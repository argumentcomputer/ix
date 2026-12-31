import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.IxVMBridge.V7Envelope
import Ix.Cert.MultiStark.V7PureVerifierSound

/-! # Transparent v7 direct receipts

The installed backend receives the host's serialized IxVM claim. Both
decoders below read the arguments of that call. The probability experiment
has one fixed verification key and lets the output register select the
claim and envelope together.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Ix.Cert.Aggr.V7DirectReceipt

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Cryptix.Merkle.Blake2b8Way
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier
open Ix.Cert.MultiStark.V7PureVerifierSound
open Ix.Cert.IxVMBridge (claimFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)
open IxVM.Refinement (packDigest)
open Ix.Cert.Aggr.RelativizedQrom (discharge_hForge_of_dbSupports)

abbrev Batch := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  v7InputMmcs.MultiProof v7FriMmcs.MultiProof

/-- Every witness is read from the accepted call. In particular the
singleton row is the concatenation over *all* shard headers. -/
theorem accepted {vk env : ByteArray} {idx : Nat} {claim : Ix.Claim}
    (ok : v7Backend.verifyV7Envelope false vk (ixvmClaimsBytes idx claim) env = .ok ()) :
    ∃ (k : DecodedV7Key) (pb : Batch) (row : Array Goldilocks),
      decodeV7Key vk = some k ∧
      decodeV7ProofBytes (env.extract 141 env.size) = some pb ∧
      decodeClaims (ixvmClaimsBytes idx claim) = some #[row] ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = #[row] ∧
      row.size = 18 ∧
      row.toList.map baseToFp = claimFp idx (packDigest (Address.b2m16 claim.ser)) ∧
      env.extract 77 141 = v7ClaimDigest64 #[row] ∧
      verifyProtocolV7Bytes vk (ixvmClaimsBytes idx claim) (env.extract 141 env.size) = true ∧
      v7BatchPreambleOk false 0 0 k.sys pb = true ∧
      PreOk k.sys (v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble ∧
      RowBudgetOk k.sys (v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble := by
  obtain ⟨body, ⟨_, w, digest⟩, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.accepted_parts ok
  simp only [Bool.false_eq_true, ↓reduceIte] at body
  obtain ⟨_, k, rows, pb, key, wire, decoded, _, _, _, degree, _, _, _, _, _, _, _, _, _, pre,
    _, _, _, _, _, _, _, fold, _, _⟩ := verifyProtocolV7Bytes_sound_guards body
  obtain ⟨row, rowWire, words⟩ := Ix.Cert.IxVMBridge.claimsFor_ixvmClaimsBytes idx claim
  have eq := Option.some.inj (wire.symm.trans rowWire)
  rw [eq] at fold
  rw [Option.some.inj (w.symm.trans rowWire)] at digest
  obtain ⟨bounds, budget, _⟩ := v7BatchPreambleOkWith_within_v7BatchBounds degree pre
  exact ⟨k, pb, row, key, decoded, rowWire, fold,
    by simpa [claimFp] using congrArg List.length words, words, digest, body, pre, bounds, budget⟩


private theorem header_claims {hs : List (ShardHeader Goldilocks Digest64)}
    {h : ShardHeader Goldilocks Digest64} (mem : h ∈ hs)
    {row : Array Goldilocks} (fold : hs.foldl (fun a h => a ++ h.claims) #[] = #[row]) :
    h.claims.size ≤ 1 ∧ ∀ c ∈ h.claims, c = row := by
  have assoc (xs : List (ShardHeader Goldilocks Digest64)) (a : Array (Array Goldilocks)) :
      xs.foldl (fun acc h => acc ++ h.claims) a =
        a ++ xs.foldl (fun acc h => acc ++ h.claims) #[] := by
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (a ++ x.claims), ih (#[] ++ x.claims)]
      simp [Array.append_assoc]
  obtain ⟨l, r, eq⟩ := List.append_of_mem mem
  rw [eq, List.foldl_append, List.foldl_cons, assoc r] at fold
  constructor
  · have sizes := congrArg Array.size fold
    simp only [Array.size_append, Array.size_singleton] at sizes
    omega
  · intro c hc
    have m : c ∈ #[row] := by
      rw [← fold]
      exact Array.mem_append.mpr (.inl (Array.mem_append.mpr (.inr hc)))
    simpa using m

/-- One set of bounds suffices across the adversary's different choices of
batch, provided that the key's maximum message length covers the VM row. -/
theorem canonical {k : DecodedV7Key} {pb : Batch} {row : Array Goldilocks}
    (capacity : 18 ≤ (v7CanonicalBounds k.sys).len)
    (fold : pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = #[row])
    (size : row.size = 18)
    (pre : v7BatchPreambleOk false 0 0 k.sys pb = true)
    (bounds : PreOk k.sys (v7BatchBounds k.sys pb.batch.preamble) pb.batch.preamble) :
    PreOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble ∧
    RowBudgetOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble := by
  have guards := v7BatchPreambleOkWith_sound pre
  obtain ⟨_, shards, _, _, _, _, _, _, closure, _, _, rows, lookups, _⟩ := guards
  obtain ⟨_, msgs, lengths⟩ := checkClosurePairsV7_sound closure
  refine ⟨⟨shards.trans (by decide : 4096 ≤ 65536), ?_, msgs, ?_⟩, rows, lookups⟩
  · intro h mem
    have head := bounds.header h mem
    rw [← Array.foldl_toList] at fold
    obtain ⟨count, singleton⟩ := header_claims (Array.mem_toList_iff.mpr mem) fold
    refine ⟨head.active, head.logDegrees, head.logDegree_le, count, ?_⟩
    intro c hc
    rw [singleton c hc, size]
    exact capacity
  · intro m hm
    rw [lengths m hm]
    exact Nat.le_trans (by decide : 3 ≤ 18) capacity

/-- The output is read exclusively from the algorithm's register. The
compressed oracle's database is invisible to the output function. -/
def Forged {X W Y : Type*} (vk : ByteArray) (idx : Nat)
    (out : X × W → Ix.Claim × ByteArray) (Run : Ix.Claim → ByteArray → Prop)
    (s : COState (X × W) X Y) : Prop :=
  v7Backend.verifyV7Envelope false vk (ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = .ok () ∧
    ¬ Run (out s.1).1 (out s.1).2


private theorem support {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P]
    (ψ : QState S) [DecidablePred (fun s => ψ s ≠ 0 ∧ P s)] :
    measProb P ψ = measProb (fun s => ψ s ≠ 0 ∧ P s) ψ := by
  unfold measProb
  congr 1
  funext s
  by_cases zero : ψ s = 0 <;> simp [proj, zero]

private theorem nil_doomed {fslots slots width : Nat}
    (k : DecodedV7Key) (V : Variant Goldilocks GoldilocksExt5 Digest64) :
    v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
      k.sys V (v7CanonicalBounds k.sys) 0 .nil := by
  unfold v7SdoomedForSys
  split
  · exact sdoomedPinnedMultiV7InnerLb3_nil _ _ _
  · exact sdoomedPinnedMultiV7Lb4_nil _ _ _


/-- The model must explain how the actual accepted batch and a failure of
the specified execution relation give a supported transcript or a collision.
This is a conditional statement about the named compressed-oracle run.
Only states of nonzero amplitude require that explanation. The event being
measured still depends solely on the output register. -/
theorem qrom_bound
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (vk : ByteArray) (idx : Nat) (out : X × W → Ix.Claim × ByteArray)
    (Run : Ix.Claim → ByteArray → Prop) [DecidablePred (Forged (Y := Y) vk idx out Run)]
    {fslots slots width : ℕ}
    (V : Variant Goldilocks GoldilocksExt5 Digest64)
    (capacity : ∀ k, decodeV7Key vk = some k → 18 ≤ (v7CanonicalBounds k.sys).len)
    (hfslots : 32 ≤ fslots)
    (hslots : ∀ k, decodeV7Key vk = some k → k.sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width) (r : ℕ)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Goldilocks GoldilocksExt5 Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    {U : X → Y → QState W → QState W} (hU : ∀ x u, IsUnitary (U x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ j, alg.oracleU j = compressedOracle U)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (bridge : ∀ (s : COState (X × W) X Y) (k : DecodedV7Key) (pb : Batch)
        (row : Array Goldilocks),
      runAlg alg (Q + Nv) s ≠ 0 →
      v7Backend.verifyV7Envelope false vk (ixvmClaimsBytes idx (out s.1).1) (out s.1).2 = .ok () →
      ¬ Run (out s.1).1 (out s.1).2 →
      decodeV7Key vk = some k →
      decodeV7ProofBytes ((out s.1).2.extract 141 (out s.1).2.size) = some pb →
      decodeClaims (ixvmClaimsBytes idx (out s.1).1) = some #[row] →
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = #[row] →
      row.toList.map baseToFp =
        claimFp idx (packDigest (Address.b2m16 (out s.1).1.ser)) →
      PreOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble →
      RowBudgetOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble →
      DbHasCollision obs s.2 ∨
        ∃ i t, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
          ¬ v7SdoomedForSys (fslots := fslots) (slots := slots) (width := width)
              k.sys V (v7CanonicalBounds k.sys) i t) :
    measProb (Forged vk idx out Run) (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb (Forged vk idx out Run) (runAlg alg (Q + Nv)) < 1 := by
  classical
  cases key : decodeV7Key vk with
  | none =>
    have no : ∀ s, ¬ Forged (Y := Y) vk idx out Run s := by
      intro s bad
      obtain ⟨_, _, _, hk, _⟩ := accepted bad.1
      rw [key] at hk
      cases hk
    have zero : proj (Forged vk idx out Run) (runAlg alg (Q + Nv)) = 0 := by
      funext s
      simp [proj, no]
    unfold measProb
    rw [zero, sqNorm_zero]
    exact ⟨sq_nonneg _, zero_lt_one⟩
  | some k =>
    have rbr := decodeV7Key_rbrSound_multi key V hfslots (hslots k key) hwidth r
    let E := fun s => runAlg alg (Q + Nv) s ≠ 0 ∧ Forged vk idx out Run s
    have contain := discharge_hForge_of_dbSupports (r := r) (decodeChal := decodeChal)
      (extractChal := extractChal) (obs := obs) (nil_doomed k V) E (by
        rintro s ⟨nz, ok, bad⟩
        obtain ⟨k', pb, row, hk, decoded, wire, fold, size, words, _, _, pre, bounds, _⟩ :=
          accepted ok
        have eq := Option.some.inj (hk.symm.trans key)
        subst k'
        obtain ⟨hp, hr⟩ := canonical (capacity k key) fold size pre bounds
        exact bridge s k pb row nz ok bad key decoded wire fold words hp hr)
    rw [support (Forged vk idx out Run) (runAlg alg (Q + Nv))]
    exact ⟨v7_compressed_oracle_128bit_pq rbr (fun _ _ => le_rfl) (by positivity) le_rfl
      decodeChal extractChal hExtract obs hObs hU alg hO hN E contain,
      v7_compressed_oracle_128bit_pq_sub_one rbr (fun _ _ => le_rfl) (by positivity) le_rfl
        decodeChal extractChal hExtract obs hObs hU alg hO hN E contain⟩

/-- info: 'Ix.Cert.Aggr.V7DirectReceipt.qrom_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms qrom_bound

/-- info: 'Ix.Cert.Aggr.V7DirectReceipt.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical

/-- info: 'Ix.Cert.Aggr.V7DirectReceipt.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted

end Ix.Cert.Aggr.V7DirectReceipt
