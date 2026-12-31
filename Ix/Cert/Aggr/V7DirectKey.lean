import Ix.Cert.Aggr.V7DirectReceipt
import Ix.Cli.BatchVerifierLean
import CryptixProofs.CertiFRI.P3.KeyCanonical

/-! # The direct transparent v7 key and batch transcript

The CLI's key-only hook uses the cursor reader in `StarkKey`. The
transparent backend uses the CertiFRI reader. We distinguish those calls
and compare the lookup widths computed from both results. The batch
variant below is fixed by the key independently of the chosen receipt.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Ix.Cert.Aggr.V7DirectKey

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.ConsumerKeyCheck (consumerKeyOnlyCheckAuto consumerKeyOnlyCheckV7)
open Ix.Cert.MultiStark.V7PureVerifier
open Ix.Cert.MultiStark.V7PureVerifierSound
open Ix.Cli.BatchVerifier (ixvmClaimLength)

/-- The actual key-only hook and claim length used on the direct VM path. -/
theorem installed :
    Ix.Cli.BatchVerifierLean.hooks.fixedKeyOnlyChecker? = some consumerKeyOnlyCheckAuto ∧
    ixvmClaimLength = 18 := ⟨rfl, rfl⟩

private theorem layout {vk : ByteArray} {k : DecodedV7Key}
    (key : decodeV7Key vk = some k) :
    2 ≤ vk.size ∧ vk.get! 0 = 8 ∧ vk.get! 1 = 0 := by
  obtain ⟨rest, h⟩ := (decodeV7KeyWith_sound_guards key).1
  have header : vk.data.toList = (8 : UInt8) :: 0 :: rest := (u16_reads h).2.symm
  have get (i : Nat) (x : UInt8) (hx : vk.data.toList[i]? = some x) : vk.get! i = x := by
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hx
    change vk.data[i]! = x
    rw [getElem!_pos vk.data i (by simpa using hlt)]
    exact heq
  refine ⟨?_, get 0 8 (by rw [header]; rfl), get 1 0 (by rw [header]; rfl)⟩
  change 2 ≤ vk.data.size
  rw [← Array.length_toList, header]
  simp

/-- The transparent backend's own key decoder forces the layout-8 branch
of the installed dispatch, including on arbitrary key byte strings. -/
theorem dispatch {vk : ByteArray} {k : DecodedV7Key}
    (key : decodeV7Key vk = some k) (n : Nat) :
    consumerKeyOnlyCheckAuto n vk = consumerKeyOnlyCheckV7 n vk := by
  obtain ⟨sz, b0, b1⟩ := layout key
  simp [consumerKeyOnlyCheckAuto, sz, b0, b1]

private def sameWidths (a b : Array (Array Nat)) : Bool := decide (a = b)

/-- Compare each lookup width in circuit and lookup order, including
boundaries between circuits. This is a separate per-key certificate.
The CLI's key-only check and the transparent decoder remain unchanged. -/
def checkAgreement (vk : ByteArray) : Bool :=
  match StarkKey.validateV7WithSystem vk true, decodeV7Key vk with
  | .ok (sys, _), some k =>
    sameWidths (sys.circuits.map (fun c => c.lookups.map fun l => l.args.size))
      (k.sys.circuits.map (fun c => c.graph.lookups.map fun l => l.args.size))
  | _, _ => false

/-- Transfer the length bound checked by the installed hook to the
canonical model of the actual transparent key. -/
theorem capacity {vk : ByteArray} (check : consumerKeyOnlyCheckAuto ixvmClaimLength vk = true)
    (agree : checkAgreement vk = true) :
    ∀ k, decodeV7Key vk = some k → 18 ≤ (v7CanonicalBounds k.sys).len := by
  intro k key
  rw [dispatch key] at check
  unfold consumerKeyOnlyCheckV7 at check
  cases read : StarkKey.validateV7WithSystem vk true with
  | error e => simp [read] at check
  | ok result =>
    obtain ⟨sys, digest⟩ := result
    simp only [read, Bool.and_eq_true, decide_eq_true_eq] at check
    simp only [checkAgreement, sameWidths, read, key, decide_eq_true_eq] at agree
    have widths := congrArg (fun cs : Array (Array Nat) =>
      cs.foldl (fun acc c => c.foldl max acc) 0) agree
    simp only [Array.foldl_map] at widths
    have bound := check.1
    rw [widths] at bound
    exact bound

/-- The key admission guard checks all six sizes used by the bounded
natural number decoder. -/
theorem canonical_sizes {vk : ByteArray} {k : DecodedV7Key} (key : decodeV7Key vk = some k) :
    BoundsLE k.sys (v7CanonicalBounds k.sys) (Goldilocks.order - 1) := by
  obtain ⟨_, _, _, degree, _, _, _, _, _, _, _, _, pin, _⟩ :=
    decodeV7KeyWith_sound_guards key
  unfold _root_.MultiStark.V7.PureVerifierV7.pinningOkV7 at pin
  dsimp only at pin
  split at pin
  · cases pin
  have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp pin).2
  change max (max (max k.sys.circuits.size
      (_root_.MultiStark.V7.PureVerifierV7.v7MaxLogDegree k.sys.fri.logBlowup false))
      (max (v7CanonicalBounds k.sys).shards (v7CanonicalBounds k.sys).claims))
    (max (v7CanonicalBounds k.sys).messages (v7CanonicalBounds k.sys).len) < Goldilocks.order at bound
  rw [← degree] at bound
  constructor <;> omega

/-- The bounded decoder of the idealized pinned batch argument. The key
fixes this variant before the algorithm chooses a proof. An invalid key
has no recognized preamble. -/
noncomputable def variant (vk : ByteArray) : Variant Goldilocks GoldilocksExt5 Digest64 :=
  match decodeV7Key vk with
  | none => ⟨fun _ => none, fun _ => 0⟩
  | some k => batchVariant k.sys (v7CanonicalBounds k.sys) (Goldilocks.order - 1)

/-- An admitted preamble is recovered from its actual initial message
by the one key-selected decoder, independently of claim and proof. -/
theorem first_message {vk : ByteArray} {k : DecodedV7Key}
    {p : BatchPreamble Goldilocks Digest64} (key : decodeV7Key vk = some k)
    (pre : PreOk k.sys (v7CanonicalBounds k.sys) p) :
    (variant vk).dec0 (batchFirstMessage k.sys p) = some p := by
  simp only [variant, key]
  exact batchVariant_dec0 (EF := GoldilocksExt5) starkModel.base (canonical_sizes key)
    (Fp5Model.natCast_inj_le (by decide)) pre

/-- The per-shard message identifies its position even when multiple
headers or proofs have identical contents. -/
theorem shard_message {vk : ByteArray} {k : DecodedV7Key} {pb : V7DirectReceipt.Batch}
    (key : decodeV7Key vk = some k)
    (pre : PreOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble)
    (count : pb.batch.proofs.size = pb.batch.preamble.headers.size)
    (γ : GoldilocksExt5) (i : Nat) (hi : i < pb.batch.proofs.size) :
    (variant vk).shard (.ext γ :: observeNat i :: secondMessage pb.batch.proofs[i]) = i := by
  have bound : i ≤ Goldilocks.order - 1 := by
    rw [count] at hi
    exact (hi.le.trans pre.shards).trans (canonical_sizes key).shards
  simp only [variant, key]
  exact batchVariant_shard starkModel.base _ _ (Fp5Model.natCast_inj_le (by decide))
    γ bound (secondMessage pb.batch.proofs[i])

/-- The direct backend fixes the VM row and the key-only consumer check
provides its budget. The same decoder recovers the preamble and each
numbered proof position for every allowed choice of claim and envelope. -/
theorem covered {vk env : ByteArray} {idx : Nat} {claim : Ix.Claim}
    (check : consumerKeyOnlyCheckAuto ixvmClaimLength vk = true)
    (agree : checkAgreement vk = true)
    (ok : Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope false vk
      (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim) env = .ok ()) :
    ∃ (k : DecodedV7Key) (pb : V7DirectReceipt.Batch) (row : Array Goldilocks),
      decodeV7Key vk = some k ∧
      decodeV7ProofBytes (env.extract 141 env.size) = some pb ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = #[row] ∧
      row.toList.map baseToFp = Ix.Cert.IxVMBridge.claimFp idx
        (IxVM.Refinement.packDigest (Address.b2m16 claim.ser)) ∧
      PreOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble ∧
      RowBudgetOk k.sys (v7CanonicalBounds k.sys) pb.batch.preamble ∧
      (variant vk).dec0 (batchFirstMessage k.sys pb.batch.preamble) = some pb.batch.preamble ∧
      1 ≤ pb.batch.proofs.size ∧
      pb.batch.proofs.size = pb.batch.preamble.headers.size ∧
      ∀ (γ : GoldilocksExt5) (i : Nat) (hi : i < pb.batch.proofs.size),
        (variant vk).shard (.ext γ :: observeNat i :: secondMessage pb.batch.proofs[i]) = i := by
  obtain ⟨k, pb, row, key, decoded, _, fold, size, words, _, _, pre, bounds, _⟩ :=
    V7DirectReceipt.accepted ok
  obtain ⟨hp, hr⟩ :=
    V7DirectReceipt.canonical (capacity check agree k key) fold size pre bounds
  obtain ⟨pos, _, count, _⟩ := v7BatchPreambleOkWith_sound pre
  exact ⟨k, pb, row, key, decoded, fold, words, hp, hr, first_message key hp,
    count.symm ▸ pos, count, shard_message (pb := pb) key hp count⟩

/-- Equal maxima are insufficient. Reordering the widths or moving the
circuit boundary invalidates the comparison. -/
theorem width_controls :
    sameWidths #[#[18, 3], #[4]] #[#[18, 3], #[4]] = true ∧
    sameWidths #[#[18, 3], #[4]] #[#[3, 18], #[4]] = false ∧
    sameWidths #[#[18, 3], #[4]] #[#[18], #[3, 4]] = false := by decide +kernel

/-- Failed decoders never agree, even on the transparent layout tag. -/
theorem rejects_short :
    checkAgreement ByteArray.empty = false ∧ checkAgreement ⟨#[8, 0]⟩ = false := by
  decide +kernel

/-- info: 'Ix.Cert.Aggr.V7DirectKey.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed

/-- info: 'Ix.Cert.Aggr.V7DirectKey.dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dispatch

/-- info: 'Ix.Cert.Aggr.V7DirectKey.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capacity

/-- info: 'Ix.Cert.Aggr.V7DirectKey.canonical_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonical_sizes

/-- info: 'Ix.Cert.Aggr.V7DirectKey.first_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_message

/-- info: 'Ix.Cert.Aggr.V7DirectKey.shard_message' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shard_message

/-- info: 'Ix.Cert.Aggr.V7DirectKey.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered

/-- info: 'Ix.Cert.Aggr.V7DirectKey.width_controls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms width_controls

/-- info: 'Ix.Cert.Aggr.V7DirectKey.rejects_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rejects_short

end Ix.Cert.Aggr.V7DirectKey
