import Ix.Cert.Whir.SingleDigestHost
import Ix.Cert.IxVMBridge.V7Envelope

/-! # Direct transparent and hiding v7 verification on a single-digest table

The same table handles mode-specific layout-8 and layout-9 key readers,
the complete framed claim, the batch challenger, transparent and salted
MMCS leaves, and internal nodes. The private envelope core still owns all
header and policy checks. Each concrete equality covers error returns.

The table is a function on initialized BLAKE2b states and whole messages.
These are deterministic equalities, with no distribution or query bound.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Direct

open Cryptix.CertiFRI
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain V7Challenger)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle chInitWith chSampleU64With
  chFlushWith chSqueezeBlockWith chSampleBaseAuxWith chSampleExt5AuxWith)
open Cryptix.Merkle.Blake2b8Way
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open _root_.MultiStark.V7.PureVerifierV7
open private BatchHashes BatchHashes.mk productionHashes decodeV7KeyReader decodeV7ZkKeyReader
  verifyProtocolV7DecodedWith verifyProtocolV7ZkDecodedWith verifyEnvelopeUsing vkAuthUsing
  from MultiStark.Modules.V7.PureVerifierV7

private def sampleBits (H : WhirHashOracle) (c : V7Challenger) (bits : Nat) :
    V7Challenger × UInt64 :=
  let (c', w) := chSampleU64With H c
  if bits == 0 then (c', 0)
  else (c', w &&& ((1 <<< bits.toUInt64) - 1))

private theorem byte_concrete : blake2bWhirOracle.hashBytes = Blake2bDomain.hashBytes := rfl

private theorem flush_concrete (c : V7Challenger) :
    chFlushWith blake2bWhirOracle c = V7Challenger.flushIfPending c := by
  simp only [chFlushWith, V7Challenger.flushIfPending, byte_concrete]

private theorem squeeze_concrete (c : V7Challenger) :
    chSqueezeBlockWith blake2bWhirOracle c = V7Challenger.squeezeBlock c := by
  simp only [chSqueezeBlockWith, V7Challenger.squeezeBlock, flush_concrete, byte_concrete]

private theorem word_concrete :
    chSampleU64With blake2bWhirOracle = V7Challenger.sampleU64 := by
  funext c
  simp only [chSampleU64With, V7Challenger.sampleU64, flush_concrete, squeeze_concrete]

private theorem bits_concrete : sampleBits blake2bWhirOracle = V7Challenger.sampleBits := by
  funext c n
  rw [sampleBits, V7Challenger.sampleBits, word_concrete]

private theorem base_concrete (n : Nat) (c : V7Challenger) :
    chSampleBaseAuxWith blake2bWhirOracle n c = V7Challenger.sampleBaseAux n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [chSampleBaseAuxWith, V7Challenger.sampleBaseAux]
    simp only [ih, word_concrete]
    cases Goldilocks.ofCanonical? (V7Challenger.sampleU64 c).2 <;> rfl

private theorem ext_concrete :
    chSampleExt5AuxWith blake2bWhirOracle = V7Challenger.sampleExt5Aux := by
  funext n c
  simp only [chSampleExt5AuxWith, V7Challenger.sampleExt5Aux, base_concrete]
  rfl

private def hasher {T : Type} (H : WhirHashOracle) (leaf node : Blake2bDomain)
    (encode : Array T → ByteArray) : MerkleHasher T Digest64 where
  hashRows row := H.hashBytes leaf (encode row)
  compress := H.compressPair node

private def batch (H : Oracle) : BatchHashes :=
  let h := whir H
  BatchHashes.mk (chInitWith h) (chSampleExt5AuxWith h) (sampleBits h)
    (hasher h .v7MerkleLeaf .v7MerkleCompress baseRowBytes)
    (hasher h .v7MerkleLeaf .v7MerkleCompress ext5RowBytes)
    (hasher h .v7ZkMerkleLeaf .v7ZkMerkleCompress saltedBaseRowBytes)
    (hasher h .v7ZkMerkleLeaf .v7ZkMerkleCompress saltedExt5RowBytes)

private theorem batch_concrete : batch concrete = productionHashes := by
  simp only [batch, whir_concrete, ext_concrete, bits_concrete, productionHashes, hasher,
    v7BaseHasher, v7Ext5Hasher, v7ZkBaseHasher, v7ZkExt5Hasher]
  rfl

def key (H : Oracle) (vk : ByteArray) : Option DecodedV7Key :=
  (decodeV7KeyReader ixV7RomPolicy (fun bytes => H (query .v7VerifyingKey bytes))).run vk

def zkKey (H : Oracle) (vk : ByteArray) : Option DecodedV7ZkKey :=
  (decodeV7ZkKeyReader ixV7RomPolicy (fun bytes => H (query .v7ZkVerifyingKey bytes))).run vk

def authKey (H : Oracle) : ByteArray → Except String Digest64 :=
  vkAuthUsing (key H) (fun bytes => H (query .v7VkAuth bytes))

def digest (H : Oracle) (rows : Array (Array Goldilocks)) : ByteArray :=
  (H (query .v7Claim (encodeClaims rows))).toBytes

/-- Both direct modes execute the deployed checks, including the mode-specific
key reader, proof size limit, challenger health and pinning. -/
def verify (H : Oracle) : Bool → ByteArray → ByteArray → ByteArray → Except String Unit :=
  verifyEnvelopeUsing (batch H) ixV7RomPolicy (key H) (zkKey H) (digest H)

theorem key_concrete : key concrete = Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key := rfl

theorem zkKey_concrete : zkKey concrete = Ix.Cert.MultiStark.V7PureVerifier.decodeV7ZkKey := rfl

theorem authKey_concrete :
    authKey concrete = Ix.Cert.MultiStark.V7PureVerifier.v7VkAuthDigest64OfKeyBytes := rfl

theorem verify_concrete :
    verify concrete = Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes := by
  rw [verify, batch_concrete]
  rfl

theorem installed : verify concrete = v7Backend.verifyV7Envelope := verify_concrete

/-- The checks after a successful key read retain the original bounded
body decoders, preamble admission and canonical witness requirements. -/
def check (H : Oracle) :=
  verifyProtocolV7DecodedWith (batch H) ixV7RomPolicy

def checkZk (H : Oracle) :=
  verifyProtocolV7ZkDecodedWith (batch H) ixV7RomPolicy

private theorem checked_rows {H : Oracle} {k : DecodedV7Key}
    {rows : Array (Array Goldilocks)} {body : ByteArray}
    (ok : check H k rows body = true) :
    bodyClaims false body = some rows := by
  unfold check verifyProtocolV7DecodedWith at ok
  split at ok
  · rename_i pb hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [bodyClaims, Bool.false_eq_true, ↓reduceIte, hp]
    exact congrArg some ok.1.1.2
  · cases ok

private theorem checked_rows_zk {H : Oracle} {k : DecodedV7ZkKey}
    {rows : Array (Array Goldilocks)} {body : ByteArray}
    (ok : checkZk H k rows body = true) :
    bodyClaims true body = some rows := by
  unfold checkZk verifyProtocolV7ZkDecodedWith at ok
  split at ok
  · rename_i pb hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [bodyClaims, ↓reduceIte, hp]
    exact congrArg some ok.1.1.2
  · cases ok

open Ix.Cert.IxVMBridge.V7Envelope
open private bind_throw except_ok_else except_ok_then except_assert except_reject
  from Ix.Cert.IxVMBridge.V7Envelope

/-- Acceptance under any single table checks the exact mode, the key
read by that mode, the complete framed wire and the same rows in the
proof body. This uses no collision or key-provenance premise. -/
theorem accepted {H : Oracle} {zk : Bool} {vk wire env : ByteArray}
    (ok : verify H zk vk wire env = .ok ()) :
    141 ≤ env.size ∧ env.size ≤ 141 + MAX_PROOF_BYTES ∧
    env.get! 1 = (if zk then 2 else 0) ∧
    env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
    ∃ rows, decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      bodyClaims zk (env.extract 141 env.size) = some rows ∧
      (if zk then ∃ k, zkKey H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
          checkZk H k rows (env.extract 141 env.size) = true
       else ∃ k, key H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
          check H k rows (env.extract 141 env.size) = true) := by
  cases zk <;> simp only [verify, verifyEnvelopeUsing, Bool.false_eq_true, ↓reduceIte,
    bind_throw, except_ok_else, except_ok_then] at ok ⊢
  all_goals
    obtain ⟨_, _, _, lo, hi, tag, _, _, _, _, _, _, ok⟩ := ok
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at tag
    refine ⟨Nat.le_of_not_lt lo, Nat.le_of_not_lt hi, tag.1.1.2, ?_⟩
    cases hc : decodeClaims wire <;> simp only [hc, except_ok_else] at ok
    · exact (except_reject _ ok).elim
    have canonical := Ix.Cert.MultiStark.Ep1Claim.encodeClaims_of_decodeClaims hc
    have hd : env.extract 77 141 = (H (query .v7Claim wire)).toBytes := by
      rw [canonical]
      simpa only [digest, bne_iff_ne, not_not] using ok.1
    refine ⟨hd, _, rfl, canonical, ?_⟩
  · cases hk : key H vk <;> simp only [hk, except_ok_else, except_assert] at ok
    · exact (except_reject _ ok.2).elim
    exact ⟨checked_rows (H := H) ok.2.2.2, _, rfl, by simpa using ok.2.1, ok.2.2.2⟩
  · cases hk : zkKey H vk <;> simp only [hk, except_ok_else, except_assert] at ok
    · exact (except_reject _ ok.2).elim
    exact ⟨checked_rows_zk (H := H) ok.2.2.2, _, rfl, by simpa using ok.2.1, ok.2.2.2⟩

open Ix.Cert.IxVMBridge (claimFp aggrClaimFp)
open Ix.Cert.MultiStark (baseToFp)
open IxVM.Refinement (packDigest)

/-- The VM entry sees all 16 words of the same table's B2M16 address. -/
theorem accepted_vm {H : Oracle} {zk : Bool} {vk env : ByteArray} {idx : Nat} {c : Ix.Claim}
    (ok : verify H zk vk (vmWire H idx c) env = .ok ()) :
    ∃ row : Array Goldilocks, row.size = 18 ∧
      bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp = claimFp idx (packDigest (address H (Ix.Claim.ser c))) ∧
      env.extract 77 141 = digest H #[row] := by
  obtain ⟨row, read, words⟩ := vmWire_claim H idx c
  obtain ⟨_, _, _, eq, rows, decoded, canonical, checked, _⟩ := accepted ok
  have same := Option.some.inj (decoded.symm.trans read)
  subst rows
  rw [canonical] at eq
  have size := congrArg List.length words
  simp only [List.length_map, Array.length_toList, claimFp, List.length_cons, List.length_ofFn] at size
  exact ⟨row, size, checked, words, eq⟩

/-- The aggregate entry sees the two complete B2M16 addresses on the
same table. Agreement of the identity bytes with the chosen key files
is an independent obligation for the caller. -/
theorem accepted_aggregate {H : Oracle} {zk : Bool} {vk env ids statement : ByteArray} {idx : Nat}
    (ok : verify H zk vk (aggregateWire H ids idx statement) env = .ok ()) :
    ∃ row : Array Goldilocks, row.size = 34 ∧
      bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (address H ids)) (packDigest (address H statement)) ∧
      env.extract 77 141 = digest H #[row] := by
  obtain ⟨row, read, words⟩ := aggregateWire_claim H ids idx statement
  obtain ⟨_, _, _, eq, rows, decoded, canonical, checked, _⟩ := accepted ok
  have same := Option.some.inj (decoded.symm.trans read)
  subst rows
  rw [canonical] at eq
  have size := congrArg List.length words
  simp only [List.length_map, Array.length_toList, aggrClaimFp, List.length_cons,
    List.length_append, List.length_ofFn] at size
  exact ⟨row, size, checked, words, eq⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_vm

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_aggregate

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.key_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.zkKey_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zkKey_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.authKey_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms authKey_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.verify_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed

end Ix.Cert.Whir.SingleDigest.Direct
