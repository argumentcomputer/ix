import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.FastLookupExtra
import IxCCAiur.Compression.StarkWireWords
import IxCCAiur.Compression.StarkWireWordsBridge
import IxCCAiur.Compression.RecursionEntryCanon
import IxCCAiur.Compression.Blake3BlocksBlk

/-!
# Narrow-tiling equation overrides for compiled fixed-hop verifiers

Provides equation theorems for helpers in `StarkWire`, `CompressWrapPure`, and
`CompressionFastLookupExtra` that minimize template-row count under narrow (`W=20`)
`tiling2` lowering:

1. `readU64LE_eq_pop4`: parses 8 canonical bytes via two calls to a flat 4-byte helper
   (`pop4Bytes`) with a single `div 256` sum check, avoiding deep 8-way nested match/if
   return muxes.
2. `takeU32Quad'_eq_words` / `takeBlock64_eq_words`: reads 4-word / 16-word blocks via
   `StarkWire.takeU32Word'` without a 16-cons fast-path branch.
3. `blake3U64RowLoop_eq_flat`: extracts per-block BLAKE3 flag computation into a scalar
   `blake3BlockFlags` helper before `blake3Compress`, avoiding join points carrying the
   16-word `Block16` across flag branches.
4. `bucketUpdate1pt_eq_via_2pt`: routes 1-point reduced-opening folds through
   `CompressionFastLookupExtra.roFold2ptChecked` with duplicated opening list `pz0`,
   reusing the certified `goldilocks.ro_fold2pt` intrinsic.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure CompressionFastLookupExtra

namespace CompressionFastTiling2

/-! ### 4-byte flat canonical reader for `StarkWire.readU64LE` -/

/-- Result of reading four canonical bytes (`< 256`) from a `ByteList`. -/
structure Pop4Out where
  ok : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Read four canonical bytes (`< 256`) with a single `div 256` sum check. -/
@[circuit_noinline]
def pop4Bytes (s : ByteList) : Pop4Out :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    if b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 == 0 then
      { ok := 1, b0 := b0, b1 := b1, b2 := b2, b3 := b3, rest := rest }
    else
      { ok := 0, b0 := 0, b1 := 0, b2 := 0, b3 := 0, rest := .nil }
  | _ => { ok := 0, b0 := 0, b1 := 0, b2 := 0, b3 := 0, rest := .nil }

/-- Equation override for `StarkWire.readU64LE` via two flat `pop4Bytes` calls. -/
theorem readU64LE_eq_pop4 (s : ByteList) :
    StarkWire.readU64LE s =
      let r0 := pop4Bytes s
      if r0.ok == 0 then { ok := 0, val := u64Zero, rest := .nil }
      else
        let r1 := pop4Bytes r0.rest
        if r1.ok == 0 then { ok := 0, val := u64Zero, rest := .nil }
        else
          { ok := 1
            val :=
              { b0 := r0.b0, b1 := r0.b1, b2 := r0.b2, b3 := r0.b3
                b4 := r1.b0, b5 := r1.b1, b6 := r1.b2, b7 := r1.b3 }
            rest := r1.rest } := by
  cases s with
  | nil => rfl
  | cons b0 s1 =>
  cases s1 with
  | nil => rfl
  | cons b1 s2 =>
  cases s2 with
  | nil => rfl
  | cons b2 s3 =>
  cases s3 with
  | nil => rfl
  | cons b3 s4 =>
    have h4 : ∀ a b c d : Nat, (a + b + c + d == 0) = true ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      intro a b c d; simp [beq_iff_eq]; omega
    cases s4 with
    | nil =>
      simp only [StarkWire.readU64LE, pop4Bytes]
      split <;> rfl
    | cons b4 s5 =>
    cases s5 with
    | nil =>
      simp only [StarkWire.readU64LE, pop4Bytes]
      split <;> rfl
    | cons b5 s6 =>
    cases s6 with
    | nil =>
      simp only [StarkWire.readU64LE, pop4Bytes]
      split <;> rfl
    | cons b6 s7 =>
    cases s7 with
    | nil =>
      simp only [StarkWire.readU64LE, pop4Bytes]
      split <;> rfl
    | cons b7 rest =>
      simp only [StarkWire.readU64LE, pop4Bytes]
      by_cases h0 : (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 == 0) = true
      · by_cases h1 : (b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0) = true
        · have hall :
              (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
                b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0) = true := by
            rw [h4] at h0 h1
            simp [h0, h1]
          simp [h0, h1, hall]
        · have hnot :
              (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
                b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0) = false := by
            cases hc :
                (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
                  b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0)
            · rfl
            · exfalso; apply h1; rw [h4]
              simp only [beq_iff_eq] at hc; omega
          simp [h0, h1, hnot]
      · have hnot :
            (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
              b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0) = false := by
          cases hc :
              (b0 / 256 + b1 / 256 + b2 / 256 + b3 / 256 +
                b4 / 256 + b5 / 256 + b6 / 256 + b7 / 256 == 0)
          · rfl
          · exfalso; apply h0; rw [h4]
            simp only [beq_iff_eq] at hc; omega
        simp [h0, hnot]

/-! ### Word-level `takeU32Quad'` and `takeBlock64` without 16-cons branches -/

/-- Equation override for `StarkWire.takeU32Quad'` via four `StarkWire.takeU32Word'` calls. -/
theorem takeU32Quad'_eq_words (s : ByteList) :
    StarkWire.takeU32Quad' s =
      let t0 := StarkWire.takeU32Word' s
      let t1 := StarkWire.takeU32Word' t0.rest
      let t2 := StarkWire.takeU32Word' t1.rest
      let t3 := StarkWire.takeU32Word' t2.rest
      { word0 := t0.word, word1 := t1.word, word2 := t2.word, word3 := t3.word
        got := t0.got + t1.got + t2.got + t3.got
        rest := t3.rest } := by
  rw [StarkWire.takeU32Quad'_eq, StarkWire.takeU32Pair'_eq, StarkWire.takeU32Pair'_eq]
  simp [StarkWire.takeU32Word_eq_takeU32Word', Nat.add_assoc]

/-- Equation override for `StarkWire.takeBlock64` directly via sixteen `StarkWire.takeU32Word'`
calls. -/
theorem takeBlock64_eq_words (s : ByteList) :
    StarkWire.takeBlock64 s =
      let t0 := StarkWire.takeU32Word' s;      let t1 := StarkWire.takeU32Word' t0.rest
      let t2 := StarkWire.takeU32Word' t1.rest; let t3 := StarkWire.takeU32Word' t2.rest
      let t4 := StarkWire.takeU32Word' t3.rest; let t5 := StarkWire.takeU32Word' t4.rest
      let t6 := StarkWire.takeU32Word' t5.rest; let t7 := StarkWire.takeU32Word' t6.rest
      let t8 := StarkWire.takeU32Word' t7.rest; let t9 := StarkWire.takeU32Word' t8.rest
      let t10 := StarkWire.takeU32Word' t9.rest; let t11 := StarkWire.takeU32Word' t10.rest
      let t12 := StarkWire.takeU32Word' t11.rest; let t13 := StarkWire.takeU32Word' t12.rest
      let t14 := StarkWire.takeU32Word' t13.rest; let t15 := StarkWire.takeU32Word' t14.rest
      { block :=
          { m0 := t0.word, m1 := t1.word, m2 := t2.word, m3 := t3.word
            m4 := t4.word, m5 := t5.word, m6 := t6.word, m7 := t7.word
            m8 := t8.word, m9 := t9.word, m10 := t10.word, m11 := t11.word
            m12 := t12.word, m13 := t13.word, m14 := t14.word, m15 := t15.word }
        len := t0.got + t1.got + t2.got + t3.got + t4.got + t5.got + t6.got + t7.got +
               t8.got + t9.got + t10.got + t11.got + t12.got + t13.got + t14.got + t15.got
        rest := t15.rest } := by
  simp only [StarkWire.takeBlock64, StarkWire.takeU32Word_eq_takeU32Word']

/-! ### Scalar flag helper for `blake3U64RowLoop` -/

/-- Packed BLAKE3 block flags and accumulated leaf-canonicity flag. -/
structure Blake3FlagsOut where
  flags : UInt32
  ok : Bool
  deriving BEq, DecidableEq, Repr

/-- Compute the BLAKE3 compression flags word and combine `ok && takenOk` from scalar loop state
alone, avoiding live `Block16`/`Digest32` values across flag-selection or `Bool.and` join points. -/
@[circuit_noinline]
def blake3BlockFlagsOk (baseFlag : UInt32) (found blockNo : Nat) (ctrLo ctrHi : UInt32)
    (ok takenOk : Bool) : Blake3FlagsOut :=
  let empty := if found == 1 then 0 else 1
  let at15 := if blockNo == 15 then 1 else 0
  let startFlag := if blockNo == 0 then 1 else 0
  let endFlag := if empty == 1 || at15 == 1 then 2 else 0
  let isChunk0 := if ctrLo.toNat == 0 && ctrHi.toNat == 0 then 1 else 0
  let rootFlag := if empty == 1 && isChunk0 == 1 then 8 else 0
  { flags := u32AddFast baseFlag (u32OfNatMod (startFlag + endFlag + rootFlag))
    ok := ok && takenOk }

/-- Equation override for `CompressionFastLookupExtra.blake3U64RowLoop` factoring flag and
canonicity combination through `blake3BlockFlagsOk`. -/
theorem blake3U64RowLoop_eq_flat (keyCv : Digest32) (baseFlag : UInt32)
    (fuelRow : U64List) (input : CompressionFastLookup.U64Cursor) (blockNo : Nat)
    (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack) (ok : Bool) :
    blake3U64RowLoop keyCv baseFlag fuelRow input blockNo ctrLo ctrHi cv layer ok =
      match fuelRow with
      | .nil => .cont ok input blockNo ctrLo ctrHi cv layer
      | .cons _ restFuel =>
        let taken := takeU64BlockChecked input
        let fl := blake3BlockFlagsOk baseFlag taken.rest.found blockNo ctrLo ctrHi ok taken.ok
        let digest := blake3Compress cv taken.block ctrLo ctrHi (u32OfNatMod taken.len) fl.flags
        if taken.rest.found == 1 then
          if blockNo == 15 then
            let nextLo := u32AddFast ctrLo (u32Lit 1)
            let nextHi := if nextLo.toNat == 0 then u32AddFast ctrHi (u32Lit 1) else ctrHi
            blake3U64RowLoop keyCv baseFlag restFuel taken.rest 0 nextLo nextHi keyCv
              (.push layer digest) fl.ok
          else
            blake3U64RowLoop keyCv baseFlag restFuel taken.rest (blockNo + 1) ctrLo ctrHi
              digest layer fl.ok
        else
          .done fl.ok (.push layer digest) := by
  cases fuelRow with
  | nil => rfl
  | cons _ restFuel =>
    rw [blake3U64RowLoop]
    dsimp only [blake3BlockFlagsOk]
    by_cases hf : (takeU64BlockChecked input).rest.found == 1
    · by_cases hb : blockNo == 15 <;> simp [hf, hb]
    · simp [hf]

/-! ### 1-point reduced-opening fold via `goldilocks.ro_fold2pt` -/

private theorem roFold2pt_diag_e0 (px : U64List) (pz colWs : ExtGlList) :
    (roFold2pt px pz pz colWs).e0 = roFold1pt px pz colWs := by
  induction px generalizing pz colWs with
  | nil => rfl
  | cons lane pxr ih =>
    cases pz with
    | nil => rfl
    | cons z r =>
      cases colWs with
      | nil => rfl
      | cons w wr =>
        simp only [roFold2pt, roFold1pt, ih r wr]

/-- Equation override for `CompressWrapPure.bucketUpdate1pt` routing through
`roFold2ptChecked px pz0 pz0 colWs` so 1-point folds use `goldilocks.ro_fold2pt`. -/
theorem bucketUpdate1pt_eq_via_2pt (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 colWs : ExtGlList) :
    CompressWrapPure.bucketUpdate1pt buckets lh px pz0 colWs =
      match buckets with
      | .nil => { ok := 0, buckets := .nil }
      | .cons b rest =>
        if b.height == lh then
          match b.openWs with
          | .nil => { ok := 0, buckets := .nil }
          | .cons w0 ow1 =>
            let folded := roFold2ptChecked px pz0 pz0 colWs
            match folded.ok with
            | true =>
              let b' : Bucket :=
                { height := b.height
                  openWs := ow1
                  ro0 := extAdd b.ro0 (extMul w0 folded.e0)
                  ro1 := b.ro1
                  ro2 := b.ro2 }
              { ok := 1, buckets := .cons b' rest }
            | false => { ok := 0, buckets := .nil }
        else
          let r := CompressWrapPure.bucketUpdate1pt rest lh px pz0 colWs
          { ok := r.ok, buckets := .cons b r.buckets } := by
  cases buckets with
  | nil => rfl
  | cons b rest =>
    rw [CompressWrapPure.bucketUpdate1pt]
    by_cases hh : (b.height == lh) = true
    · simp only [hh, ↓reduceIte]
      cases b.openWs with
      | nil => rfl
      | cons w0 ow1 =>
        have ⟨hok, he⟩ := roFold2ptChecked_spec px pz0 pz0 colWs
        dsimp only
        cases hfold : (roFold2ptChecked px pz0 pz0 colWs).ok
        · rw [hfold] at hok
          cases h0 : (u64ListLen px == extGlListLen pz0) <;>
            simp [bne, h0] at hok ⊢
        · obtain ⟨he0, _⟩ := he hfold
          rw [hfold] at hok
          cases h0 : (u64ListLen px == extGlListLen pz0) <;>
            simp [bne, h0, he0, roFold2pt_diag_e0] at hok ⊢
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

/-- info: 'CompressionFastTiling2.readU64LE_eq_pop4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readU64LE_eq_pop4

/-- info: 'CompressionFastTiling2.takeU32Quad'_eq_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeU32Quad'_eq_words

/-- info: 'CompressionFastTiling2.takeBlock64_eq_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeBlock64_eq_words

/-- info: 'CompressionFastTiling2.blake3U64RowLoop_eq_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3U64RowLoop_eq_flat

/-- info: 'CompressionFastTiling2.bucketUpdate1pt_eq_via_2pt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bucketUpdate1pt_eq_via_2pt

/-! ### Canonical-stream fixed-hop entry (`verifyBatchBytesHopCore'` / `verifyFixedHopWithCanon'`) -/

/-- `RecursionEntryCanon.verifyBatchBytesHopCore` over the primed claims and batch-proof readers
from `StarkWireWords`. -/
@[circuit_noinline]
def verifyBatchBytesHopCore' (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) :
    Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims' claimsBytes
    if pClaims.ok == 0 then 0
    else if RecursionEntryCanon.claimsHopOk pSys.val pClaims.val == 0 then 0
    else
      let pBatch := readBatchProof' pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else if RecursionEntryCanon.batchHopShape pBatch.val == 0 then 0
      else if RecursionEntryCanon.batchScheduleCanonical pSys.val pBatch.val == 0 then 0
      else if RecursionEntryCanon.batchQuotientDomainOk pSys.val pBatch.val == 0 then 0
      else
        let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- The primed fixed-hop core agrees with `RecursionEntryCanon.verifyBatchBytesHopCore` on
canonical claims and proof streams. -/
theorem verifyBatchBytesHopCore'_eq (enforceFloor : Nat) (keyBytes : ByteList)
    {claimsBytes proofBytes : ByteList} (hc : bytesCanon claimsBytes)
    (hp : bytesCanon proofBytes) :
    verifyBatchBytesHopCore' enforceFloor keyBytes claimsBytes proofBytes =
      RecursionEntryCanon.verifyBatchBytesHopCore enforceFloor keyBytes claimsBytes proofBytes := by
  simp only [verifyBatchBytesHopCore', RecursionEntryCanon.verifyBatchBytesHopCore,
    readClaims'_eq hc, readBatchProof'_eq _ hp]

/-- `RecursionEntryCanon.verifyFixedHopWithCanon` over `verifyBatchBytesHopCore'`. -/
@[circuit_noinline]
def verifyFixedHopWithCanon' (pinned reserved statement : Digest32Words)
    (vk claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let keyDigest := blake3HashBytes vk
    if RecursionEntryPure.digestWordsEqNat (packDigest keyDigest) pinned == 0 then 0
    else
      let claimsDigest := blake3HashBytes claims
      let stmt := packDigest (blake3HashBytes (statementPreimage keyDigest claimsDigest))
      if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
      else verifyBatchBytesHopCore' 1 vk claims proof

/-- `verifyFixedHopWithCanon'` agrees with `RecursionEntryCanon.verifyFixedHopWithCanon` on
canonical claims and proof streams. -/
theorem verifyFixedHopWithCanon'_eq (pinned reserved statement : Digest32Words) (vk : ByteList)
    {claims proof : ByteList} (hc : VerifierEntries.canonicalBytes claims)
    (hp : VerifierEntries.canonicalBytes proof) :
    verifyFixedHopWithCanon' pinned reserved statement vk claims proof =
      RecursionEntryCanon.verifyFixedHopWithCanon pinned reserved statement vk claims proof := by
  simp only [verifyFixedHopWithCanon', RecursionEntryCanon.verifyFixedHopWithCanon,
    verifyBatchBytesHopCore'_eq 1 vk
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hc)
      ((VerifierEntries.bytesCanon_iff_canonicalBytes _).mpr hp)]

/-- info: 'CompressionFastTiling2.verifyBatchBytesHopCore'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesHopCore'_eq

/-- info: 'CompressionFastTiling2.verifyFixedHopWithCanon'_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyFixedHopWithCanon'_eq

/-! ### `extScale` via certified `goldilocks.ext_mul` -/

private theorem glAdd_zero_right (a : Nat) : glAdd a 0 = a % glPrime := by
  simp only [glAdd, Nat.add_zero]

private theorem glMul_zero_right (a : Nat) : glMul a 0 = 0 := by
  simp only [glMul, Nat.mul_zero, Nat.zero_mod]

private theorem glSub_zero_right (a : Nat) (ha : a < glPrime) : glSub a 0 = a := by
  simp only [glSub, Nat.zero_mod]
  have h1 : a + glPrime - 0 = a + glPrime := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private theorem glAdd_zero_of_lt (a : Nat) (ha : a < glPrime) : glAdd a 0 = a := by
  rw [glAdd_zero_right, Nat.mod_eq_of_lt ha]

private theorem glSub_glMul_add (a b k : Nat) :
    glSub (glMul (glAdd a b) (k % glPrime)) (glMul a k) = glMul b k := by
  have hp : 0 < glPrime := by decide
  have hlt : glMul b k < glPrime := Nat.mod_lt _ hp
  have h1 : glMul (glAdd a b) (k % glPrime) = ((a + b) * k) % glPrime := by
    simp only [glMul, glAdd, Nat.mul_mod, Nat.mod_mod]
  have h2 : glMul a k = (a * k) % glPrime := rfl
  have h3 : glSub (glMul (glAdd a b) (k % glPrime)) (glMul a k) =
      (((a + b) * k) % glPrime + glPrime - (a * k) % glPrime) % glPrime := by
    simp only [glSub, h1, h2, Nat.mod_mod]
  rw [h3]
  have ha : (a * k) % glPrime < glPrime := Nat.mod_lt _ hp
  have hge : (a * k) % glPrime ≤ ((a + b) * k) % glPrime + glPrime := by omega
  have hcong : (((a + b) * k) % glPrime + glPrime - (a * k) % glPrime) % glPrime =
      (b * k) % glPrime := by
    have hadd : ((((a + b) * k) % glPrime + glPrime - (a * k) % glPrime) + (a * k) % glPrime) % glPrime =
        ((b * k) % glPrime + (a * k) % glPrime) % glPrime := by
      rw [Nat.sub_add_cancel hge, Nat.add_mod_right, Nat.mod_mod]
      rw [← Nat.add_mod, Nat.add_mul, Nat.add_comm (b * k) (a * k)]
    have hdiff : ∀ x y z : Nat, x < glPrime → y < glPrime →
        (x + z) % glPrime = (y + z) % glPrime → x = y := by
      intro x y z hx hy heq
      have hxz : (x + z % glPrime) % glPrime = (y + z % glPrime) % glPrime := by
        simpa [Nat.add_mod] using heq
      have hz : z % glPrime < glPrime := Nat.mod_lt _ hp
      have hmod : ∀ u : Nat, glPrime ≤ u → u < 2 * glPrime → u % glPrime = u - glPrime := by
        intro u hge hlt
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : x + z % glPrime < glPrime <;> by_cases h2 : y + z % glPrime < glPrime
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hxz; omega
      · rw [Nat.mod_eq_of_lt h1, hmod (y + z % glPrime) (by omega) (by omega)] at hxz; omega
      · rw [hmod (x + z % glPrime) (by omega) (by omega), Nat.mod_eq_of_lt h2] at hxz; omega
      · rw [hmod (x + z % glPrime) (by omega) (by omega),
            hmod (y + z % glPrime) (by omega) (by omega)] at hxz; omega
    exact hdiff _ _ _ (Nat.mod_lt _ hp) hlt (by simpa [Nat.add_mod] using hadd)
  exact hcong

/-- Equation override routing `StarkWire.extScale` through the certified `goldilocks.ext_mul`
intrinsic. -/
theorem extScale_eq_extMul (a : ExtGl) (k : Nat) :
    StarkWire.extScale a k = StarkWire.extMul a { c0 := k, c1 := 0, c2 := 0 } := by
  have hp : 0 < glPrime := by decide
  have h0 : glMul a.c0 k < glPrime := Nat.mod_lt _ hp
  have h1 : glMul a.c1 k < glPrime := Nat.mod_lt _ hp
  have h2 : glMul a.c2 k < glPrime := Nat.mod_lt _ hp
  simp only [StarkWire.extScale, StarkWire.extMul, glMul_zero_right, glAdd_zero_right]
  have hm12 : glSub (glSub (glMul (glAdd a.c1 a.c2) (0 % glPrime)) 0) 0 = 0 := by
    simp [glMul_zero_right, glSub, glPrime]
  rw [hm12]
  rw [glSub_glMul_add a.c0 a.c1 k, glSub_glMul_add a.c0 a.c2 k]
  rw [glSub_zero_right _ h1, glSub_zero_right _ h2]
  simp only [glAdd_zero_of_lt _ h0, glAdd_zero_of_lt _ h1, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-! ### 4-byte flat canonical-stream reader for `StarkWire.readU64LE'` -/

/-- Read four bytes from a canonical `ByteList` without byte-range checks. -/
@[circuit_noinline]
def pop4Bytes' (s : ByteList) : Pop4Out :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 rest))) =>
    { ok := 1, b0 := b0, b1 := b1, b2 := b2, b3 := b3, rest := rest }
  | _ => { ok := 0, b0 := 0, b1 := 0, b2 := 0, b3 := 0, rest := .nil }

/-- Equation override for `StarkWire.readU64LE'` via two flat `pop4Bytes'` calls. -/
theorem readU64LE'_eq_pop4' (s : ByteList) :
    StarkWire.readU64LE' s =
      let r0 := pop4Bytes' s
      if r0.ok == 0 then { ok := 0, val := u64Zero, rest := .nil }
      else
        let r1 := pop4Bytes' r0.rest
        if r1.ok == 0 then { ok := 0, val := u64Zero, rest := .nil }
        else
          { ok := 1
            val :=
              { b0 := r0.b0, b1 := r0.b1, b2 := r0.b2, b3 := r0.b3
                b4 := r1.b0, b5 := r1.b1, b6 := r1.b2, b7 := r1.b3 }
            rest := r1.rest } := by
  cases s with
  | nil => rfl
  | cons b0 s1 =>
  cases s1 with
  | nil => rfl
  | cons b1 s2 =>
  cases s2 with
  | nil => rfl
  | cons b2 s3 =>
  cases s3 with
  | nil => rfl
  | cons b3 s4 =>
  cases s4 with
  | nil => rfl
  | cons b4 s5 =>
  cases s5 with
  | nil => rfl
  | cons b5 s6 =>
  cases s6 with
  | nil => rfl
  | cons b6 s7 =>
  cases s7 with
  | nil => rfl
  | cons b7 rest => rfl

/-! ### Factored pair/sibling helpers for `CompressWrapPure.frontierLevelFuel` -/

/-- Result of merging one frontier pair into its parent node. -/
structure FrontierPairOut where
  ok : Nat
  node : FrontierNode
  deriving BEq, DecidableEq, Repr

/-- Merge two sibling frontier nodes `a` and `b` sharing parent `(aParent, aParentBits)`. -/
@[circuit_noinline]
def frontierMergePair (a b : FrontierNode) (aParent : Nat) (aParentBits : BitList)
    (lhs : NatList) (nextLh : Nat) : FrontierPairOut :=
  let sameOk := assertSameClaims (selectRowsLe a.rows lhs nextLh) (selectRowsLe b.rows lhs nextLh)
  let merged := injectMaybe a.rows lhs nextLh (v6MerkleCompress a.digest b.digest)
  let ok := if sameOk == 1 && merged.ok == 1 then 1 else 0
  { ok := ok
    node := { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } }

/-- Merge frontier node `a` with sibling digest `sib`. -/
@[circuit_noinline]
def frontierMergeSib (a : FrontierNode) (abit aParent : Nat) (aParentBits : BitList)
    (sib : DigestBytes) (lhs : NatList) (nextLh : Nat) : FrontierPairOut :=
  let merged := injectMaybe a.rows lhs nextLh (compressOrdered abit a.digest sib)
  { ok := merged.ok
    node := { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } }

/-- Equation override for `CompressWrapPure.frontierLevelFuel` factoring pair and sibling merges
into `frontierMergePair` / `frontierMergeSib`. -/
theorem frontierLevelFuel_eq_flat (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (nextLh : Nat) :
    CompressWrapPure.frontierLevelFuel fuel nodes proof lhs nextLh =
      match fuel with
      | 0 => { ok := 0, nodes := nodes, proof := proof }
      | fuel' + 1 =>
        match nodes with
        | .nil => { ok := 1, nodes := .nil, proof := proof }
        | .cons a rest =>
          match a.bits with
          | .nil => { ok := 0, nodes := .nil, proof := proof }
          | .cons abit aParentBits =>
            let aParent := bitsToNum aParentBits
            match rest with
            | .cons b brest =>
              match b.bits with
              | .nil => { ok := 0, nodes := .nil, proof := proof }
              | .cons _ bParentBits =>
                let bParent := bitsToNum bParentBits
                if aParent == bParent then
                  let mp := frontierMergePair a b aParent aParentBits lhs nextLh
                  let tail := CompressWrapPure.frontierLevelFuel fuel' brest proof lhs nextLh
                  let ok := if mp.ok == 1 && tail.ok == 1 then 1 else 0
                  { ok := ok, nodes := .cons mp.node tail.nodes, proof := tail.proof }
                else
                  match proof with
                  | .nil => { ok := 0, nodes := .nil, proof := .nil }
                  | .cons sib prest =>
                    let ms := frontierMergeSib a abit aParent aParentBits sib lhs nextLh
                    let tail := CompressWrapPure.frontierLevelFuel fuel' rest prest lhs nextLh
                    let ok := if ms.ok == 1 && tail.ok == 1 then 1 else 0
                    { ok := ok, nodes := .cons ms.node tail.nodes, proof := tail.proof }
            | .nil =>
              match proof with
              | .nil => { ok := 0, nodes := .nil, proof := .nil }
              | .cons sib prest =>
                let ms := frontierMergeSib a abit aParent aParentBits sib lhs nextLh
                { ok := ms.ok, nodes := .cons ms.node .nil, proof := prest } := by
  cases fuel with
  | zero => rfl
  | succ fuel' =>
    cases nodes with
    | nil => rfl
    | cons a rest =>
      cases hba : a.bits with
      | nil => simp [CompressWrapPure.frontierLevelFuel, hba]
      | cons abit aParentBits =>
        cases rest with
        | nil =>
          cases proof with
          | nil => simp [CompressWrapPure.frontierLevelFuel, hba]
          | cons sib prest =>
            simp [CompressWrapPure.frontierLevelFuel, frontierMergeSib, hba]
        | cons b brest =>
          cases hbb : b.bits with
          | nil => simp [CompressWrapPure.frontierLevelFuel, hba, hbb]
          | cons bbit bParentBits =>
            rw [CompressWrapPure.frontierLevelFuel]
            simp only [hba, hbb]
            by_cases hp : (bitsToNum aParentBits == bitsToNum bParentBits) = true
            · simp only [hp, ↓reduceIte, frontierMergePair]
              by_cases hs :
                  (assertSameClaims (selectRowsLe a.rows lhs nextLh)
                      (selectRowsLe b.rows lhs nextLh) == 1) = true <;>
                by_cases hm :
                    ((injectMaybe a.rows lhs nextLh (v6MerkleCompress a.digest b.digest)).ok == 1) = true <;>
                by_cases ht :
                    ((CompressWrapPure.frontierLevelFuel fuel' brest proof lhs nextLh).ok == 1) = true <;>
                simp [hs, hm, ht]
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
              cases proof with
              | nil => rfl
              | cons sib prest =>
                simp [frontierMergeSib]

/-- info: 'CompressionFastTiling2.extScale_eq_extMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extScale_eq_extMul

/-- info: 'CompressionFastTiling2.readU64LE'_eq_pop4'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms readU64LE'_eq_pop4'

/-- info: 'CompressionFastTiling2.frontierLevelFuel_eq_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontierLevelFuel_eq_flat

/-! ### `Digest32`-native MMCS frontier (`mmcsVerifyMulti_eq_digest32`) -/

private theorem u32OfBytes_pack (w : UInt32) :
    u32OfBytes (byteOf w.toNat) (byteOf (w.toNat / 256)) (byteOf (w.toNat / 256 / 256))
      (byteOf (w.toNat / 256 / 256 / 256)) = w := by
  apply UInt32.toNat_inj.mp
  have hw : w.toNat < 4294967296 := w.toNat_lt
  simp only [u32OfBytes, u32OfNatMod, UInt32.toNat_ofNatLT, byteOf_eq]
  omega

private theorem u64LoU32_u64OfTwoU32 (lo hi : UInt32) :
    u64LoU32 (u64OfTwoU32 lo hi) = lo :=
  u32OfBytes_pack lo

private theorem u64HiU32_u64OfTwoU32 (lo hi : UInt32) :
    u64HiU32 (u64OfTwoU32 lo hi) = hi :=
  u32OfBytes_pack hi

private theorem u64OfTwoU32_inj {lo1 hi1 lo2 hi2 : UInt32}
    (h : u64OfTwoU32 lo1 hi1 = u64OfTwoU32 lo2 hi2) : lo1 = lo2 ∧ hi1 = hi2 := by
  have hlo : u64LoU32 (u64OfTwoU32 lo1 hi1) = u64LoU32 (u64OfTwoU32 lo2 hi2) :=
    congrArg u64LoU32 h
  have hhi : u64HiU32 (u64OfTwoU32 lo1 hi1) = u64HiU32 (u64OfTwoU32 lo2 hi2) :=
    congrArg u64HiU32 h
  rw [u64LoU32_u64OfTwoU32, u64LoU32_u64OfTwoU32] at hlo
  rw [u64HiU32_u64OfTwoU32, u64HiU32_u64OfTwoU32] at hhi
  exact ⟨hlo, hhi⟩

private theorem u64BytesEq_eq_one_iff (x y : U64Bytes) :
    u64BytesEq x y = 1 ↔ x = y := by
  cases x; cases y
  simp only [u64BytesEq, U64Bytes.mk.injEq]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨fun _ => ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, fun _ => rfl⟩
  · rename_i h
    refine ⟨fun hc => by omega, fun heq => ?_⟩
    rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp at h

private theorem digestBytesEq_eq_one_iff (a b : DigestBytes) :
    digestBytesEq a b = 1 ↔ a = b := by
  cases a; cases b
  simp only [digestBytesEq, DigestBytes.mk.injEq]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, u64BytesEq_eq_one_iff] at h
    rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨fun _ => ⟨h0, h1, h2, h3⟩, fun _ => rfl⟩
  · rename_i h
    refine ⟨fun hc => by omega, fun heq => ?_⟩
    rcases heq with ⟨rfl, rfl, rfl, rfl⟩
    simp [u64BytesEq_eq_one_iff] at h

private theorem digestBytesEq_zero_or_one (a b : DigestBytes) :
    digestBytesEq a b = 0 ∨ digestBytesEq a b = 1 := by
  unfold digestBytesEq
  split <;> simp

/-- Exact equality on `Digest32` (`8 × UInt32`). -/
@[circuit_inline]
def digest32Eq (a b : Digest32) : Nat :=
  if a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3 &&
     a.w4 == b.w4 && a.w5 == b.w5 && a.w6 == b.w6 && a.w7 == b.w7 then 1 else 0

private theorem digest32Eq_eq_digestBytesEq (a b : Digest32) :
    digest32Eq a b = digestBytesEq (digest32ToDigestBytes a) (digest32ToDigestBytes b) := by
  have hiff : digest32Eq a b = 1 ↔ digest32ToDigestBytes a = digest32ToDigestBytes b := by
    cases a; cases b
    constructor
    · intro h
      unfold digest32Eq at h
      split at h
      · rename_i heq
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases heq with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rfl
      · omega
    · intro h
      simp only [digest32ToDigestBytes, DigestBytes.mk.injEq] at h
      rcases h with ⟨h0, h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := u64OfTwoU32_inj h0
      obtain ⟨rfl, rfl⟩ := u64OfTwoU32_inj h1
      obtain ⟨rfl, rfl⟩ := u64OfTwoU32_inj h2
      obtain ⟨rfl, rfl⟩ := u64OfTwoU32_inj h3
      simp [digest32Eq]
  have h01 : digest32Eq a b = 0 ∨ digest32Eq a b = 1 := by
    unfold digest32Eq; split <;> simp
  rcases h01 with h0 | h1 <;> rcases digestBytesEq_zero_or_one (digest32ToDigestBytes a)
      (digest32ToDigestBytes b) with hb0 | hb1
  · rw [h0, hb0]
  · have := (digestBytesEq_eq_one_iff _ _).mp hb1
    have := hiff.mpr this
    omega
  · have := hiff.mp h1
    have := (digestBytesEq_eq_one_iff _ _).mpr this
    omega
  · rw [h1, hb1]

/-- 2-to-1 `v6` MMCS compression directly on `Digest32` operands. -/
@[circuit_noinline]
def v6MerkleCompress32 (a b : Digest32) : Digest32 :=
  let blk : Block16 :=
    { m0 := a.w0, m1 := a.w1, m2 := a.w2, m3 := a.w3
      m4 := a.w4, m5 := a.w5, m6 := a.w6, m7 := a.w7
      m8 := b.w0, m9 := b.w1, m10 := b.w2, m11 := b.w3
      m12 := b.w4, m13 := b.w5, m14 := b.w6, m15 := b.w7 }
  blake3Compress v6MerkleCompressCv blk (u32Lit 0) (u32Lit 0) (u32Lit 64) (u32Lit 75)

/-- 2-to-1 `v6` MMCS compression with internal `Digest32` and proof sibling `DigestBytes`. -/
@[circuit_noinline]
def compressOrdered32 (bit : Nat) (a : Digest32) (sib : DigestBytes) : Digest32 :=
  let s0 := u64LoU32 sib.d0; let s1 := u64HiU32 sib.d0
  let s2 := u64LoU32 sib.d1; let s3 := u64HiU32 sib.d1
  let s4 := u64LoU32 sib.d2; let s5 := u64HiU32 sib.d2
  let s6 := u64LoU32 sib.d3; let s7 := u64HiU32 sib.d3
  let sb : Digest32 :=
    { w0 := s0, w1 := s1, w2 := s2, w3 := s3, w4 := s4, w5 := s5, w6 := s6, w7 := s7 }
  if bit == 0 then v6MerkleCompress32 a sb else v6MerkleCompress32 sb a

private theorem v6MerkleCompress32_eq (a b : Digest32) :
    digest32ToDigestBytes (v6MerkleCompress32 a b) =
      v6MerkleCompress (digest32ToDigestBytes a) (digest32ToDigestBytes b) := by
  simp only [v6MerkleCompress32, v6MerkleCompress, digest32ToDigestBytes,
    u64LoU32_u64OfTwoU32, u64HiU32_u64OfTwoU32]

private theorem compressOrdered32_eq (bit : Nat) (a : Digest32) (sib : DigestBytes) :
    digest32ToDigestBytes (compressOrdered32 bit a sib) =
      compressOrdered bit (digest32ToDigestBytes a) sib := by
  unfold compressOrdered32 compressOrdered
  by_cases hb : (bit == 0) = true
  · simp only [hb, ↓reduceIte, v6MerkleCompress32, v6MerkleCompress, digest32ToDigestBytes,
      u64LoU32_u64OfTwoU32, u64HiU32_u64OfTwoU32]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, v6MerkleCompress32, v6MerkleCompress,
      digest32ToDigestBytes, u64LoU32_u64OfTwoU32, u64HiU32_u64OfTwoU32]

/-- Leaf hash result carrying a `Digest32` directly. -/
structure LeafHash32Result where
  ok : Nat
  digest : Digest32
  deriving BEq, DecidableEq, Repr

/-- Fused `v6` Merkle leaf hash returning `Digest32` without intermediate byte packing. -/
@[circuit_noinline]
def v6MerkleLeafHashChecked32 (rows : U64ListList) : LeafHash32Result :=
  let c0 := CompressionFastLookup.u64CursorNext .nil rows
  let res := blake3U64RowsLoop v6MerkleLeafCv (u32Lit 64) (.cons .nil c0.rows)
    (.cons c0.x c0.row) c0 0 (u32Lit 0) (u32Lit 0) v6MerkleLeafCv .nil true
  { ok := match res.ok with | true => 1 | false => 0
    digest := blake3CompressLayerFuel v6MerkleLeafCv (u32Lit 64) (layerStackDepth res.layer + 1)
      res.layer }

private theorem v6MerkleLeafHashChecked32_spec (rows : U64ListList) :
    (v6MerkleLeafHashChecked32 rows).ok = (v6MerkleLeafHashChecked rows).ok ∧
    digest32ToDigestBytes (v6MerkleLeafHashChecked32 rows).digest =
      (v6MerkleLeafHashChecked rows).digest := by
  rw [v6MerkleLeafHashChecked_eq_fused]
  simp only [v6MerkleLeafHashChecked32, v6MerkleLeafHashCheckedFused]
  refine ⟨?_, trivial⟩
  generalize blake3U64RowsLoop v6MerkleLeafCv (u32Lit 64)
    (.cons .nil (CompressionFastLookup.u64CursorNext .nil rows).rows)
    (.cons (CompressionFastLookup.u64CursorNext .nil rows).x
      (CompressionFastLookup.u64CursorNext .nil rows).row)
    (CompressionFastLookup.u64CursorNext .nil rows) 0 (u32Lit 0) (u32Lit 0)
    v6MerkleLeafCv .nil true = res
  cases res.ok <;> rfl

@[circuit_inline]
def leafHashAt32 (rows : U64ListList) (lhs : NatList) (target : Nat) : LeafHash32Result :=
  v6MerkleLeafHashChecked32 (selectRows rows lhs target)

@[circuit_noinline]
def injectMaybe32 (rows : U64ListList) (lhs : NatList) (lh : Nat) (d : Digest32) :
    LeafHash32Result :=
  if hasHeight lhs lh == 0 then { ok := 1, digest := d }
  else
    let lhRes := leafHashAt32 rows lhs lh
    { ok := lhRes.ok, digest := v6MerkleCompress32 d lhRes.digest }

private theorem injectMaybe32_spec (rows : U64ListList) (lhs : NatList) (lh : Nat) (d : Digest32) :
    (injectMaybe32 rows lhs lh d).ok = (injectMaybe rows lhs lh (digest32ToDigestBytes d)).ok ∧
    digest32ToDigestBytes (injectMaybe32 rows lhs lh d).digest =
      (injectMaybe rows lhs lh (digest32ToDigestBytes d)).digest := by
  unfold injectMaybe32 injectMaybe leafHashAt32 leafHashAt
  by_cases h : (hasHeight lhs lh == 0) = true
  · simp [h]
  · have hl := v6MerkleLeafHashChecked32_spec (selectRows rows lhs lh)
    simp only [h, Bool.false_eq_true, ↓reduceIte, hl.1, v6MerkleCompress32_eq, hl.2, and_self]

/-- MMCS frontier node storing its running digest as `Digest32`. -/
structure FrontierNode32 where
  idx : Nat
  bits : BitList
  rows : U64ListList
  digest : Digest32
  deriving BEq, DecidableEq, Repr

inductive FrontierList32 where
  | nil
  | cons (head : FrontierNode32) (tail : FrontierList32)
  deriving BEq, DecidableEq, Repr

structure FrontierMerge32Res where
  ok : Nat
  nodes : FrontierList32
  deriving BEq, DecidableEq, Repr

structure FrontierPair32 where
  left : FrontierList32
  right : FrontierList32
  deriving BEq, DecidableEq, Repr

structure FrontierFold32Res where
  ok : Nat
  nodes : FrontierList32
  proof : DigestBytesList
  deriving BEq, DecidableEq, Repr

structure FrontierStep32Out where
  ok : Nat
  node : FrontierNode32
  deriving BEq, DecidableEq, Repr

private def FrontierNode32.toNode (n : FrontierNode32) : FrontierNode :=
  { idx := n.idx, bits := n.bits, rows := n.rows, digest := digest32ToDigestBytes n.digest }

private def FrontierList32.toList : FrontierList32 → FrontierList
  | .nil => .nil
  | .cons n rest => .cons n.toNode rest.toList

@[circuit_noinline]
def frontierLen32 : FrontierList32 → Nat
  | .nil => 0
  | .cons _ rest => 1 + frontierLen32 rest
termination_by structural xs => xs

private theorem frontierLen32_eq (xs : FrontierList32) :
    frontierLen32 xs = frontierLen xs.toList := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp [frontierLen32, frontierLen, FrontierList32.toList, ih]

@[circuit_noinline]
def frontierMergeFuel32 (fuel : Nat) (xs ys : FrontierList32) : FrontierMerge32Res :=
  match fuel with
  | 0 => { ok := 0, nodes := xs }
  | fuel' + 1 =>
    match xs with
    | .nil => { ok := 1, nodes := ys }
    | .cons x xrest =>
      match ys with
      | .nil => { ok := 1, nodes := xs }
      | .cons y yrest =>
        if x.idx < y.idx then
          let r := frontierMergeFuel32 fuel' xrest ys
          { ok := r.ok, nodes := .cons x r.nodes }
        else if x.idx == y.idx then
          let eqOk :=
            if digest32Eq x.digest y.digest == 1 && assertSameClaims x.rows y.rows == 1 then 1
            else 0
          let r := frontierMergeFuel32 fuel' xrest yrest
          { ok := if eqOk == 1 && r.ok == 1 then 1 else 0, nodes := .cons x r.nodes }
        else
          let r := frontierMergeFuel32 fuel' xs yrest
          { ok := r.ok, nodes := .cons y r.nodes }
termination_by structural fuel

private theorem frontierMergeFuel32_spec (fuel : Nat) (xs ys : FrontierList32) :
    (frontierMergeFuel32 fuel xs ys).ok = (frontierMergeFuel fuel xs.toList ys.toList).ok ∧
    (frontierMergeFuel32 fuel xs ys).nodes.toList =
      (frontierMergeFuel fuel xs.toList ys.toList).nodes := by
  induction fuel generalizing xs ys with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel' ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xrest =>
      cases ys with
      | nil => exact ⟨rfl, rfl⟩
      | cons y yrest =>
        unfold frontierMergeFuel32 frontierMergeFuel
        simp only [FrontierList32.toList, FrontierNode32.toNode]
        by_cases hlt : x.idx < y.idx
        · have hr := ih xrest (.cons y yrest)
          simp only [hlt, ↓reduceIte, FrontierList32.toList]
          exact ⟨hr.1, congrArg (FrontierList.cons x.toNode) hr.2⟩
        · simp only [hlt, ↓reduceIte]
          by_cases heq : (x.idx == y.idx) = true
          · have hr := ih xrest yrest
            simp only [heq, ↓reduceIte, digest32Eq_eq_digestBytesEq, hr.1, FrontierList32.toList]
            exact ⟨trivial, congrArg (FrontierList.cons x.toNode) hr.2⟩
          · have hr := ih (.cons x xrest) yrest
            simp only [heq, Bool.false_eq_true, ↓reduceIte, FrontierList32.toList]
            exact ⟨hr.1, congrArg (FrontierList.cons y.toNode) hr.2⟩

@[circuit_noinline]
def frontierSplit32 : FrontierList32 → FrontierPair32
  | .nil => { left := .nil, right := .nil }
  | .cons x rest =>
    match rest with
    | .nil => { left := .cons x .nil, right := .nil }
    | .cons y tail =>
      let p := frontierSplit32 tail
      { left := .cons x p.left, right := .cons y p.right }
termination_by structural xs => xs

private theorem frontierSplit32_spec (xs : FrontierList32) :
    (frontierSplit32 xs).left.toList = (frontierSplit xs.toList).left ∧
    (frontierSplit32 xs).right.toList = (frontierSplit xs.toList).right := by
  match xs with
  | .nil => exact ⟨rfl, rfl⟩
  | .cons x .nil => exact ⟨rfl, rfl⟩
  | .cons x (.cons y tail) =>
    have ih := frontierSplit32_spec tail
    simp only [frontierSplit32, frontierSplit, FrontierList32.toList, ih.1, ih.2, and_self]
termination_by xs

@[circuit_noinline]
def frontierSortFuel32 (fuel : Nat) (xs : FrontierList32) : FrontierMerge32Res :=
  match fuel with
  | 0 => { ok := 1, nodes := xs }
  | fuel' + 1 =>
    match xs with
    | .nil => { ok := 1, nodes := .nil }
    | .cons _ rest =>
      match rest with
      | .nil => { ok := 1, nodes := xs }
      | .cons _ _ =>
        let p := frontierSplit32 xs
        let sl := frontierSortFuel32 fuel' p.left
        let sr := frontierSortFuel32 fuel' p.right
        let m :=
          frontierMergeFuel32 (frontierLen32 sl.nodes + frontierLen32 sr.nodes + 1)
            sl.nodes sr.nodes
        { ok := if sl.ok == 1 && sr.ok == 1 && m.ok == 1 then 1 else 0, nodes := m.nodes }
termination_by structural fuel

private theorem frontierSortFuel32_spec (fuel : Nat) (xs : FrontierList32) :
    (frontierSortFuel32 fuel xs).ok = (frontierSortFuel fuel xs.toList).ok ∧
    (frontierSortFuel32 fuel xs).nodes.toList = (frontierSortFuel fuel xs.toList).nodes := by
  induction fuel generalizing xs with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel' ih =>
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x rest =>
      cases rest with
      | nil => exact ⟨rfl, rfl⟩
      | cons y tail =>
        unfold frontierSortFuel32 frontierSortFuel
        have hp := frontierSplit32_spec (.cons x (.cons y tail))
        have hsl := ih (frontierSplit32 (.cons x (.cons y tail))).left
        have hsr := ih (frontierSplit32 (.cons x (.cons y tail))).right
        have hm := frontierMergeFuel32_spec
          (frontierLen32 (frontierSortFuel32 fuel' (frontierSplit32 (.cons x (.cons y tail))).left).nodes +
            frontierLen32 (frontierSortFuel32 fuel' (frontierSplit32 (.cons x (.cons y tail))).right).nodes + 1)
          (frontierSortFuel32 fuel' (frontierSplit32 (.cons x (.cons y tail))).left).nodes
          (frontierSortFuel32 fuel' (frontierSplit32 (.cons x (.cons y tail))).right).nodes
        simp only [FrontierList32.toList] at hp ⊢
        rw [hp.1] at hsl
        rw [hp.2] at hsr
        rw [frontierLen32_eq, frontierLen32_eq, hsl.2, hsr.2] at hm ⊢
        simp only [hsl.1, hsr.1, hm.1, hm.2]
        exact ⟨rfl, trivial⟩

@[circuit_noinline]
def frontierLeaves32 (indices : BitListList) (rows : U64List3) (lhs : NatList) (logMax : Nat) :
    FrontierMerge32Res :=
  match indices with
  | .nil =>
    match rows with
    | .nil => { ok := 1, nodes := .nil }
    | .cons _ _ => { ok := 0, nodes := .nil }
  | .cons bits irest =>
    match rows with
    | .nil => { ok := 0, nodes := .nil }
    | .cons r rrest =>
      let d := leafHashAt32 r lhs logMax
      let tail := frontierLeaves32 irest rrest lhs logMax
      let ok := if d.ok == 1 && tail.ok == 1 then 1 else 0
      { ok := ok
        nodes := .cons { idx := bitsToNum bits, bits := bits, rows := r, digest := d.digest }
          tail.nodes }
termination_by structural indices

private theorem frontierLeaves32_spec (indices : BitListList) (rows : U64List3) (lhs : NatList)
    (logMax : Nat) :
    (frontierLeaves32 indices rows lhs logMax).ok = (frontierLeaves indices rows lhs logMax).ok ∧
    (frontierLeaves32 indices rows lhs logMax).nodes.toList =
      (frontierLeaves indices rows lhs logMax).nodes := by
  induction indices generalizing rows with
  | nil => cases rows <;> exact ⟨rfl, rfl⟩
  | cons bits irest ih =>
    cases rows with
    | nil => exact ⟨rfl, rfl⟩
    | cons r rrest =>
      have hd := v6MerkleLeafHashChecked32_spec (selectRows r lhs logMax)
      have ht := ih rrest
      simp only [frontierLeaves32, frontierLeaves, leafHashAt32, leafHashAt,
        FrontierList32.toList, FrontierNode32.toNode, hd.1, hd.2, ht.1, ht.2]
      exact ⟨rfl, trivial⟩

@[circuit_noinline]
def frontierMergePair32 (a b : FrontierNode32) (aParent : Nat) (aParentBits : BitList)
    (lhs : NatList) (nextLh : Nat) : FrontierStep32Out :=
  let sameOk := assertSameClaims (selectRowsLe a.rows lhs nextLh) (selectRowsLe b.rows lhs nextLh)
  let merged := injectMaybe32 a.rows lhs nextLh (v6MerkleCompress32 a.digest b.digest)
  let ok := if sameOk == 1 && merged.ok == 1 then 1 else 0
  { ok := ok
    node := { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } }

@[circuit_noinline]
def frontierMergeSib32 (a : FrontierNode32) (abit aParent : Nat) (aParentBits : BitList)
    (sib : DigestBytes) (lhs : NatList) (nextLh : Nat) : FrontierStep32Out :=
  let merged := injectMaybe32 a.rows lhs nextLh (compressOrdered32 abit a.digest sib)
  { ok := merged.ok
    node := { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } }

@[circuit_noinline]
def frontierLevelFuel32 (fuel : Nat) (nodes : FrontierList32) (proof : DigestBytesList)
    (lhs : NatList) (nextLh : Nat) : FrontierFold32Res :=
  match fuel with
  | 0 => { ok := 0, nodes := nodes, proof := proof }
  | fuel' + 1 =>
    match nodes with
    | .nil => { ok := 1, nodes := .nil, proof := proof }
    | .cons a rest =>
      match a.bits with
      | .nil => { ok := 0, nodes := .nil, proof := proof }
      | .cons abit aParentBits =>
        let aParent := bitsToNum aParentBits
        match rest with
        | .cons b brest =>
          match b.bits with
          | .nil => { ok := 0, nodes := .nil, proof := proof }
          | .cons _ bParentBits =>
            let bParent := bitsToNum bParentBits
            if aParent == bParent then
              let mp := frontierMergePair32 a b aParent aParentBits lhs nextLh
              let tail := frontierLevelFuel32 fuel' brest proof lhs nextLh
              let ok := if mp.ok == 1 && tail.ok == 1 then 1 else 0
              { ok := ok, nodes := .cons mp.node tail.nodes, proof := tail.proof }
            else
              match proof with
              | .nil => { ok := 0, nodes := .nil, proof := .nil }
              | .cons sib prest =>
                let ms := frontierMergeSib32 a abit aParent aParentBits sib lhs nextLh
                let tail := frontierLevelFuel32 fuel' rest prest lhs nextLh
                let ok := if ms.ok == 1 && tail.ok == 1 then 1 else 0
                { ok := ok, nodes := .cons ms.node tail.nodes, proof := tail.proof }
        | .nil =>
          match proof with
          | .nil => { ok := 0, nodes := .nil, proof := .nil }
          | .cons sib prest =>
            let ms := frontierMergeSib32 a abit aParent aParentBits sib lhs nextLh
            { ok := ms.ok, nodes := .cons ms.node .nil, proof := prest }
termination_by structural fuel

private theorem frontierLevelFuel32_spec (fuel : Nat) (nodes : FrontierList32)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    (frontierLevelFuel32 fuel nodes proof lhs nextLh).ok =
      (frontierLevelFuel fuel nodes.toList proof lhs nextLh).ok ∧
    (frontierLevelFuel32 fuel nodes proof lhs nextLh).nodes.toList =
      (frontierLevelFuel fuel nodes.toList proof lhs nextLh).nodes ∧
    (frontierLevelFuel32 fuel nodes proof lhs nextLh).proof =
      (frontierLevelFuel fuel nodes.toList proof lhs nextLh).proof := by
  induction fuel generalizing nodes proof with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ fuel' ih =>
    cases nodes with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons a rest =>
      cases hba : a.bits with
      | nil => simp [frontierLevelFuel32, frontierLevelFuel, FrontierList32.toList, FrontierNode32.toNode, hba]
      | cons abit aParentBits =>
        cases rest with
        | nil =>
          cases proof with
          | nil =>
            simp [frontierLevelFuel32, frontierLevelFuel, FrontierList32.toList, FrontierNode32.toNode, hba]
          | cons sib prest =>
            have hm := injectMaybe32_spec a.rows lhs nextLh (compressOrdered32 abit a.digest sib)
            rw [compressOrdered32_eq] at hm
            simp only [frontierLevelFuel32, frontierLevelFuel, frontierMergeSib32,
              FrontierList32.toList, FrontierNode32.toNode, hba, hm.1, hm.2, and_self]
        | cons b brest =>
          cases hbb : b.bits with
          | nil =>
            simp [frontierLevelFuel32, frontierLevelFuel, FrontierList32.toList, FrontierNode32.toNode, hba, hbb]
          | cons bbit bParentBits =>
            unfold frontierLevelFuel32 frontierLevelFuel
            simp only [FrontierList32.toList, FrontierNode32.toNode, hba, hbb]
            by_cases hp : (bitsToNum aParentBits == bitsToNum bParentBits) = true
            · have hm := injectMaybe32_spec a.rows lhs nextLh (v6MerkleCompress32 a.digest b.digest)
              rw [v6MerkleCompress32_eq] at hm
              have ht := ih brest proof
              simp only [hp, ↓reduceIte, frontierMergePair32, FrontierList32.toList,
                FrontierNode32.toNode, hm.1, hm.2, ht.1, ht.2.1, ht.2.2]
              refine ⟨?_, trivial, trivial⟩
              by_cases hs :
                  (assertSameClaims (selectRowsLe a.rows lhs nextLh)
                      (selectRowsLe b.rows lhs nextLh) == 1) = true <;>
                by_cases hmo :
                    ((injectMaybe a.rows lhs nextLh
                        (v6MerkleCompress (digest32ToDigestBytes a.digest)
                          (digest32ToDigestBytes b.digest))).ok == 1) = true <;>
                by_cases hto :
                    ((frontierLevelFuel fuel' brest.toList proof lhs nextLh).ok == 1) = true <;>
                simp [hs, hmo, hto]
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
              cases proof with
              | nil => exact ⟨rfl, rfl, rfl⟩
              | cons sib prest =>
                have hm := injectMaybe32_spec a.rows lhs nextLh (compressOrdered32 abit a.digest sib)
                rw [compressOrdered32_eq] at hm
                have ht := ih (.cons b brest) prest
                simp only [FrontierList32.toList, FrontierNode32.toNode, hbb] at ht
                simp only [frontierMergeSib32, FrontierList32.toList, FrontierNode32.toNode,
                  hm.1, hm.2, ht.1, ht.2.1, ht.2.2]
                exact ⟨trivial, trivial, trivial⟩

@[circuit_noinline]
def frontierFold32 (nodes : FrontierList32) (proof : DigestBytesList) (lhs : NatList) :
    Nat → FrontierFold32Res
  | 0 => { ok := 1, nodes := nodes, proof := proof }
  | levels + 1 =>
    let step := frontierLevelFuel32 (frontierLen32 nodes + 1) nodes proof lhs levels
    if step.ok == 0 then { ok := 0, nodes := .nil, proof := .nil }
    else frontierFold32 step.nodes step.proof lhs levels
termination_by structural levels => levels

private theorem frontierFold32_spec (nodes : FrontierList32) (proof : DigestBytesList)
    (lhs : NatList) (levels : Nat) :
    (frontierFold32 nodes proof lhs levels).ok =
      (frontierFold nodes.toList proof lhs levels).ok ∧
    (frontierFold32 nodes proof lhs levels).nodes.toList =
      (frontierFold nodes.toList proof lhs levels).nodes ∧
    (frontierFold32 nodes proof lhs levels).proof =
      (frontierFold nodes.toList proof lhs levels).proof := by
  induction levels generalizing nodes proof with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ levels ih =>
    unfold frontierFold32 frontierFold
    have hs := frontierLevelFuel32_spec (frontierLen32 nodes + 1) nodes proof lhs levels
    rw [frontierLen32_eq] at hs ⊢
    by_cases hok : ((frontierLevelFuel (frontierLen nodes.toList + 1) nodes.toList proof lhs levels).ok == 0) = true
    · simp [hs.1, hok, FrontierList32.toList]
    · simp only [hs.1, hok, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (frontierLevelFuel32 (frontierLen nodes.toList + 1) nodes proof lhs levels).nodes
        (frontierLevelFuel32 (frontierLen nodes.toList + 1) nodes proof lhs levels).proof
      rw [hs.2.1, hs.2.2] at hrec
      rw [hs.2.2]
      exact hrec

/-- Equation override for `CompressWrapPure.mmcsVerifyMulti` keeping internal Merkle digests as
`Digest32` throughout the frontier fold and converting once at the final cap comparison. -/
theorem mmcsVerifyMulti_eq_digest32 (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    CompressWrapPure.mmcsVerifyMulti cap rows lhs indices proof logMax =
      if u64List3Len rows != bitListListLen indices then 0
      else
        let leavesRes := frontierLeaves32 indices rows lhs logMax
        if leavesRes.ok == 0 then 0
        else
          let sortedRes := frontierSortFuel32 (frontierLen32 leavesRes.nodes + 2) leavesRes.nodes
          if sortedRes.ok == 0 then 0
          else
            let foldRes := frontierFold32 sortedRes.nodes proof lhs logMax
            if foldRes.ok == 0 then 0
            else
              match foldRes.proof with
              | .cons _ _ => 0
              | .nil =>
                match foldRes.nodes with
                | .nil => 0
                | .cons root noMore =>
                  match noMore with
                  | .cons _ _ => 0
                  | .nil =>
                    if root.idx != 0 then 0
                    else
                      match cap with
                      | .nil => 0
                      | .cons expected capRest =>
                        match capRest with
                        | .cons _ _ => 0
                        | .nil => digestBytesEq expected (digest32ToDigestBytes root.digest) := by
  unfold CompressWrapPure.mmcsVerifyMulti
  by_cases hlen : (u64List3Len rows != bitListListLen indices) = true
  · simp [hlen]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    have hL := frontierLeaves32_spec indices rows lhs logMax
    by_cases hLok : ((frontierLeaves indices rows lhs logMax).ok == 0) = true
    · simp [hL.1, hLok]
    · simp only [hL.1, hLok, Bool.false_eq_true, ↓reduceIte]
      have hS := frontierSortFuel32_spec
        (frontierLen32 (frontierLeaves32 indices rows lhs logMax).nodes + 2)
        (frontierLeaves32 indices rows lhs logMax).nodes
      rw [frontierLen32_eq, hL.2] at hS ⊢
      by_cases hSok :
          ((frontierSortFuel (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
              (frontierLeaves indices rows lhs logMax).nodes).ok == 0) = true
      · simp [hS.1, hSok]
      · simp only [hS.1, hSok, Bool.false_eq_true, ↓reduceIte]
        have hF := frontierFold32_spec
          (frontierSortFuel32 (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
            (frontierLeaves32 indices rows lhs logMax).nodes).nodes
          proof lhs logMax
        rw [hS.2] at hF
        by_cases hFok :
            ((frontierFold
                (frontierSortFuel (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
                  (frontierLeaves indices rows lhs logMax).nodes).nodes
                proof lhs logMax).ok == 0) = true
        · simp [hF.1, hFok]
        · simp only [hF.1, hFok, Bool.false_eq_true, ↓reduceIte]
          rw [← hF.2.2, ← hF.2.1]
          cases (frontierFold32
            (frontierSortFuel32 (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
              (frontierLeaves32 indices rows lhs logMax).nodes).nodes
            proof lhs logMax).proof with
          | cons _ _ => rfl
          | nil =>
            cases (frontierFold32
              (frontierSortFuel32 (frontierLen (frontierLeaves indices rows lhs logMax).nodes + 2)
                (frontierLeaves32 indices rows lhs logMax).nodes).nodes
              proof lhs logMax).nodes with
            | nil => rfl
            | cons root noMore =>
              cases noMore with
              | cons _ _ => rfl
              | nil =>
                simp only [FrontierList32.toList, FrontierNode32.toNode]
                rfl

/-- info: 'CompressionFastTiling2.mmcsVerifyMulti_eq_digest32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mmcsVerifyMulti_eq_digest32

/-! ### Unrolled in-row 8-`u64` leaf block reader (`takeU64BlockChecked_eq_fast`) -/

private theorem byteWord4_byteOf_lt' (b0 b1 b2 b3 : Nat) :
    StarkWire.byteOf b0 + StarkWire.byteOf b1 * 256 +
      StarkWire.byteOf b2 * 65536 + StarkWire.byteOf b3 * 16777216 < 4294967296 := by
  simp only [StarkWire.byteOf_eq]
  omega

/-- Returns `0` when `glLtPBytes x = 1` (`x < p_GL`) and `1` otherwise. -/
@[circuit_inline]
def glGePFlag (x : U64Bytes) : Nat :=
  let hiSum := x.b4 + x.b5 + x.b6 + x.b7
  let loSum := x.b0 + x.b1 + x.b2 + x.b3
  if hiSum == 1020 then
    if loSum == 0 then 0 else 1
  else 0

private theorem glGePFlag_eq_zero_iff (x : U64Bytes) :
    glGePFlag x = 0 ↔ (glLtPBytes x == 1) = true := by
  unfold glGePFlag glLtPBytes
  by_cases h1 : (x.b4 + x.b5 + x.b6 + x.b7 == 1020) = true
  · by_cases h2 : (x.b0 + x.b1 + x.b2 + x.b3 == 0) = true
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

/-- Pack the low 4 bytes of a `U64Bytes` into a little-endian `UInt32` via `byteOf`. -/
@[circuit_inline]
def u64LoWordByteOf (x : U64Bytes) : UInt32 :=
  u32OfNatSmall
    (StarkWire.byteOf x.b0 + StarkWire.byteOf x.b1 * 256 +
      StarkWire.byteOf x.b2 * 65536 + StarkWire.byteOf x.b3 * 16777216)
    (byteWord4_byteOf_lt' x.b0 x.b1 x.b2 x.b3)

/-- Pack the high 4 bytes of a `U64Bytes` into a little-endian `UInt32` via `byteOf`. -/
@[circuit_inline]
def u64HiWordByteOf (x : U64Bytes) : UInt32 :=
  u32OfNatSmall
    (StarkWire.byteOf x.b4 + StarkWire.byteOf x.b5 * 256 +
      StarkWire.byteOf x.b6 * 65536 + StarkWire.byteOf x.b7 * 16777216)
    (byteWord4_byteOf_lt' x.b4 x.b5 x.b6 x.b7)

/-- Four checked `u64` words packed into eight `UInt32` message words plus accumulated
non-canonical count `bad`. -/
structure U64QuadCheckedOut where
  bad : Nat
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  deriving BEq, DecidableEq, Repr

/-- Fallback for `take4U64Checked` when at least one high 32-bit byte sum equals `1020`. -/
@[circuit_noinline]
def take4U64CheckedSlow (x0 x1 x2 x3 : U64Bytes) : U64QuadCheckedOut :=
  { bad := glGePFlag x0 + glGePFlag x1 + glGePFlag x2 + glGePFlag x3
    w0 := u64LoWordByteOf x0, w1 := u64HiWordByteOf x0
    w2 := u64LoWordByteOf x1, w3 := u64HiWordByteOf x1
    w4 := u64LoWordByteOf x2, w5 := u64HiWordByteOf x2
    w6 := u64LoWordByteOf x3, w7 := u64HiWordByteOf x3 }

/-- Flat conversion and `< p_GL` check for four `U64Bytes` values without cursor branching.
Each `hiSum == 1020` guard sits in tail position so the common case avoids non-tail join points
and skips computing the low-word sums. -/
@[circuit_noinline]
def take4U64Checked (x0 x1 x2 x3 : U64Bytes) : U64QuadCheckedOut :=
  if x0.b4 + x0.b5 + x0.b6 + x0.b7 == 1020 then take4U64CheckedSlow x0 x1 x2 x3
  else if x1.b4 + x1.b5 + x1.b6 + x1.b7 == 1020 then take4U64CheckedSlow x0 x1 x2 x3
  else if x2.b4 + x2.b5 + x2.b6 + x2.b7 == 1020 then take4U64CheckedSlow x0 x1 x2 x3
  else if x3.b4 + x3.b5 + x3.b6 + x3.b7 == 1020 then take4U64CheckedSlow x0 x1 x2 x3
  else
    { bad := 0
      w0 := u64LoWordByteOf x0, w1 := u64HiWordByteOf x0
      w2 := u64LoWordByteOf x1, w3 := u64HiWordByteOf x1
      w4 := u64LoWordByteOf x2, w5 := u64HiWordByteOf x2
      w6 := u64LoWordByteOf x3, w7 := u64HiWordByteOf x3 }

private theorem take4U64Checked_eq (x0 x1 x2 x3 : U64Bytes) :
    take4U64Checked x0 x1 x2 x3 = take4U64CheckedSlow x0 x1 x2 x3 := by
  unfold take4U64Checked
  by_cases h0 : (x0.b4 + x0.b5 + x0.b6 + x0.b7 == 1020) = true
  · simp only [h0, ↓reduceIte]
  by_cases h1 : (x1.b4 + x1.b5 + x1.b6 + x1.b7 == 1020) = true
  · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (x2.b4 + x2.b5 + x2.b6 + x2.b7 == 1020) = true
  · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (x3.b4 + x3.b5 + x3.b6 + x3.b7 == 1020) = true
  · simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  simp only [take4U64CheckedSlow, glGePFlag, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- Boundary fallback matching `takeU64BlockChecked` when fewer than 8 elements remain in the
current row. The extra `_tag` parameter distinguishes its content-addressed Ixon identity from
`CompressionFastLookupExtra.takeU64BlockChecked`. -/
@[circuit_noinline]
def takeU64BlockCheckedSlow (_tag : Nat) (c : CompressionFastLookup.U64Cursor) :
    U64BlockCheckedOut :=
  let t0 := takeU64WordsChecked c;       let t1 := takeU64WordsChecked t0.next
  let t2 := takeU64WordsChecked t1.next; let t3 := takeU64WordsChecked t2.next
  let t4 := takeU64WordsChecked t3.next; let t5 := takeU64WordsChecked t4.next
  let t6 := takeU64WordsChecked t5.next; let t7 := takeU64WordsChecked t6.next
  { ok := t0.ok && t1.ok && t2.ok && t3.ok && t4.ok && t5.ok && t6.ok && t7.ok
    block :=
      { m0 := t0.lo, m1 := t0.hi, m2 := t1.lo, m3 := t1.hi
        m4 := t2.lo, m5 := t2.hi, m6 := t3.lo, m7 := t3.hi
        m8 := t4.lo, m9 := t4.hi, m10 := t5.lo, m11 := t5.hi
        m12 := t6.lo, m13 := t6.hi, m14 := t7.lo, m15 := t7.hi }
    len := t0.got + t1.got + t2.got + t3.got + t4.got + t5.got + t6.got + t7.got
    rest := t7.next }

private theorem takeU64BlockCheckedSlow_eq (c : CompressionFastLookup.U64Cursor) :
    takeU64BlockCheckedSlow 0 c = takeU64BlockChecked c := rfl

private theorem sum8_eq_zero_iff (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) :
    (a0 + a1 + a2 + a3 + (a4 + a5 + a6 + a7) == 0) = true ↔
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
  simp only [beq_iff_eq]
  omega

/-- Equation override for `CompressionFastLookupExtra.takeU64BlockChecked`: fast-paths in-row
8-word blocks via two flat `take4U64Checked` calls and a single `u64CursorStep`. -/
theorem takeU64BlockChecked_eq_fast (c : CompressionFastLookup.U64Cursor) :
    CompressionFastLookupExtra.takeU64BlockChecked c =
      if c.found == 1 then
        match c.row with
        | .cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 rest)))))) =>
          let q0 := take4U64Checked c.x x1 x2 x3
          let q1 := take4U64Checked x4 x5 x6 x7
          { ok := q0.bad + q1.bad == 0
            block :=
              { m0 := q0.w0, m1 := q0.w1, m2 := q0.w2, m3 := q0.w3
                m4 := q0.w4, m5 := q0.w5, m6 := q0.w6, m7 := q0.w7
                m8 := q1.w0, m9 := q1.w1, m10 := q1.w2, m11 := q1.w3
                m12 := q1.w4, m13 := q1.w5, m14 := q1.w6, m15 := q1.w7 }
            len := 64
            rest := CompressionFastLookup.u64CursorStep rest c.rows }
        | _ => takeU64BlockCheckedSlow 0 c
      else
        { ok := true
          block :=
            { m0 := u32Lit 0, m1 := u32Lit 0, m2 := u32Lit 0, m3 := u32Lit 0
              m4 := u32Lit 0, m5 := u32Lit 0, m6 := u32Lit 0, m7 := u32Lit 0
              m8 := u32Lit 0, m9 := u32Lit 0, m10 := u32Lit 0, m11 := u32Lit 0
              m12 := u32Lit 0, m13 := u32Lit 0, m14 := u32Lit 0, m15 := u32Lit 0 }
          len := 0
          rest := c } := by
  by_cases hf : (c.found == 1) = true
  · simp only [hf, ↓reduceIte]
    cases hrow : c.row with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x1 r1 =>
    cases r1 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x2 r2 =>
    cases r2 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x3 r3 =>
    cases r3 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x4 r4 =>
    cases r4 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x5 r5 =>
    cases r5 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x6 r6 =>
    cases r6 with
    | nil => exact (takeU64BlockCheckedSlow_eq c).symm
    | cons x7 rest =>
      simp only [takeU64BlockChecked, takeU64WordsChecked, CompressionFastLookup.u64CursorStep,
        take4U64Checked_eq, take4U64CheckedSlow, u64LoWordByteOf, u64HiWordByteOf, hf, hrow,
        beq_self_eq_true, ↓reduceIte, U64BlockCheckedOut.mk.injEq, and_true]
      apply Bool.eq_iff_iff.mpr
      rw [sum8_eq_zero_iff]
      simp only [Bool.and_eq_true, glGePFlag_eq_zero_iff, and_assoc]
  · have hf' : (c.found == 1) = false := Bool.eq_false_iff.mpr hf
    simp only [hf', Bool.false_eq_true, ↓reduceIte, takeU64BlockChecked, takeU64WordsChecked,
      Bool.and_true]

/-- info: 'CompressionFastTiling2.takeU64BlockChecked_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms takeU64BlockChecked_eq_fast

/-! ### Fuel-free DAG-memoized AIR evaluation (`oodComposition_eq_memo`) -/

/-- Pre-indexed `EvalCtx` holding `ExtTrie` lookup structures once per circuit so `evalAtMemo`
avoids repeated `ExtTrie.ofList` calls across `.var` / `.pub` / stage-2 lookups. -/
structure EvalCtxTrie where
  main : CompressionFastLookup.ExtTrie
  mainNext : CompressionFastLookup.ExtTrie
  prep : CompressionFastLookup.ExtTrie
  prepNext : CompressionFastLookup.ExtTrie
  s2 : CompressionFastLookup.ExtTrie
  s2Next : CompressionFastLookup.ExtTrie
  publics : CompressionFastLookup.ExtTrie
  isf : ExtGl
  isl : ExtGl
  ist : ExtGl

@[circuit_inline]
def EvalCtxTrie.ofCtx (ctx : EvalCtx) : EvalCtxTrie :=
  { main := CompressionFastLookup.ExtTrie.ofList ctx.main
    mainNext := CompressionFastLookup.ExtTrie.ofList ctx.mainNext
    prep := CompressionFastLookup.ExtTrie.ofList ctx.prep
    prepNext := CompressionFastLookup.ExtTrie.ofList ctx.prepNext
    s2 := CompressionFastLookup.ExtTrie.ofList ctx.s2
    s2Next := CompressionFastLookup.ExtTrie.ofList ctx.s2Next
    publics := CompressionFastLookup.ExtTrie.ofList ctx.publics
    isf := ctx.isf
    isl := ctx.isl
    ist := ctx.ist }

@[circuit_inline]
def topoNodeOk (nd : SysNode) (idx : Nat) : Bool :=
  match nd with
  | .add a b | .sub a b | .mul a b => decide (a < idx) && decide (b < idx)
  | .neg a => decide (a < idx)
  | _ => true

/-- Linear pass verifying that every `SysNode` at index `idx` only references strictly smaller
node indices (`< idx`). -/
@[circuit_noinline]
def isTopoDag : SysNodeList → Nat → Bool
  | .nil, _ => true
  | .cons nd rest, idx =>
    if topoNodeOk nd idx then isTopoDag rest (idx + 1) else false
termination_by structural ns => ns

private theorem isTopoDag_lookup (nodes : SysNodeList) (base i : Nat)
    (h : isTopoDag nodes base = true) :
    match CompressWrapPure.sysNodeLookup nodes i with
    | .add a b | .sub a b | .mul a b => a < base + i ∧ b < base + i
    | .neg a => a < base + i
    | _ => True := by
  induction nodes generalizing base i with
  | nil =>
    cases i <;> simp [CompressWrapPure.sysNodeLookup]
  | cons nd rest ih =>
    unfold isTopoDag at h
    cases hok : topoNodeOk nd base
    · rw [hok] at h; cases h
    · rw [hok] at h
      cases i with
      | zero =>
        simp only [CompressWrapPure.sysNodeLookup, Nat.add_zero]
        unfold topoNodeOk at hok
        cases nd <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hok ⊢ <;> exact hok
      | succ k =>
        simp only [CompressWrapPure.sysNodeLookup]
        have hrest : isTopoDag rest (base + 1) = true := by simpa only [↓reduceIte] using h
        have hk := ih (base + 1) k hrest
        have hidx : base + 1 + k = base + (k + 1) := by omega
        rw [hidx] at hk
        exact hk

/-- Fuel-free topological AIR `SysNode` DAG evaluator: omitting `fuel` lets Aiur's call-table
deduplication memoize each shared `(ns, ctx, i)` node at most once across all DAG depths. -/
@[circuit_noinline]
def evalAtMemo (ns : CompressionFastLookup.NodeSkew) (ctx : EvalCtxTrie) (i : Nat) : ExtGl :=
  match ns.get i with
  | .const c => extOfBase c
  | .var src off idx =>
    let sel := src + src + off
    if sel == 0 then ctx.prep.get idx
    else if sel == 1 then ctx.prepNext.get idx
    else if sel == 2 then ctx.main.get idx
    else if sel == 3 then ctx.mainNext.get idx
    else if sel == 4 then ctx.s2.get idx
    else ctx.s2Next.get idx
  | .pub idx => ctx.publics.get idx
  | .isFirstRow => ctx.isf
  | .isLastRow => ctx.isl
  | .isTransition => ctx.ist
  | .add a b =>
    if a < i then
      if b < i then extAdd (evalAtMemo ns ctx a) (evalAtMemo ns ctx b)
      else extZero
    else extZero
  | .sub a b =>
    if a < i then
      if b < i then extSub (evalAtMemo ns ctx a) (evalAtMemo ns ctx b)
      else extZero
    else extZero
  | .mul a b =>
    if a < i then
      if b < i then extMul (evalAtMemo ns ctx a) (evalAtMemo ns ctx b)
      else extZero
    else extZero
  | .neg a =>
    if a < i then extNeg (evalAtMemo ns ctx a)
    else extZero
termination_by i

private theorem evalAtMemo_eq_evalAtFuel (nodes : SysNodeList) (ctx : EvalCtx)
    (hTopo : isTopoDag nodes 0 = true) (i fuel : Nat) (hi : i < fuel) :
    evalAtMemo (CompressionFastLookup.NodeSkew.ofList nodes) (EvalCtxTrie.ofCtx ctx) i =
      CompressWrapPure.evalAtFuel nodes ctx fuel i := by
  induction i using Nat.strongRecOn generalizing fuel with
  | ind i ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hNode := isTopoDag_lookup nodes 0 i hTopo
      simp only [Nat.zero_add] at hNode
      rw [evalAtMemo]
      unfold CompressWrapPure.evalAtFuel
      rw [CompressionFastLookup.NodeSkew.get_ofList]
      cases hget : CompressWrapPure.sysNodeLookup nodes i with
      | const c => rfl
      | var src off idx =>
        simp only [EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
      | pub idx =>
        simp only [EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
      | isFirstRow => rfl
      | isLastRow => rfl
      | isTransition => rfl
      | add a b =>
        rw [hget] at hNode
        have ha : a < i := hNode.1
        have hb : b < i := hNode.2
        simp only [ha, hb, ↓reduceIte]
        rw [ih a ha fuel' (by omega), ih b hb fuel' (by omega)]
      | sub a b =>
        rw [hget] at hNode
        have ha : a < i := hNode.1
        have hb : b < i := hNode.2
        simp only [ha, hb, ↓reduceIte]
        rw [ih a ha fuel' (by omega), ih b hb fuel' (by omega)]
      | mul a b =>
        rw [hget] at hNode
        have ha : a < i := hNode.1
        have hb : b < i := hNode.2
        simp only [ha, hb, ↓reduceIte]
        rw [ih a ha fuel' (by omega), ih b hb fuel' (by omega)]
      | neg a =>
        rw [hget] at hNode
        have ha : a < i := hNode
        simp only [ha, ↓reduceIte]
        rw [ih a ha fuel' (by omega)]

@[circuit_noinline]
def foldRootsMemo (acc alpha : ExtGl) (zeros : NatList) (nodes : SysNodeList)
    (ns : CompressionFastLookup.NodeSkew) (ctx : EvalCtx) (ctxT : EvalCtxTrie) (fuel : Nat) :
    ExtGl :=
  match zeros with
  | .nil => acc
  | .cons z rest =>
    let v := if z < fuel then evalAtMemo ns ctxT z else evalAtFuel nodes ctx fuel z
    foldRootsMemo (oodFold acc alpha v) alpha rest nodes ns ctx ctxT fuel
termination_by structural zeros

private theorem foldRootsMemo_eq (acc alpha : ExtGl) (zeros : NatList) (nodes : SysNodeList)
    (ctx : EvalCtx) (fuel : Nat) (hTopo : isTopoDag nodes 0 = true) :
    foldRootsMemo acc alpha zeros nodes (CompressionFastLookup.NodeSkew.ofList nodes)
      ctx (EvalCtxTrie.ofCtx ctx) fuel =
      CompressWrapPure.foldRoots acc alpha zeros nodes ctx fuel := by
  induction zeros generalizing acc with
  | nil => rfl
  | cons z rest ih =>
    unfold foldRootsMemo CompressWrapPure.foldRoots
    by_cases hz : z < fuel
    · simp only [hz, ↓reduceIte, evalAtMemo_eq_evalAtFuel nodes ctx hTopo z fuel hz]
      exact ih _
    · simp only [hz, ↓reduceIte]
      exact ih _

@[circuit_noinline]
def logupFingerprintMemo (args : NatList) (gv : ExtTriple) (nodes : SysNodeList)
    (ns : CompressionFastLookup.NodeSkew) (ctx : EvalCtx) (ctxT : EvalCtxTrie) (fuel : Nat) :
    ExtTriple :=
  match args with
  | .nil => { e0 := extZero, e1 := extZero, e2 := extZero }
  | .cons a rest =>
    let f := logupFingerprintMemo rest gv nodes ns ctx ctxT fuel
    let m := tripleMul f gv
    let av := if a < fuel then evalAtMemo ns ctxT a else evalAtFuel nodes ctx fuel a
    { e0 := extAdd m.e0 av, e1 := m.e1, e2 := m.e2 }
termination_by structural args

private theorem logupFingerprintMemo_eq (args : NatList) (gv : ExtTriple) (nodes : SysNodeList)
    (ctx : EvalCtx) (fuel : Nat) (hTopo : isTopoDag nodes 0 = true) :
    logupFingerprintMemo args gv nodes (CompressionFastLookup.NodeSkew.ofList nodes)
      ctx (EvalCtxTrie.ofCtx ctx) fuel =
      CompressWrapPure.logupFingerprint args gv nodes ctx fuel := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    unfold logupFingerprintMemo CompressWrapPure.logupFingerprint
    rw [ih]
    by_cases ha : a < fuel
    · simp only [ha, ↓reduceIte, evalAtMemo_eq_evalAtFuel nodes ctx hTopo a fuel ha]
    · simp only [ha, ↓reduceIte]

@[circuit_noinline]
def logupStepsFoldMemo (acc alpha : ExtGl) (lks : SysLookupList) (j lcount g rem k : Nat)
    (pv rv inj bv gv : ExtTriple) (nodes : SysNodeList)
    (ns : CompressionFastLookup.NodeSkew) (ctx : EvalCtx) (ctxT : EvalCtxTrie) (fuel : Nat) :
    ExtGl :=
  match lks with
  | .nil => acc
  | .cons lk rest =>
    let f := logupFingerprintMemo lk.args gv nodes ns ctx ctxT fuel
    let mv : ExtTriple :=
      { e0 := extAdd f.e0 bv.e0, e1 := extAdd f.e1 bv.e1, e2 := extAdd f.e2 bv.e2 }
    let mult :=
      if lk.multNode < fuel then evalAtMemo ns ctxT lk.multNode
      else evalAtFuel nodes ctx fuel lk.multNode
    let rm := tripleMul rv mv
    let nr : ExtTriple :=
      { e0 := extAdd rm.e0 (extMul mult pv.e0)
        e1 := extAdd rm.e1 (extMul mult pv.e1)
        e2 := extAdd rm.e2 (extMul mult pv.e2) }
    let np := tripleMul pv mv
    if j + 1 == lcount then
      let g3 := g + g + g
      let s0 := ctxT.s2.get g3
      let s1 := ctxT.s2.get (g3 + 1)
      let s2v := ctxT.s2.get (g3 + 2)
      let t0 := ctxT.s2Next.get 0
      let t1 := ctxT.s2Next.get 1
      let t2 := ctxT.s2Next.get 2
      let c := tripleMul np
        { e0 := extSub (extAdd t0 inj.e0) s0
          e1 := extSub (extAdd t1 inj.e1) s1
          e2 := extSub (extAdd t2 inj.e2) s2v }
      oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
    else if rem == 1 then
      let g3 := g + g + g
      let s0 := ctxT.s2.get g3
      let s1 := ctxT.s2.get (g3 + 1)
      let s2v := ctxT.s2.get (g3 + 2)
      let t0 := ctxT.s2.get (g3 + 3)
      let t1 := ctxT.s2.get (g3 + 4)
      let t2 := ctxT.s2.get (g3 + 5)
      let c := tripleMul np { e0 := extSub t0 s0, e1 := extSub t1 s1, e2 := extSub t2 s2v }
      let acc1 := oodFold (oodFold (oodFold acc alpha (extSub c.e0 nr.e0)) alpha (extSub c.e1 nr.e1))
        alpha (extSub c.e2 nr.e2)
      logupStepsFoldMemo acc1 alpha rest (j + 1) lcount (g + 1) k k
        { e0 := extOne, e1 := extZero, e2 := extZero }
        { e0 := extZero, e1 := extZero, e2 := extZero }
        inj bv gv nodes ns ctx ctxT fuel
    else
      logupStepsFoldMemo acc alpha rest (j + 1) lcount g (rem - 1) k np nr inj bv gv
        nodes ns ctx ctxT fuel
termination_by structural lks

private theorem logupStepsFoldMemo_eq (acc alpha : ExtGl) (lks : SysLookupList)
    (j lcount g rem k : Nat) (pv rv inj bv gv : ExtTriple) (nodes : SysNodeList)
    (ctx : EvalCtx) (fuel : Nat) (hTopo : isTopoDag nodes 0 = true) :
    logupStepsFoldMemo acc alpha lks j lcount g rem k pv rv inj bv gv nodes
      (CompressionFastLookup.NodeSkew.ofList nodes) ctx (EvalCtxTrie.ofCtx ctx) fuel =
      CompressWrapPure.logupStepsFold acc alpha lks j lcount g rem k pv rv inj bv gv
        nodes ctx fuel := by
  induction lks generalizing acc j g rem pv rv with
  | nil => rfl
  | cons lk rest ih =>
    unfold logupStepsFoldMemo CompressWrapPure.logupStepsFold
    rw [logupFingerprintMemo_eq lk.args gv nodes ctx fuel hTopo]
    have hmult :
        (if lk.multNode < fuel then
          evalAtMemo (CompressionFastLookup.NodeSkew.ofList nodes) (EvalCtxTrie.ofCtx ctx) lk.multNode
        else evalAtFuel nodes ctx fuel lk.multNode) =
        evalAtFuel nodes ctx fuel lk.multNode := by
      by_cases hm : lk.multNode < fuel
      · simp only [hm, ↓reduceIte, evalAtMemo_eq_evalAtFuel nodes ctx hTopo lk.multNode fuel hm]
      · simp only [hm, ↓reduceIte]
    rw [hmult]
    dsimp only
    by_cases hlast : (j + 1 == lcount) = true
    · simp only [hlast, ↓reduceIte, EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
    · simp only [hlast, Bool.false_eq_true, ↓reduceIte]
      by_cases hrem : (rem == 1) = true
      · simp only [hrem, ↓reduceIte, EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
        exact ih _ _ _ _ _ _
      · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
        exact ih _ _ _ _ _ _

@[circuit_noinline]
def oodCompositionMemo (nodes : SysNodeList) (nodeCount : Nat) (zeros : NatList)
    (lks : SysLookupList) (k : Nat) (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl)
    (inorm : Nat) : ExtGl :=
  let ns := CompressionFastLookup.NodeSkew.ofList nodes
  let ctxT := EvalCtxTrie.ofCtx ctx
  let base := foldRootsMemo extZero alpha zeros nodes ns ctx ctxT (nodeCount + 1)
  let bv : ExtTriple := { e0 := extOfBase lch.c0, e1 := extOfBase lch.c1, e2 := extOfBase lch.c2 }
  let gv : ExtTriple := { e0 := extOfBase fch.c0, e1 := extOfBase fch.c1, e2 := extOfBase fch.c2 }
  let inj : ExtTriple :=
    { e0 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm))
      e1 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm))
      e2 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)) }
  match lks with
  | .nil =>
    let a1 := oodFold base alpha (extAdd (extSub (ctxT.s2Next.get 0) (ctxT.s2.get 0)) inj.e0)
    let a2 := oodFold a1 alpha (extAdd (extSub (ctxT.s2Next.get 1) (ctxT.s2.get 1)) inj.e1)
    oodFold a2 alpha (extAdd (extSub (ctxT.s2Next.get 2) (ctxT.s2.get 2)) inj.e2)
  | .cons _ _ =>
    logupStepsFoldMemo base alpha lks 0 (sysLookupListLen lks) 0 k k
      { e0 := extOne, e1 := extZero, e2 := extZero }
      { e0 := extZero, e1 := extZero, e2 := extZero }
      inj bv gv nodes ns ctx ctxT (nodeCount + 1)

/-- Fallback matching `CompressWrapPure.oodComposition` for non-topological inputs. The extra
`_tag` parameter distinguishes its content-addressed Ixon identity from `oodComposition`. -/
@[circuit_noinline]
def oodCompositionSlow (_tag : Nat) (nodes : SysNodeList) (nodeCount : Nat) (zeros : NatList)
    (lks : SysLookupList) (k : Nat) (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl)
    (inorm : Nat) : ExtGl :=
  let base := foldRoots extZero alpha zeros nodes ctx (nodeCount + 1)
  let bv : ExtTriple := { e0 := extOfBase lch.c0, e1 := extOfBase lch.c1, e2 := extOfBase lch.c2 }
  let gv : ExtTriple := { e0 := extOfBase fch.c0, e1 := extOfBase fch.c1, e2 := extOfBase fch.c2 }
  let inj : ExtTriple :=
    { e0 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c0) (extOfBase accp.c0)) (extOfBase inorm))
      e1 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c1) (extOfBase accp.c1)) (extOfBase inorm))
      e2 := extMul ctx.isl (extMul (extSub (extOfBase naccp.c2) (extOfBase accp.c2)) (extOfBase inorm)) }
  match lks with
  | .nil =>
    let a1 := oodFold base alpha (extAdd (extSub (extGlListLookup ctx.s2Next 0) (extGlListLookup ctx.s2 0)) inj.e0)
    let a2 := oodFold a1 alpha (extAdd (extSub (extGlListLookup ctx.s2Next 1) (extGlListLookup ctx.s2 1)) inj.e1)
    oodFold a2 alpha (extAdd (extSub (extGlListLookup ctx.s2Next 2) (extGlListLookup ctx.s2 2)) inj.e2)
  | .cons _ _ =>
    logupStepsFold base alpha lks 0 (sysLookupListLen lks) 0 k k
      { e0 := extOne, e1 := extZero, e2 := extZero }
      { e0 := extZero, e1 := extZero, e2 := extZero }
      inj bv gv nodes ctx (nodeCount + 1)

private theorem oodCompositionSlow_eq (nodes : SysNodeList) (nodeCount : Nat) (zeros : NatList)
    (lks : SysLookupList) (k : Nat) (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl)
    (inorm : Nat) :
    oodCompositionSlow 0 nodes nodeCount zeros lks k ctx lch fch accp naccp alpha inorm =
      CompressWrapPure.oodComposition nodes nodeCount zeros lks k ctx lch fch accp naccp alpha inorm :=
  rfl

/-- Unconditional equation override for `CompressWrapPure.oodComposition`: on topological `SysNode`
DAGs, pre-indexes `NodeSkew` and `EvalCtxTrie` once per circuit and evaluates every shared node at
most once via fuel-free `evalAtMemo`. -/
theorem oodComposition_eq_memo (nodes : SysNodeList) (nodeCount : Nat) (zeros : NatList)
    (lks : SysLookupList) (k : Nat) (ctx : EvalCtx) (lch fch accp naccp alpha : ExtGl)
    (inorm : Nat) :
    CompressWrapPure.oodComposition nodes nodeCount zeros lks k ctx lch fch accp naccp alpha inorm =
      if isTopoDag nodes 0 then
        oodCompositionMemo nodes nodeCount zeros lks k ctx lch fch accp naccp alpha inorm
      else
        oodCompositionSlow 0 nodes nodeCount zeros lks k ctx lch fch accp naccp alpha inorm := by
  by_cases hTopo : isTopoDag nodes 0 = true
  · simp only [hTopo, ↓reduceIte]
    unfold CompressWrapPure.oodComposition oodCompositionMemo
    dsimp only
    rw [foldRootsMemo_eq _ _ _ _ _ _ hTopo]
    cases lks with
    | nil =>
      simp only [EvalCtxTrie.ofCtx, CompressionFastLookup.ExtTrie.get_ofList]
    | cons lk rest =>
      rw [logupStepsFoldMemo_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTopo]
  · simp only [hTopo, Bool.false_eq_true, ↓reduceIte, oodCompositionSlow_eq]

/-- info: 'CompressionFastTiling2.oodComposition_eq_memo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oodComposition_eq_memo

end CompressionFastTiling2
