import IxMP.Matrix.Frodo1344
import IxMP.Matrix.Proof.Frodo1344
import IxCCTests.GuardRunner

/-!
# Tests for `IxMP.Matrix.Frodo1344`

Compile-time `#guard` tests and `#print axioms` fences covering:
1. Canonical `frodoEncode` / `frodoDecode` round-trip and exact `±2047` vs `+2048`/`-2049`
   noise boundaries across all 16 nibble values and 32-byte messages.
2. Full-scan branchless `sampleCdt1344` across every threshold boundary of `T_χ`
   and both sign bits (`+` and `-` mod `2^16`).
3. Little-endian `pack16` / `unpack16` wire codecs.
4. End-to-end FrodoKEM algebraic key-agreement and decryption check:
   `B = A*S + E`, `B' = S'*A + E'`, `V = S'*B + E''` vs `B'*S`, wire-packed
   and decoded back to the exact 32-byte message.
5. Standard-axiom fences for every exported theorem.
-/

set_option compiler.extract_closed false

namespace IxCCTests.IxMP.Frodo1344Tests

open IxMP.Matrix.Frodo1344

/-! ## 1. Parameter & CDT boundary checks -/

private def _guard_1 (_ : Unit) : Bool :=
  n == 1344
private def _guard_2 (_ : Unit) : Bool :=
  mBar == 8
private def _guard_3 (_ : Unit) : Bool :=
  nBar == 8
private def _guard_4 (_ : Unit) : Bool :=
  logQ == 16
private def _guard_5 (_ : Unit) : Bool :=
  extractedBits == 4
private def _guard_6 (_ : Unit) : Bool :=
  msgBytes == 32
private def _guard_7 (_ : Unit) : Bool :=
  msgEntries == 64
private def _guard_8 (_ : Unit) : Bool :=
  cdtTable == [9142, 23462, 30338, 32361, 32725, 32765, 32767]

private def mkRandWord (t : UInt16) (neg : Bool) : UInt16 :=
  (t <<< 1) ||| (if neg then 1 else 0)

-- Every CDT table boundary (both sign = 0 and sign = 1)
private def _guard_9 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 0 false)) == 0
private def _guard_10 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 0 true)) == 0
private def _guard_11 (_ : Unit) : Bool :=
  sampleCdt1344 (mkRandWord 0 true) == 0

private def _guard_12 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 9142 false)) == 0
private def _guard_13 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 9142 true)) == 0
private def _guard_14 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 9143 false)) == 1
private def _guard_15 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 9143 true)) == -1
private def _guard_16 (_ : Unit) : Bool :=
  sampleCdt1344 (mkRandWord 9143 true) == (0 - 1 : UInt16)

private def _guard_17 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 23462 false)) == 1
private def _guard_18 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 23462 true)) == -1
private def _guard_19 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 23463 false)) == 2
private def _guard_20 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 23463 true)) == -2

private def _guard_21 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 30338 false)) == 2
private def _guard_22 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 30338 true)) == -2
private def _guard_23 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 30339 false)) == 3
private def _guard_24 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 30339 true)) == -3

private def _guard_25 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32361 false)) == 3
private def _guard_26 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32361 true)) == -3
private def _guard_27 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32362 false)) == 4
private def _guard_28 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32362 true)) == -4

private def _guard_29 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32725 false)) == 4
private def _guard_30 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32725 true)) == -4
private def _guard_31 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32726 false)) == 5
private def _guard_32 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32726 true)) == -5

private def _guard_33 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32765 false)) == 5
private def _guard_34 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32765 true)) == -5
private def _guard_35 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32766 false)) == 6
private def _guard_36 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32766 true)) == -6
private def _guard_37 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32767 false)) == 6
private def _guard_38 (_ : Unit) : Bool :=
  centeredInt16 (sampleCdt1344 (mkRandWord 32767 true)) == -6
private def _guard_39 (_ : Unit) : Bool :=
  sampleCdt1344 0xFFFF == (0 - 6 : UInt16)
private def _guard_40 (_ : Unit) : Bool :=
  centeredAbs16 (sampleCdt1344 0xFFFF) == 6

/-! ## 2. `frodoEncode` / `frodoDecode` round-trip & noise boundaries -/

private def mkMsg (f : Nat → UInt8) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := msgBytes) fun i => f i.val)

private def msgZero : ByteArray := mkMsg fun _ => 0x00
private def msgOnes : ByteArray := mkMsg fun _ => 0xFF
private def msgSeq : ByteArray := mkMsg fun i => UInt8.ofNat (i * 7 + 13)
private def msgAlt : ByteArray := mkMsg fun i => if i % 2 == 0 then 0x5A else 0xA5

private def _guard_41 (_ : Unit) : Bool :=
  frodoDecode (frodoEncode msgZero) == msgZero
private def _guard_42 (_ : Unit) : Bool :=
  frodoDecode (frodoEncode msgOnes) == msgOnes
private def _guard_43 (_ : Unit) : Bool :=
  frodoDecode (frodoEncode msgSeq) == msgSeq
private def _guard_44 (_ : Unit) : Bool :=
  frodoDecode (frodoEncode msgAlt) == msgAlt

-- Exhaustive nibble-level boundary check: all 16 nibbles recover at ±2047 and flip at +2048 / -2049
private def _guard_45 (_ : Unit) : Bool :=
  (List.range 16).all fun k =>
    let nib := UInt8.ofNat k
    let enc := encodeNibble nib
    decodeNibble (enc + 2047) == nib &&
    decodeNibble (enc + (0 - 2047 : UInt16)) == nib &&
    decodeNibble (enc + 2048) != nib &&
    decodeNibble (enc + (0 - 2049 : UInt16)) != nib

-- Full 32-byte message recovers under alternating +2047 / -2047 max-amplitude noise
private def _guard_46 (_ : Unit) : Bool :=
  let maxNoise : Array UInt16 :=
    Array.ofFn (n := msgEntries) fun i =>
      if i.val % 2 == 0 then 2047 else (0 - 2047 : UInt16)
  frodoDecode (addMat mBar nBar (frodoEncode msgSeq) maxNoise) == msgSeq

-- Flipping a single entry by +2048 or -2049 flips the decoded message
private def _guard_47 (_ : Unit) : Bool :=
  let overPos : Array UInt16 := (zeroMat mBar nBar).set! 17 2048
  let overNeg : Array UInt16 := (zeroMat mBar nBar).set! 42 (0 - 2049 : UInt16)
  frodoDecode (addMat mBar nBar (frodoEncode msgSeq) overPos) != msgSeq &&
  frodoDecode (addMat mBar nBar (frodoEncode msgSeq) overNeg) != msgSeq

/-! ## 3. Little-endian `pack16` / `unpack16` wire codecs -/

private def sampleWords : Array UInt16 :=
  #[0, 1, 255, 256, 0x1234, 0x7FFF, 0x8000, 0xABCD, 0xFFFF]

private def _guard_48 (_ : Unit) : Bool :=
  unpack16 (pack16 #[]) == #[]
private def _guard_49 (_ : Unit) : Bool :=
  unpack16 (pack16 sampleWords) == sampleWords
private def _guard_50 (_ : Unit) : Bool :=
  (pack16 #[0x1234]).data == #[0x34, 0x12]
private def _guard_51 (_ : Unit) : Bool :=
  pack16 (unpack16 msgSeq) == msgSeq
private def _guard_52 (_ : Unit) : Bool :=
  unpack16 (pack16 (frodoEncode msgSeq)) == frodoEncode msgSeq

/-! ## 4. End-to-end FrodoKEM algebraic key-agreement & decryption check -/

-- Deterministic LCG for reproducible test matrices (no PRNG claims; pure algebraic KAT)
private def lcgWords (seed count : Nat) : Array UInt16 :=
  Array.ofFn (n := count) fun i =>
    let x := (seed * 6364136223846793005 + (i.val + 1) * 1442695040888963407) >>> 16
    UInt16.ofNat (x % 65536)

private def testKeyAgreement (dim : Nat) (seed : Nat) (msg : ByteArray) : Bool :=
  let a := lcgWords (seed + 1) (dim * dim)
  let s := sampleMatrix (lcgWords (seed + 2) (dim * nBar))
  let e := sampleMatrix (lcgWords (seed + 3) (dim * nBar))
  let s' := sampleMatrix (lcgWords (seed + 4) (mBar * dim))
  let e' := sampleMatrix (lcgWords (seed + 5) (mBar * dim))
  let e'' := sampleMatrix (lcgWords (seed + 6) (mBar * nBar))
  -- KeyGen: B = A * S + E
  let b := mulAddAsPlusE a s e dim nBar
  -- Wire round-trip on public key matrix B
  let bWire := unpack16 (pack16 b)
  -- Encaps: B' = S' * A + E', V = S' * B + E'', C = V + Encode(msg)
  let b' := mulAddSaPlusE s' a e' mBar dim
  let v := mulAddSbPlusE s' bWire e'' mBar dim nBar
  let c := addMat mBar nBar v (frodoEncode msg)
  -- Wire round-trip on ciphertext (B', C)
  let b'Wire := unpack16 (pack16 b')
  let cWire := unpack16 (pack16 c)
  -- Decaps: W = C - B' * S, msg' = Decode(W)
  let b's := mulMat mBar dim nBar b'Wire s
  let w := subMat mBar nBar cWire b's
  let dec := frodoDecode w
  -- Algebraic noise identity: V - B'*S == (S'*E + E'') - E'*S
  let lhsDiff := subMat mBar nBar v b's
  let rhsDiff := subMat mBar nBar (mulAddMat mBar dim nBar s' e e'') (mulMat mBar dim nBar e' s)
  let noiseBounded := lhsDiff.toList.all fun x => centeredAbs16 x < 2048
  b.size == dim * nBar &&
  b'.size == mBar * dim &&
  v.size == mBar * nBar &&
  lhsDiff == rhsDiff &&
  noiseBounded &&
  dec == msg

private def _guard_53 (_ : Unit) : Bool :=
  testKeyAgreement 16 101 msgZero
private def _guard_54 (_ : Unit) : Bool :=
  testKeyAgreement 16 202 msgOnes
private def _guard_55 (_ : Unit) : Bool :=
  testKeyAgreement 32 303 msgSeq
private def _guard_56 (_ : Unit) : Bool :=
  testKeyAgreement 32 404 msgAlt

-- Matrix associativity & distributivity concrete spot checks
private def _guard_57 (_ : Unit) : Bool :=
  let a := lcgWords 11 (8 * 12)
  let b := lcgWords 22 (12 * 10)
  let c := lcgWords 33 (10 * 8)
  let b2 := lcgWords 44 (12 * 10)
  mulMat 8 10 8 (mulMat 8 12 10 a b) c == mulMat 8 12 8 a (mulMat 12 10 8 b c) &&
  mulMat 8 12 10 a (addMat 12 10 b b2) ==
    addMat 8 10 (mulMat 8 12 10 a b) (mulMat 8 12 10 a b2)

-- Fast-path vs reference `ofFn` equivalence, zero-dimension edge cases, and short-array fallbacks
private def refAddMat (rows cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := rows * cols) fun idx => a[idx.val]?.getD 0 + b[idx.val]?.getD 0

private def refSubMat (rows cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := rows * cols) fun idx => a[idx.val]?.getD 0 - b[idx.val]?.getD 0

private def refMulMat (rows inner cols : Nat) (a b : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := rows * cols) fun idx =>
    sumRange inner (fun k =>
      matEntry a inner (idx.val / cols) k * matEntry b cols k (idx.val % cols))

private def refMulAddMat (rows inner cols : Nat) (a b e : Array UInt16) : Array UInt16 :=
  Array.ofFn (n := rows * cols) fun idx =>
    sumRange inner (fun k =>
      matEntry a inner (idx.val / cols) k * matEntry b cols k (idx.val % cols)) +
      matEntry e cols (idx.val / cols) (idx.val % cols)

private def _guard_58 (_ : Unit) : Bool :=
  let a := lcgWords 51 (5 * 7)
  let b := lcgWords 52 (7 * 6)
  let e := lcgWords 53 (5 * 6)
  let e2 := lcgWords 54 (5 * 6)
  -- Well-formed fast paths (exact size and oversized arrays)
  addMat 5 6 e e2 == refAddMat 5 6 e e2 &&
  subMat 5 6 e e2 == refSubMat 5 6 e e2 &&
  mulMat 5 7 6 a b == refMulMat 5 7 6 a b &&
  mulAddMat 5 7 6 a b e == refMulAddMat 5 7 6 a b e &&
  mulAddMat 5 7 6 (a.push 99) (b.push 88) (e.push 77) ==
    refMulAddMat 5 7 6 (a.push 99) (b.push 88) (e.push 77) &&
  -- Zero-dimension fast paths
  addMat 0 6 #[] #[] == #[] &&
  mulMat 0 7 6 #[] b == #[] &&
  mulMat 5 0 6 #[] #[] == zeroMat 5 6 &&
  mulMat 5 7 0 a #[] == #[] &&
  mulAddMat 5 0 6 #[] #[] e == e &&
  -- Undersized fallback paths (total semantics match `ofFn` with zero padding)
  let aShort := lcgWords 61 10
  let bShort := lcgWords 62 11
  let eShort := lcgWords 63 12
  addMat 5 6 aShort bShort == refAddMat 5 6 aShort bShort &&
  subMat 5 6 aShort bShort == refSubMat 5 6 aShort bShort &&
  mulMat 5 7 6 aShort bShort == refMulMat 5 7 6 aShort bShort &&
  mulAddMat 5 7 6 aShort bShort eShort == refMulAddMat 5 7 6 aShort bShort eShort &&
  -- Short `frodoEncode` / `frodoDecode` fallbacks
  (frodoEncode (ByteArray.mk #[0xAB, 0xCD])).size == msgEntries &&
  (frodoDecode #[0x1000, 0x2000, 0x3000]).size == msgBytes

/-! ## 5. Standard-axiom fences -/

/-- info: 'IxMP.Matrix.Frodo1344.sampleCdt1344_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.sampleCdt1344_spec

/-- info: 'IxMP.Matrix.Frodo1344.sampleCdt1344_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.sampleCdt1344_bounded

/-- info: 'IxMP.Matrix.Frodo1344.frodoDecode_frodoEncode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.frodoDecode_frodoEncode

/-- info: 'IxMP.Matrix.Frodo1344.frodoDecode_frodoEncode_noisy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.frodoDecode_frodoEncode_noisy

/-- info: 'IxMP.Matrix.Frodo1344.unpack16_pack16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.unpack16_pack16

/-- info: 'IxMP.Matrix.Frodo1344.pack16_unpack16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.pack16_unpack16

/-- info: 'IxMP.Matrix.Frodo1344.mulMat_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.mulMat_assoc

/-- info: 'IxMP.Matrix.Frodo1344.frodo_key_agreement_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.frodo_key_agreement_diff

/-- info: 'IxMP.Matrix.Frodo1344.frodo_kem_decaps_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Matrix.Frodo1344.frodo_kem_decaps_exact


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "IxMP.Frodo1344Tests"
  r.check "L25" (_guard_1 ())
  r.check "L26" (_guard_2 ())
  r.check "L27" (_guard_3 ())
  r.check "L28" (_guard_4 ())
  r.check "L29" (_guard_5 ())
  r.check "L30" (_guard_6 ())
  r.check "L31" (_guard_7 ())
  r.check "L32" (_guard_8 ())
  r.check "L38" (_guard_9 ())
  r.check "L39" (_guard_10 ())
  r.check "L40" (_guard_11 ())
  r.check "L42" (_guard_12 ())
  r.check "L43" (_guard_13 ())
  r.check "L44" (_guard_14 ())
  r.check "L45" (_guard_15 ())
  r.check "L46" (_guard_16 ())
  r.check "L48" (_guard_17 ())
  r.check "L49" (_guard_18 ())
  r.check "L50" (_guard_19 ())
  r.check "L51" (_guard_20 ())
  r.check "L53" (_guard_21 ())
  r.check "L54" (_guard_22 ())
  r.check "L55" (_guard_23 ())
  r.check "L56" (_guard_24 ())
  r.check "L58" (_guard_25 ())
  r.check "L59" (_guard_26 ())
  r.check "L60" (_guard_27 ())
  r.check "L61" (_guard_28 ())
  r.check "L63" (_guard_29 ())
  r.check "L64" (_guard_30 ())
  r.check "L65" (_guard_31 ())
  r.check "L66" (_guard_32 ())
  r.check "L68" (_guard_33 ())
  r.check "L69" (_guard_34 ())
  r.check "L70" (_guard_35 ())
  r.check "L71" (_guard_36 ())
  r.check "L72" (_guard_37 ())
  r.check "L73" (_guard_38 ())
  r.check "L74" (_guard_39 ())
  r.check "L75" (_guard_40 ())
  r.check "L87" (_guard_41 ())
  r.check "L88" (_guard_42 ())
  r.check "L89" (_guard_43 ())
  r.check "L90" (_guard_44 ())
  r.check "L93" (_guard_45 ())
  r.check "L102" (_guard_46 ())
  r.check "L109" (_guard_47 ())
  r.check "L120" (_guard_48 ())
  r.check "L121" (_guard_49 ())
  r.check "L122" (_guard_50 ())
  r.check "L123" (_guard_51 ())
  r.check "L124" (_guard_52 ())
  r.check "L167" (_guard_53 ())
  r.check "L168" (_guard_54 ())
  r.check "L169" (_guard_55 ())
  r.check "L170" (_guard_56 ())
  r.check "L173" (_guard_57 ())
  r.check "L200" (_guard_58 ())
  r.finish

end IxCCTests.IxMP.Frodo1344Tests
