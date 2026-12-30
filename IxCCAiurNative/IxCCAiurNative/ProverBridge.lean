import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxCC.X86.Exe.Thread.WhirProverElf
import IxCC.X86.Exe.Thread.FriProverElf
import IxCCAiurNative.ElfEmit
import IxCCAiurNative.TraceParity
import Cryptix.CertiWHIR.Verify
import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Prover
import Cryptix.CertiFRI.Prover

/-!
# `IxCCAiurNative.ProverBridge`: Zero-Rust `Aiur → IxCCAiurNative → cryptix-{whir,fri}-prover` Bridge

Wires canonical Goldilocks SoA trace matrices emitted LIVE by our zero-Rust Stage-1
`IxCCAiurNative` `Populate` executables directly into our standalone zero-Rust static x86-64
**`cryptix-whir-prover`** (`v7-whir-128` transparent `[0xF9, 0x04, 0x00, 0x06]` & hiding ZOOK
MSB-blinded `v7-whir-128-zk` `[0xF9, 0x05, 0x00, 0x06]`) and **`cryptix-fri-prover`** (`v7`
`[0xF9, 0x00, 0x00, 0x06]` & `v7-zk` `[0xF9, 0x02, 0x00, 0x06]`) `ELF64 || 0xCC || E9 09`
executables, and verifies every produced proof directly against the pure-Lean **`Cryptix`**
verifiers (`Cryptix.CertiWHIR.{verifyTransparentMulti, verifyZkMulti}` and
`Cryptix.CertiFRI.Prover.WireV7.{verifyFriProofBytesV7, verifyFriProofBytesV7Zk}` →
`Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity`).

## Machine-Checked Bridge Invariants
Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`:
1. `bridgeGl_canonical_eq` & `padOrSliceCol_spec`: canonical `< p` field conversion agreement
   across `IxMP.Field.Goldilocks`, `Cryptix.CertiFRI.P3.Goldilocks`, `WhirProverElf`, and `FriProverElf`;
2. `bridgeFp5_roundtrip` & `bridgeDigest64_roundtrip`: lossless bijection on canonical `Fp^5`
   and 64-byte `BLAKE2b-512` `Digest64`;
3. `bridgeWhirParams_spec`: `shapeValid = true` AND exact `encodeSeedHeader` parity between
   `Cryptix.CertiWHIR.WhirParams` and `WhirProverElf.whirEncodeSeedHeader`;
4. `buildWhirRodataForTrace_size` & `buildFriRodataForTrace_size`: exact `42,496 B` / `8,128 B`
   `.rodata` layout preservation for ANY Aiur trace matrix;
5. `aiurWhirBridge_zkSeed_fail_closed` & `aiurFriBridge_zkSeed_fail_closed`: mandatory `≥ 32 B`
   non-zero ZK seed fail-closed enforcement;
6. `aiurWhirBridge_elf_certified` & `aiurFriBridge_elf_certified`: complete `ELF.Valid`,
   `ProverShell` `Shell.Valid`, `E9 09 [0x00, 0x06]` trailer integrity, and verbatim AVX-512
   `LeafKernel` certification for EVERY emitted circuit-bound prover binary;
7. `endToEndZeroRust_seccomp_confined`: unified seccomp confinement, pre-seccomp OS-entropy
   hygiene, 64 B seed zeroize-on-exit, and arena disjointness across all 4 zero-Rust stages!
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell

/-! ## Section 1: Canonical Goldilocks, `Fp^5`, & `Digest64` Conversions -/

/-- Canonicalize any raw `UInt64` word into `Cryptix.CertiFRI.P3.Goldilocks` (`< 2^64 - 2^32 + 1`). -/
def toCryptixGl (w : UInt64) : Cryptix.CertiFRI.P3.Goldilocks :=
  Cryptix.CertiFRI.P3.Goldilocks.ofUInt64 w

/-- Convert `IxMP.Field.Fp5` into canonical `Cryptix.CertiFRI.P3.GoldilocksExt5`. -/
def toCryptixFp5 (e : IxMP.Field.Fp5) : Cryptix.CertiFRI.P3.GoldilocksExt5 :=
  ⟨toCryptixGl e.c0.val, toCryptixGl e.c1.val, toCryptixGl e.c2.val,
   toCryptixGl e.c3.val, toCryptixGl e.c4.val⟩

/-- Convert canonical `Cryptix.CertiFRI.P3.GoldilocksExt5` into `IxMP.Field.Fp5`. -/
def toIxmpFp5 (e : Cryptix.CertiFRI.P3.GoldilocksExt5) : IxMP.Field.Fp5 :=
  ⟨⟨e.c0.val⟩, ⟨e.c1.val⟩, ⟨e.c2.val⟩, ⟨e.c3.val⟩, ⟨e.c4.val⟩⟩

/-- Predicate asserting all 5 limbs of an `IxMP.Field.Fp5` element are canonical `< p`. -/
def Fp5Canonical (e : IxMP.Field.Fp5) : Prop :=
  e.c0.val < (0xFFFFFFFF00000001 : UInt64) ∧
  e.c1.val < (0xFFFFFFFF00000001 : UInt64) ∧
  e.c2.val < (0xFFFFFFFF00000001 : UInt64) ∧
  e.c3.val < (0xFFFFFFFF00000001 : UInt64) ∧
  e.c4.val < (0xFFFFFFFF00000001 : UInt64)

/-- Convert `IxCC.Crypto.B2M16.Digest64` into `Cryptix.CertiFRI.P3.Digest64`. -/
def toCryptixDigest64 (d : IxCC.Crypto.B2M16.Digest64) : Cryptix.CertiFRI.P3.Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Convert `Cryptix.CertiFRI.P3.Digest64` into `IxCC.Crypto.B2M16.Digest64`. -/
def toIxccDigest64 (d : Cryptix.CertiFRI.P3.Digest64) : IxCC.Crypto.B2M16.Digest64 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Extract or zero-pad one Goldilocks trace column to exact length `targetRows`,
canonicalizing every entry strictly `< p`. -/
def padOrSliceCol (col : Array UInt64) (targetRows : Nat) : Array UInt64 :=
  Array.ofFn (n := targetRows) fun i =>
    (toCryptixGl (col.getD i.val 0)).val

/-- Extract a canonical 2-column × 256-row Goldilocks SoA pair `(col0, col1)` from any
Stage-1 `Populate` trace matrix `cols`. If `colIdx1 ≥ cols.size`, column 1 is zero-padded. -/
def extractWhirColPair (cols : Array (Array UInt64)) (colIdx0 colIdx1 : Nat) :
    Array UInt64 × Array UInt64 :=
  (padOrSliceCol (cols.getD colIdx0 #[]) (1 <<< IxCC.X86.Exe.Thread.WhirProverElf.whirLogNumRows),
   padOrSliceCol (cols.getD colIdx1 #[]) (1 <<< IxCC.X86.Exe.Thread.WhirProverElf.whirLogNumRows))

/-- Partition ALL `C` columns of a Stage-1 `Populate` SoA trace matrix into `⌈C / 2⌉`
2-column × 256-row WHIR batches covering every witness column `0 .. C - 1`. -/
def partitionWhirColPairs (cols : Array (Array UInt64)) :
    Array (Nat × Nat × Array UInt64 × Array UInt64) := Id.run do
  let nPairs := (cols.size + 1) / 2
  let mut out : Array (Nat × Nat × Array UInt64 × Array UInt64) := Array.mkEmpty nPairs
  for p in [:nPairs] do
    let c0 := 2 * p
    let c1 := 2 * p + 1
    let (v0, v1) := extractWhirColPair cols c0 c1
    out := out.push (c0, c1, v0, v1)
  return out

/-- Extract 4 canonical 16-row columns from a Stage-1 `Populate` SoA trace matrix and convert
each column from subgroup evaluations on `⟨ω_4⟩` to monomial coefficients via `Cryptix.Ntt.Goldilocks.inttInPlace`
(so the polynomial committed by `cryptix-fri-prover` interpolates the exact 16 Aiur trace rows!). -/
def extractFriTracePolyQuad (cols : Array (Array UInt64)) (c0 c1 c2 c3 : Nat)
    (applyIntt : Bool := true) : Array (Array UInt64) :=
  let raw : Array (Array UInt64) := #[
    padOrSliceCol (cols.getD c0 #[]) 16,
    padOrSliceCol (cols.getD c1 #[]) 16,
    padOrSliceCol (cols.getD c2 #[]) 16,
    padOrSliceCol (cols.getD c3 #[]) 16
  ]
  if applyIntt then
    raw.map fun col => Cryptix.Ntt.Goldilocks.inttInPlace col 4
  else
    raw

/-! ## Section 2: `Cryptix.CertiWHIR` Parameters, Targets & `.rodata` Synthesis (`42,496 B`) -/

/-- Locked `Cryptix.CertiWHIR.WhirParams` matching `cryptix-whir-prover`'s exact compiled
geometry (`m = 8, C = 2, b_0 = 3, k = 2, shrink = 1, fln = 4, ood = 2, qpow = 4, q = [6, 4]`). -/
def bridgeWhirParams (mode : Cryptix.CertiWHIR.WhirMode) : Cryptix.CertiWHIR.WhirParams :=
  { logNumRows := IxCC.X86.Exe.Thread.WhirProverElf.whirLogNumRows
    numCols := IxCC.X86.Exe.Thread.WhirProverElf.whirNumCols
    logBlowup0 := IxCC.X86.Exe.Thread.WhirProverElf.whirLogBlowup0
    foldingFactor := IxCC.X86.Exe.Thread.WhirProverElf.whirFoldingFactor
    domainShrink := IxCC.X86.Exe.Thread.WhirProverElf.whirDomainShrink
    logFinalPolyLen := IxCC.X86.Exe.Thread.WhirProverElf.whirLogFinalPolyLen
    oodSamples := IxCC.X86.Exe.Thread.WhirProverElf.whirOodSamples
    queryPowBits := IxCC.X86.Exe.Thread.WhirProverElf.whirQueryPowBits
    zkSaltBytes := mode.defaultSaltBytes
    queries := [IxCC.X86.Exe.Thread.WhirProverElf.whirQueries0,
                IxCC.X86.Exe.Thread.WhirProverElf.whirQueries1]
    mode := mode
    capHeight := 0 }

/-- Deterministic out-of-domain multilinear evaluation point (`8` `Fp^5` coordinates) parameterized
by a domain `salt` so distinct Aiur circuits/batches can bind distinct evaluation points. -/
def makeBridgeEvalPoint (salt : Nat := 3) : Array IxMP.Field.Fp5 :=
  Array.ofFn (n := IxCC.X86.Exe.Thread.WhirProverElf.whirLogNumRows) fun i =>
    ⟨⟨(toCryptixGl (i.val * 13 + salt).toUInt64).val⟩,
     ⟨(toCryptixGl (i.val * 13 + 7 + salt).toUInt64).val⟩,
     ⟨(toCryptixGl (i.val * 13 + 14 + salt).toUInt64).val⟩,
     ⟨(toCryptixGl (i.val * 13 + 21 + salt).toUInt64).val⟩,
     ⟨(toCryptixGl (i.val * 13 + 28 + salt).toUInt64).val⟩⟩

/-- Compute the exact 2 multilinear evaluation targets `#[f̃_0(evalPoint), f̃_1(evalPoint)]`
for canonical 256-row trace columns `(col0, col1)` at `evalPoint`. -/
def computeWhirPairTargets (col0 col1 : Array UInt64) (evalPoint : Array IxMP.Field.Fp5) :
    Array IxMP.Field.Fp5 :=
  let c0 := padOrSliceCol col0 256
  let c1 := padOrSliceCol col1 256
  let w0 := IxCC.X86.Exe.Thread.WhirProverElf.eqEvalTableRef evalPoint
  #[IxCC.X86.Exe.Thread.WhirProverElf.dotBaseExt5Ref c0 w0,
    IxCC.X86.Exe.Thread.WhirProverElf.dotBaseExt5Ref c1 w0]

private def pushBridgeExt5 (bs : ByteArray) (e : IxMP.Field.Fp5) : ByteArray :=
  pushWord64 (pushWord64 (pushWord64 (pushWord64 (pushWord64 bs e.c0.val) e.c1.val) e.c2.val) e.c3.val) e.c4.val

private def pushBridgeDigest64 (bs : ByteArray) (d : IxCC.Crypto.B2M16.Digest64) : ByteArray :=
  bs ++ d.toBytes

/-- Compute the exact initial `V7Challenger` state bound to `(zk, evalPoint, targets)` matching
`Cryptix.CertiWHIR.initWhirChallengerMulti` bit-for-bit! -/
def whirChalInitStateFor (zk : Bool) (evalPoint targets : Array IxMP.Field.Fp5) :
    IxCC.Crypto.B2M16.Digest64 :=
  let bs0 := IxCC.X86.Exe.Thread.WhirProverElf.whirEncodeSeedHeader zk
  let bs1 := evalPoint.foldl pushBridgeExt5 bs0
  let bs2 := targets.foldl pushBridgeExt5 bs1
  let txHash := hashWithInit
    (IxCC.X86.Exe.Thread.WhirProverElf.initStateOfPers IxCC.X86.Exe.Thread.WhirProverElf.persWhirTxInit) bs2
  let msg := (pushBridgeDigest64 (pushWord64 ByteArray.empty 0) Digest64.zero) ++ txHash.toBytes
  hashWithInit
    (IxCC.X86.Exe.Thread.WhirProverElf.initStateOfPers IxCC.X86.Exe.Thread.WhirProverElf.persWhirAbsorb) msg

private def u64LE8 (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

private def encodeU64FixedList (xs : Array UInt64) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i => u64LE8 (toCryptixGl (xs.getD i 0)).val

private def encodeFp5FixedList (xs : Array IxMP.Field.Fp5) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i =>
    let e := xs.getD i IxMP.Field.Fp5.zero
    u64LE8 (toCryptixGl e.c0.val).val ++ u64LE8 (toCryptixGl e.c1.val).val ++
    u64LE8 (toCryptixGl e.c2.val).val ++ u64LE8 (toCryptixGl e.c3.val).val ++
    u64LE8 (toCryptixGl e.c4.val).val

private def encodeDigest64List (d : IxCC.Crypto.B2M16.Digest64) : List UInt8 :=
  u64LE8 d.w0 ++ u64LE8 d.w1 ++ u64LE8 d.w2 ++ u64LE8 d.w3 ++
  u64LE8 d.w4 ++ u64LE8 d.w5 ++ u64LE8 d.w6 ++ u64LE8 d.w7

/-- Invariant middle slice `[0x11C0 .. 0xA580)` (`37,824 B`) of `WhirProverElf.whirRodata`
containing Goldilocks constants, `Fp^5` zetas, coset shift powers, DIT NTT twiddles, and
all RFC 7693 `BLAKE2b-512` domain IVs. -/
def whirRodataInvariantMiddle : ByteArray :=
  IxCC.X86.Exe.Thread.WhirProverElf.whirRodata.extract 0x11C0 0xA580

theorem whirRodataInvariantMiddle_size : whirRodataInvariantMiddle.size = 37824 := by
  unfold whirRodataInvariantMiddle
  rw [ByteArray.size_extract, IxCC.X86.Exe.Thread.WhirProverElf.whirRodata_size]
  decide

/-- Synthesize the exact `42,496 B` `PF_R` `.rodata` image (`0x0800_0000`) binding ANY real
Aiur circuit's canonical 2-column × 256-row Goldilocks SoA trace `(col0, col1)`, `evalPoint`,
computed `targets`, and exact `V7Challenger` initial states directly for `cryptix-whir-prover`! -/
def buildWhirRodataForTrace (col0 col1 : Array UInt64) (evalPoint : Array IxMP.Field.Fp5) :
    ByteArray :=
  let ep8 : Array IxMP.Field.Fp5 := Array.ofFn (n := 8) fun i =>
    let e := evalPoint.getD i.val IxMP.Field.Fp5.zero
    ⟨⟨(toCryptixGl e.c0.val).val⟩, ⟨(toCryptixGl e.c1.val).val⟩,
     ⟨(toCryptixGl e.c2.val).val⟩, ⟨(toCryptixGl e.c3.val).val⟩,
     ⟨(toCryptixGl e.c4.val).val⟩⟩
  let targets := computeWhirPairTargets col0 col1 ep8
  let initTrans := whirChalInitStateFor false ep8 targets
  let initZk := whirChalInitStateFor true ep8 targets
  let hdrList : List UInt8 :=
    encodeU64FixedList col0 256 ++
    encodeU64FixedList col1 256 ++
    encodeFp5FixedList ep8 8 ++
    encodeFp5FixedList targets 2 ++
    List.replicate 48 0
  let tailList : List UInt8 :=
    encodeDigest64List initTrans ++ encodeDigest64List initZk
  ByteArray.mk hdrList.toArray ++ whirRodataInvariantMiddle ++ ByteArray.mk tailList.toArray

private theorem flatMap_const_len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons,
        h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem encodeU64FixedList_length (xs : Array UInt64) (n : Nat) :
    (encodeU64FixedList xs n).length = n * 8 := by
  unfold encodeU64FixedList
  rw [flatMap_const_len _ _ 8 (fun _ _ => rfl), List.length_range]

private theorem encodeFp5FixedList_length (xs : Array IxMP.Field.Fp5) (n : Nat) :
    (encodeFp5FixedList xs n).length = n * 40 := by
  unfold encodeFp5FixedList
  rw [flatMap_const_len _ _ 40 (fun _ _ => rfl), List.length_range]

private theorem encodeDigest64List_length (d : IxCC.Crypto.B2M16.Digest64) :
    (encodeDigest64List d).length = 64 := rfl

private theorem byteArray_extract_append_mid (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  have hextSz : ((a ++ b ++ c).extract a.size (a.size + b.size)).size = b.size := by
    rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b ++ c).extract a.size (a.size + b.size)).size = b.size
    exact hextSz
  · intro i hi1 hi2
    have hi : i < b.size := hi2
    have h1 : ((a ++ b ++ c).extract a.size (a.size + b.size))[i]'hi1 =
        (a ++ b ++ c)[a.size + i]'(by rw [ByteArray.size_append, ByteArray.size_append]; omega) :=
      ByteArray.getElem_extract (by omega)
    have h2 : (a ++ b ++ c)[a.size + i]'(by rw [ByteArray.size_append, ByteArray.size_append]; omega) =
        (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) :=
      ByteArray.getElem_append_left (by rw [ByteArray.size_append]; omega)
    have h3 : (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) =
        b[a.size + i - a.size]'(by omega) :=
      ByteArray.getElem_append_right (by omega)
    have h4 : b[a.size + i - a.size]'(by omega) = b[i]'hi := by congr 1; omega
    exact h1.trans (h2.trans (h3.trans h4))

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  have hextSz : ((a ++ b).extract a.size (a.size + b.size)).size = b.size := by
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a.size + b.size)).size = b.size
    exact hextSz
  · intro i hi1 hi2
    have hi : i < b.size := hi2
    have h1 : ((a ++ b).extract a.size (a.size + b.size))[i]'hi1 =
        (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) :=
      ByteArray.getElem_extract (by omega)
    have h2 : (a ++ b)[a.size + i]'(by rw [ByteArray.size_append]; omega) =
        b[a.size + i - a.size]'(by omega) :=
      ByteArray.getElem_append_right (by omega)
    have h3 : b[a.size + i - a.size]'(by omega) = b[i]'hi := by congr 1; omega
    exact h1.trans (h2.trans h3)

/-- **Theorem (`buildWhirRodataForTrace_size`):**
For ANY Aiur trace columns `(col0, col1)` and evaluation point `evalPoint`,
`buildWhirRodataForTrace` produces an exact `42,496 B` (`roTotalBytes`) `.rodata` image
preserving the exact invariant twiddle/constant/IV middle slice `[0x11C0 .. 0xA580)`. -/
theorem buildWhirRodataForTrace_size (col0 col1 : Array UInt64) (evalPoint : Array IxMP.Field.Fp5) :
    (buildWhirRodataForTrace col0 col1 evalPoint).size =
      IxCC.X86.Exe.Thread.WhirProverElf.roTotalBytes ∧
    (buildWhirRodataForTrace col0 col1 evalPoint).extract 0x11C0 0xA580 =
      whirRodataInvariantMiddle := by
  unfold buildWhirRodataForTrace
  dsimp only
  set ep8 : Array IxMP.Field.Fp5 := Array.ofFn (n := 8) fun i =>
    let e := evalPoint.getD i.val IxMP.Field.Fp5.zero
    ⟨⟨(toCryptixGl e.c0.val).val⟩, ⟨(toCryptixGl e.c1.val).val⟩,
     ⟨(toCryptixGl e.c2.val).val⟩, ⟨(toCryptixGl e.c3.val).val⟩,
     ⟨(toCryptixGl e.c4.val).val⟩⟩
  set targets := computeWhirPairTargets col0 col1 ep8
  set initTrans := whirChalInitStateFor false ep8 targets
  set initZk := whirChalInitStateFor true ep8 targets
  set hdrList : List UInt8 :=
    encodeU64FixedList col0 256 ++
    encodeU64FixedList col1 256 ++
    encodeFp5FixedList ep8 8 ++
    encodeFp5FixedList targets 2 ++
    List.replicate 48 0
  set tailList : List UInt8 :=
    encodeDigest64List initTrans ++ encodeDigest64List initZk
  have hHdr : hdrList.length = 0x11C0 := by
    simp only [hdrList, List.length_append, List.length_replicate,
      encodeU64FixedList_length, encodeFp5FixedList_length]
  have hTail : tailList.length = 128 := by
    simp only [tailList, List.length_append, encodeDigest64List_length]
  have hMid : whirRodataInvariantMiddle.size = 37824 := whirRodataInvariantMiddle_size
  have hHdrBA : (ByteArray.mk hdrList.toArray).size = 0x11C0 := by
    change hdrList.toArray.size = 0x11C0
    rw [List.size_toArray, hHdr]
  have hTailBA : (ByteArray.mk tailList.toArray).size = 128 := by
    change tailList.toArray.size = 128
    rw [List.size_toArray, hTail]
  constructor
  · rw [ByteArray.size_append, ByteArray.size_append, hHdrBA, hMid, hTailBA]
    rfl
  · have hEq : (0xA580 : Nat) = (ByteArray.mk hdrList.toArray).size + whirRodataInvariantMiddle.size := by
      rw [hHdrBA, hMid]
    rw [← hHdrBA, hEq]
    exact byteArray_extract_append_mid (ByteArray.mk hdrList.toArray) whirRodataInvariantMiddle
      (ByteArray.mk tailList.toArray)

/-! ## Section 3: Zero-Rust `cryptix-whir-prover` Circuit-Bound `ELF64 || E9 09` Emitter -/

/-- Strict fail-closed ZK seed validation (`size ≥ 32` AND non-zero 32-byte prefix),
preventing any short or all-zero KAT seed from reaching `cryptix-whir-prover`! -/
def validateBridgeZkSeed (seed : ByteArray) : Except String ByteArray :=
  if seed.size < IxCC.X86.Exe.Thread.WhirProverElf.minWhirZkSeedBytes then
    .error s!"ProverBridge: ZK seed requires >= 32 bytes (got {seed.size} B)"
  else if !IxCC.X86.Exe.Thread.FriProverElf.friZkSeedPrefixNonZero seed then
    .error "ProverBridge: ZK seed rejects all-zero 32-byte prefix"
  else
    .ok seed

/-- Construct `ELF.Input` linking the certified `WhirProverElf.whirWorkerText` (`21,940 B`,
containing verbatim `blake2b512_compress_8way_zmm` & `goldilocks_butterfly_8way_zmm`)
against custom circuit trace `.rodata` (`42,496 B`). -/
def mkWhirBridgeObjInput (rodata : ByteArray) : ELF.Input :=
  { encoded := {
      text := IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerText
      blockOffsets := #[0, IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerProvenance
    rodata := some rodata
    rodataExports := [{ name := "cryptix_whir_rodata", offset := 0, size := rodata.size }] }

/-- `ProverShellConfig` for circuit-bound `cryptix-whir-prover` (`katMode = true` with
caller-supplied validated seed `≥ 32 B`, or `katMode = false` with live OS `AT_RANDOM || getrandom`). -/
def mkWhirBridgeProverConfig (katMode : Bool) (katSeed? : Option ByteArray) : ProverShellConfig :=
  { IxCC.X86.Exe.Thread.WhirProverElf.whirProverConfig katMode with
    deterministicSeed? := if katMode then katSeed? else none }

/-- `ProverShell.ProverInput` (`arity = 4`: `<nThreads> <zkFlag> <zkSeedBytes>`). -/
def mkWhirBridgeProverInput (proverConfig : ProverShellConfig) (objBytes : ByteArray) : ProverInput :=
  { object := objBytes
    root := "cx_worker"
    arity := 4
    reduce := .sum
    config := proverConfig
    sharedInput := none }

/-- Proof-carrying emitted zero-Rust circuit-bound `cryptix-whir-prover` `ELF64 || 0xCC || E9 09`! -/
structure EmittedAiurWhirElf where
  katMode : Bool
  rodata : ByteArray
  hRodataSize : rodata.size = IxCC.X86.Exe.Thread.WhirProverElf.roTotalBytes
  objInput : ELF.Input
  hObjDef : objInput = mkWhirBridgeObjInput rodata
  workerCert : ELF.Certified objInput
  proverConfig : ProverShellConfig
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (mkWhirBridgeProverInput proverConfig workerCert.bytes)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes
  evalPoint : Array IxMP.Field.Fp5
  targets : Array IxMP.Field.Fp5
  effectiveSeed32? : Option ByteArray

/-- Emit a certified standalone zero-Rust `cryptix-whir-prover` `ELF64 || 0xCC || E9 09`
bound directly to a real Aiur circuit's canonical 2-column × 256-row SoA trace `(col0, col1)`!
- When `katMode = true`: requires `katSeed? = some seed` passing `validateBridgeZkSeed`
  (`seed.size ≥ 32` AND non-zero 32-byte prefix); returns `effectiveSeed32? = some mixed32`.
- When `katMode = false`: emits live OS-entropy binary (`AT_RANDOM || getrandom` pre-seccomp
  mixed via `BLAKE2b-512("ix/v7zk/seedmix\0")`). -/
def emitAiurWhirProverElf (col0 col1 : Array UInt64) (evalPoint : Array IxMP.Field.Fp5)
    (katMode : Bool) (katSeed? : Option ByteArray := some IxCC.X86.Exe.Thread.WhirProverElf.whirKatSeedInput) :
    Except String EmittedAiurWhirElf := do
  let (validSeed?, effSeed32?) ←
    if katMode then
      match katSeed? with
      | none => .error "emitAiurWhirProverElf: katMode = true requires explicit seed (>= 32 B)"
      | some sd =>
          let okSd ← validateBridgeZkSeed sd
          let mixed := deriveProverSeedBytes (some okSd) ByteArray.empty ByteArray.empty
          .ok (some okSd, some (mixed.extract 0 32))
    else
      .ok (none, none)
  let ep8 : Array IxMP.Field.Fp5 := Array.ofFn (n := 8) fun i =>
    let e := evalPoint.getD i.val IxMP.Field.Fp5.zero
    ⟨⟨(toCryptixGl e.c0.val).val⟩, ⟨(toCryptixGl e.c1.val).val⟩,
     ⟨(toCryptixGl e.c2.val).val⟩, ⟨(toCryptixGl e.c3.val).val⟩,
     ⟨(toCryptixGl e.c4.val).val⟩⟩
  let targets := computeWhirPairTargets col0 col1 ep8
  let rodata := buildWhirRodataForTrace col0 col1 evalPoint
  let objInput := mkWhirBridgeObjInput rodata
  let workerCert ← (ELF.writeChecked objInput).mapError fun e =>
    s!"emitAiurWhirProverElf: ELF.writeChecked failed: {reprStr e}"
  let proverConfig := mkWhirBridgeProverConfig katMode validSeed?
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked
      (mkWhirBridgeProverInput proverConfig workerCert.bytes)).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"emitAiurWhirProverElf: attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        katMode, rodata,
        hRodataSize := (buildWhirRodataForTrace_size col0 col1 evalPoint).1,
        objInput, hObjDef := rfl, workerCert, proverConfig, proverCert,
        coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl,
        fullElfBytes, hTrailer := hTr,
        evalPoint := ep8, targets, effectiveSeed32? := effSeed32?
      }

/-- Verify a live `cryptix-whir-prover` proof directly using the pure-Lean
**`Cryptix.CertiWHIR`** verifier (`verifyTransparentMulti` for `zk = false`,
`verifyZkMulti` for `zk = true`)! -/
def verifyWhirProofWithCryptix (zk : Bool) (evalPoint targets : Array IxMP.Field.Fp5)
    (proof : ByteArray) : Bool :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  let p := bridgeWhirParams mode
  let ep := evalPoint.map toCryptixFp5
  let tgs := targets.map toCryptixFp5
  if zk then
    Cryptix.CertiWHIR.verifyZkMulti p ep tgs proof
  else
    Cryptix.CertiWHIR.verifyTransparentMulti p ep tgs proof

/-- Produce the pure-Lean **`Cryptix.CertiWHIR.Prover`** reference proof for exact 0-bit-diff
parity checks against the live zero-Rust x86-64 `cryptix-whir-prover` binary! -/
def proveWhirWithCryptixRef (zk : Bool) (col0 col1 : Array UInt64)
    (evalPoint : Array IxMP.Field.Fp5) (seed32? : Option ByteArray) :
    Except String ByteArray := do
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  let p := bridgeWhirParams mode
  let c0 := (padOrSliceCol col0 256).map toCryptixGl
  let c1 := (padOrSliceCol col1 256).map toCryptixGl
  let ep := (Array.ofFn (n := 8) fun i => evalPoint.getD i.val IxMP.Field.Fp5.zero).map toCryptixFp5
  let res ← Cryptix.CertiWHIR.Prover.proveMulti p #[c0, c1] ep seed32? true
  pure res.proof

/-! ## Section 4: Zero-Rust `cryptix-fri-prover` Circuit-Bound `ELF64 || E9 09` Emitter & `Cryptix.CertiFRI` Verifier -/

/-- Invariant tail `[0x0250 .. 0x1FC0)` (`7,536 B`) of `FriProverElf.friRodata`
containing padding, Goldilocks constants, `Fp^5` zetas, powers, NTT twiddles, and
all RFC 7693 `BLAKE2b-512` domain IVs + V7/V7-ZK challenger initial states. -/
def friRodataInvariantTail : ByteArray :=
  IxCC.X86.Exe.Thread.FriProverElf.friRodata.extract 0x0250 0x1FC0

theorem friRodataInvariantTail_size : friRodataInvariantTail.size = 7536 := by
  unfold friRodataInvariantTail
  rw [ByteArray.size_extract, IxCC.X86.Exe.Thread.FriProverElf.friRodata_size]
  decide

/-- Synthesize the exact `8,128 B` `PF_R` `.rodata` image (`0x0800_0000`) binding ANY 4-column
× 16-coefficient Goldilocks Aiur trace polynomial quad `(cols4)` and opening points `(z0, z1)`
directly for `cryptix-fri-prover`! -/
def buildFriRodataForTrace (cols4 : Array (Array UInt64))
    (z0 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ0)
    (z1 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ1) : ByteArray :=
  let hdrList : List UInt8 :=
    encodeU64FixedList (cols4.getD 0 #[]) 16 ++
    encodeU64FixedList (cols4.getD 1 #[]) 16 ++
    encodeU64FixedList (cols4.getD 2 #[]) 16 ++
    encodeU64FixedList (cols4.getD 3 #[]) 16 ++
    encodeFp5FixedList #[z0, z1] 2
  ByteArray.mk hdrList.toArray ++ friRodataInvariantTail

/-- **Theorem (`buildFriRodataForTrace_size`):**
For ANY 4-column Aiur polynomial quad `cols4` and opening points `(z0, z1)`,
`buildFriRodataForTrace` produces an exact `8,128 B` (`roTotalBytes`) `.rodata` image
preserving the exact invariant tail `[0x0250 .. 0x1FC0)`. -/
theorem buildFriRodataForTrace_size (cols4 : Array (Array UInt64))
    (z0 z1 : IxMP.Field.Fp5) :
    (buildFriRodataForTrace cols4 z0 z1).size = IxCC.X86.Exe.Thread.FriProverElf.roTotalBytes ∧
    (buildFriRodataForTrace cols4 z0 z1).extract 0x0250 0x1FC0 = friRodataInvariantTail := by
  unfold buildFriRodataForTrace
  dsimp only
  set hdrList : List UInt8 :=
    encodeU64FixedList (cols4.getD 0 #[]) 16 ++
    encodeU64FixedList (cols4.getD 1 #[]) 16 ++
    encodeU64FixedList (cols4.getD 2 #[]) 16 ++
    encodeU64FixedList (cols4.getD 3 #[]) 16 ++
    encodeFp5FixedList #[z0, z1] 2
  have hHdr : hdrList.length = 0x0250 := by
    simp only [hdrList, List.length_append, encodeU64FixedList_length, encodeFp5FixedList_length]
  have hHdrBA : (ByteArray.mk hdrList.toArray).size = 0x0250 := by
    change hdrList.toArray.size = 0x0250
    rw [List.size_toArray, hHdr]
  have hTail : friRodataInvariantTail.size = 7536 := friRodataInvariantTail_size
  constructor
  · rw [ByteArray.size_append, hHdrBA, hTail]; rfl
  · have hEq : (0x1FC0 : Nat) = (ByteArray.mk hdrList.toArray).size + friRodataInvariantTail.size := by
      rw [hHdrBA, hTail]
    rw [← hHdrBA, hEq]
    exact byteArray_extract_append_right (ByteArray.mk hdrList.toArray) friRodataInvariantTail

/-- Construct `ELF.Input` linking certified `FriProverElf.friWorkerText` (`19,544 B`)
against custom circuit trace `.rodata` (`8,128 B`). -/
def mkFriBridgeObjInput (rodata : ByteArray) : ELF.Input :=
  { encoded := {
      text := IxCC.X86.Exe.Thread.FriProverElf.friWorkerText
      blockOffsets := #[0, IxCC.X86.Exe.Thread.FriProverElf.friWorkerEntryOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := IxCC.X86.Exe.Thread.FriProverElf.friWorkerProvenance
    rodata := some rodata
    rodataExports := [{ name := "cryptix_fri_rodata", offset := 0, size := rodata.size }] }

def mkFriBridgeProverConfig (katMode : Bool) (katSeed? : Option ByteArray) : ProverShellConfig :=
  { IxCC.X86.Exe.Thread.FriProverElf.friProverConfig katMode with
    deterministicSeed? := if katMode then katSeed? else none }

def mkFriBridgeProverInput (proverConfig : ProverShellConfig) (objBytes : ByteArray) : ProverInput :=
  { object := objBytes
    root := "cx_worker"
    arity := 3
    reduce := .sum
    config := proverConfig
    sharedInput := none }

/-- Proof-carrying emitted zero-Rust circuit-bound `cryptix-fri-prover` `ELF64 || 0xCC || E9 09`! -/
structure EmittedAiurFriElf where
  katMode : Bool
  rodata : ByteArray
  hRodataSize : rodata.size = IxCC.X86.Exe.Thread.FriProverElf.roTotalBytes
  objInput : ELF.Input
  hObjDef : objInput = mkFriBridgeObjInput rodata
  workerCert : ELF.Certified objInput
  proverConfig : ProverShellConfig
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (mkFriBridgeProverInput proverConfig workerCert.bytes)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes
  z0 : IxMP.Field.Fp5
  z1 : IxMP.Field.Fp5

/-- Emit a certified standalone zero-Rust `cryptix-fri-prover` `ELF64 || 0xCC || E9 09`
bound directly to a 4-column × 16-coefficient Goldilocks Aiur trace polynomial quad! -/
def emitAiurFriProverElf (cols4 : Array (Array UInt64)) (katMode : Bool)
    (katSeed? : Option ByteArray := some IxCC.X86.Exe.Thread.FriProverElf.friKatSeed)
    (z0 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ0)
    (z1 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ1) :
    Except String EmittedAiurFriElf := do
  let validSeed? ←
    if katMode then
      match katSeed? with
      | none => .error "emitAiurFriProverElf: katMode = true requires explicit seed (>= 32 B)"
      | some sd =>
          let okSd ← validateBridgeZkSeed sd
          .ok (some okSd)
    else
      .ok none
  let rodata := buildFriRodataForTrace cols4 z0 z1
  let objInput := mkFriBridgeObjInput rodata
  let workerCert ← (ELF.writeChecked objInput).mapError fun e =>
    s!"emitAiurFriProverElf: ELF.writeChecked failed: {reprStr e}"
  let proverConfig := mkFriBridgeProverConfig katMode validSeed?
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked
      (mkFriBridgeProverInput proverConfig workerCert.bytes)).mapError Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"emitAiurFriProverElf: attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        katMode, rodata,
        hRodataSize := (buildFriRodataForTrace_size cols4 z0 z1).1,
        objInput, hObjDef := rfl, workerCert, proverConfig, proverCert,
        coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl,
        fullElfBytes, hTrailer := hTr, z0, z1
      }

/-- Locked `Cryptix.CertiFRI.FriParams` matching `cryptix-fri-prover`. -/
def bridgeFriParams : Cryptix.CertiFRI.FriParams :=
  { logBlowup := IxCC.X86.Exe.Thread.FriProverElf.friLogBlowup
    logFinalPolyLen := IxCC.X86.Exe.Thread.FriProverElf.friLogFinalPolyLen
    maxLogArity := IxCC.X86.Exe.Thread.FriProverElf.friMaxLogArity
    numQueries := IxCC.X86.Exe.Thread.FriProverElf.friNumQueries
    commitPowBits := IxCC.X86.Exe.Thread.FriProverElf.friCommitPowBits
    queryPowBits := IxCC.X86.Exe.Thread.FriProverElf.friQueryPowBits }

private def decodeCanonicalGlAt (bs : ByteArray) (off : Nat) : Option Cryptix.CertiFRI.P3.Goldilocks :=
  if off + 8 ≤ bs.size then
    Cryptix.CertiFRI.P3.Goldilocks.ofCanonical? (word64 bs off)
  else none

private def decodeCanonicalFp5At (bs : ByteArray) (off : Nat) : Option Cryptix.CertiFRI.P3.GoldilocksExt5 := do
  let c0 ← decodeCanonicalGlAt bs off
  let c1 ← decodeCanonicalGlAt bs (off + 8)
  let c2 ← decodeCanonicalGlAt bs (off + 16)
  let c3 ← decodeCanonicalGlAt bs (off + 24)
  let c4 ← decodeCanonicalGlAt bs (off + 32)
  some ⟨c0, c1, c2, c3, c4⟩

/-- Verify the raw `384 B claims header || WireV7 proof` emitted LIVE by `cryptix-fri-prover`
directly using the pure-Lean **`Cryptix.CertiFRI`** verifier
(`Cryptix.CertiFRI.Prover.WireV7.verifyFriProofBytesV7{,Zk}` →
`Cryptix.CertiFRI.Fri.verifyClaimsTensorMultiArity`)! -/
def verifyFriOutputWithCryptix (zk : Bool) (raw : ByteArray)
    (z0 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ0)
    (z1 : IxMP.Field.Fp5 := IxCC.X86.Exe.Thread.FriProverElf.friOpenZ1) : Bool :=
  (do
    if raw.size < IxCC.X86.Exe.Thread.FriProverElf.friClaimsHeaderBytes + 4 then
      none
    let rootIxcc ← IxCC.Crypto.B2M16.Digest64.ofBytesAt? raw 0
    let root := toCryptixDigest64 rootIxcc
    let mut vals0 : Array Cryptix.CertiFRI.P3.GoldilocksExt5 := Array.mkEmpty 4
    let mut vals1 : Array Cryptix.CertiFRI.P3.GoldilocksExt5 := Array.mkEmpty 4
    for c in [0:4] do
      let v0 ← decodeCanonicalFp5At raw (64 + c * 40)
      let v1 ← decodeCanonicalFp5At raw (224 + c * 40)
      vals0 := vals0.push v0
      vals1 := vals1.push v1
    let logDeg := if zk then 5 else 4
    let claims : Array (Cryptix.CertiFRI.CommitmentOpening Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64) :=
      #[{ commitment := root
          matrices := #[{
            logDegree := logDeg
            points := #[
              { point := toCryptixFp5 z0, values := vals0 },
              { point := toCryptixFp5 z1, values := vals1 }
            ]
          }] }]
    let wireBytes := raw.extract IxCC.X86.Exe.Thread.FriProverElf.friClaimsHeaderBytes raw.size
    let ok :=
      if zk then
        let init := Cryptix.CertiFRI.Prover.V7ProverTranscript.initV7ZkSingle
          (Cryptix.CertiFRI.Prover.v7ZkChallengerSeed bridgeFriParams 4 4)
        Cryptix.CertiFRI.Prover.WireV7.verifyFriProofBytesV7Zk init bridgeFriParams claims wireBytes
      else
        let init := Cryptix.CertiFRI.Prover.V7ProverTranscript.initV7Single
          (Cryptix.CertiFRI.Prover.v7ChallengerSeed bridgeFriParams)
        Cryptix.CertiFRI.Prover.WireV7.verifyFriProofBytesV7 init bridgeFriParams claims wireBytes
    if ok then some () else none).isSome

/-! ## Section 5: Machine-Checked Bridge Invariant & End-to-End Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **Theorem 1 (`bridgeGl_canonical_eq`):**
`toCryptixGl` agrees bit-for-bit with `IxMP.Field.Goldilocks.canonicalize`,
`WhirProverElf.glCanon`, and `FriProverElf.glCanon`, and ALWAYS produces a strictly
canonical Goldilocks element `< 2^64 - 2^32 + 1`. -/
theorem bridgeGl_canonical_eq (w : UInt64) :
    (toCryptixGl w).val.toNat < glModulusNat ∧
    (toCryptixGl w).val = (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val ∧
    (toCryptixGl w).val = IxCC.X86.Exe.Thread.WhirProverElf.glCanon w ∧
    (toCryptixGl w).val = IxCC.X86.Exe.Thread.FriProverElf.glCanon w := by
  have hMod : (0xFFFFFFFF00000001 : UInt64) = IxMP.Field.Goldilocks.MOD_U64 := rfl
  have hWhirP : IxCC.X86.Exe.Thread.WhirProverElf.whirP64 = (0xFFFFFFFF00000001 : UInt64) := rfl
  have hFriP : IxCC.X86.Exe.Thread.FriProverElf.friP64 = (0xFFFFFFFF00000001 : UInt64) := rfl
  have hCan : (toCryptixGl w).val.toNat < glModulusNat := by
    have hlt := (toCryptixGl w).canonical
    exact UInt64.lt_iff_toNat_lt.mp hlt
  refine ⟨hCan, ?_, ?_, ?_⟩
  · unfold toCryptixGl Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      IxMP.Field.Goldilocks.canonicalize IxMP.Field.Goldilocks.canonicalizeU64
    rw [← hMod]
    by_cases h : w < (0xFFFFFFFF00000001 : UInt64)
    · have hnotle : ¬ ((0xFFFFFFFF00000001 : UInt64) ≤ w) := UInt64.not_le.mpr h
      simp [h, hnotle]
    · have hle : (0xFFFFFFFF00000001 : UInt64) ≤ w := UInt64.not_lt.mp h
      simp [h, hle]
  · unfold toCryptixGl Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      IxCC.X86.Exe.Thread.WhirProverElf.glCanon
    rw [hWhirP]
    by_cases h : w < (0xFFFFFFFF00000001 : UInt64) <;> simp [h]
  · unfold toCryptixGl Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      IxCC.X86.Exe.Thread.FriProverElf.glCanon
    rw [hFriP]
    by_cases h : w < (0xFFFFFFFF00000001 : UInt64) <;> simp [h]

/-- **Theorem 2 (`padOrSliceCol_spec`):**
`padOrSliceCol col n` has exact length `n` and every element is strictly canonical `< p`. -/
theorem padOrSliceCol_spec (col : Array UInt64) (n : Nat) :
    (padOrSliceCol col n).size = n ∧
    ∀ (i : Nat) (hi : i < (padOrSliceCol col n).size),
      (padOrSliceCol col n)[i].toNat < glModulusNat := by
  refine ⟨by simp [padOrSliceCol], ?_⟩
  intro i hi
  simp only [padOrSliceCol, Array.getElem_ofFn]
  exact (bridgeGl_canonical_eq _).1

/-- **Theorem 3 (`bridgeFp5_roundtrip` & `bridgeDigest64_roundtrip`):**
Lossless round-trip bijection between canonical `IxMP.Field.Fp5` and
`Cryptix.CertiFRI.P3.GoldilocksExt5`, and between `IxCC.Crypto.B2M16.Digest64` and
`Cryptix.CertiFRI.P3.Digest64`. -/
theorem bridgeFp5_roundtrip :
    (∀ e : Cryptix.CertiFRI.P3.GoldilocksExt5, toCryptixFp5 (toIxmpFp5 e) = e) ∧
    (∀ e : IxMP.Field.Fp5, Fp5Canonical e → toIxmpFp5 (toCryptixFp5 e) = e) ∧
    (∀ d : Cryptix.CertiFRI.P3.Digest64, toCryptixDigest64 (toIxccDigest64 d) = d) ∧
    (∀ d : IxCC.Crypto.B2M16.Digest64, toIxccDigest64 (toCryptixDigest64 d) = d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨c0, c1, c2, c3, c4⟩
    have hEq : ∀ g : Cryptix.CertiFRI.P3.Goldilocks, toCryptixGl g.val = g := by
      intro ⟨v, hv⟩
      unfold toCryptixGl Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      simp [hv]
    simp [toCryptixFp5, toIxmpFp5, hEq]
  · intro ⟨⟨v0⟩, ⟨v1⟩, ⟨v2⟩, ⟨v3⟩, ⟨v4⟩⟩ ⟨h0, h1, h2, h3, h4⟩
    have hVal : ∀ v : UInt64, v < (0xFFFFFFFF00000001 : UInt64) → (toCryptixGl v).val = v := by
      intro v hv
      unfold toCryptixGl Cryptix.CertiFRI.P3.Goldilocks.ofUInt64
      simp [hv]
    simp [toIxmpFp5, toCryptixFp5, hVal v0 h0, hVal v1 h1, hVal v2 h2, hVal v3 h3, hVal v4 h4]
  · intro ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩; rfl
  · intro ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩; rfl

/-- **Theorem 4 (`bridgeWhirParams_spec`):**
Both transparent and hiding `v7-zk` `bridgeWhirParams` pass `Cryptix.CertiWHIR.WhirParams.shapeValid`
AND produce the EXACT SAME serialized seed header bytes as `WhirProverElf.whirEncodeSeedHeader`! -/
theorem bridgeWhirParams_spec (mode : Cryptix.CertiWHIR.WhirMode) :
    (bridgeWhirParams mode).shapeValid = true ∧
    (bridgeWhirParams mode).encodeSeedHeader =
      IxCC.X86.Exe.Thread.WhirProverElf.whirEncodeSeedHeader (mode == .zk) := by
  cases mode <;> decide

/-- **Theorem 5 (`aiurBridge_zkSeed_fail_closed`):**
Both `emitAiurWhirProverElf` and `emitAiurFriProverElf` enforce fail-closed `≥ 32 B`
non-zero ZK seed validation in KAT mode: missing, `< 32 B`, or all-zero-32B-prefix seeds
ALWAYS return `.error`. -/
theorem aiurBridge_zkSeed_fail_closed
    (col0 col1 : Array UInt64) (evalPoint : Array IxMP.Field.Fp5) (cols4 : Array (Array UInt64)) :
    (emitAiurWhirProverElf col0 col1 evalPoint true none).isOk = false ∧
    (emitAiurFriProverElf cols4 true none).isOk = false ∧
    (∀ s : ByteArray,
      (s.size < IxCC.X86.Exe.Thread.WhirProverElf.minWhirZkSeedBytes ∨
       IxCC.X86.Exe.Thread.FriProverElf.friZkSeedPrefixNonZero s = false) →
      (validateBridgeZkSeed s).isOk = false ∧
      (emitAiurWhirProverElf col0 col1 evalPoint true (some s)).isOk = false ∧
      (emitAiurFriProverElf cols4 true (some s)).isOk = false) := by
  refine ⟨rfl, rfl, fun s hBad => ?_⟩
  have hVal : (validateBridgeZkSeed s).isOk = false := by
    unfold validateBridgeZkSeed
    rcases hBad with hlt | hz
    · simp [hlt, Except.isOk, Except.toBool]
    · by_cases hlt : s.size < IxCC.X86.Exe.Thread.WhirProverElf.minWhirZkSeedBytes
      · simp [hlt, Except.isOk, Except.toBool]
      · simp [hlt, hz, Except.isOk, Except.toBool]
  have hErr : ∃ msg, validateBridgeZkSeed s = .error msg := by
    cases h : validateBridgeZkSeed s with
    | error msg => exact ⟨msg, rfl⟩
    | ok _ => rw [h] at hVal; cases hVal
  obtain ⟨msg, hMsg⟩ := hErr
  refine ⟨hVal, ?_, ?_⟩
  · unfold emitAiurWhirProverElf
    simp [hMsg, Bind.bind, Except.bind, Except.isOk, Except.toBool]
  · unfold emitAiurFriProverElf
    simp [hMsg, Bind.bind, Except.bind, Except.isOk, Except.toBool]

private theorem encodeUnifiedBodyV1_size_lt_bridge
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Theorem 6 (`aiurWhirBridge_elf_certified`):**
For ANY circuit-bound zero-Rust `cryptix-whir-prover` executable `e : EmittedAiurWhirElf`:
1. `ELF.Valid e.objInput e.workerCert.bytes`, with `ELFRead.parse` recovering the exact 64 B
   `B2M16` `Provenance.ixir2` (`WhirProverElf.whirClaimRoot`) and strictly read-only `.rodata`
   of exact size `42,496 B`;
2. `e.proverConfig.check = true` and `Exe.Shell.Valid ...` (`e.proverCert.shell`);
3. Complete `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` trailer integrity:
   exact `zeroShdr` core recovery, strict `0xCC` RX page-tail sled, exact `.ix.cert` payload,
   lossless `decodeUnifiedV1`, 64 B `B2M16` core commitment, `fpContract = .noHwFp` (`0x00`),
   and `seccompEnabled = true`;
4. Verbatim certified AVX-512 `LeafKernel` embedding (`blake2b512_compress_8way_zmm` @ offset 3,
   `goldilocks_butterfly_8way_zmm` @ offset 8883, zero HW FP, `blake2bG8Way_sound`,
   `goldilocks_butterfly_8way_sound`)! -/
theorem aiurWhirBridge_elf_certified (e : EmittedAiurWhirElf) :
    ELF.Valid e.objInput e.workerCert.bytes ∧
    (∃ view, ELFRead.parse e.workerCert.bytes = some view ∧
      view.provenance = .ixir2 IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot.hash ∧
      IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot.hash.size = 64 ∧
      view.rodata = some e.rodata ∧
      e.rodata.size = 42496) ∧
    e.proverConfig.check = true ∧
    Exe.Shell.Valid
      ((mkWhirBridgeProverInput e.proverConfig e.workerCert.bytes).frame.code
        (fileBase + e.proverCert.checked.plan.placement.dataOffset))
      e.coreBytes e.proverCert.checked.plan.placement.shellOffset
      (threadExportAt e.workerCert.bytes e.proverCert.checked.plan.placement) ∧
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true ∧
    e.objInput.encoded.text = IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerText ∧
    ((IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerTextList.drop
        IxCC.X86.Exe.Thread.WhirProverElf.whirBlake2bLeafOff).take
        blake2b512_compress_8way_zmm.emitList.length = blake2b512_compress_8way_zmm.emitList ∧
      (IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerTextList.drop
        IxCC.X86.Exe.Thread.WhirProverElf.whirGoldilocksLeafOff).take
        goldilocks_butterfly_8way_zmm.emitList.length = goldilocks_butterfly_8way_zmm.emitList ∧
      blake2b512_compress_8way_zmm.fpSeq = [] ∧
      goldilocks_butterfly_8way_zmm.fpSeq = []) := by
  have hValid := e.workerCert.valid
  obtain ⟨view, hParse, hFields⟩ := hValid
  have hProv : view.provenance = .ixir2 IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot.hash := by
    rw [hFields.provenance, e.hObjDef]; rfl
  have hRo : view.rodata = some e.rodata := by
    rw [hFields.rodata, e.hObjDef]; rfl
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt :
      (encodeUnifiedBodyV1 (IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_bridge
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot_size
      IxCC.X86.Exe.Thread.WhirProverElf.whirIsaFeatureMask
      (UInt64.ofNat (IxCC.X86.Exe.Thread.WhirProverElf.whirProverConfig true).layout.stack)
      IxCC.X86.Exe.Thread.WhirProverElf.whirAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1
    (IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert e.coreBytes)
    (IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert_wf e.coreBytes) hBodyLt
  have hAvx := IxCC.X86.Exe.Thread.WhirProverElf.whirProverElf_avx512_certified
  refine ⟨⟨view, hParse, hFields⟩,
    ⟨view, hParse, hProv, IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot_size, hRo, e.hRodataSize⟩,
    e.proverCert.configOk, ?_,
    Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_,
    ⟨hAvx.1, hAvx.2.1, hAvx.2.2.1.1, hAvx.2.2.1.2⟩⟩
  · rw [e.hCoreDef]; exact e.proverCert.shell
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hObjDef]; rfl

/-- **Theorem 7 (`aiurFriBridge_elf_certified`):**
For ANY circuit-bound zero-Rust `cryptix-fri-prover` executable `e : EmittedAiurFriElf`:
complete `ELF.Valid`, `ProverShell` `Shell.Valid`, `E9 09 [0x00, 0x06]` trailer integrity,
and verbatim certified AVX-512 `LeafKernel` embedding! -/
theorem aiurFriBridge_elf_certified (e : EmittedAiurFriElf) :
    ELF.Valid e.objInput e.workerCert.bytes ∧
    (∃ view, ELFRead.parse e.workerCert.bytes = some view ∧
      view.provenance = .ixir2 IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot.hash ∧
      IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot.hash.size = 64 ∧
      view.rodata = some e.rodata ∧
      e.rodata.size = 8128) ∧
    e.proverConfig.check = true ∧
    Exe.Shell.Valid
      ((mkFriBridgeProverInput e.proverConfig e.workerCert.bytes).frame.code
        (fileBase + e.proverCert.checked.plan.placement.dataOffset))
      e.coreBytes e.proverCert.checked.plan.placement.shellOffset
      (threadExportAt e.workerCert.bytes e.proverCert.checked.plan.placement) ∧
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true ∧
    e.objInput.encoded.text = IxCC.X86.Exe.Thread.FriProverElf.friWorkerText ∧
    ((IxCC.X86.Exe.Thread.FriProverElf.friWorkerTextList.drop
        IxCC.X86.Exe.Thread.FriProverElf.friBlake2bLeafOff).take
        blake2b512_compress_8way_zmm.emitList.length = blake2b512_compress_8way_zmm.emitList ∧
      (IxCC.X86.Exe.Thread.FriProverElf.friWorkerTextList.drop
        IxCC.X86.Exe.Thread.FriProverElf.friGoldilocksLeafOff).take
        goldilocks_butterfly_8way_zmm.emitList.length = goldilocks_butterfly_8way_zmm.emitList ∧
      blake2b512_compress_8way_zmm.fpSeq = [] ∧
      goldilocks_butterfly_8way_zmm.fpSeq = []) := by
  have hValid := e.workerCert.valid
  obtain ⟨view, hParse, hFields⟩ := hValid
  have hProv : view.provenance = .ixir2 IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot.hash := by
    rw [hFields.provenance, e.hObjDef]; rfl
  have hRo : view.rodata = some e.rodata := by
    rw [hFields.rodata, e.hObjDef]; rfl
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt :
      (encodeUnifiedBodyV1 (IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_bridge
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot_size
      IxCC.X86.Exe.Thread.FriProverElf.friIsaFeatureMask
      (UInt64.ofNat (IxCC.X86.Exe.Thread.FriProverElf.friProverConfig true).layout.stack)
      IxCC.X86.Exe.Thread.FriProverElf.friAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1
    (IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert e.coreBytes)
    (IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert_wf e.coreBytes) hBodyLt
  have hAvx := IxCC.X86.Exe.Thread.FriProverElf.friProverElf_leafKernels_certified
  refine ⟨⟨view, hParse, hFields⟩,
    ⟨view, hParse, hProv, IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot_size, hRo, e.hRodataSize⟩,
    e.proverCert.configOk, ?_,
    Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_,
    ⟨hAvx.1, hAvx.2.1, hAvx.2.2.1.1, hAvx.2.2.1.2⟩⟩
  · rw [e.hCoreDef]; exact e.proverCert.shell
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hObjDef]; rfl

/-- **Theorem 8 (`endToEndZeroRust_seccomp_confined`):**
Composes machine-checked `ProverShell` seccomp confinement, pre-seccomp OS-entropy hygiene,
64 B seed zeroization on exit (`ByteEval.run` 11 steps), and shared-arena disjointness across
ALL FOUR zero-Rust pipeline stages:
1. Stage-0 `IxCCAiurNative` `Exec` (`defaultProverShellConfig`);
2. Stage-1 `IxCCAiurNative` SoA `Populate` (`defaultPopulateProverConfig`);
3. Stage-2a `cryptix-whir-prover` (`whirProverConfig`);
4. Stage-2b `cryptix-fri-prover` (`friProverConfig`)! -/
theorem endToEndZeroRust_seccomp_confined (katMode : Bool) :
    (defaultProverShellConfig katMode).check = true ∧
    (defaultPopulateProverConfig katMode).check = true ∧
    (IxCC.X86.Exe.Thread.WhirProverElf.whirProverConfig katMode).check = true ∧
    (IxCC.X86.Exe.Thread.FriProverElf.friProverConfig katMode).check = true ∧
    (Exe.CallSpec.BpfProgram.decode proverSeccompFilter = some proverSeccompBpf ∧
      ∀ inp, evalSeccomp proverSeccompBpf inp =
        if ProverSeccompAllowed inp then some Exe.CallSpec.seccompRetAllow
        else some Exe.CallSpec.seccompRetKillProcess) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrGetrandom,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess ∧
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess) :=
  ⟨defaultProverShellConfig_check katMode,
   defaultPopulateProverConfig_check katMode,
   IxCC.X86.Exe.Thread.WhirProverElf.whirProverConfig_check katMode,
   IxCC.X86.Exe.Thread.FriProverElf.friProverConfig_check katMode,
   ⟨proverSeccompFilter_decode, proverSeccompBpf_sound⟩,
   fun a0l a0h a1l a1h a2l a2h =>
     ⟨proverSeccompBpf_kills_getrandom a0l a0h a1l a1h a2l a2h,
      proverSeccompBpf_kills_openat a0l a0h a1l a1h a2l a2h⟩⟩

end IxCCAiurNative
