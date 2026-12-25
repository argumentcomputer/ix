import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Blake3KeyedSpec
import IxCCAiur.CompressionIntrinsicsProof

/-! # Pure-Lean Functional Correctness of `StarkWire` & `CompressWrapPure` (`CompressWrapSpec`)

Imports all pure compiler-free core definitions and theorems from
`IxCCAiur.Compression.CompressWrapCoreSpec` and adds:
1. `WitnessIO` / `CompressionIntrinsicsProof.glModulus` compatibility bridges,
2. Exact `Blake3KeyedSpec` bridges (`blake3HashBytesWithCv_eq_digestCVWith`,
   `v6TranscriptBatchHash_eq_pure`, `v6MerkleLeafHashChecked_eq_pure`,
   `v6MerkleCompress_eq_pure`),
3. `CompressionIntrinsicsProof.ExtGL` ring-homomorphism, FRI/DEEP/OOD/LogUp soundness
   (`extGlToExtGL`, `polyEvalExtGL`, `FinalizeBucketsValid`, `OodLoopValid`,
   `ShardAccepted`, `BatchAccepted`, `CompressWrapAccepted`),
4. End-to-End Composition with `CompressionIntrinsicsProof.CompressionCert` (Section 5), and
5. Kernel-Checked Axiom Fences (Section 6).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`/`unsafe`; strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace CompressWrapSpec

open StarkWire CompressWrapPure

/-! ## Bridges to `WitnessIO`, `CompressionIntrinsicsProof.glModulus`, and `Blake3KeyedSpec` -/

theorem validBytes_iff_isValidByteList (xs : ByteList) :
    ValidBytes xs ↔ IxCC.AiurBackend.WitnessIO.isValidByteList (byteListToList xs) := by
  induction xs with
  | nil =>
    simp [ValidBytes, byteListToList, IxCC.AiurBackend.WitnessIO.isValidByteList]
  | cons b rest ih =>
    simp [ValidBytes, byteListToList, IxCC.AiurBackend.WitnessIO.isValidByteList, ih]


theorem glPrime_eq_glModulus : glPrime = IxCC.AiurBackend.CompressionIntrinsicsProof.glModulus := rfl

theorem uint32_add_eq_or_of_validDomainFlags {baseFlag bFlags : UInt32}
    (hd : IxCC.AiurBackend.Blake3KeyedSpec.ValidDomainFlags baseFlag) (hb : bFlags.toNat < 16) :
    UInt32.add baseFlag bFlags = baseFlag ||| bFlags := by
  apply UInt32.toNat_inj.mp
  rw [IxCC.AiurBackend.Blake3KeyedSpec.or_toNat_eq_add_of_validDomainFlags hd hb]
  change (baseFlag + bFlags).toNat = baseFlag.toNat + bFlags.toNat
  rw [UInt32.toNat_add]
  have hlt : baseFlag.toNat + bFlags.toNat < 2 ^ 32 := by have := hd.1; omega
  exact Nat.mod_eq_of_lt hlt


/-! ### Exact Bridge Between `Blake3KeyedSpec` and `Ix.Cert.MultiStark` Parameterized BLAKE3 -/

private theorem chunkLoopWith_bridge (flags : UInt32) (counter : UInt64) (cv : Blake3.Pure.CV)
    (start : Bool) (input : List UInt8) :
    IxCC.AiurBackend.Blake3KeyedSpec.chunkLoopWith flags counter cv start input =
      Ix.Cert.MultiStark.chunkLoopWith flags counter cv start input := by
  by_cases small : input.length ≤ 64
  · rw [IxCC.AiurBackend.Blake3KeyedSpec.chunkLoopWith_of_le flags counter cv start input small,
        Ix.Cert.MultiStark.chunkLoopWith_of_le flags counter cv start input small]
  · have large : 64 < input.length := by omega
    rw [IxCC.AiurBackend.Blake3KeyedSpec.chunkLoopWith_of_gt flags counter cv start input large,
        Ix.Cert.MultiStark.chunkLoopWith_of_gt flags counter cv start input large]
    exact chunkLoopWith_bridge flags counter _ false (input.drop 64)
termination_by input.length
decreasing_by simp only [List.length_drop]; omega

private theorem subtreeWith_bridge (key : Blake3.Pure.CV) (flags : UInt32) (counter : Nat)
    (input : List UInt8) :
    IxCC.AiurBackend.Blake3KeyedSpec.subtreeWith key flags counter input =
      Ix.Cert.MultiStark.subtreeWith key flags counter input := by
  by_cases small : input.length ≤ 1024
  · rw [IxCC.AiurBackend.Blake3KeyedSpec.subtreeWith_of_le key flags counter input small,
        Ix.Cert.MultiStark.subtreeWith_of_le key flags counter input small]
    exact chunkLoopWith_bridge flags counter.toUInt64 key true input
  · have large : 1024 < input.length := by omega
    rw [IxCC.AiurBackend.Blake3KeyedSpec.subtreeWith_of_gt key flags counter input large,
        Ix.Cert.MultiStark.subtreeWith_of_gt key flags counter input large,
        subtreeWith_bridge key flags counter (input.take (Blake3.Pure.leftLen input.length)),
        subtreeWith_bridge key flags (counter + Blake3.Pure.leftLen input.length / 1024)
          (input.drop (Blake3.Pure.leftLen input.length))]
    rfl
termination_by input.length
decreasing_by
  · have := Blake3.Pure.leftLen_lt (size := input.length) (by omega)
    simp only [List.length_take]; omega
  · have := Blake3.Pure.leftLen_positive input.length
    simp only [List.length_drop]; omega

theorem digestCVWith_bridge (key : Blake3.Pure.CV) (flags : UInt32) (input : List UInt8) :
    IxCC.AiurBackend.Blake3KeyedSpec.digestCVWith key flags input =
      Ix.Cert.MultiStark.digestCVWith key flags input := by
  unfold IxCC.AiurBackend.Blake3KeyedSpec.digestCVWith Ix.Cert.MultiStark.digestCVWith
  rw [subtreeWith_bridge]

theorem digestDeriveKey_bridge (ctx : String) (input : List UInt8) :
    IxCC.AiurBackend.Blake3KeyedSpec.digestDeriveKey ctx input =
      Ix.Cert.MultiStark.digestDeriveKey ctx input := by
  unfold IxCC.AiurBackend.Blake3KeyedSpec.digestDeriveKey Ix.Cert.MultiStark.digestDeriveKey
  rw [IxCC.AiurBackend.Blake3KeyedSpec.digestWith_eq_cvBytes_digestCVWith,
      Ix.Cert.MultiStark.digestWith_eq_cvBytes_digestCVWith,
      digestCVWith_bridge]
  unfold IxCC.AiurBackend.Blake3KeyedSpec.deriveKeyContextCV Ix.Cert.MultiStark.deriveKeyContextCV
  rw [digestCVWith_bridge]
  rfl

/-! ### Exact Protocol `v6` Domain-Separated Hasher Equivalences -/

theorem v6MerkleLeafCv_eq_deriveKeyContextCV :
    digest32ToCV v6MerkleLeafCv =
      IxCC.AiurBackend.Blake3KeyedSpec.deriveKeyContextCV
        "multi-stark/v6/merkle/leaf".toUTF8.data.toList :=
  IxCC.AiurBackend.Blake3KeyedSpec.ProtocolDomain.pinnedCV_eq_deriveKeyContextCV
    .v6MerkleLeaf "multi-stark/v6/merkle/leaf" rfl

theorem v6MerkleCompressCv_eq_deriveKeyContextCV :
    digest32ToCV v6MerkleCompressCv =
      IxCC.AiurBackend.Blake3KeyedSpec.deriveKeyContextCV
        "multi-stark/v6/merkle/compress".toUTF8.data.toList :=
  IxCC.AiurBackend.Blake3KeyedSpec.ProtocolDomain.pinnedCV_eq_deriveKeyContextCV
    .v6MerkleCompress "multi-stark/v6/merkle/compress" rfl

theorem v6TranscriptBatchCv_eq_deriveKeyContextCV :
    digest32ToCV v6TranscriptBatchCv =
      IxCC.AiurBackend.Blake3KeyedSpec.deriveKeyContextCV
        "multi-stark/v6/transcript/batch".toUTF8.data.toList :=
  IxCC.AiurBackend.Blake3KeyedSpec.ProtocolDomain.pinnedCV_eq_deriveKeyContextCV
    .v6TranscriptBatch "multi-stark/v6/transcript/batch" rfl


theorem blake3HashBytesWithCv_eq_digestCVWith (keyCv : Digest32) (baseFlag : UInt32)
    (hd : IxCC.AiurBackend.Blake3KeyedSpec.ValidDomainFlags baseFlag)
    {bytes : ByteList} (hv : ValidBytes bytes) (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    digest32ToCV (blake3HashBytesWithCv keyCv baseFlag bytes) =
      IxCC.AiurBackend.Blake3KeyedSpec.digestCVWith (digest32ToCV keyCv) baseFlag
        (byteListToUInt8List bytes) := by
  rw [blake3HashBytesWithCv_eq_multiStarkDigestCVWith keyCv baseFlag hd hv hlen,
      digestCVWith_bridge]



/-- **Protocol `v6` Transcript Hash Equivalence (`StarkWire.v6TranscriptBatchHash`)**:
matches two-pass pure `digestDeriveKey "multi-stark/v6/transcript/batch"` AND
`Cryptix.CertiFRI.P3.blake3Transcript .v6Batch` byte-for-byte. -/
theorem v6TranscriptBatchHash_eq_pure {bytes : ByteList} (hv : ValidBytes bytes)
    (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    digest32ToBytes (v6TranscriptBatchHash bytes) =
      IxCC.AiurBackend.Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/transcript/batch"
        (byteListToUInt8List bytes) ∧
    byteListToByteArray (digest32Onto (v6TranscriptBatchHash bytes) .nil) =
      Cryptix.CertiFRI.P3.blake3Transcript .v6Batch (byteListToByteArray bytes) := by
  obtain ⟨h1, h2⟩ := v6TranscriptBatchHash_eq_p3 hv hlen
  exact ⟨h1.trans (digestDeriveKey_bridge _ _).symm, h2⟩

/-- **Protocol `v6` MMCS Leaf Hash Equivalence (`StarkWire.v6MerkleLeafHashChecked`)**:
returns `ok = 1` iff every opened Goldilocks word in `rows` is canonical `< p_GL`, and its
32-byte digest equals two-pass pure `digestDeriveKey "multi-stark/v6/merkle/leaf"` of the
flattened row bytes. -/
theorem v6MerkleLeafHashChecked_eq_pure {rows : U64ListList}
    (hv : ValidU64ListListBytes rows)
    (hlen : byteListLen (flattenRowsChecked rows).bytes ≤ 1024 * 2 ^ 64) :
    ((v6MerkleLeafHashChecked rows).ok = 1 ↔ ValidCanonicalU64ListList rows) ∧
    ValidDigestBytes (v6MerkleLeafHashChecked rows).digest ∧
    digestBytesToUInt8List (v6MerkleLeafHashChecked rows).digest =
      (IxCC.AiurBackend.Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/leaf"
        (byteListToUInt8List (flattenRowsChecked rows).bytes)).toList := by
  obtain ⟨h1, h2, h3⟩ := v6MerkleLeafHashChecked_eq_multiStark hv hlen
  exact ⟨h1, h2, by rw [h3, digestDeriveKey_bridge]⟩

/-- **Protocol `v6` MMCS 2-to-1 Compression Equivalence (`StarkWire.v6MerkleCompress`)**:
matches BOTH two-pass pure `digestDeriveKey "multi-stark/v6/merkle/compress"` of `a ‖ b` AND
`(Cryptix.CertiFRI.P3.baseHasherSep .v6Batch).compress` byte-for-byte. -/
theorem v6MerkleCompress_eq_pure {a b : DigestBytes}
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b) :
    ValidDigestBytes (v6MerkleCompress a b) ∧
    digestBytesToUInt8List (v6MerkleCompress a b) =
      (IxCC.AiurBackend.Blake3KeyedSpec.digestDeriveKey "multi-stark/v6/merkle/compress"
        (digestBytesToUInt8List a ++ digestBytesToUInt8List b)).toList ∧
    digestBytesToUInt8List (v6MerkleCompress a b) =
      ((Cryptix.CertiFRI.P3.baseHasherSep .v6Batch).compress (digestBytesToP3 a) (digestBytesToP3 b)).toBytes.data.toList := by
  obtain ⟨h1, h2, h3⟩ := v6MerkleCompress_eq_p3 ha hb
  exact ⟨h1, by rw [h2, digestDeriveKey_bridge], h3⟩


/-! ### Section 4D: Goldilocks `ExtGl` Ring Homomorphism, FRI Folding, Horner & PCS Soundness -/

/-- Canonical embedding of `StarkWire.ExtGl` into `CompressionIntrinsicsProof.ExtGL = GLF[X]/(X^3 - X - 1)`. -/
def extGlToExtGL (e : ExtGl) : IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL :=
  ⟨(e.c0 : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF),
   (e.c1 : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF),
   (e.c2 : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF)⟩

private theorem glPrime_eq_mod : glPrime = IxCC.AiurBackend.CompressionIntrinsicsProof.glModulus := rfl

private theorem natCast_glMod (n : Nat) :
    ((n % glPrime : Nat) : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) =
      (n : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) := by
  rw [glPrime_eq_mod, ZMod.natCast_mod]

theorem glAdd_toGLF (a b : Nat) :
    ((glAdd a b : Nat) : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) = (a : _) + (b : _) := by
  unfold glAdd; rw [natCast_glMod, Nat.cast_add]

theorem glSub_toGLF (a b : Nat) :
    ((glSub a b : Nat) : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) = (a : _) - (b : _) := by
  unfold glSub
  rw [natCast_glMod]
  have hlt : b % glPrime < glPrime := Nat.mod_lt b (by decide)
  have hadd : (a + glPrime - b % glPrime) + b % glPrime = a + glPrime := by omega
  have hcast := congrArg (Nat.cast : Nat → IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) hadd
  simp only [Nat.cast_add, glPrime_eq_mod, ZMod.natCast_self, add_zero, ZMod.natCast_mod] at hcast
  exact eq_sub_of_add_eq hcast

theorem glMul_toGLF (a b : Nat) :
    ((glMul a b : Nat) : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) = (a : _) * (b : _) := by
  unfold glMul; rw [natCast_glMod, Nat.cast_mul]

theorem extGlToExtGL_add (a b : ExtGl) :
    extGlToExtGL (extAdd a b) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add (extGlToExtGL a) (extGlToExtGL b) := by
  simp [extGlToExtGL, extAdd, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add, glAdd_toGLF]

theorem extGlToExtGL_sub (a b : ExtGl) :
    extGlToExtGL (extSub a b) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.sub (extGlToExtGL a) (extGlToExtGL b) := by
  simp [extGlToExtGL, extSub, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.sub, glSub_toGLF]

theorem extGlToExtGL_scale (a : ExtGl) (k : Nat) :
    extGlToExtGL (extScale a k) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (extGlToExtGL a) ⟨(k : _), 0, 0⟩ := by
  simp [extGlToExtGL, extScale, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul, glMul_toGLF]

theorem extGlToExtGL_mul (a b : ExtGl) :
    extGlToExtGL (extMul a b) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (extGlToExtGL a) (extGlToExtGL b) := by
  rw [← IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.karatsubaMul_eq_mul]
  simp only [extGlToExtGL, extMul, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.karatsubaMul,
    glAdd_toGLF, glSub_toGLF, glMul_toGLF]

theorem extGlToExtGL_eq_iff (a b : ExtGl) :
    extEq a b = 1 ↔ extGlToExtGL a = extGlToExtGL b := by
  rw [extEq_eq_one_iff]
  simp only [extGlToExtGL, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mk.injEq,
    ZMod.natCast_eq_natCast_iff', glPrime_eq_mod]

theorem extGlToExtGL_isZero_iff (a : ExtGl) :
    extIsZero a = 1 ↔ extGlToExtGL a = IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero := by
  rw [extIsZero_eq_one_iff]
  simp only [extGlToExtGL, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero,
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mk.injEq,
    ← Nat.cast_zero (R := IxCC.AiurBackend.CompressionIntrinsicsProof.GLF),
    ZMod.natCast_eq_natCast_iff', Nat.zero_mod, glPrime_eq_mod]

/-- Direct power-series polynomial evaluation `∑ c_i · x^i` in `ExtGL`. -/
def polyEvalExtGL (coeffs : ExtGlList) (x : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF)
    (pow : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) :
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL :=
  match coeffs with
  | .nil => IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero
  | .cons c rest =>
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add
      (IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (extGlToExtGL c) ⟨pow, 0, 0⟩)
      (polyEvalExtGL rest x (pow * x))

private theorem polyEvalExtGL_scale (coeffs : ExtGlList)
    (x p : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) :
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (polyEvalExtGL coeffs x 1) ⟨p, 0, 0⟩ =
      polyEvalExtGL coeffs x p := by
  have aux : ∀ cs a b,
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (polyEvalExtGL cs x a) ⟨b, 0, 0⟩ =
        polyEvalExtGL cs x (a * b) := by
    intro cs; induction cs with
    | nil =>
      intro a b
      simp [polyEvalExtGL, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero,
        IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul]
    | cons c rest ih =>
      intro a b
      simp only [polyEvalExtGL]
      rw [IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_comm,
          IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_add,
          IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_comm ⟨b, 0, 0⟩,
          IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_comm ⟨b, 0, 0⟩,
          ih (a * x) b, IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_assoc]
      have h1 : IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul ⟨a, 0, 0⟩ ⟨b, 0, 0⟩ = ⟨a * b, 0, 0⟩ := by
        simp [IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul]
      rw [h1, show a * x * b = a * b * x by ring]
  simpa [one_mul] using aux coeffs 1 p

/-- **Horner Final-Polynomial Soundness (`CompressWrapPure.evalFinalPoly`)**:
`evalFinalPoly coeffs x` computes the exact polynomial evaluation `∑_i c_i · x^i` in `ExtGL`. -/
theorem evalFinalPoly_spec (coeffs : ExtGlList) (x : Nat) :
    extGlToExtGL (evalFinalPoly coeffs x) = polyEvalExtGL coeffs (x : _) 1 := by
  induction coeffs with
  | nil => rfl
  | cons c rest ih =>
    unfold evalFinalPoly polyEvalExtGL
    rw [extGlToExtGL_add, extGlToExtGL_scale, ih, polyEvalExtGL_scale, one_mul,
        show (⟨(1 : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF), 0, 0⟩ :
            IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL) =
          IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.one from rfl,
        IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul_one]

/-- **Degree-2 FRI Butterfly Exactness (`CompressWrapPure.friFold2Step`)**:
if `e0 = p(x) = a + b · x` and `e1 = p(-x) = a - b · x` in `ExtGL` and `inv2x = (2x)⁻¹` in `GLF`,
then `friFold2Step inv2x β e0 e1 = a + β · b` identically in `ExtGL`. -/
theorem friFold2Step_linear_poly_sound
    (a b : IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL)
    {x inv2x : Nat} {β e0 e1 : ExtGl}
    (hinv : (inv2x : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) * (2 * (x : _)) = 1)
    (he0 : extGlToExtGL e0 = IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add a
      (IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul b ⟨(x : _), 0, 0⟩))
    (he1 : extGlToExtGL e1 = IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.sub a
      (IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul b ⟨(x : _), 0, 0⟩)) :
    extGlToExtGL (friFold2Step inv2x β e0 e1) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add a
        (IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (extGlToExtGL β) b) := by
  have h2inv : ((glInv2 : Nat) : IxCC.AiurBackend.CompressionIntrinsicsProof.GLF) * 2 = 1 := by
    have hval : glInv2 = 9223372034707292161 := rfl
    rw [hval]; decide
  unfold friFold2Step
  rw [extGlToExtGL_add, extGlToExtGL_scale, extGlToExtGL_add, extGlToExtGL_mul,
      extGlToExtGL_scale, extGlToExtGL_sub, he0, he1]
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  rcases extGlToExtGL β with ⟨β0, β1, β2⟩
  simp only [IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.add,
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.sub,
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul,
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a0 * h2inv + (β0 * b0 + β1 * b2 + β2 * b1) * hinv
  · linear_combination a1 * h2inv + (β0 * b1 + β1 * b0 + β1 * b2 + β2 * b1 + β2 * b2) * hinv
  · linear_combination a2 * h2inv + (β0 * b2 + β2 * b0 + β1 * b1 + β2 * b2) * hinv


/-- Per-bucket DEEP denominator non-zero (including `z₀ - x` under stage-1 pinning) & bottom-height
vanishing postcondition. -/
def FinalizeBucketsValid (logBlowup : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl) :
    BucketList → HeightInfoList → BitList → Nat → RollBucketList → Prop
  | .nil, .nil, _, _, .nil => True
  | .cons b br, .cons info ir, curBits, prevH, .cons rb rbr =>
    let bitsH := bitListDrop (prevH - b.height) curBits
    let x := glMul glCosetShift (glExpByBits info.genH (bitListRevOnto bitsH .nil))
    extGlToExtGL (extSub zeta (extOfBase x)) ≠ IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero ∧
    extGlToExtGL (extSub info.zetaNext (extOfBase x)) ≠ IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero ∧
    (pinning = 1 →
      extGlToExtGL (extSub z0 (extOfBase x)) ≠ IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero) ∧
    rb.height = b.height ∧
    (b.height = logBlowup → extGlToExtGL rb.ro = IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero) ∧
    FinalizeBucketsValid logBlowup zeta pinning z0 br ir bitsH b.height rbr
  | _, _, _, _, _ => False

theorem finalizeBuckets_sound :
    ∀ (buckets : BucketList) (infos : HeightInfoList) (curBits : BitList)
      (prevH logBlowup : Nat) (zeta : ExtGl) (pinning : Nat) (z0 : ExtGl),
      (finalizeBuckets buckets infos curBits prevH logBlowup zeta pinning z0).ok = 1 →
      FinalizeBucketsValid logBlowup zeta pinning z0 buckets infos curBits prevH
        (finalizeBuckets buckets infos curBits prevH logBlowup zeta pinning z0).rollBuckets
  | .nil, .nil, _, _, _, _, _, _, _ => trivial
  | .nil, .cons _ _, _, _, _, _, _, _, hok => by simp [finalizeBuckets] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, hok => by simp [finalizeBuckets] at hok
  | .cons b br, .cons info ir, curBits, prevH, logBlowup, zeta, pinning, z0, hok => by
    unfold finalizeBuckets at hok ⊢
    dsimp only at hok ⊢
    set bitsH := bitListDrop (prevH - b.height) curBits
    set x := glMul glCosetShift (glExpByBits info.genH (bitListRevOnto bitsH .nil))
    by_cases hz : (extIsZero (extSub zeta (extOfBase x)) == 1 ||
        extIsZero (extSub info.zetaNext (extOfBase x)) == 1 ||
        (pinning == 1 && extIsZero (extSub z0 (extOfBase x)) == 1)) = true
    · simp [hz] at hok
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hnz : (extIsZero (extSub zeta (extOfBase x)) ≠ 1 ∧
          extIsZero (extSub info.zetaNext (extOfBase x)) ≠ 1) ∧
          (pinning = 1 → extIsZero (extSub z0 (extOfBase x)) ≠ 1) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hz; exact hz
      set ro := if pinning == 1 then
          extAdd (extAdd (extMul (extInvDirect (extSub zeta (extOfBase x))) b.ro0)
            (extMul (extInvDirect (extSub info.zetaNext (extOfBase x))) b.ro1))
            (extMul (extInvDirect (extSub z0 (extOfBase x))) b.ro2)
        else extAdd (extMul (extInvDirect (extSub zeta (extOfBase x))) b.ro0)
          (extMul (extInvDirect (extSub info.zetaNext (extOfBase x))) b.ro1)
      set zeroOk := if b.height == logBlowup then extIsZero ro else 1
      generalize htailEq : finalizeBuckets br ir bitsH b.height logBlowup zeta pinning z0 = tail at hok ⊢
      have hfl : zeroOk = 1 ∧ tail.ok = 1 := by
        by_cases h1 : zeroOk = 1
        · by_cases h2 : tail.ok = 1
          · exact ⟨h1, h2⟩
          · have h2f : (tail.ok == 1) = false := beq_false_of_ne h2; simp [h1, h2f] at hok
        · have h1f : (zeroOk == 1) = false := beq_false_of_ne h1; simp [h1f] at hok
      have ih := finalizeBuckets_sound br ir bitsH b.height logBlowup zeta pinning z0
        (htailEq.symm ▸ hfl.2)
      rw [htailEq] at ih
      refine ⟨mt (extGlToExtGL_isZero_iff _).mpr hnz.1.1,
        mt (extGlToExtGL_isZero_iff _).mpr hnz.1.2,
        fun hp => mt (extGlToExtGL_isZero_iff _).mpr (hnz.2 hp), rfl, ?_, ih⟩
      intro hbh
      have hz1 : extIsZero ro = 1 := by
        have := hfl.1; dsimp only [zeroOk] at this; rw [hbh] at this; simpa using this
      exact (extGlToExtGL_isZero_iff ro).mp hz1

/-- Per-circuit OOD constraint & quotient identity postcondition enforced by `oodLoop`. -/
def OodLoopValid :
    SysCircuitList → OptIdxList → NatList → ExtGlList →
    OpenedRound → OpenedRound → PreprocessedOpt → OpenedRound →
    ExtGl → ExtGl → ExtGl → ExtGl → ExtGl → Prop
  | .nil, .nil, .nil, .nil, .nil, .nil, .noPreprocessed, .nil, _, _, _, _, _ => True
  | .nil, .nil, .nil, .nil, .nil, .nil, .somePreprocessed .nil, .nil, _, _, _, _, _ => True
  | .cons circ rest, .cons pi piRest, .cons ld ldRest, .cons naccp accRest,
    .cons (.cons main (.cons mainNext .nil)) s1Rest,
    .cons (.cons s2row (.cons s2next .nil)) s2Rest,
    prepOpt,
    .cons (.cons qrow .nil) qRest, accp, lch, fch, alpha, zeta =>
    let pr := oodPrepRows prepOpt pi
    let sel := traceSelectors zeta ld
    let height := glPow2 ld
    let inorm := glInv (glMul height sel.gen)
    let ctx : EvalCtx :=
      { main := main, mainNext := mainNext, prep := pr.prep, prepNext := pr.prepNext
        s2 := s2row, s2Next := s2next, publics := buildPublics lch fch accp naccp
        isf := sel.isFirst, isl := sel.isLast, ist := sel.isTrans }
    let comp := oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
      circ.lookupGroupSize ctx lch fch accp naccp alpha inorm
    let qd := quotientDegreeOf circ.maxDegree
    let quot := quotientEval (reconstructExtRowFuel qd qrow) sel.zetaPowN extOne
    ld < 32 ∧
    pr.ok = 1 ∧
    extGlListLen main = circ.mainWidth ∧ extGlListLen mainNext = circ.mainWidth ∧
    extGlListLen s2row = circ.stage2Width ∧ extGlListLen s2next = circ.stage2Width ∧
    extGlListLen pr.prep = circ.prepWidth ∧ extGlListLen pr.prepNext = circ.prepWidth ∧
    extGlToExtGL (extSub sel.zetaPowN extOne) ≠ IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero ∧
    (circ.prepHeight ≠ 0 → height = circ.prepHeight) ∧
    extGlListLen qrow = 3 * qd ∧
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul (extGlToExtGL comp) (extGlToExtGL sel.invVan) =
      extGlToExtGL quot ∧
    OodLoopValid rest piRest ldRest accRest s1Rest s2Rest pr.nextOpt qRest naccp lch fch alpha zeta
  | _, _, _, _, _, _, _, _, _, _, _, _, _ => False

/-- **AIR + LogUp OOD Quotient Soundness (`CompressWrapPure.oodLoop`)**:
acceptance enforces `OodLoopValid` across every active circuit (width match, `ld < 32`,
`prepHeight` match, non-zero vanishing polynomial `ζ^(2^ld) - 1 ≠ 0`, and exact
`comp · invVan = quot` in `ExtGL`). -/
theorem oodLoop_sound :
    ∀ (circuits : SysCircuitList) (prepIndices : OptIdxList) (logDegrees : NatList)
      (accs : ExtGlList) (stage1 stage2 : OpenedRound) (prepOpt : PreprocessedOpt)
      (qOpened : OpenedRound) (accp lch fch alpha zeta : ExtGl),
      oodLoop circuits prepIndices logDegrees accs stage1 stage2 prepOpt qOpened
        accp lch fch alpha zeta = 1 →
      OodLoopValid circuits prepIndices logDegrees accs stage1 stage2 prepOpt qOpened
        accp lch fch alpha zeta
  | .nil, .nil, .nil, .nil, .nil, .nil, .noPreprocessed, .nil, _, _, _, _, _, _ => trivial
  | .nil, .nil, .nil, .nil, .nil, .nil, .somePreprocessed .nil, .nil, _, _, _, _, _, _ => trivial
  | .nil, .nil, .nil, .nil, .nil, .nil, .somePreprocessed (.cons _ _), .nil, _, _, _, _, _, hok => by
    simp [oodLoop] at hok
  | .nil, prepIndices, logDegrees, accs, stage1, stage2, prepOpt, qOpened, _, _, _, _, _, hok => by
    cases prepIndices <;> cases logDegrees <;> cases accs <;> cases stage1 <;>
      cases stage2 <;> cases qOpened <;> cases prepOpt
    all_goals first
      | (simp [oodLoop] at hok; done)
      | trivial
      | (cases ‹OpenedRound› <;> [trivial; simp [oodLoop] at hok])
  | .cons circ rest, prepIndices, logDegrees, accs, stage1, stage2, prepOpt, qOpened,
    accp, lch, fch, alpha, zeta, hok => by
    cases prepIndices with | nil => simp [oodLoop] at hok | cons pi piRest =>
    cases logDegrees with | nil => simp [oodLoop] at hok | cons ld ldRest =>
    cases accs with | nil => simp [oodLoop] at hok | cons naccp accRest =>
    cases stage1 with | nil => simp [oodLoop] at hok | cons m1 s1Rest =>
    cases m1 with | nil => simp [oodLoop] at hok | cons main m1r =>
    cases m1r with | nil => simp [oodLoop] at hok | cons mainNext m1rr =>
    cases m1rr with | cons _ _ => simp [oodLoop] at hok | nil =>
    cases stage2 with | nil => simp [oodLoop] at hok | cons m2 s2Rest =>
    cases m2 with | nil => simp [oodLoop] at hok | cons s2row m2r =>
    cases m2r with | nil => simp [oodLoop] at hok | cons s2next m2rr =>
    cases m2rr with | cons _ _ => simp [oodLoop] at hok | nil =>
    cases qOpened with | nil => simp [oodLoop] at hok | cons mq qRest =>
    cases mq with | nil => simp [oodLoop] at hok | cons qrow mqr =>
    cases mqr with | cons _ _ => simp [oodLoop] at hok | nil =>
    unfold oodLoop at hok
    dsimp only at hok
    by_cases hld : ld ≥ 32
    · rw [ite_eq_left hld] at hok; cases hok
    · rw [ite_eq_right hld] at hok
      by_cases hpr0 : (oodPrepRows prepOpt pi).ok = 0
      · simp [hpr0] at hok
      · have hpr1 : (oodPrepRows prepOpt pi).ok = 1 := by
          have : (oodPrepRows prepOpt pi).ok = 0 ∨ (oodPrepRows prepOpt pi).ok = 1 := by
            unfold oodPrepRows; cases pi with
            | noIdx => exact Or.inr rfl
            | someIdx _ =>
              cases prepOpt with
              | noPreprocessed => exact Or.inl rfl
              | somePreprocessed r =>
                cases r with
                | nil => exact Or.inl rfl
                | cons m _ =>
                  cases m with
                  | nil => exact Or.inl rfl
                  | cons _ mr =>
                    cases mr with
                    | nil => exact Or.inl rfl
                    | cons _ mrr =>
                      cases mrr with
                      | nil => exact Or.inr rfl
                      | cons _ _ => exact Or.inl rfl
          exact this.resolve_left hpr0
        rw [ite_eq_right (by rw [beq_iff_eq]; exact hpr0)] at hok
        by_cases hmw : (extGlListLen main != circ.mainWidth || extGlListLen mainNext != circ.mainWidth) = true
        · simp [hmw] at hok
        · simp only [hmw, Bool.false_eq_true, ↓reduceIte] at hok
          have hmwEq : extGlListLen main = circ.mainWidth ∧ extGlListLen mainNext = circ.mainWidth := by
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hmw; exact hmw
          by_cases hs2w : (extGlListLen s2row != circ.stage2Width || extGlListLen s2next != circ.stage2Width) = true
          · simp [hs2w] at hok
          · simp only [hs2w, Bool.false_eq_true, ↓reduceIte] at hok
            have hs2wEq : extGlListLen s2row = circ.stage2Width ∧ extGlListLen s2next = circ.stage2Width := by
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hs2w; exact hs2w
            by_cases hpw : (extGlListLen (oodPrepRows prepOpt pi).prep != circ.prepWidth ||
                extGlListLen (oodPrepRows prepOpt pi).prepNext != circ.prepWidth) = true
            · simp [hpw] at hok
            · simp only [hpw, Bool.false_eq_true, ↓reduceIte] at hok
              have hpwEq : extGlListLen (oodPrepRows prepOpt pi).prep = circ.prepWidth ∧
                  extGlListLen (oodPrepRows prepOpt pi).prepNext = circ.prepWidth := by
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hpw; exact hpw
              by_cases hvan : extIsZero (extSub (traceSelectors zeta ld).zetaPowN extOne) = 1
              · simp [hvan] at hok
              · rw [ite_eq_right (by rw [beq_iff_eq]; exact hvan)] at hok
                by_cases hph : (circ.prepHeight != 0 && glPow2 ld != circ.prepHeight) = true
                · simp [hph] at hok
                · simp only [hph, Bool.false_eq_true, ↓reduceIte] at hok
                  have hphImp : circ.prepHeight ≠ 0 → glPow2 ld = circ.prepHeight := by
                    intro hne
                    simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_not] at hph
                    exact hph hne
                  by_cases hql : extGlListLen qrow ≠ quotientDegreeOf circ.maxDegree +
                      quotientDegreeOf circ.maxDegree + quotientDegreeOf circ.maxDegree
                  · rw [ite_eq_left (bne_iff_ne.mpr hql)] at hok; cases hok
                  · have hqlEq : extGlListLen qrow = 3 * quotientDegreeOf circ.maxDegree := by
                      have := Classical.not_not.mp hql; omega
                    rw [ite_eq_right (by rw [bne_iff_ne]; exact hql)] at hok
                    set ctx : EvalCtx :=
                      { main := main, mainNext := mainNext
                        prep := (oodPrepRows prepOpt pi).prep
                        prepNext := (oodPrepRows prepOpt pi).prepNext
                        s2 := s2row, s2Next := s2next
                        publics := buildPublics lch fch accp naccp
                        isf := (traceSelectors zeta ld).isFirst
                        isl := (traceSelectors zeta ld).isLast
                        ist := (traceSelectors zeta ld).isTrans }
                    set comp := oodComposition circ.nodes circ.nodeCount circ.zeros circ.lookups
                      circ.lookupGroupSize ctx lch fch accp naccp alpha
                      (glInv (glMul (glPow2 ld) (traceSelectors zeta ld).gen))
                    set quot := quotientEval (reconstructExtRowFuel (quotientDegreeOf circ.maxDegree) qrow)
                      (traceSelectors zeta ld).zetaPowN extOne
                    by_cases heq0 : extEq (extMul comp (traceSelectors zeta ld).invVan) quot = 0
                    · simp [heq0] at hok
                    · have heq1 : extEq (extMul comp (traceSelectors zeta ld).invVan) quot = 1 := by
                        have h01 : ∀ a b, extEq a b = 0 ∨ extEq a b = 1 := by
                          intro a b; unfold extEq; split
                          · split
                            · unfold glEq; split <;> [exact Or.inr rfl; exact Or.inl rfl]
                            · exact Or.inl rfl
                          · exact Or.inl rfl
                        exact (h01 _ _).resolve_left heq0
                      rw [ite_eq_right (by rw [beq_iff_eq]; exact heq0)] at hok
                      have hqId : IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.mul
                          (extGlToExtGL comp) (extGlToExtGL (traceSelectors zeta ld).invVan) =
                          extGlToExtGL quot := by
                        rw [← extGlToExtGL_mul]
                        exact (extGlToExtGL_eq_iff _ _).mp heq1
                      exact ⟨by omega, hpr1, hmwEq.1, hmwEq.2, hs2wEq.1, hs2wEq.2, hpwEq.1, hpwEq.2,
                        mt (extGlToExtGL_isZero_iff _).mpr hvan, hphImp, hqlEq, hqId,
                        oodLoop_sound rest piRest ldRest accRest s1Rest s2Rest
                          (oodPrepRows prepOpt pi).nextOpt qRest naccp lch fch alpha zeta hok⟩

private theorem ite_proj_zero_or_one {α : Type} (c : Prop) [Decidable c]
    (f : α → Nat) (a b : α) (ha : f a = 0 ∨ f a = 1) (hb : f b = 0 ∨ f b = 1) :
    f (if c then a else b) = 0 ∨ f (if c then a else b) = 1 := by
  by_cases h : c
  · rw [ite_eq_left h]; exact ha
  · rw [ite_eq_right h]; exact hb

private theorem ite_nat_zero_or_one (c : Prop) [Decidable c] (a b : Nat)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if c then a else b) = 0 ∨ (if c then a else b) = 1 :=
  ite_proj_zero_or_one c id a b ha hb

private theorem ite_verifyShard_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_verifyBatch_ok {c : Prop} [Decidable c] {t : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem ite_nat_zero_eq_one {c : Prop} [Decidable c] {t : Nat}
    (h : (if c then 0 else t) = 1) :
    ¬ c ∧ t = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

private theorem extIsZero_zero_or_one (a : ExtGl) :
    extIsZero a = 0 ∨ extIsZero a = 1 := by
  unfold extIsZero glIsZero
  apply ite_nat_zero_or_one _ _ _ _ (Or.inl rfl)
  apply ite_nat_zero_or_one _ _ _ _ (Or.inl rfl)
  exact ite_nat_zero_or_one _ _ _ (Or.inr rfl) (Or.inl rfl)


/-- Complete verification postcondition for a single production shard (`verifyShard`). -/
structure ShardAccepted (sys : SysKey) (header : ShardHeader) (shard : Nat) (proof : ShardProof)
    (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) : Prop where
  capHeight_zero : sys.params.capHeight = 0
  maxLogArity_bounds : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3
  securityFloor : SecurityFloorHolds sys.params
  numCircuits_pos : extGlListLen proof.intermediateAccs ≠ 0
  active_bits : AllBits proof.active
  logDegrees_ok : AllLogDegreesLe32 proof.logDegrees
  active_match : header.active = proof.active
  stage1_match : header.stage1 = proof.commitments.stage1
  logDegrees_match : header.logDegrees = proof.logDegrees
  active_len : natListLen proof.active = sysCircuitListLen sys.circuits
  countOnes_match : countOnes proof.active = natListLen proof.logDegrees
  prep_presence_match :
    (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
    (∃ c p, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed p)
  fs_ok : (shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
            proof.intermediateAccs).ok = 1
  zeta_nonzero : extGlToExtGL (shardFiatShamir input shard proof.commitments.stage2
    proof.commitments.quotient proof.intermediateAccs).zeta ≠
    IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero
  claimsAcc_ok : (claimsAcc extZero header.claims lch fch).ok = 1
  ood_valid :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let acc0Res := claimsAcc extZero header.claims lch fch
    OodLoopValid ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
      proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta
  pinned_openings_ok :
    (pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      (selectActiveCircuits sys.circuits proof.active).circuits
      (selectActivePrep sys.prepIndices proof.active).prepIndices pins
      proof.stage1Opened proof.preprocessedOpened).ok = 1
  pcs_accepted :
    let ac := selectActiveCircuits sys.circuits proof.active
    let ap := selectActivePrep sys.prepIndices proof.active
    let fs := shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
      proof.intermediateAccs
    let po := pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
      ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
    PcsFriAccepted fs.postZetaInput po.stage1 proof.stage2Opened
      proof.quotientOpened po.prepOpt proof.openingProof
      proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
      (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
      sys.params.logBlowup sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits sys.params.queryPowBits
      sys.params.pinning z0
  lastAcc_eq : (verifyShard sys header shard proof input lch fch z0 pins).lastAcc = lastAcc proof.intermediateAccs

/-- **Headline Production Single-Shard Soundness (`verifyShard`)**:
acceptance (`ok = 1`) implies all in-circuit security-floor assertions, active-circuit /
preprocessed-commitment consistency, non-zero OOD challenge `zeta`, per-circuit AIR OOD
quotient & LogUp checks (`OodLoopValid`), full batched MMCS + multi-arity FRI + zero-PoW
canonicalized PCS acceptance (`PcsFriAccepted`), and exact `lastAcc` return value. -/
theorem verifyShard_sound {sys : SysKey} {header : ShardHeader} {shard : Nat}
    {proof : ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShard sys header shard proof input lch fch z0 pins).ok = 1) :
    ShardAccepted sys header shard proof input lch fch z0 pins := by
  unfold verifyShard verifyShardWithFloor at hok
  obtain ⟨hcap, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨har, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hpar, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hfl, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hnc, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hs1l, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hs2l, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hql, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hbits, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨halen, hok⟩ := ite_verifyShard_ok hok
  generalize hac : selectActiveCircuits sys.circuits proof.active = ac at hok
  generalize hap : selectActivePrep sys.prepIndices proof.active = ap at hok
  obtain ⟨hacp, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hacl, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hactEq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hs1Eq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hldEq, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hldOk, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hco, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hpm, hok⟩ := ite_verifyShard_ok hok
  generalize hfs : shardFiatShamir input shard proof.commitments.stage2
    proof.commitments.quotient proof.intermediateAccs = fs at hok
  obtain ⟨hfsRaw, hok⟩ := ite_verifyShard_ok hok
  generalize hacc0 : claimsAcc extZero header.claims lch fch = acc0Res at hok
  obtain ⟨hacc0Ok, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hood, hok⟩ := ite_verifyShard_ok hok
  generalize hpo : pinnedOpenings sys.params.pinning z0 proof.logDegrees sys.params.logBlowup
    ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened = po at hok
  obtain ⟨hpoRaw, hok⟩ := ite_verifyShard_ok hok
  obtain ⟨hpcs, _⟩ := ite_verifyShard_ok hok
  have hcap0 : sys.params.capHeight = 0 := by simpa [bne_iff_ne] using hcap
  have har' : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at har; omega
  have hfl1 : checkSecurityFloor sys.params = 1 := by
    have hfl' := hfl
    simp only [bne_iff_ne, beq_iff_eq, Bool.and_eq_true, not_and] at hfl'
    exact (checkSecurityFloor_zero_or_one sys.params).resolve_left (hfl' (by decide))
  have hpo1 : po.ok = 1 := by
    have h01 := pinnedOpenings_ok_zero_or_one sys.params.pinning z0 proof.logDegrees
      sys.params.logBlowup ac.circuits ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
    rw [hpo] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hpoRaw)
  have hnc0 : extGlListLen proof.intermediateAccs ≠ 0 := by simpa [beq_iff_eq] using hnc
  have hbits1 : assertBits proof.active = 1 :=
    (assertBits_zero_or_one proof.active).resolve_left (by simpa [beq_iff_eq] using hbits)
  have halenEq : natListLen proof.active = sysCircuitListLen sys.circuits := by
    simpa [bne_iff_ne] using halen
  have hactMatch : header.active = proof.active :=
    (assertSameNatList_eq_one_iff _ _).mp
      ((assertSameNatList_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hactEq))
  have hs1Match : header.stage1 = proof.commitments.stage1 :=
    (assertSameCap_eq_one_iff _ _).mp
      ((assertSameCap_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hs1Eq))
  have hldMatch : header.logDegrees = proof.logDegrees :=
    (assertSameNatList_eq_one_iff _ _).mp
      ((assertSameNatList_zero_or_one _ _).resolve_left (by simpa [beq_iff_eq] using hldEq))
  have hldOk1 : assertLogDegreesOk proof.logDegrees = 1 :=
    (assertLogDegreesOk_zero_or_one _).resolve_left (by simpa [beq_iff_eq] using hldOk)
  have hcoEq : countOnes proof.active = natListLen proof.logDegrees := by
    simpa [bne_iff_ne] using hco
  have hprepMatch :
      (sys.prepCommit = .noCommit ∧ proof.preprocessedOpened = .noPreprocessed) ∨
      (∃ c p, sys.prepCommit = .someCommit c ∧ proof.preprocessedOpened = .somePreprocessed p) := by
    cases hpc : sys.prepCommit <;> cases hpo : proof.preprocessedOpened
    · exact Or.inl ⟨rfl, rfl⟩
    · simp [hpc, hpo] at hpm
    · simp [hpc, hpo] at hpm
    · exact Or.inr ⟨_, _, rfl, rfl⟩
  have hfsOk : fs.ok ≠ 0 ∧ extIsZero fs.zeta ≠ 1 := by
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using hfsRaw
  have hfs1 : fs.ok = 1 := by
    have h01 := shardFiatShamir_ok_zero_or_one input shard
      proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
    rw [hfs] at h01
    exact h01.resolve_left hfsOk.1
  have hzetaNe : extGlToExtGL fs.zeta ≠
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero := fun hz =>
    hfsOk.2 ((extGlToExtGL_isZero_iff fs.zeta).mpr hz)
  have hacc0_1 : acc0Res.ok = 1 := by
    have h01 := claimsAcc_ok_zero_or_one extZero header.claims lch fch
    rw [hacc0] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hacc0Ok)
  have hood1 : oodLoop ac.circuits ap.prepIndices proof.logDegrees
      proof.intermediateAccs proof.stage1Opened proof.stage2Opened
      proof.preprocessedOpened proof.quotientOpened
      acc0Res.lastAcc lch fch fs.alpha fs.zeta = 1 :=
    (oodLoop_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left
      (by simpa [beq_iff_eq] using hood)
  have hpcs1 : pcsFriVerify fs.postZetaInput po.stage1
      proof.stage2Opened proof.quotientOpened po.prepOpt
      proof.openingProof proof.commitments.stage1 proof.commitments.stage2
      proof.commitments.quotient (optCommitCap sys.prepCommit)
      ap.prepIndices proof.logDegrees fs.zeta sys.params.logBlowup
      sys.params.logFinalPolyLen sys.params.maxLogArity
      sys.params.numQueries sys.params.commitPowBits
      sys.params.queryPowBits sys.params.pinning z0 = 1 :=
    (pcsFriVerify_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left
      (by simpa [beq_iff_eq] using hpcs)
  have hlastEq : (verifyShard sys header shard proof input lch fch z0 pins).lastAcc =
      lastAcc proof.intermediateAccs := by
    unfold verifyShard verifyShardWithFloor
    rw [ite_eq_right hcap, ite_eq_right har, ite_eq_right hpar, ite_eq_right hfl,
        ite_eq_right hnc, ite_eq_right hs1l, ite_eq_right hs2l, ite_eq_right hql,
        ite_eq_right hbits, ite_eq_right halen, hac, hap,
        ite_eq_right hacp, ite_eq_right hacl, ite_eq_right hactEq, ite_eq_right hs1Eq,
        ite_eq_right hldEq, ite_eq_right hldOk, ite_eq_right hco, ite_eq_right hpm,
        hfs, ite_eq_right hfsRaw, hacc0, ite_eq_right hacc0Ok,
        ite_eq_right hood, hpo, ite_eq_right hpoRaw, ite_eq_right hpcs]
  exact
    { capHeight_zero := hcap0
      maxLogArity_bounds := har'
      securityFloor := checkSecurityFloor_sound hfl1
      numCircuits_pos := hnc0
      active_bits := assertBits_sound proof.active hbits1
      logDegrees_ok := assertLogDegreesOk_sound proof.logDegrees hldOk1
      active_match := hactMatch
      stage1_match := hs1Match
      logDegrees_match := hldMatch
      active_len := halenEq
      countOnes_match := hcoEq
      prep_presence_match := hprepMatch
      fs_ok := by rw [hfs]; exact hfs1
      zeta_nonzero := by rw [hfs]; exact hzetaNe
      claimsAcc_ok := by rw [hacc0]; exact hacc0_1
      ood_valid := by
        dsimp only
        rw [hac, hap, hfs, hacc0]
        exact oodLoop_sound _ _ _ _ _ _ _ _ _ _ _ _ _ hood1
      pinned_openings_ok := by rw [hac, hap, hpo]; exact hpo1
      pcs_accepted := by
        dsimp only
        rw [hac, hap, hfs, hpo]
        exact pcsFriVerify_sound hpcs1
      lastAcc_eq := hlastEq }

/-- Exact running LogUp accumulator sum over a sequence of shard proofs starting at `acc`. -/
def foldShardAccs (acc : ExtGl) : ShardProofList → ExtGl
  | .nil => acc
  | .cons p prest => foldShardAccs (extAdd acc (lastAcc p.intermediateAccs)) prest

/-- Every `(header, proof)` pair in `(headers, proofs)` passes full production `ShardAccepted`. -/
def ShardsAllAccepted (sys : SysKey) :
    ShardHeaderList → ShardProofList → OpenedRound → Nat → ByteList → ExtGl → ExtGl → ExtGl → Prop
  | .nil, .nil, _, _, _, _, _, _ => True
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0 =>
    ShardAccepted sys h shard p input lch fch z0 (nextPins pinned) ∧
    ShardsAllAccepted sys hrest prest (restPins pinned) (shard + 1) input lch fch z0
  | _, _, _, _, _, _, _, _ => False

theorem verifyShards_sound (sys : SysKey) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShards sys headers proofs pinned shard input lch fch z0 acc).ok = 1 →
      ShardsAllAccepted sys headers proofs pinned shard input lch fch z0 ∧
      (verifyShards sys headers proofs pinned shard input lch fch z0 acc).lastAcc =
        foldShardAccs acc proofs
  | .nil, .nil, _, _, _, _, _, _, acc, _ =>
    ⟨trivial, rfl⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, hok => by simp [verifyShards, verifyShardsWithFloor] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShards, verifyShardsWithFloor] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShards verifyShardsWithFloor at hok ⊢
    dsimp only at hok ⊢
    by_cases hr0 : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hr0)] at hok; cases hok
    · have hr1 : (verifyShard sys h shard p input lch fch z0 (nextPins pinned)).ok = 1 :=
        (verifyShardWithFloor_ok_zero_or_one 1 sys h shard p input lch fch z0 (nextPins pinned)).resolve_left hr0
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok ⊢
      have hsa := verifyShard_sound hr1
      obtain ⟨hrestAcc, hrestLast⟩ := verifyShards_sound sys hrest prest (restPins pinned) (shard + 1) input lch fch z0
        (extAdd acc (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).lastAcc) hok
      refine ⟨⟨hsa, hrestAcc⟩, ?_⟩
      unfold verifyShards at hrestLast
      rw [hrestLast]
      have hl : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).lastAcc = lastAcc p.intermediateAccs :=
        hsa.lastAcc_eq
      rw [hl]; rfl

/-- Complete verification postcondition for a production multi-shard batch (`verifyBatch`). -/
structure BatchAccepted (sys : SysKey) (batch : BatchProof) : Prop where
  numShards_bounds : 1 ≤ shardHeaderListLen batch.headers ∧ shardHeaderListLen batch.headers ≤ 65536
  proofs_len_match : shardProofListLen batch.proofs = shardHeaderListLen batch.headers
  capHeight_zero : sys.params.capHeight = 0
  maxLogArity_bounds : 1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3
  securityFloor : SecurityFloorHolds sys.params
  lookups_bounded : LookupsBounded sys.circuits
  batchRows_bounded :
    totalBatchWeightedRows (circuitRowWeights sys.circuits) batch.headers ≤ maxBatchRows
  row_budget_ok : rowBudgetOk sys batch.headers = 1
  memseg_pairs_valid : MemsegPairsValid u64Zero u64Zero 0 batch.messages
  no_forbidden_memseg : assertNoForbiddenMemseg sys.circuits = 1
  closure_widths_valid : ClosureWidthsValid (systemRomWidths sys.circuits) batch.messages
  closure_pairs_bounded :
    batchMessagePairCount batch.messages ≤
      shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits)
  batchFs_ok :
    (batchChallenges sys batch.headers batch.messages batch.pinned).ok = 1
  messagesAcc_ok :
    let bfs := batchChallenges sys batch.headers batch.messages batch.pinned
    (messagesAcc extZero batch.messages bfs.lch bfs.fch).ok = 1
  shards_accepted :
    let bfs := batchChallenges sys batch.headers batch.messages batch.pinned
    ShardsAllAccepted sys batch.headers batch.proofs batch.pinned 0 bfs.input bfs.lch bfs.fch bfs.z0
  logup_global_closure :
    let bfs := batchChallenges sys batch.headers batch.messages batch.pinned
    let mAcc := messagesAcc extZero batch.messages bfs.lch bfs.fch
    extGlToExtGL (foldShardAccs mAcc.lastAcc batch.proofs) =
      IxCC.AiurBackend.CompressionIntrinsicsProof.ExtGL.zero
  claims_eq : (verifyBatch sys batch).claims = batchClaims batch.headers

/-- **Headline Production Multi-Shard Batch Soundness (`verifyBatch`)**:
acceptance (`ok = 1`) implies non-empty bounded shard count (`1 ≤ numShards ≤ 65536`),
all production security-floor assertions (via the verified first shard), `< 2^24` lookups
per circuit, ROM-lane-weighted total batch row count `≤ 2^39`, strict monotonic disjoint
`MEMSEG = 16` closure pairs over declared ROM widths, valid batch Fiat–Shamir transcript,
full `ShardAccepted` on every shard, global LogUp running-sum closure (`= 0 ∈ GF(p_GL^3)`),
and exact extracted `batchClaims`. -/
theorem verifyBatch_sound {sys : SysKey} {batch : BatchProof}
    (hok : (verifyBatch sys batch).ok = 1) :
    BatchAccepted sys batch := by
  unfold verifyBatch verifyBatchWithFloor at hok
  dsimp only at hok
  obtain ⟨hns, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hplen, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hlk, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hcpulls, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hbr, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hadm, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hcp, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hfm, hok⟩ := ite_verifyBatch_ok hok
  generalize hcw : assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0 = cw at hok
  obtain ⟨hcwRaw, hok⟩ := ite_verifyBatch_ok hok
  obtain ⟨hunseg, hok⟩ := ite_verifyBatch_ok hok
  generalize hbfs : batchChallenges sys batch.headers batch.messages batch.pinned = bfs at hok
  obtain ⟨hbfsOk, hok⟩ := ite_verifyBatch_ok hok
  generalize hmAcc : messagesAcc extZero batch.messages bfs.lch bfs.fch = mAcc at hok
  obtain ⟨hmAccOk, hok⟩ := ite_verifyBatch_ok hok
  generalize htot : verifyShardsWithFloor 1 sys batch.headers batch.proofs batch.pinned 0
    bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc = total at hok
  obtain ⟨htotRaw, _⟩ := ite_verifyBatch_ok hok
  have hnsB : 1 ≤ shardHeaderListLen batch.headers ∧ shardHeaderListLen batch.headers ≤ 65536 := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hns; omega
  have hplenEq : shardProofListLen batch.proofs = shardHeaderListLen batch.headers := by
    simpa [bne_iff_ne] using hplen
  have hlk1 : lookupsCountOk sys.circuits = 1 :=
    (lookupsCountOk_zero_or_one sys.circuits).resolve_left (by simpa [beq_iff_eq] using hlk)
  have hbr1 : batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 = 1 :=
    (batchRowsOk_zero_or_one _ _ _).resolve_left (by simpa [beq_iff_eq] using hbr)
  have hcp1 : assertClosurePairs batch.messages u64Zero u64Zero 0 = 1 :=
    (assertClosurePairs_zero_or_one _ _ _ _).resolve_left (by simpa [beq_iff_eq] using hcp)
  have hfm1 : assertNoForbiddenMemseg sys.circuits = 1 :=
    (assertNoForbiddenMemseg_zero_or_one sys.circuits).resolve_left (by simpa [beq_iff_eq] using hfm)
  have hcwOk : cw.fst ≠ 0 ∧ ¬ cw.snd > shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) := by
    simpa [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] using hcwRaw
  have hcw1 : cw.fst = 1 := by
    have h01 := assertClosureWidthsLoop_fst_zero_or_one (systemRomWidths sys.circuits) batch.messages 0
    rw [hcw] at h01
    exact h01.resolve_left hcwOk.1
  have hcwSnd : cw.snd ≤ shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) := by
    omega
  obtain ⟨hcwValid, hcwCnt⟩ := assertClosureWidthsLoop_sound (systemRomWidths sys.circuits)
    batch.messages 0 (by rw [hcw]; exact hcw1)
  rw [hcw, Nat.zero_add] at hcwCnt
  have hbfs1 : bfs.ok = 1 := by
    have h01 := batchChallenges_ok_zero_or_one sys batch.headers batch.messages batch.pinned
    rw [hbfs] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hbfsOk)
  have hmAcc1 : mAcc.ok = 1 := by
    have h01 := messagesAcc_ok_zero_or_one extZero batch.messages bfs.lch bfs.fch
    rw [hmAcc] at h01
    exact h01.resolve_left (by simpa [beq_iff_eq] using hmAccOk)
  have htotOk : total.ok ≠ 0 ∧ extIsZero total.lastAcc ≠ 0 := by
    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using htotRaw
  have htot1 : total.ok = 1 := by
    have h01 := verifyShardsWithFloor_ok_zero_or_one 1 sys batch.headers batch.proofs batch.pinned 0
      bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc
    rw [htot] at h01
    exact h01.resolve_left htotOk.1
  have hzero1 : extIsZero total.lastAcc = 1 :=
    (extIsZero_zero_or_one total.lastAcc).resolve_left htotOk.2
  obtain ⟨hShards, hLastEq⟩ := verifyShards_sound sys batch.headers batch.proofs batch.pinned 0
    bfs.input bfs.lch bfs.fch bfs.z0 mAcc.lastAcc
    (by change (verifyShardsWithFloor 1 _ _ _ _ _ _ _ _ _ _).ok = 1; rw [htot]; exact htot1)
  have htotLast : total.lastAcc = foldShardAccs mAcc.lastAcc batch.proofs := by
    rw [← htot]; exact hLastEq
  have hfirst : sys.params.capHeight = 0 ∧
      (1 ≤ sys.params.maxLogArity ∧ sys.params.maxLogArity ≤ 3) ∧
      SecurityFloorHolds sys.params := by
    cases hh : batch.headers with
    | nil => simp [hh, shardHeaderListLen] at hnsB
    | cons h0 hrest =>
      cases hp : batch.proofs with
      | nil => simp [hh, hp, shardHeaderListLen, shardProofListLen] at hplenEq; omega
      | cons p0 prest =>
        rw [hh, hp] at hShards
        exact ⟨hShards.1.capHeight_zero, hShards.1.maxLogArity_bounds, hShards.1.securityFloor⟩
  have hclaimsEq : (verifyBatch sys batch).claims = batchClaims batch.headers := by
    unfold verifyBatch verifyBatchWithFloor
    dsimp only
    rw [ite_eq_right hns, ite_eq_right hplen, ite_eq_right hlk, ite_eq_right hcpulls,
        ite_eq_right hbr, ite_eq_right hadm,
        ite_eq_right hcp, ite_eq_right hfm, hcw, ite_eq_right hcwRaw, ite_eq_right hunseg, hbfs, ite_eq_right hbfsOk,
        hmAcc, ite_eq_right hmAccOk, htot, ite_eq_right htotRaw]
  exact
    { numShards_bounds := hnsB
      proofs_len_match := hplenEq
      capHeight_zero := hfirst.1
      maxLogArity_bounds := hfirst.2.1
      securityFloor := hfirst.2.2
      lookups_bounded := lookupsCountOk_sound sys.circuits hlk1
      batchRows_bounded := by
        simpa using batchRowsOk_sound (circuitRowWeights sys.circuits) batch.headers 0 (Nat.zero_le _) hbr1
      row_budget_ok := (rowBudgetOk_zero_or_one sys _).resolve_left
        (by unfold rowBudgetOk; simpa [beq_iff_eq] using hadm)
      memseg_pairs_valid := assertClosurePairs_sound batch.messages u64Zero u64Zero 0 hcp1
      no_forbidden_memseg := hfm1
      closure_widths_valid := hcwValid
      closure_pairs_bounded := by rw [← hcwCnt]; exact hcwSnd
      batchFs_ok := by rw [hbfs]; exact hbfs1
      messagesAcc_ok := by dsimp only; rw [hbfs, hmAcc]; exact hmAcc1
      shards_accepted := by dsimp only; rw [hbfs]; exact hShards
      logup_global_closure := by
        dsimp only
        rw [hbfs, hmAcc, ← htotLast]
        exact (extGlToExtGL_isZero_iff total.lastAcc).mp hzero1
      claims_eq := hclaimsEq }

/-- **Master Pure Mathematical Postcondition of `CompressWrap::verify_root`**
(`verifyRootBytes r0..r7 s0..s7 keyBytes claimsBytes proofBytes = 1`):
bundles all 8 zero reserved words, exact `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement
binding (`Ix.Cert.AiurCompression.rootStatementWords`), canonical trailing-byte-free wire
decoding (`readSystem`, `readClaims`, `readBatchProof`), structural VK invariants
(`SysKeyWellFormed`), full production batch verification (`BatchAccepted`: all 8+ security-floor
assertions, zero-PoW canonicalization, MMCS, multi-arity FRI, DEEP quotient, Horner final poly,
AIR OOD quotient, global LogUp closure, ROM-lane-weighted `≤ 2^39` row bound, MEMSEG closure),
and word-for-word equality of verified batch claims with the bound public claims stream. -/
structure CompressWrapAccepted
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Prop where
  reserved_zero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 ∧ r6 = 0 ∧ r7 = 0
  valid_keyBytes : ValidBytes keyBytes
  valid_claimsBytes : ValidBytes claimsBytes
  valid_proofBytes : ValidBytes proofBytes
  keyBytes_len_le : byteListLen keyBytes ≤ 1024 * 2 ^ 64
  claimsBytes_len_le : byteListLen claimsBytes ≤ 1024 * 2 ^ 64
  statement_digest_eq :
    computeStatementDigest keyBytes claimsBytes =
      { w0 := s0, w1 := s1, w2 := s2, w3 := s3, w4 := s4, w5 := s5, w6 := s6, w7 := s7 }
  statement_words_eq_pure :
    [s0, s1, s2, s3, s4, s5, s6, s7] =
      Ix.Cert.AiurCompression.rootStatementWords
        (Blake3.Pure.digest (byteListToUInt8List keyBytes))
        (byteListToUInt8List claimsBytes)
  statement_words_lt : ∀ w ∈ [s0, s1, s2, s3, s4, s5, s6, s7], w < 2 ^ 32
  sys_ok : (readSystem keyBytes).ok = 1
  sys_rest_nil : (readSystem keyBytes).rest = .nil
  sys_header_pin :
    (readU16LE keyBytes).val = 7 ∧
    (readU16LE (readU16LE keyBytes).rest).val = 3 ∧
    (readU16LE (readU16LE (readU16LE keyBytes).rest).rest).val = 1
  sys_wf : SysKeyWellFormed (readSystem keyBytes).val
  sys_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil → (readSystem (byteListAppend keyBytes extra)).ok = 0
  claims_ok : (readClaims claimsBytes).ok = 1
  claims_rest_nil : (readClaims claimsBytes).rest = .nil
  claims_canonical : CanonicalClaims (readClaims claimsBytes).val
  claims_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil → (readClaims (byteListAppend claimsBytes extra)).ok = 0
  batch_ok : (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).ok = 1
  batch_rest_nil : (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).rest = .nil
  batch_wf : BatchProofDecodedWellFormed (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val
  batch_no_trailing :
    ∀ extra : ByteList, extra ≠ .nil → (readBatchProof (readSystem keyBytes).val.params.pinning (byteListAppend proofBytes extra)).ok = 0
  batch_accepted : BatchAccepted (readSystem keyBytes).val (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val
  claims_match : batchClaims (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val.headers = (readClaims claimsBytes).val

/-- **Headline Pure-Lean Functional Correctness of `CompressWrapPure.verifyRootBytes`**
(zero side hypotheses — byte validity and BLAKE3 counter ceiling are proved automatically from
canonical wire decoding!):
any input tuple for which `verifyRootBytes` returns `1` satisfies the complete mathematical
postcondition `CompressWrapAccepted`. -/
theorem verifyRootBytes_sound
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hok : verifyRootBytes r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1) :
    CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes := by
  unfold verifyRootBytes verifyRootBytesWithFloor at hok
  obtain ⟨hres, hok⟩ := ite_nat_zero_eq_one hok
  generalize hstmt : computeStatementDigest keyBytes claimsBytes = stmt at hok
  obtain ⟨hs, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpSys : readSystem keyBytes = pSys at hok
  obtain ⟨hsys0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpClaims : readClaims claimsBytes = pClaims at hok
  obtain ⟨hcl0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hpBatch : readBatchProof pSys.val.params.pinning proofBytes = pBatch at hok
  obtain ⟨hba0, hok⟩ := ite_nat_zero_eq_one hok
  generalize hvb : verifyBatchWithFloor 1 pSys.val pBatch.val = vb at hok
  obtain ⟨hvb0, hok⟩ := ite_nat_zero_eq_one hok
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hres hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩, hr7⟩ := hres
  obtain ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hs
  have hstmtEq : stmt = { w0 := s0, w1 := s1, w2 := s2, w3 := s3, w4 := s4, w5 := s5, w6 := s6, w7 := s7 } := by
    cases stmt; dsimp only at hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7; subst hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7; rfl
  have hsys1 : (readSystem keyBytes).ok = 1 := by
    have h01 := readSystem_ok_zero_or_one keyBytes
    rw [hpSys] at h01
    rw [hpSys]
    exact h01.resolve_left (by simpa [beq_iff_eq] using hsys0)
  have hcl1 : (readClaims claimsBytes).ok = 1 := by
    have h01 := readClaims_ok_zero_or_one claimsBytes
    rw [hpClaims] at h01
    rw [hpClaims]
    exact h01.resolve_left (by simpa [beq_iff_eq] using hcl0)
  have hba1 : (readBatchProof pSys.val.params.pinning proofBytes).ok = 1 := by
    have h01 := readBatchProof_ok_zero_or_one pSys.val.params.pinning proofBytes
    rw [hpBatch] at h01
    rw [hpBatch]
    exact h01.resolve_left (by simpa [beq_iff_eq] using hba0)
  have hvb1 : (verifyBatch pSys.val pBatch.val).ok = 1 := by
    have h01 := verifyBatchWithFloor_ok_zero_or_one 1 pSys.val pBatch.val
    rw [hvb] at h01
    change (verifyBatchWithFloor 1 pSys.val pBatch.val).ok = 1
    rw [hvb]
    exact h01.resolve_left (by simpa [beq_iff_eq] using hvb0)
  have hsameClaims : vb.claims = pClaims.val :=
    (assertSameClaims_eq_one_iff vb.claims pClaims.val).mp hok
  obtain ⟨hsysRest, hsysV, hsys6, hsys3, hsys1v, hsysWf, hsysLen, hsysNoTr⟩ :=
    readSystem_sound keyBytes hsys1
  obtain ⟨hclRest, hclV, hclCan, hclLen, hclNoTr⟩ :=
    readClaims_sound claimsBytes hcl1
  obtain ⟨hbaRest, hbaV, hbaWf, hbaNoTr⟩ :=
    readBatchProof_sound _ proofBytes hba1
  obtain ⟨hstmtPure, hstmtLt⟩ := computeStatementDigest_eq_pure hsysV hclV hsysLen hclLen
  have hwordsEq : digest32WordsToList (computeStatementDigest keyBytes claimsBytes) =
      [s0, s1, s2, s3, s4, s5, s6, s7] := by
    rw [hstmt, hstmtEq]; rfl
  have hbatchAcc := verifyBatch_sound hvb1
  have hclaimsMatch : batchClaims pBatch.val.headers = pClaims.val := by
    have hce := hbatchAcc.claims_eq
    change (verifyBatchWithFloor 1 pSys.val pBatch.val).claims = _ at hce
    rw [hvb] at hce
    rw [← hce, hsameClaims]
  exact
    { reserved_zero := ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩
      valid_keyBytes := hsysV
      valid_claimsBytes := hclV
      valid_proofBytes := hbaV
      keyBytes_len_le := hsysLen
      claimsBytes_len_le := hclLen
      statement_digest_eq := by rw [hstmt, hstmtEq]
      statement_words_eq_pure := by rw [← hwordsEq]; exact hstmtPure
      statement_words_lt := by rw [← hwordsEq]; exact hstmtLt
      sys_ok := hsys1
      sys_rest_nil := hsysRest
      sys_header_pin := ⟨hsys6, hsys3, hsys1v⟩
      sys_wf := hsysWf
      sys_no_trailing := hsysNoTr
      claims_ok := hcl1
      claims_rest_nil := hclRest
      claims_canonical := hclCan
      claims_no_trailing := hclNoTr
      batch_ok := by rw [hpSys]; exact hba1
      batch_rest_nil := by rw [hpSys]; exact hbaRest
      batch_wf := by rw [hpSys]; exact hbaWf
      batch_no_trailing := by rw [hpSys]; exact hbaNoTr
      batch_accepted := by rw [hpSys, hpBatch]; exact hbatchAcc
      claims_match := by rw [hpSys, hpBatch, hpClaims]; exact hclaimsMatch }

/-- **Collision-Resistant Statement Uniqueness for `CompressWrapAccepted`**:
Any two accepted `CompressWrap` executions sharing the same 8 public statement words
`s0..s7` must have byte-for-byte identical `(keyBytes, claimsBytes)` (and therefore identical
decoded verifying key `SysKey` and public `Claims`) — or else the byte strings the two executions
hashed collide (`StatementDigestCollision k₁ c₁ k₂ c₂`). -/
theorem compressWrapAccepted_statement_unique_or_collision
    {r0 r1 r2 r3 r4 r5 r6 r7 r0' r1' r2' r3' r4' r5' r6' r7' s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k₁ c₁ p₁ k₂ c₂ p₂ : ByteList}
    (h₁ : CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 k₁ c₁ p₁)
    (h₂ : CompressWrapAccepted r0' r1' r2' r3' r4' r5' r6' r7' s0 s1 s2 s3 s4 s5 s6 s7 k₂ c₂ p₂) :
    StatementDigestCollision k₁ c₁ k₂ c₂ ∨
    (k₁ = k₂ ∧ c₁ = c₂ ∧
      (readSystem k₁).val = (readSystem k₂).val ∧
      (readClaims c₁).val = (readClaims c₂).val) := by
  have heq : computeStatementDigest k₁ c₁ = computeStatementDigest k₂ c₂ := by
    rw [h₁.statement_digest_eq, h₂.statement_digest_eq]
  rcases computeStatementDigest_injective_or_collision
      h₁.valid_keyBytes h₁.valid_claimsBytes h₂.valid_keyBytes h₂.valid_claimsBytes
      h₁.keyBytes_len_le h₁.claimsBytes_len_le h₂.keyBytes_len_le h₂.claimsBytes_len_le heq with
    hcol | ⟨hk, hc⟩
  · exact Or.inl hcol
  · subst hk hc; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 5: End-to-End Composition with `CompressionIntrinsicsProof.CompressionCert`

Connects the pure functional soundness theorem `verifyRootBytes_sound` (`CompressWrapAccepted`)
directly to `IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert`:
any weighted execution trace accepted by `cert.plan.checkMemo` on an `IxCCAiur`-compiled
`CompressWrap::verify_root` circuit (with `--assert-ok` and 3 witness byte-stream channels
`keyBytes`, `claimsBytes`, `proofBytes`, over arbitrary prime fields `[Field F] [DecidableEq F]`
or concretely over Goldilocks `p_G`, BN254 `Fr`, or BLS12-381 `Fr`) yields finite canonical
witness byte streams satisfying the full pure mathematical `CompressWrapAccepted` postcondition
and exact `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement digest binding. -/

section EndToEndComposition

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC IxCC.AiurBackend
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower (qualified qualifyExprF hasDoubleColon entryName natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.Progress (checkShape)
open IxCC.AiurBackend.WitnessIO
  (ByteStreamRel StarkIOWorld KzgIOWorld
   WitnessChannelKind witnessVarName witnessWrapperBody)
open IxCC.AiurBackend.CompressionIntrinsics (CompressionConfig)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF CompressionLowerBridge CompressionCert
   compressionCert_witness_goldilocks compressionCert_witness_bn254 compressionCert_witness_bls12381)

/-- Canonical 16-word public input vector `[r0..r7, s0..s7]` for `CompressWrap::verify_root`,
embedded into an arbitrary field `F` via `Value.field (n : F)`. -/
def compressWrapPubVals (F : Type) [Field F]
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    List (SourceValue F) :=
  [r0, r1, r2, r3, r4, r5, r6, r7, s0, s1, s2, s3, s4, s5, s6, s7].map (fun n => .field (n : F))

/-- Pre-intrinsic functional refinement contract linking the lowered verifier function
`checkFnName` in `wOrig` to `CompressWrapPure.verifyRootBytes`: whenever `checkFnName`
evaluates to `.field 1` on the 16 public words `(r0..r7, s0..s7)` and 3 `ByteStreamRel`-linked
witness byte streams `[keyBytes, claimsBytes, proofBytes]`, pure `verifyRootBytes` returns `1`. -/
def VerifyRootEvalSound {F : Type} [Field F] [DecidableEq F]
    (wOrig : World F) (checkFnName : String)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) : Prop :=
  ∀ (h1 h2 : Heap F)
    (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
    ws.length = 3 →
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName
      (compressWrapPubVals F r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 ++ wPtrs)
      h1 (.field 1) h2 →
    match ws with
    | [keyBytes, claimsBytes, proofBytes] =>
      verifyRootBytes r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) = 1
    | _ => False

/-- Witness-wrapper postcondition predicate passed to `CompressionCert.accepted_witness_assertOk_sound`. -/
def CompressWrapWitnessSpec {F : Type} [Field F]
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (pub : List (SourceValue F)) (ws : List (List UInt8)) : Prop :=
  pub = compressWrapPubVals F r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 →
  ws.length = 3 →
  ∃ keyBytes claimsBytes proofBytes : List UInt8,
    ws = [keyBytes, claimsBytes, proofBytes] ∧
    CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes)

private theorem verifyRootEvalSound_to_witnessSpec {F : Type} [Field F] [DecidableEq F]
    {wOrig : World F} {checkFnName : String}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7) :
    ∀ (pubArgs : List (SourceValue F))
      (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      CompressWrapWitnessSpec r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 pubArgs ws := by
  intro pubArgs h1 h2 wPtrs ws hRel ev hpub hlen3
  subst hpub
  have hok := href h1 h2 wPtrs ws hlen3 hRel ev
  rcases ws with _ | ⟨k, _ | ⟨c, _ | ⟨p, _ | _⟩⟩⟩
  · simp at hlen3
  · simp at hlen3
  · simp at hlen3
  · exact ⟨k, c, p, rfl, verifyRootBytes_sound hok⟩
  · simp at hlen3

/-- **Headline End-to-End Composition with `CompressionCert` (Arbitrary Prime Field `F`)**:
any accepted trace (`cert.plan.checkMemo (rawROM rom) root rows = .ok ()`) of a compiled
`--assert-ok` `CompressWrap::verify_root` circuit over `[Field F] [DecidableEq F]` with
3 witness channels yields finite byte streams `(keyBytes, claimsBytes, proofBytes)` satisfying:
1. Full `CompressWrapAccepted` (canonical wire decoding, structural VK invariants, all 8+
   production security-floor assertions, zero-PoW canonicalization, batched MMCS, multi-arity
   FRI, DEEP/Horner, AIR OOD quotient, global LogUp closure, `≤ 2^39` rows, MEMSEG closure),
2. All 8 reserved public words equal to `0`, and
3. Exact `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement digest binding
   `[s0..s7] = Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes`. -/
theorem compressionCert_compressWrap_accepted {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (compressWrapPubVals F r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    cert.accepted_witness_assertOk_sound characteristic hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyRootEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  obtain ⟨k, c, p, _, hacc⟩ := hspec rfl (hwsLen.trans hchLen)
  have hstmt := hacc.statement_words_eq_pure
  rw [byteListToUInt8List_ofUInt8List, byteListToUInt8List_ofUInt8List] at hstmt
  exact ⟨k, c, p, hacc, hstmt⟩

/-- **Goldilocks (`p_G`) End-to-End `CompressWrap` Theorem**
(characteristic condition discharged automatically via `compressionCert_witness_goldilocks`). -/
theorem compressionCert_compressWrap_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (compressWrapPubVals GLF r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_goldilocks cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyRootEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  obtain ⟨k, c, p, _, hacc⟩ := hspec rfl (hwsLen.trans hchLen)
  have hstmt := hacc.statement_words_eq_pure
  rw [byteListToUInt8List_ofUInt8List, byteListToUInt8List_ofUInt8List] at hstmt
  exact ⟨k, c, p, hacc, hstmt⟩

/-- **BN254 (`Fr`) End-to-End `CompressWrap` Theorem**
(characteristic condition discharged automatically via `compressionCert_witness_bn254`). -/
theorem compressionCert_compressWrap_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (compressWrapPubVals Aiur.Library.Field.BN254.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_bn254 cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyRootEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  obtain ⟨k, c, p, _, hacc⟩ := hspec rfl (hwsLen.trans hchLen)
  have hstmt := hacc.statement_words_eq_pure
  rw [byteListToUInt8List_ofUInt8List, byteListToUInt8List_ofUInt8List] at hstmt
  exact ⟨k, c, p, hacc, hstmt⟩

/-- **BLS12-381 (`Fr`) End-to-End `CompressWrap` Theorem**
(characteristic condition discharged automatically via `compressionCert_witness_bls12381`). -/
theorem compressionCert_compressWrap_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (compressWrapPubVals Aiur.Library.Field.BLS12381.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨ws, hwsLen, _, hspec⟩ :=
    compressionCert_witness_bls12381 cert hAssert hsio hkio bridge
      hchkQual hnd hwrap (verifyRootEvalSound_to_witnessSpec href)
      valid signed rooted outside bound checked arguments decoded
  obtain ⟨k, c, p, _, hacc⟩ := hspec rfl (hwsLen.trans hchLen)
  have hstmt := hacc.statement_words_eq_pure
  rw [byteListToUInt8List_ofUInt8List, byteListToUInt8List_ofUInt8List] at hstmt
  exact ⟨k, c, p, hacc, hstmt⟩

/-- **Source-Level `Recheck.FrontFir` Composition (`CompressionCert.accepted_assertOk_source`)**:
for any prime field `ZMod p` where the checked Lean/Ix source evaluator at export `i` refines
`CompressWrapPure.verifyRootBytes`, an accepted trace (`cert.plan.checkMemo = .ok ()`) yields
both the escape-free source evaluation `obs v = some (.nat 1)` AND the complete mathematical
`CompressWrapAccepted` postcondition! -/
theorem compressionCert_compressWrap_source_accepted {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Aiur.Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : ByteList}
    (hSrcRefine :
      (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1)) →
      verifyRootBytes r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        keyBytes claimsBytes proofBytes = 1) :
    CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes :=
  verifyRootBytes_sound <| hSrcRefine <|
    cert.accepted_assertOk_source fc characteristic hnat hf hAssert hexp hret hfn
      hwOrig bridge valid signed rooted outside bound checked arguments decoded hcov hshape

end EndToEndComposition

/-! ## Section 6: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

-- Section 2: Wire Decoders & Structural VK Validation
/-- info: 'CompressWrapSpec.readU32LE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readU32LE_sound

/-- info: 'CompressWrapSpec.readU64LE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readU64LE_sound

/-- info: 'CompressWrapSpec.readGlCanonical_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readGlCanonical_sound

/-- info: 'CompressWrapSpec.readExtGl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readExtGl_sound

/-- info: 'CompressWrapSpec.readDigest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readDigest_sound

/-- info: 'CompressWrapSpec.readClaims_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readClaims_sound

/-- info: 'CompressWrapSpec.readSystem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readSystem_sound

/-- info: 'CompressWrapSpec.readBatchProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.readBatchProof_sound

-- Section 3: Pure BLAKE3 Parity, Statement Binding & Protocol v6 Challenger
/-- info: 'CompressWrapSpec.blake3Compress_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.blake3Compress_eq_pure

/-- info: 'CompressWrapSpec.blake3HashBytesWithCv_eq_digestCVWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.blake3HashBytesWithCv_eq_digestCVWith

/-- info: 'CompressWrapSpec.blake3HashBytes_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.blake3HashBytes_eq_pure

/-- info: 'CompressWrapSpec.v6TranscriptBatchHash_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.v6TranscriptBatchHash_eq_pure

/-- info: 'CompressWrapSpec.v6MerkleLeafHashChecked_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.v6MerkleLeafHashChecked_eq_pure

/-- info: 'CompressWrapSpec.v6MerkleCompress_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.v6MerkleCompress_eq_pure

/-- info: 'CompressWrapSpec.computeStatementDigest_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.computeStatementDigest_eq_pure

/-- info: 'CompressWrapSpec.computeStatementDigest_injective_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.computeStatementDigest_injective_or_collision

/-- info: 'CompressWrapSpec.computeStatementDigest_statementPolicy_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.computeStatementDigest_statementPolicy_link

/-- info: 'CompressWrapSpec.chSample8_eq_sampleWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.chSample8_eq_sampleWord

/-- info: 'CompressWrapSpec.chSampleGl_eq_sampleBaseStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.chSampleGl_eq_sampleBaseStrict

/-- info: 'CompressWrapSpec.chSampleExt_eq_sampleExtStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.chSampleExt_eq_sampleExtStrict

/-- info: 'CompressWrapSpec.chSampleBits_eq_sampleBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.chSampleBits_eq_sampleBits

-- Section 4: Security Floor, Zero-PoW, MMCS, FRI, AIR, LogUp, MEMSEG & Verifier Soundness
/-- info: 'CompressWrapSpec.checkSecurityFloor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.checkSecurityFloor_sound

/-- info: 'CompressWrapSpec.checkSecurityFloor_implies_meetsSecurityFloor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.checkSecurityFloor_implies_meetsSecurityFloor

/-- info: 'CompressWrapSpec.pcsCheckWitness_zero_bits_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.pcsCheckWitness_zero_bits_canonical

/-- info: 'CompressWrapSpec.pcsCheckWitness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.pcsCheckWitness_sound

/-- info: 'CompressWrapSpec.pcsBetas_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.pcsBetas_sound

/-- info: 'CompressWrapSpec.mmcsVerifyMulti_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.mmcsVerifyMulti_sound

/-- info: 'CompressWrapSpec.evalFinalPoly_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.evalFinalPoly_spec

/-- info: 'CompressWrapSpec.friFold2Step_linear_poly_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.friFold2Step_linear_poly_sound

/-- info: 'CompressWrapSpec.finalizeBuckets_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.finalizeBuckets_sound

/-- info: 'CompressWrapSpec.verifyQueryMulti_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.verifyQueryMulti_sound

/-- info: 'CompressWrapSpec.pcsFriVerify_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.pcsFriVerify_sound

/-- info: 'CompressWrapSpec.evalAtFuel_dag_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.evalAtFuel_dag_invariant

/-- info: 'CompressWrapSpec.oodLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.oodLoop_sound

/-- info: 'CompressWrapSpec.assertClosurePairs_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.assertClosurePairs_sound

/-- info: 'CompressWrapSpec.verifyShard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.verifyShard_sound

/-- info: 'CompressWrapSpec.verifyBatch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.verifyBatch_sound

/-- info: 'CompressWrapSpec.verifyRootBytes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.verifyRootBytes_sound

/-- info: 'CompressWrapSpec.compressWrapAccepted_statement_unique_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressWrapAccepted_statement_unique_or_collision

-- Section 5: End-to-End Composition with CompressionIntrinsicsProof.CompressionCert
/-- info: 'CompressWrapSpec.compressionCert_compressWrap_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressionCert_compressWrap_accepted

/-- info: 'CompressWrapSpec.compressionCert_compressWrap_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressionCert_compressWrap_goldilocks

/-- info: 'CompressWrapSpec.compressionCert_compressWrap_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressionCert_compressWrap_bn254

/-- info: 'CompressWrapSpec.compressionCert_compressWrap_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressionCert_compressWrap_bls12381

/-- info: 'CompressWrapSpec.compressionCert_compressWrap_source_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressWrapSpec.compressionCert_compressWrap_source_accepted

end AxiomFences

end CompressWrapSpec

