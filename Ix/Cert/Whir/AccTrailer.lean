import Ix.Address.B2M16
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.Whir.BoundVerifier

/-! # Ix 0.7 WHIR ACC `.ix.cert` & `.ixffi` Trailer Spec, Verifier & Proofs (`Ix.Cert.Whir.AccTrailer`)

Implements the pure-Lean, zero-FFI, Mathlib-free **Argument-Carrying Code (ACC)** trailer
formats and Option D2 v2 `CertiWHIR` (`F9 04` `< 512,000 B` Transparent / `F9 05` `< 560,000 B`
ZOOK MSB ZK) verifiers for Ix 0.7:

1. **`.ix.cert` WHIR ACC mode (`[0xE9, 0x24, 0x00, 0x06]`, `Ix.TagRegistry.ObjectTag.ixCertWhirAcc`):**
   - Binds canonical `B2M16` statement
     `(binaryCoreB2M16, sourceRootB2M16, compilerProfileTag, seccompPolicy, abiTag)`
     via domain-separated `B2M16("IX-CERT-WHIR-ACC-STMT-V1\x00" ++ encodeStmt)` and
     canonical `W = 20` narrow claims row (`busCode = 0x43455254`).
   - Attaches a bound Option D2 v2 `CertiWHIR` proof verified fail-closed via
     `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` (`requirePinnedVk := true`,
     strict mode cap `< 512,000 B` / `< 560,000 B`, exact `vkDigest`, exact `claimDigest64`,
     exact mode parity, rejecting retired `v6` and unbound `v1` stubs), replacing full-compiler
     PCC replay with `O(1)` `< 5 ms` ACC verification while keeping PCC `E9 09` as explicit
     legacy/bootstrap mode.
2. **`.ixffi` WHIR ACC mode (`[0xE9, 0x25, 0x00, 0x06]`, `Ix.TagRegistry.ObjectTag.ixFfiWhirAcc`):**
   - Binds canonical `B2M16` statement
     `(ffiExportDigest, abiSignatureDigest, sandboxManifestDigest, coreBinaryB2M16)`
     via domain-separated `B2M16("IX-FFI-WHIR-ACC-STMT-V1\x00" ++ encodeStmt)` and
     canonical `W = 20` narrow claims row (`busCode = 0x46464900`).
   - Verified fail-closed via `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`.

Wire layout is **byte-for-byte identical** to `IxCC.Exe.Cert.WhirAcc`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.AccTrailer

open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.TagRegistry
open Ix.Crypto.Blake2b512 (Digest64)

/-! ## 1. Wire Constants & Domain Separators -/

/-- Four-byte versioned magic for `.ix.cert` WHIR ACC (`[0xE9, 0x24, 0x00, 0x06]`). -/
def ixCertWhirAccMagicList : List UInt8 := [0xE9, 0x24, 0x00, 0x06]

/-- Four-byte versioned magic for `.ixffi` WHIR ACC (`[0xE9, 0x25, 0x00, 0x06]`). -/
def ixFfiWhirAccMagicList : List UInt8 := [0xE9, 0x25, 0x00, 0x06]

def ixCertWhirAccMagic : ByteArray := ByteArray.mk ixCertWhirAccMagicList.toArray
def ixFfiWhirAccMagic : ByteArray := ByteArray.mk ixFfiWhirAccMagicList.toArray

/-- Domain-separated `W = 20` Option D2 bus code for `.ix.cert` WHIR ACC (`"CERT"`). -/
def IX_CERT_ACC_WHIR_BUS_CODE : UInt64 := 0x43455254

/-- Domain-separated `W = 20` Option D2 bus code for `.ixffi` WHIR ACC (`"FFI\0"`). -/
def IX_FFI_ACC_WHIR_BUS_CODE : UInt64 := 0x46464900

/-- Domain prefix for `.ix.cert` WHIR ACC canonical `B2M16` statement hashing. -/
def ixCertAccStmtDomain : List UInt8 := "IX-CERT-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList

/-- Domain prefix for `.ixffi` WHIR ACC canonical `B2M16` statement hashing. -/
def ixFfiAccStmtDomain : List UInt8 := "IX-FFI-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList

/-- Exclusive upper bound for 64-bit wire lengths. -/
def accU64Limit : Nat := 2 ^ 64

/-- True iff `bytes` begins with the 4-byte `.ix.cert` WHIR ACC prefix `[0xE9, 0x24, 0x00, 0x06]`. -/
def isIxCertWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 4 == ixCertWhirAccMagicList

/-- True iff `bytes` begins with the 4-byte `.ixffi` WHIR ACC prefix `[0xE9, 0x25, 0x00, 0x06]`. -/
def isIxFfiWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 4 == ixFfiWhirAccMagicList

/-! ## 2. Core Data Structures -/

/-- Option D2 v2 `CertiWHIR` proof mode carried by a WHIR ACC trailer. -/
inductive AccProofMode where
  /-- Transparent `F9 04 00 06` (`< 512,000 B`). -/
  | transparentF904
  /-- Zero-Knowledge `F9 05 00 06` (`< 560,000 B`, ZOOK MSB). -/
  | zkF905
  deriving BEq, DecidableEq, Repr, Inhabited

namespace AccProofMode

def toUInt8 : AccProofMode → UInt8
  | .transparentF904 => 0x04
  | .zkF905          => 0x05

def ofUInt8? : UInt8 → Option AccProofMode
  | 0x04 => some .transparentF904
  | 0x05 => some .zkF905
  | _    => none

def isZk : AccProofMode → Bool
  | .transparentF904 => false
  | .zkF905          => true

def maxEnvelopeBytes (m : AccProofMode) : Nat :=
  whirMaxEnvelopeBytesForMode m.isZk

theorem ofUInt8?_toUInt8 (m : AccProofMode) : ofUInt8? m.toUInt8 = some m := by
  cases m <;> rfl

end AccProofMode

/-- Runtime seccomp & stack envelope policy bound into a `.ix.cert` WHIR ACC statement. -/
structure SeccompPolicySpec where
  seccompEnabled     : Bool := true
  allowedSyscallMask : UInt64 := 0
  maxStackBytes      : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical `.ix.cert` WHIR ACC statement (`153 B`) binding binary core, source root,
compiler profile, seccomp policy, and ABI tag. -/
structure IxCertAccStatement where
  binaryCoreB2M16    : ByteArray
  sourceRootB2M16    : ByteArray
  compilerProfileTag : UInt32
  seccompPolicy      : SeccompPolicySpec
  abiTag             : UInt32
  deriving BEq, DecidableEq, Inhabited

def IxCertAccStatement.wf (s : IxCertAccStatement) : Prop :=
  s.binaryCoreB2M16.size = 64 ∧
  s.sourceRootB2M16.size = 64

/-- Self-contained `.ix.cert` WHIR ACC trailer (`[0xE9, 0x24, 0x00, 0x06]`). -/
structure IxCertAccTrailer where
  proofMode        : AccProofMode
  pinnedVkDigest64 : ByteArray
  statement        : IxCertAccStatement
  whirEnvelope     : ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Check that `env` carries the exact 4-byte `F9 04 00 06` / `F9 05 00 06` Option D2 v2
envelope prefix (`envelopeVersion = 2`) matching `mode`, is strictly under the mode byte cap,
and is not a retired `v6` or unbound `v1` stub. -/
def whirEnvelopePrefixOk (mode : AccProofMode) (env : ByteArray) : Bool :=
  let expTag1 : UInt8 := if mode.isZk then 0x05 else 0x04
  !isRetiredV6ProofTag env &&
  !isWhirV1EnvelopePrefix env &&
  decide (whirHeaderV2Len ≤ env.size) &&
  decide (env.size < mode.maxEnvelopeBytes) &&
  env.data.toList.take 4 == [0xF9, expTag1, 0x00, 0x06] &&
  env.data.toList[11]? == some whirEnvelopeVersionV2

def IxCertAccTrailer.wf (t : IxCertAccTrailer) : Prop :=
  t.pinnedVkDigest64.size = 64 ∧
  t.statement.wf ∧
  t.whirEnvelope.size < accU64Limit ∧
  whirEnvelopePrefixOk t.proofMode t.whirEnvelope = true

/-- Canonical `.ixffi` WHIR ACC statement (`256 B`) binding FFI export digest, ABI signature
digest, sandbox manifest digest, and core binary `B2M16`. -/
structure IxFfiAccStatement where
  ffiExportDigest       : ByteArray
  abiSignatureDigest    : ByteArray
  sandboxManifestDigest : ByteArray
  coreBinaryB2M16       : ByteArray
  deriving BEq, DecidableEq, Inhabited

def IxFfiAccStatement.wf (s : IxFfiAccStatement) : Prop :=
  s.ffiExportDigest.size = 64 ∧
  s.abiSignatureDigest.size = 64 ∧
  s.sandboxManifestDigest.size = 64 ∧
  s.coreBinaryB2M16.size = 64

/-- Self-contained `.ixffi` WHIR ACC trailer (`[0xE9, 0x25, 0x00, 0x06]`). -/
structure IxFfiAccTrailer where
  proofMode        : AccProofMode
  pinnedVkDigest64 : ByteArray
  statement        : IxFfiAccStatement
  whirEnvelope     : ByteArray
  deriving BEq, DecidableEq, Inhabited

def IxFfiAccTrailer.wf (t : IxFfiAccTrailer) : Prop :=
  t.pinnedVkDigest64.size = 64 ∧
  t.statement.wf ∧
  t.whirEnvelope.size < accU64Limit ∧
  whirEnvelopePrefixOk t.proofMode t.whirEnvelope = true

/-! ## 3. Canonical Binary List Codecs & Exact Round-Trip Lemmas -/

def encBool (b : Bool) : List UInt8 := [if b then 1 else 0]

def decBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _         => none

def encU32LE (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
    some (UInt32.ofNat n, rest)
  | _ => none

def encU64LE (v : UInt64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n :=
      b0.toNat +
      b1.toNat * 256 +
      b2.toNat * 65536 +
      b3.toNat * 16777216 +
      b4.toNat * 4294967296 +
      b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 +
      b7.toNat * 72057594037927936
    some (UInt64.ofNat n, rest)
  | _ => none

def decFixedBytes (n : Nat) (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  if bs.length < n then none
  else some (ByteArray.mk (bs.take n).toArray, bs.drop n)

def encLenPrefixedBytes (b : ByteArray) : List UInt8 :=
  encU64LE (UInt64.ofNat b.size) ++ b.data.toList

def decLenPrefixedBytes (bs : List UInt8) : Option (ByteArray × List UInt8) := do
  let (len, r1) ← decU64LE bs
  decFixedBytes len.toNat r1

private theorem decBool_encBool (b : Bool) (rest : List UInt8) :
    decBool (encBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

private theorem u8_ofNat_toNat_mod (n : Nat) : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
  simp [UInt8.toNat, UInt8.ofNat, Nat.mod_eq_of_lt (Nat.mod_lt n (by decide : 0 < 256))]

private theorem decU32LE_encU32LE (v : UInt32) (rest : List UInt8) :
    decU32LE (encU32LE v ++ rest) = some (v, rest) := by
  have hv : v.toNat < 2 ^ 32 := v.toBitVec.isLt
  unfold encU32LE decU32LE
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true,
    u8_ofNat_toNat_mod]
  have h : v.toNat % 256 + v.toNat / 256 % 256 * 256 +
      v.toNat / 65536 % 256 * 65536 + v.toNat / 16777216 % 256 * 16777216 = v.toNat := by omega
  rw [h, UInt32.ofNat_toNat]

private theorem decU64LE_encU64LE (v : UInt64) (rest : List UInt8) :
    decU64LE (encU64LE v ++ rest) = some (v, rest) := by
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  unfold encU64LE decU64LE
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true,
    u8_ofNat_toNat_mod]
  have h : v.toNat % 256 + v.toNat / 256 % 256 * 256 +
      v.toNat / 65536 % 256 * 65536 + v.toNat / 16777216 % 256 * 16777216 +
      v.toNat / 4294967296 % 256 * 4294967296 +
      v.toNat / 1099511627776 % 256 * 1099511627776 +
      v.toNat / 281474976710656 % 256 * 281474976710656 +
      v.toNat / 72057594037927936 % 256 * 72057594037927936 = v.toNat := by omega
  rw [h, UInt64.ofNat_toNat]

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b := by
  cases a; cases b
  congr 1
  exact Array.toList_inj.mp h

private theorem decFixedBytes_append (b : ByteArray) (n : Nat) (h : b.size = n)
    (rest : List UInt8) :
    decFixedBytes n (b.data.toList ++ rest) = some (b, rest) := by
  have hlen : b.data.toList.length = n := by rw [Array.length_toList]; exact h
  subst hlen
  unfold decFixedBytes
  have hnotlt : ¬(b.data.toList ++ rest).length < b.data.toList.length := by
    rw [List.length_append]; omega
  simp only [hnotlt, ↓reduceIte, Option.some.injEq]
  refine Prod.ext ?_ ?_
  · apply byteArray_ext_toList
    simp
  · simp

private theorem optBind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

private theorem decLenPrefixedBytes_encLenPrefixedBytes (b : ByteArray)
    (hsz : b.size < accU64Limit) (rest : List UInt8) :
    decLenPrefixedBytes (encLenPrefixedBytes b ++ rest) = some (b, rest) := by
  unfold decLenPrefixedBytes encLenPrefixedBytes
  rw [List.append_assoc, decU64LE_encU64LE, optBind_some]
  dsimp only
  have hnat : (UInt64.ofNat b.size).toNat = b.size := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  rw [hnat]
  exact decFixedBytes_append b b.size rfl rest

/-! ## 4. Canonical `B2M16` Statements & Option D2 Narrow Claims Encoding -/

def encodeSeccompPolicyList (p : SeccompPolicySpec) : List UInt8 :=
  encBool p.seccompEnabled ++ encU64LE p.allowedSyscallMask ++ encU64LE p.maxStackBytes

def decodeSeccompPolicyList (bs : List UInt8) : Option (SeccompPolicySpec × List UInt8) := do
  let (seccompEnabled, r1) ← decBool bs
  let (allowedSyscallMask, r2) ← decU64LE r1
  let (maxStackBytes, r3) ← decU64LE r2
  return ({ seccompEnabled, allowedSyscallMask, maxStackBytes }, r3)

def encodeIxCertAccStatementList (s : IxCertAccStatement) : List UInt8 :=
  s.binaryCoreB2M16.data.toList ++
  s.sourceRootB2M16.data.toList ++
  encU32LE s.compilerProfileTag ++
  encodeSeccompPolicyList s.seccompPolicy ++
  encU32LE s.abiTag

def decodeIxCertAccStatementList (bs : List UInt8) : Option (IxCertAccStatement × List UInt8) := do
  let (binaryCoreB2M16, r1) ← decFixedBytes 64 bs
  let (sourceRootB2M16, r2) ← decFixedBytes 64 r1
  let (compilerProfileTag, r3) ← decU32LE r2
  let (seccompPolicy, r4) ← decodeSeccompPolicyList r3
  let (abiTag, r5) ← decU32LE r4
  return ({ binaryCoreB2M16, sourceRootB2M16, compilerProfileTag, seccompPolicy, abiTag }, r5)

/-- Canonical 64-byte `B2M16` digest binding `(binaryCoreB2M16, sourceRootB2M16,
compilerProfileTag, seccompPolicy, abiTag)`. -/
def ixCertAccStatementDigest64 (s : IxCertAccStatement) : ByteArray :=
  (Ix.Address.B2M16.root (ByteArray.mk (ixCertAccStmtDomain ++ encodeIxCertAccStatementList s).toArray)).toBytes

/-- Canonical `176 B` `W = 20` Option D2 narrow claims encoding for `.ix.cert` WHIR ACC. -/
def ixCertAccClaimsBytes (s : IxCertAccStatement) : Except String ByteArray :=
  narrowClaimsBytesOfDigest64 IX_CERT_ACC_WHIR_BUS_CODE (ixCertAccStatementDigest64 s)

def encodeIxFfiAccStatementList (s : IxFfiAccStatement) : List UInt8 :=
  s.ffiExportDigest.data.toList ++
  s.abiSignatureDigest.data.toList ++
  s.sandboxManifestDigest.data.toList ++
  s.coreBinaryB2M16.data.toList

def decodeIxFfiAccStatementList (bs : List UInt8) : Option (IxFfiAccStatement × List UInt8) := do
  let (ffiExportDigest, r1) ← decFixedBytes 64 bs
  let (abiSignatureDigest, r2) ← decFixedBytes 64 r1
  let (sandboxManifestDigest, r3) ← decFixedBytes 64 r2
  let (coreBinaryB2M16, r4) ← decFixedBytes 64 r3
  return ({ ffiExportDigest, abiSignatureDigest, sandboxManifestDigest, coreBinaryB2M16 }, r4)

/-- Canonical 64-byte `B2M16` digest binding `(ffiExportDigest, abiSignatureDigest,
sandboxManifestDigest, coreBinaryB2M16)`. -/
def ixFfiAccStatementDigest64 (s : IxFfiAccStatement) : ByteArray :=
  (Ix.Address.B2M16.root (ByteArray.mk (ixFfiAccStmtDomain ++ encodeIxFfiAccStatementList s).toArray)).toBytes

/-- Canonical `176 B` `W = 20` Option D2 narrow claims encoding for `.ixffi` WHIR ACC. -/
def ixFfiAccClaimsBytes (s : IxFfiAccStatement) : Except String ByteArray :=
  narrowClaimsBytesOfDigest64 IX_FFI_ACC_WHIR_BUS_CODE (ixFfiAccStatementDigest64 s)

/-! ## 5. `.ix.cert` & `.ixffi` WHIR ACC Trailer Encoders / Fail-Closed Decoders -/

def encodeIxCertAccTrailerList (t : IxCertAccTrailer) : List UInt8 :=
  ixCertWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxCertAccStatementList t.statement ++
  encLenPrefixedBytes t.whirEnvelope

/-- Canonical binary encoding of a `.ix.cert` WHIR ACC trailer (`[0xE9, 0x24, 0x00, 0x06]`). -/
def encodeIxCertAccTrailer (t : IxCertAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxCertAccTrailerList t).toArray

private def parseIxCertAccBody (proofMode : AccProofMode) (rest : List UInt8) :
    Option (IxCertAccTrailer × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxCertAccStatementList r1
  let (whirEnvelope, r3) ← decLenPrefixedBytes r2
  pure ({ proofMode, pinnedVkDigest64, statement, whirEnvelope }, r3)

/-- Fail-closed decoder for `.ix.cert` WHIR ACC trailers (`[0xE9, 0x24, 0x00, 0x06]`):
rejects bad magic/version, PCC `E9 09`, `.ixffi` `E9 17`/`E9 25`, retired `v6`, unbound `v1`,
invalid mode, oversized proof, truncation, and trailing bytes. -/
def decodeIxCertAccTrailer (bytes : ByteArray) : Except String IxCertAccTrailer :=
  match bytes.data.toList with
  | 0xE9 :: 0x24 :: 0x00 :: 0x06 :: modeByte :: rest =>
    match AccProofMode.ofUInt8? modeByte with
    | none => .error "ix.cert WHIR ACC: invalid proofMode byte (expected 0x04 F9 04 or 0x05 F9 05)"
    | some proofMode =>
      match parseIxCertAccBody proofMode rest with
      | none => .error "ix.cert WHIR ACC: truncated trailer payload"
      | some (t, []) =>
        if !whirEnvelopePrefixOk t.proofMode t.whirEnvelope then
          .error "ix.cert WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched Option D2 v2 WHIR envelope"
        else
          .ok t
      | some (_, _ :: _) => .error "ix.cert WHIR ACC: trailing bytes after WHIR envelope"
  | _ => .error "ix.cert WHIR ACC: bad magic/version (expected [0xE9, 0x24, 0x00, 0x06])"

def encodeIxFfiAccTrailerList (t : IxFfiAccTrailer) : List UInt8 :=
  ixFfiWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxFfiAccStatementList t.statement ++
  encLenPrefixedBytes t.whirEnvelope

/-- Canonical binary encoding of a `.ixffi` WHIR ACC trailer (`[0xE9, 0x25, 0x00, 0x06]`). -/
def encodeIxFfiAccTrailer (t : IxFfiAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxFfiAccTrailerList t).toArray

private def parseIxFfiAccBody (proofMode : AccProofMode) (rest : List UInt8) :
    Option (IxFfiAccTrailer × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxFfiAccStatementList r1
  let (whirEnvelope, r3) ← decLenPrefixedBytes r2
  pure ({ proofMode, pinnedVkDigest64, statement, whirEnvelope }, r3)

/-- Fail-closed decoder for `.ixffi` WHIR ACC trailers (`[0xE9, 0x25, 0x00, 0x06]`):
rejects bad magic/version, PCC `E9 09`, legacy `.ixffi` `E9 17`, `.ix.cert` ACC `E9 24`,
retired `v6`, unbound `v1`, invalid mode, oversized proof, truncation, and trailing bytes. -/
def decodeIxFfiAccTrailer (bytes : ByteArray) : Except String IxFfiAccTrailer :=
  match bytes.data.toList with
  | 0xE9 :: 0x25 :: 0x00 :: 0x06 :: modeByte :: rest =>
    match AccProofMode.ofUInt8? modeByte with
    | none => .error "ixffi WHIR ACC: invalid proofMode byte (expected 0x04 F9 04 or 0x05 F9 05)"
    | some proofMode =>
      match parseIxFfiAccBody proofMode rest with
      | none => .error "ixffi WHIR ACC: truncated trailer payload"
      | some (t, []) =>
        if !whirEnvelopePrefixOk t.proofMode t.whirEnvelope then
          .error "ixffi WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched Option D2 v2 WHIR envelope"
        else
          .ok t
      | some (_, _ :: _) => .error "ixffi WHIR ACC: trailing bytes after WHIR envelope"
  | _ => .error "ixffi WHIR ACC: bad magic/version (expected [0xE9, 0x25, 0x00, 0x06])"

/-! ## 6. Fail-Closed Production ACC Verifiers Wired onto `BoundVerifier` -/

/-- Admission policy for `.ix.cert` WHIR ACC (`#1`) verification. -/
structure IxCertAccPolicy where
  requireZk               : Bool := false
  requireSeccomp          : Bool := true
  allowedSyscallMask      : UInt64 := 0xFFFFFFFFFFFFFFFF
  maxStackBytes           : UInt64 := 0xFFFFFFFFFFFFFFFF
  expectedSourceRoot?     : Option ByteArray := none
  expectedCompilerProfile?: Option UInt32 := none
  expectedAbiTag?         : Option UInt32 := none
  expectedPinnedVk?       : Option ByteArray := none
  deriving BEq, DecidableEq, Inhabited

/-- Verified output of `verifyIxCertAccWith` / `verifyIxCertAcc`. -/
structure VerifiedIxCertAcc where
  trailer           : IxCertAccTrailer
  statementDigest64 : ByteArray
  verifiedWhir      : VerifiedWhirV2Envelope

/-- Admission policy for `.ixffi` WHIR ACC (`#2`) verification. -/
structure IxFfiAccPolicy where
  requireZk                : Bool := false
  expectedFfiExport?       : Option ByteArray := none
  expectedAbiSignature?    : Option ByteArray := none
  expectedSandboxManifest? : Option ByteArray := none
  expectedPinnedVk?        : Option ByteArray := none
  deriving BEq, DecidableEq, Inhabited

/-- Verified output of `verifyIxFfiAccWith` / `verifyIxFfiAcc`. -/
structure VerifiedIxFfiAcc where
  trailer           : IxFfiAccTrailer
  statementDigest64 : ByteArray
  verifiedWhir      : VerifiedWhirV2Envelope

private def checkOptEq {α : Type} [BEq α] (actual : α) (expected? : Option α) (msg : String) :
    Except String Unit :=
  match expected? with
  | none => .ok ()
  | some exp => if actual != exp then .error msg else .ok ()

/-- Parameterized pure-Lean zero-FFI `.ix.cert` WHIR ACC verifier (`#1`):
1. Decodes `IxCertAccTrailer` (`[0xE9, 0x24, 0x00, 0x06]`) fail-closed;
2. Computes `B2M16(binaryCoreBytes)` and rejects any 1-bit binary tamper (`binaryCoreB2M16`);
3. Enforces `IxCertAccPolicy` (`requireZk`, `requireSeccomp`, `allowedSyscallMask`, `maxStackBytes`,
   optional `sourceRootB2M16`, `compilerProfileTag`, `abiTag`, `pinnedVkDigest64`);
4. Encodes the canonical `B2M16` statement digest into `ixCertAccClaimsBytes`;
5. Runs `verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope true`
   (`requirePinnedVk := true`) and enforces exact mode match (`verifiedWhir.header.zk == trailer.proofMode.isZk`). -/
def verifyIxCertAccWith (backend : BoundHop4Backend)
    (trailerBytes binaryCoreBytes : ByteArray) (policy : IxCertAccPolicy := {}) :
    Except String VerifiedIxCertAcc := do
  let trailer ← decodeIxCertAccTrailer trailerBytes
  let actualCoreRoot := (Ix.Address.B2M16.root binaryCoreBytes).toBytes
  if actualCoreRoot != trailer.statement.binaryCoreB2M16 then
    throw "ix.cert WHIR ACC: binaryCoreB2M16 does not match B2M16(binaryCoreBytes)"
  if policy.requireZk && !trailer.proofMode.isZk then
    throw "ix.cert WHIR ACC: policy requires F9 05 ZK proof mode"
  if policy.requireSeccomp && !trailer.statement.seccompPolicy.seccompEnabled then
    throw "ix.cert WHIR ACC: policy requires seccompEnabled = true"
  if (trailer.statement.seccompPolicy.allowedSyscallMask &&& (~~~policy.allowedSyscallMask)) != 0 then
    throw "ix.cert WHIR ACC: allowedSyscallMask exceeds policy allowlist"
  if trailer.statement.seccompPolicy.maxStackBytes > policy.maxStackBytes then
    throw "ix.cert WHIR ACC: maxStackBytes exceeds policy ceiling"
  checkOptEq trailer.statement.sourceRootB2M16 policy.expectedSourceRoot?
    "ix.cert WHIR ACC: sourceRootB2M16 does not match expected source root"
  checkOptEq trailer.statement.compilerProfileTag policy.expectedCompilerProfile?
    "ix.cert WHIR ACC: compilerProfileTag does not match policy"
  checkOptEq trailer.statement.abiTag policy.expectedAbiTag?
    "ix.cert WHIR ACC: abiTag does not match policy"
  checkOptEq trailer.pinnedVkDigest64 policy.expectedPinnedVk?
    "ix.cert WHIR ACC: pinnedVkDigest64 does not match expected pinned VK"
  let stmtDig := ixCertAccStatementDigest64 trailer.statement
  let claimsBytes ← ixCertAccClaimsBytes trailer.statement
  let verifiedWhir ← verifyBoundWhirEnvelopeV2With backend
    trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope (requirePinnedVk := true)
  if verifiedWhir.header.zk != trailer.proofMode.isZk then
    throw "ix.cert WHIR ACC: verified WHIR envelope mode disagrees with trailer proofMode"
  pure { trailer, statementDigest64 := stmtDig, verifiedWhir }

/-- Production pure-Lean zero-FFI `.ix.cert` WHIR ACC verifier (`#1`), wired directly onto
`defaultBoundHop4Backend` (`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`). -/
def verifyIxCertAcc (trailerBytes binaryCoreBytes : ByteArray)
    (policy : IxCertAccPolicy := {}) : Except String VerifiedIxCertAcc :=
  verifyIxCertAccWith defaultBoundHop4Backend trailerBytes binaryCoreBytes policy

/-- Parameterized pure-Lean zero-FFI `.ixffi` WHIR ACC verifier (`#2`):
1. Decodes `IxFfiAccTrailer` (`[0xE9, 0x25, 0x00, 0x06]`) fail-closed;
2. Computes `B2M16(coreBinaryBytes)` and rejects any 1-bit FFI binary tamper (`coreBinaryB2M16`);
3. Enforces `IxFfiAccPolicy` (`requireZk`, optional `ffiExportDigest`, `abiSignatureDigest`,
   `sandboxManifestDigest`, `pinnedVkDigest64`);
4. Encodes the canonical `B2M16` FFI statement digest into `ixFfiAccClaimsBytes`;
5. Runs `verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope true`
   (`requirePinnedVk := true`) and enforces exact mode match (`verifiedWhir.header.zk == trailer.proofMode.isZk`). -/
def verifyIxFfiAccWith (backend : BoundHop4Backend)
    (trailerBytes coreBinaryBytes : ByteArray) (policy : IxFfiAccPolicy := {}) :
    Except String VerifiedIxFfiAcc := do
  let trailer ← decodeIxFfiAccTrailer trailerBytes
  let actualCoreRoot := (Ix.Address.B2M16.root coreBinaryBytes).toBytes
  if actualCoreRoot != trailer.statement.coreBinaryB2M16 then
    throw "ixffi WHIR ACC: coreBinaryB2M16 does not match B2M16(coreBinaryBytes)"
  if policy.requireZk && !trailer.proofMode.isZk then
    throw "ixffi WHIR ACC: policy requires F9 05 ZK proof mode"
  checkOptEq trailer.statement.ffiExportDigest policy.expectedFfiExport?
    "ixffi WHIR ACC: ffiExportDigest does not match policy"
  checkOptEq trailer.statement.abiSignatureDigest policy.expectedAbiSignature?
    "ixffi WHIR ACC: abiSignatureDigest does not match policy"
  checkOptEq trailer.statement.sandboxManifestDigest policy.expectedSandboxManifest?
    "ixffi WHIR ACC: sandboxManifestDigest does not match policy"
  checkOptEq trailer.pinnedVkDigest64 policy.expectedPinnedVk?
    "ixffi WHIR ACC: pinnedVkDigest64 does not match expected pinned VK"
  let stmtDig := ixFfiAccStatementDigest64 trailer.statement
  let claimsBytes ← ixFfiAccClaimsBytes trailer.statement
  let verifiedWhir ← verifyBoundWhirEnvelopeV2With backend
    trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope (requirePinnedVk := true)
  if verifiedWhir.header.zk != trailer.proofMode.isZk then
    throw "ixffi WHIR ACC: verified WHIR envelope mode disagrees with trailer proofMode"
  pure { trailer, statementDigest64 := stmtDig, verifiedWhir }

/-- Production pure-Lean zero-FFI `.ixffi` WHIR ACC verifier (`#2`), wired directly onto
`defaultBoundHop4Backend` (`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`). -/
def verifyIxFfiAcc (trailerBytes coreBinaryBytes : ByteArray)
    (policy : IxFfiAccPolicy := {}) : Except String VerifiedIxFfiAcc :=
  verifyIxFfiAccWith defaultBoundHop4Backend trailerBytes coreBinaryBytes policy

/-! ## 7. Formal Theorems (Zero `sorry`, Standard Axioms Only) -/

private theorem decodeSeccompPolicyList_encode (p : SeccompPolicySpec) (rest : List UInt8) :
    decodeSeccompPolicyList (encodeSeccompPolicyList p ++ rest) = some (p, rest) := by
  unfold decodeSeccompPolicyList encodeSeccompPolicyList
  simp only [List.append_assoc]
  rw [decBool_encBool, optBind_some]; dsimp only
  rw [decU64LE_encU64LE, optBind_some]; dsimp only
  rw [decU64LE_encU64LE, optBind_some]; rfl

private theorem decodeIxCertAccStatementList_encode (s : IxCertAccStatement)
    (hwf : s.wf) (rest : List UInt8) :
    decodeIxCertAccStatementList (encodeIxCertAccStatementList s ++ rest) = some (s, rest) := by
  rcases hwf with ⟨h1, h2⟩
  unfold decodeIxCertAccStatementList encodeIxCertAccStatementList
  simp only [List.append_assoc]
  rw [decFixedBytes_append _ 64 h1, optBind_some]; dsimp only
  rw [decFixedBytes_append _ 64 h2, optBind_some]; dsimp only
  rw [decU32LE_encU32LE, optBind_some]; dsimp only
  rw [decodeSeccompPolicyList_encode, optBind_some]; dsimp only
  rw [decU32LE_encU32LE, optBind_some]; rfl

private theorem decodeIxFfiAccStatementList_encode (s : IxFfiAccStatement)
    (hwf : s.wf) (rest : List UInt8) :
    decodeIxFfiAccStatementList (encodeIxFfiAccStatementList s ++ rest) = some (s, rest) := by
  rcases hwf with ⟨h1, h2, h3, h4⟩
  unfold decodeIxFfiAccStatementList encodeIxFfiAccStatementList
  simp only [List.append_assoc]
  rw [decFixedBytes_append _ 64 h1, optBind_some]; dsimp only
  rw [decFixedBytes_append _ 64 h2, optBind_some]; dsimp only
  rw [decFixedBytes_append _ 64 h3, optBind_some]; dsimp only
  rw [decFixedBytes_append _ 64 h4, optBind_some]; rfl

private theorem parseIxCertAccBody_encode (t : IxCertAccTrailer) (hwf : t.wf) :
    parseIxCertAccBody t.proofMode
      (t.pinnedVkDigest64.data.toList ++ (encodeIxCertAccStatementList t.statement ++
        encLenPrefixedBytes t.whirEnvelope)) = some (t, []) := by
  rcases hwf with ⟨hvk, hst, hsz, _⟩
  unfold parseIxCertAccBody
  rw [decFixedBytes_append _ 64 hvk, optBind_some]; dsimp only
  rw [decodeIxCertAccStatementList_encode _ hst, optBind_some]; dsimp only
  have hl := decLenPrefixedBytes_encLenPrefixedBytes t.whirEnvelope hsz []
  rw [List.append_nil] at hl
  rw [hl, optBind_some]; rfl

/-- **Theorem 1 (`decodeIxCertAccTrailer_encodeIxCertAccTrailer`):**
Exact canonical codec round-trip for every well-formed `.ix.cert` WHIR ACC trailer. -/
theorem decodeIxCertAccTrailer_encodeIxCertAccTrailer (t : IxCertAccTrailer) (hwf : t.wf) :
    decodeIxCertAccTrailer (encodeIxCertAccTrailer t) = .ok t := by
  have hpref := hwf.2.2.2
  have hbody := parseIxCertAccBody_encode t hwf
  unfold decodeIxCertAccTrailer encodeIxCertAccTrailer encodeIxCertAccTrailerList ixCertWhirAccMagicList
  simp only [List.append_assoc, List.cons_append, List.nil_append, AccProofMode.ofUInt8?_toUInt8]
  rw [hbody]
  simp [hpref]

/-- **Theorem 2 (`encodeIxCertAccTrailer_injective`):**
Canonical `.ix.cert` WHIR ACC wire encoding is strictly injective on well-formed trailers. -/
theorem encodeIxCertAccTrailer_injective {t1 t2 : IxCertAccTrailer}
    (h1 : t1.wf) (h2 : t2.wf)
    (heq : encodeIxCertAccTrailer t1 = encodeIxCertAccTrailer t2) : t1 = t2 := by
  have d1 := decodeIxCertAccTrailer_encodeIxCertAccTrailer t1 h1
  have d2 := decodeIxCertAccTrailer_encodeIxCertAccTrailer t2 h2
  rw [heq] at d1
  rw [d1] at d2
  exact Except.ok.inj d2

private theorem parseIxFfiAccBody_encode (t : IxFfiAccTrailer) (hwf : t.wf) :
    parseIxFfiAccBody t.proofMode
      (t.pinnedVkDigest64.data.toList ++ (encodeIxFfiAccStatementList t.statement ++
        encLenPrefixedBytes t.whirEnvelope)) = some (t, []) := by
  rcases hwf with ⟨hvk, hst, hsz, _⟩
  unfold parseIxFfiAccBody
  rw [decFixedBytes_append _ 64 hvk, optBind_some]; dsimp only
  rw [decodeIxFfiAccStatementList_encode _ hst, optBind_some]; dsimp only
  have hl := decLenPrefixedBytes_encLenPrefixedBytes t.whirEnvelope hsz []
  rw [List.append_nil] at hl
  rw [hl, optBind_some]; rfl

/-- **Theorem 3 (`decodeIxFfiAccTrailer_encodeIxFfiAccTrailer`):**
Exact canonical codec round-trip for every well-formed `.ixffi` WHIR ACC trailer. -/
theorem decodeIxFfiAccTrailer_encodeIxFfiAccTrailer (t : IxFfiAccTrailer) (hwf : t.wf) :
    decodeIxFfiAccTrailer (encodeIxFfiAccTrailer t) = .ok t := by
  have hpref := hwf.2.2.2
  have hbody := parseIxFfiAccBody_encode t hwf
  unfold decodeIxFfiAccTrailer encodeIxFfiAccTrailer encodeIxFfiAccTrailerList ixFfiWhirAccMagicList
  simp only [List.append_assoc, List.cons_append, List.nil_append, AccProofMode.ofUInt8?_toUInt8]
  rw [hbody]
  simp [hpref]

/-- **Theorem 4 (`encodeIxFfiAccTrailer_injective`):**
Canonical `.ixffi` WHIR ACC wire encoding is strictly injective on well-formed trailers. -/
theorem encodeIxFfiAccTrailer_injective {t1 t2 : IxFfiAccTrailer}
    (h1 : t1.wf) (h2 : t2.wf)
    (heq : encodeIxFfiAccTrailer t1 = encodeIxFfiAccTrailer t2) : t1 = t2 := by
  have d1 := decodeIxFfiAccTrailer_encodeIxFfiAccTrailer t1 h1
  have d2 := decodeIxFfiAccTrailer_encodeIxFfiAccTrailer t2 h2
  rw [heq] at d1
  rw [d1] at d2
  exact Except.ok.inj d2

/-- **Theorem 5 (`accTrailer_prefix_disjoint`):**
WHIR ACC `.ix.cert` (`E9 24 00 06`) and `.ixffi` (`E9 25 00 06`) trailers are registered in
`Ix.TagRegistry`, strictly pairwise disjoint, and cannot alias PCC `.ix.cert` (`E9 09`),
legacy `.ixffi` (`E9 17`), retired Protocol `v6` (`IXSTARK6\0`/`IXAIUR2\0`/`IXAGGR2\0`/
`F8 00 00 06`), or unbound `v1` WHIR stubs (`F9 04`/`F9 05`). -/
theorem accTrailer_prefix_disjoint :
    (∀ (tc : IxCertAccTrailer) (tf : IxFfiAccTrailer),
      encodeIxCertAccTrailer tc ≠ encodeIxFfiAccTrailer tf ∧
      (decodeIxFfiAccTrailer (encodeIxCertAccTrailer tc)).isOk = false ∧
      (decodeIxCertAccTrailer (encodeIxFfiAccTrailer tf)).isOk = false) ∧
    (∀ (bs : ByteArray),
      (bs.data.toList.take 2 = [0xE9, 0x09] ∨
       bs.data.toList.take 2 = [0xE9, 0x17] ∨
       isRetiredV6ProofTag bs = true ∨
       isWhirV1EnvelopePrefix bs = true) →
      (decodeIxCertAccTrailer bs).isOk = false ∧
      (decodeIxFfiAccTrailer bs).isOk = false) ∧
    (∀ tc : IxCertAccTrailer,
      peekHeaderProduction (encodeIxCertAccTrailer tc) =
        .ok ⟨.ixCertWhirAcc, some IxVersion.current, 4, none⟩) ∧
    (∀ tf : IxFfiAccTrailer,
      peekHeaderProduction (encodeIxFfiAccTrailer tf) =
        .ok ⟨.ixFfiWhirAcc, some IxVersion.current, 4, none⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tc tf
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun b => b.data.toList[1]?) h
      simp [encodeIxCertAccTrailer, encodeIxCertAccTrailerList, ixCertWhirAccMagicList,
            encodeIxFfiAccTrailer, encodeIxFfiAccTrailerList, ixFfiWhirAccMagicList] at h1
    · unfold decodeIxFfiAccTrailer encodeIxCertAccTrailer encodeIxCertAccTrailerList ixCertWhirAccMagicList
      rfl
    · unfold decodeIxCertAccTrailer encodeIxFfiAccTrailer encodeIxFfiAccTrailerList ixFfiWhirAccMagicList
      rfl
  · intro bs hbad
    cases bs with | mk arr =>
    cases arr with | mk l =>
    cases l with
    | nil =>
      unfold decodeIxCertAccTrailer decodeIxFfiAccTrailer
      exact ⟨rfl, rfl⟩
    | cons b0 r0 =>
      cases r0 with
      | nil =>
        unfold decodeIxCertAccTrailer decodeIxFfiAccTrailer
        constructor
        · split
          · rename_i m r h; cases h
          · rfl
        · split
          · rename_i m r h; cases h
          · rfl
      | cons b1 r1 =>
        have hNot24 : ¬(b0 = 0xE9 ∧ b1 = 0x24) := by
          rintro ⟨rfl, rfl⟩
          rcases hbad with h09 | h17 | hv6 | hv1
          · simp at h09
          · simp at h17
          · simp [isRetiredV6ProofTag, retiredIxStark6Bytes, retiredIxAiur2Bytes,
                  retiredIxAggr2Bytes, retiredF8StarkBytes] at hv6
          · have hb0 : Ix.Crypto.Blake2b512.byteOrZero
                (ByteArray.mk (Array.mk (0xE9 :: 0x24 :: r1))) 0 = 0xE9 := by
              unfold Ix.Crypto.Blake2b512.byteOrZero
              have hlt : 0 < (ByteArray.mk (Array.mk (0xE9 :: 0x24 :: r1))).size := by
                change 0 < (0xE9 :: 0x24 :: r1).length; simp
              simp only [hlt, ↓reduceDIte]
              rfl
            unfold isWhirV1EnvelopePrefix isWhirPrefix at hv1
            rw [hb0] at hv1
            simp at hv1
        have hNot25 : ¬(b0 = 0xE9 ∧ b1 = 0x25) := by
          rintro ⟨rfl, rfl⟩
          rcases hbad with h09 | h17 | hv6 | hv1
          · simp at h09
          · simp at h17
          · simp [isRetiredV6ProofTag, retiredIxStark6Bytes, retiredIxAiur2Bytes,
                  retiredIxAggr2Bytes, retiredF8StarkBytes] at hv6
          · have hb0 : Ix.Crypto.Blake2b512.byteOrZero
                (ByteArray.mk (Array.mk (0xE9 :: 0x25 :: r1))) 0 = 0xE9 := by
              unfold Ix.Crypto.Blake2b512.byteOrZero
              have hlt : 0 < (ByteArray.mk (Array.mk (0xE9 :: 0x25 :: r1))).size := by
                change 0 < (0xE9 :: 0x25 :: r1).length; simp
              simp only [hlt, ↓reduceDIte]
              rfl
            unfold isWhirV1EnvelopePrefix isWhirPrefix at hv1
            rw [hb0] at hv1
            simp at hv1
        constructor
        · unfold decodeIxCertAccTrailer
          split
          · rename_i m r heq
            cases heq
            exact False.elim (hNot24 ⟨rfl, rfl⟩)
          · rfl
        · unfold decodeIxFfiAccTrailer
          split
          · rename_i m r heq
            cases heq
            exact False.elim (hNot25 ⟨rfl, rfl⟩)
          · rfl
  · intro tc
    have hsz : 4 ≤ (encodeIxCertAccTrailer tc).size := by
      change 4 ≤ (encodeIxCertAccTrailerList tc).length
      unfold encodeIxCertAccTrailerList ixCertWhirAccMagicList
      simp
    have h0 : 0 < (encodeIxCertAccTrailer tc).size := by omega
    have h1 : 1 < (encodeIxCertAccTrailer tc).size := by omega
    have h2 : 2 < (encodeIxCertAccTrailer tc).size := by omega
    have h3 : 3 < (encodeIxCertAccTrailer tc).size := by omega
    have g0 : (encodeIxCertAccTrailer tc)[0]'h0 = 0xE9 := rfl
    have g1 : (encodeIxCertAccTrailer tc)[1]'h1 = 0x24 := rfl
    have g2 : (encodeIxCertAccTrailer tc)[2]'h2 = 0x00 := rfl
    have g3 : (encodeIxCertAccTrailer tc)[3]'h3 = 0x06 := rfl
    unfold peekHeaderProduction peekHeader Ix.IxVersion.ofBytesAt?
    simp [h0, h1, h3, g0, g1, g2, g3,
      isFrozenCoreNibble, decodeE9?, ObjectTag.isTestOnly, ObjectTag.isDeprecatedMigrationOnly,
      ObjectTag.carriesIxVersion, ObjectTag.bank, ObjectTag.securityLevel?,
      ObjectTag.toCryptoPayloadTag?, Ix.IxVersion.validateProduction, Ix.IxVersion.current,
      Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]
  · intro tf
    have hsz : 4 ≤ (encodeIxFfiAccTrailer tf).size := by
      change 4 ≤ (encodeIxFfiAccTrailerList tf).length
      unfold encodeIxFfiAccTrailerList ixFfiWhirAccMagicList
      simp
    have h0 : 0 < (encodeIxFfiAccTrailer tf).size := by omega
    have h1 : 1 < (encodeIxFfiAccTrailer tf).size := by omega
    have h2 : 2 < (encodeIxFfiAccTrailer tf).size := by omega
    have h3 : 3 < (encodeIxFfiAccTrailer tf).size := by omega
    have g0 : (encodeIxFfiAccTrailer tf)[0]'h0 = 0xE9 := rfl
    have g1 : (encodeIxFfiAccTrailer tf)[1]'h1 = 0x25 := rfl
    have g2 : (encodeIxFfiAccTrailer tf)[2]'h2 = 0x00 := rfl
    have g3 : (encodeIxFfiAccTrailer tf)[3]'h3 = 0x06 := rfl
    unfold peekHeaderProduction peekHeader Ix.IxVersion.ofBytesAt?
    simp [h0, h1, h3, g0, g1, g2, g3,
      isFrozenCoreNibble, decodeE9?, ObjectTag.isTestOnly, ObjectTag.isDeprecatedMigrationOnly,
      ObjectTag.carriesIxVersion, ObjectTag.bank, ObjectTag.securityLevel?,
      ObjectTag.toCryptoPayloadTag?, Ix.IxVersion.validateProduction, Ix.IxVersion.current,
      Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

/-- **Theorem 6 (`verifyIxCertAccWith_sound`):**
Soundness of `.ix.cert` WHIR ACC verification: acceptance implies canonical decode, exact
`B2M16(binaryCoreBytes)` match, exact `verifyBoundWhirEnvelopeV2With` acceptance with
`requirePinnedVk := true`, exact pinned VK match, exact mode & strict byte cap, and exact
`B2M16` statement claim digest binding! -/
theorem verifyIxCertAccWith_sound {backend : BoundHop4Backend}
    {trailerBytes binaryCoreBytes : ByteArray} {policy : IxCertAccPolicy} {res : VerifiedIxCertAcc}
    (hacc : verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy = .ok res) :
    decodeIxCertAccTrailer trailerBytes = .ok res.trailer ∧
    (Ix.Address.B2M16.root binaryCoreBytes).toBytes = res.trailer.statement.binaryCoreB2M16 ∧
    res.statementDigest64 = ixCertAccStatementDigest64 res.trailer.statement ∧
    (policy.requireZk = true → res.trailer.proofMode = .zkF905) ∧
    (policy.requireSeccomp = true → res.trailer.statement.seccompPolicy.seccompEnabled = true) ∧
    ∃ claimsBytes expectedVk clBytes expectedCl,
      ixCertAccClaimsBytes res.trailer.statement = .ok claimsBytes ∧
      verifyBoundWhirEnvelopeV2With backend res.trailer.pinnedVkDigest64 claimsBytes
        res.trailer.whirEnvelope true = .ok res.verifiedWhir ∧
      res.verifiedWhir.header.zk = res.trailer.proofMode.isZk ∧
      res.trailer.whirEnvelope.size < res.trailer.proofMode.maxEnvelopeBytes ∧
      isPinnedAggrV7Vk64 res.verifiedWhir.header.innerVkDigest64 = true ∧
      Digest64.ofBytes? res.trailer.pinnedVkDigest64 = some expectedVk ∧
      res.verifiedWhir.header.innerVkDigest64 = expectedVk ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.verifiedWhir.header.claimDigest64 = expectedCl := by
  unfold verifyIxCertAccWith at hacc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hacc
  cases hdec : decodeIxCertAccTrailer trailerBytes with
  | error _ => rw [hdec] at hacc; cases hacc
  | ok trailer =>
    rw [hdec] at hacc; dsimp only at hacc
    split at hacc; · cases hacc
    rename_i hCoreNe
    have hCoreEq : (Ix.Address.B2M16.root binaryCoreBytes).toBytes = trailer.statement.binaryCoreB2M16 := by
      rw [bne_iff_ne] at hCoreNe
      exact Classical.not_not.mp hCoreNe
    split at hacc; · cases hacc
    rename_i hNotBadZk
    split at hacc; · cases hacc
    rename_i hNotBadSec
    split at hacc; · cases hacc
    split at hacc; · cases hacc
    cases hOpt1 : checkOptEq trailer.statement.sourceRootB2M16 policy.expectedSourceRoot?
        "ix.cert WHIR ACC: sourceRootB2M16 does not match expected source root" with
    | error _ => rw [hOpt1] at hacc; cases hacc
    | ok _ =>
      rw [hOpt1] at hacc; dsimp only at hacc
      cases hOpt2 : checkOptEq trailer.statement.compilerProfileTag policy.expectedCompilerProfile?
          "ix.cert WHIR ACC: compilerProfileTag does not match policy" with
      | error _ => rw [hOpt2] at hacc; cases hacc
      | ok _ =>
        rw [hOpt2] at hacc; dsimp only at hacc
        cases hOpt3 : checkOptEq trailer.statement.abiTag policy.expectedAbiTag?
            "ix.cert WHIR ACC: abiTag does not match policy" with
        | error _ => rw [hOpt3] at hacc; cases hacc
        | ok _ =>
          rw [hOpt3] at hacc; dsimp only at hacc
          cases hOpt4 : checkOptEq trailer.pinnedVkDigest64 policy.expectedPinnedVk?
              "ix.cert WHIR ACC: pinnedVkDigest64 does not match expected pinned VK" with
          | error _ => rw [hOpt4] at hacc; cases hacc
          | ok _ =>
            rw [hOpt4] at hacc; dsimp only at hacc
            cases hCl : ixCertAccClaimsBytes trailer.statement with
            | error _ => rw [hCl] at hacc; cases hacc
            | ok claimsBytes =>
              rw [hCl] at hacc; dsimp only at hacc
              cases hBv : verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes
                  trailer.whirEnvelope true with
              | error _ => rw [hBv] at hacc; cases hacc
              | ok vw =>
                rw [hBv] at hacc; dsimp only at hacc
                split at hacc; · cases hacc
                rename_i hModeNe
                have hModeEq : vw.header.zk = trailer.proofMode.isZk := by
                  rw [bne_iff_ne] at hModeNe
                  exact Classical.not_not.mp hModeNe
                cases hacc
                obtain ⟨hlt, _, _, ⟨expectedVk, hVkOpt, hVkEq, _, _, _⟩, _⟩ :=
                  verifyBoundWhirEnvelopeV2With_invariants hBv
                have hpin := (verifyBoundWhirEnvelopeV2With_binds_pinned_vk hBv).1
                obtain ⟨clBytes, expectedCl, hClV7, hClOpt, hClEq⟩ :=
                  verifyBoundWhirEnvelopeV2With_binds_claim hBv
                rw [hModeEq] at hlt
                refine ⟨rfl, hCoreEq, rfl, ?_, ?_,
                  ⟨claimsBytes, expectedVk, clBytes, expectedCl,
                    hCl, hBv, hModeEq, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩
                · intro hzk
                  cases hm : trailer.proofMode
                  · simp [hzk, hm, AccProofMode.isZk] at hNotBadZk
                  · rfl
                · intro hsec
                  cases hs : trailer.statement.seccompPolicy.seccompEnabled
                  · simp [hsec, hs] at hNotBadSec
                  · rfl

/-- **Theorem 7 (`verifyIxCertAcc_sound`):**
Production `.ix.cert` WHIR ACC soundness: acceptance implies `verifyBoundWhirEnvelopeV2Bytes`
accepted with exact pinned VK, exact mode & byte cap (`< 512,000 B` / `< 560,000 B`), and
exact `B2M16` binary core + statement claim digest! -/
theorem verifyIxCertAcc_sound {trailerBytes binaryCoreBytes : ByteArray}
    {policy : IxCertAccPolicy} {res : VerifiedIxCertAcc}
    (hacc : verifyIxCertAcc trailerBytes binaryCoreBytes policy = .ok res) :
    decodeIxCertAccTrailer trailerBytes = .ok res.trailer ∧
    (Ix.Address.B2M16.root binaryCoreBytes).toBytes = res.trailer.statement.binaryCoreB2M16 ∧
    ∃ claimsBytes expectedVk clBytes expectedCl,
      ixCertAccClaimsBytes res.trailer.statement = .ok claimsBytes ∧
      verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
        res.trailer.whirEnvelope = .ok res.verifiedWhir.header ∧
      res.verifiedWhir.header.zk = res.trailer.proofMode.isZk ∧
      res.trailer.whirEnvelope.size < res.trailer.proofMode.maxEnvelopeBytes ∧
      isPinnedAggrV7Vk64 res.verifiedWhir.header.innerVkDigest64 = true ∧
      Digest64.ofBytes? res.trailer.pinnedVkDigest64 = some expectedVk ∧
      res.verifiedWhir.header.innerVkDigest64 = expectedVk ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.verifiedWhir.header.claimDigest64 = expectedCl := by
  obtain ⟨hdec, hcore, _, _, _, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBv, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩ :=
    verifyIxCertAccWith_sound hacc
  have hBytes : verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
      res.trailer.whirEnvelope = .ok res.verifiedWhir.header := by
    unfold verifyBoundWhirEnvelopeV2Bytes
    simp [bind, Except.bind, pure, Except.pure, hBv]
  exact ⟨hdec, hcore, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBytes, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩

/-- **Theorem 8 (`verifyIxFfiAccWith_sound`):**
Soundness of `.ixffi` WHIR ACC verification: acceptance implies canonical decode, exact
`B2M16(coreBinaryBytes)` match, exact `verifyBoundWhirEnvelopeV2With` acceptance with
`requirePinnedVk := true`, exact pinned VK match, exact mode & strict byte cap, and exact
`B2M16` FFI statement claim digest binding! -/
theorem verifyIxFfiAccWith_sound {backend : BoundHop4Backend}
    {trailerBytes coreBinaryBytes : ByteArray} {policy : IxFfiAccPolicy} {res : VerifiedIxFfiAcc}
    (hacc : verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy = .ok res) :
    decodeIxFfiAccTrailer trailerBytes = .ok res.trailer ∧
    (Ix.Address.B2M16.root coreBinaryBytes).toBytes = res.trailer.statement.coreBinaryB2M16 ∧
    res.statementDigest64 = ixFfiAccStatementDigest64 res.trailer.statement ∧
    (policy.requireZk = true → res.trailer.proofMode = .zkF905) ∧
    ∃ claimsBytes expectedVk clBytes expectedCl,
      ixFfiAccClaimsBytes res.trailer.statement = .ok claimsBytes ∧
      verifyBoundWhirEnvelopeV2With backend res.trailer.pinnedVkDigest64 claimsBytes
        res.trailer.whirEnvelope true = .ok res.verifiedWhir ∧
      res.verifiedWhir.header.zk = res.trailer.proofMode.isZk ∧
      res.trailer.whirEnvelope.size < res.trailer.proofMode.maxEnvelopeBytes ∧
      isPinnedAggrV7Vk64 res.verifiedWhir.header.innerVkDigest64 = true ∧
      Digest64.ofBytes? res.trailer.pinnedVkDigest64 = some expectedVk ∧
      res.verifiedWhir.header.innerVkDigest64 = expectedVk ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.verifiedWhir.header.claimDigest64 = expectedCl := by
  unfold verifyIxFfiAccWith at hacc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hacc
  cases hdec : decodeIxFfiAccTrailer trailerBytes with
  | error _ => rw [hdec] at hacc; cases hacc
  | ok trailer =>
    rw [hdec] at hacc; dsimp only at hacc
    split at hacc; · cases hacc
    rename_i hCoreNe
    have hCoreEq : (Ix.Address.B2M16.root coreBinaryBytes).toBytes = trailer.statement.coreBinaryB2M16 := by
      rw [bne_iff_ne] at hCoreNe
      exact Classical.not_not.mp hCoreNe
    split at hacc; · cases hacc
    rename_i hNotBadZk
    cases hOpt1 : checkOptEq trailer.statement.ffiExportDigest policy.expectedFfiExport?
        "ixffi WHIR ACC: ffiExportDigest does not match policy" with
    | error _ => rw [hOpt1] at hacc; cases hacc
    | ok _ =>
      rw [hOpt1] at hacc; dsimp only at hacc
      cases hOpt2 : checkOptEq trailer.statement.abiSignatureDigest policy.expectedAbiSignature?
          "ixffi WHIR ACC: abiSignatureDigest does not match policy" with
      | error _ => rw [hOpt2] at hacc; cases hacc
      | ok _ =>
        rw [hOpt2] at hacc; dsimp only at hacc
        cases hOpt3 : checkOptEq trailer.statement.sandboxManifestDigest policy.expectedSandboxManifest?
            "ixffi WHIR ACC: sandboxManifestDigest does not match policy" with
        | error _ => rw [hOpt3] at hacc; cases hacc
        | ok _ =>
          rw [hOpt3] at hacc; dsimp only at hacc
          cases hOpt4 : checkOptEq trailer.pinnedVkDigest64 policy.expectedPinnedVk?
              "ixffi WHIR ACC: pinnedVkDigest64 does not match expected pinned VK" with
          | error _ => rw [hOpt4] at hacc; cases hacc
          | ok _ =>
            rw [hOpt4] at hacc; dsimp only at hacc
            cases hCl : ixFfiAccClaimsBytes trailer.statement with
            | error _ => rw [hCl] at hacc; cases hacc
            | ok claimsBytes =>
              rw [hCl] at hacc; dsimp only at hacc
              cases hBv : verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes
                  trailer.whirEnvelope true with
              | error _ => rw [hBv] at hacc; cases hacc
              | ok vw =>
                rw [hBv] at hacc; dsimp only at hacc
                split at hacc; · cases hacc
                rename_i hModeNe
                have hModeEq : vw.header.zk = trailer.proofMode.isZk := by
                  rw [bne_iff_ne] at hModeNe
                  exact Classical.not_not.mp hModeNe
                cases hacc
                obtain ⟨hlt, _, _, ⟨expectedVk, hVkOpt, hVkEq, _, _, _⟩, _⟩ :=
                  verifyBoundWhirEnvelopeV2With_invariants hBv
                have hpin := (verifyBoundWhirEnvelopeV2With_binds_pinned_vk hBv).1
                obtain ⟨clBytes, expectedCl, hClV7, hClOpt, hClEq⟩ :=
                  verifyBoundWhirEnvelopeV2With_binds_claim hBv
                rw [hModeEq] at hlt
                refine ⟨rfl, hCoreEq, rfl, ?_,
                  ⟨claimsBytes, expectedVk, clBytes, expectedCl,
                    hCl, hBv, hModeEq, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩
                intro hzk
                cases hm : trailer.proofMode
                · simp [hzk, hm, AccProofMode.isZk] at hNotBadZk
                · rfl

/-- **Theorem 9 (`verifyIxFfiAcc_sound`):**
Production `.ixffi` WHIR ACC soundness: acceptance implies `verifyBoundWhirEnvelopeV2Bytes`
accepted with exact pinned VK, exact mode & byte cap (`< 512,000 B` / `< 560,000 B`), and
exact `B2M16` FFI binary + statement claim digest! -/
theorem verifyIxFfiAcc_sound {trailerBytes coreBinaryBytes : ByteArray}
    {policy : IxFfiAccPolicy} {res : VerifiedIxFfiAcc}
    (hacc : verifyIxFfiAcc trailerBytes coreBinaryBytes policy = .ok res) :
    decodeIxFfiAccTrailer trailerBytes = .ok res.trailer ∧
    (Ix.Address.B2M16.root coreBinaryBytes).toBytes = res.trailer.statement.coreBinaryB2M16 ∧
    ∃ claimsBytes expectedVk clBytes expectedCl,
      ixFfiAccClaimsBytes res.trailer.statement = .ok claimsBytes ∧
      verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
        res.trailer.whirEnvelope = .ok res.verifiedWhir.header ∧
      res.verifiedWhir.header.zk = res.trailer.proofMode.isZk ∧
      res.trailer.whirEnvelope.size < res.trailer.proofMode.maxEnvelopeBytes ∧
      isPinnedAggrV7Vk64 res.verifiedWhir.header.innerVkDigest64 = true ∧
      Digest64.ofBytes? res.trailer.pinnedVkDigest64 = some expectedVk ∧
      res.verifiedWhir.header.innerVkDigest64 = expectedVk ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.verifiedWhir.header.claimDigest64 = expectedCl := by
  obtain ⟨hdec, hcore, _, _, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBv, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩ :=
    verifyIxFfiAccWith_sound hacc
  have hBytes : verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
      res.trailer.whirEnvelope = .ok res.verifiedWhir.header := by
    unfold verifyBoundWhirEnvelopeV2Bytes
    simp [bind, Except.bind, pure, Except.pure, hBv]
  exact ⟨hdec, hcore, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBytes, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩

/-- **Theorem 10 (`verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk`):**
Fail-closed tamper rejection for `.ix.cert` WHIR ACC across ANY `BoundHop4Backend`. -/
theorem verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk (backend : BoundHop4Backend)
    (trailerBytes binaryCoreBytes : ByteArray) (policy : IxCertAccPolicy) :
    (∀ t, decodeIxCertAccTrailer trailerBytes = .ok t →
      ((Ix.Address.B2M16.root binaryCoreBytes).toBytes ≠ t.statement.binaryCoreB2M16 ∨
       (∀ d, Digest64.ofBytes? t.pinnedVkDigest64 = some d → isPinnedAggrV7Vk64 d = false)) →
      (verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy).isOk = false) := by
  intro t hdec hbad
  cases hres : verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy with
  | error _ => rfl
  | ok res =>
    obtain ⟨hdec', hcore, _, _, _, ⟨_, expectedVk, _, _, _, _, _, _, hpin, hVkOpt, hVkEq, _, _, _⟩⟩ :=
      verifyIxCertAccWith_sound hres
    rw [hdec] at hdec'
    cases hdec'
    rcases hbad with hne | hunpin
    · exact False.elim (hne hcore)
    · have hf := hunpin expectedVk hVkOpt
      rw [hVkEq] at hpin; rw [hpin] at hf; cases hf

/-- **Theorem 11 (`verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk`):**
Fail-closed tamper rejection for `.ixffi` WHIR ACC across ANY `BoundHop4Backend`. -/
theorem verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk (backend : BoundHop4Backend)
    (trailerBytes coreBinaryBytes : ByteArray) (policy : IxFfiAccPolicy) :
    (∀ t, decodeIxFfiAccTrailer trailerBytes = .ok t →
      ((Ix.Address.B2M16.root coreBinaryBytes).toBytes ≠ t.statement.coreBinaryB2M16 ∨
       (∀ d, Digest64.ofBytes? t.pinnedVkDigest64 = some d → isPinnedAggrV7Vk64 d = false)) →
      (verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy).isOk = false) := by
  intro t hdec hbad
  cases hres : verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy with
  | error _ => rfl
  | ok res =>
    obtain ⟨hdec', hcore, _, _, ⟨_, expectedVk, _, _, _, _, _, _, hpin, hVkOpt, hVkEq, _, _, _⟩⟩ :=
      verifyIxFfiAccWith_sound hres
    rw [hdec] at hdec'
    cases hdec'
    rcases hbad with hne | hunpin
    · exact False.elim (hne hcore)
    · have hf := hunpin expectedVk hVkOpt
      rw [hVkEq] at hpin; rw [hpin] at hf; cases hf

/-! ## Axiom Audit Fences -/

/-- info: 'Ix.Cert.Whir.AccTrailer.decodeIxCertAccTrailer_encodeIxCertAccTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.decodeIxCertAccTrailer_encodeIxCertAccTrailer

/-- info: 'Ix.Cert.Whir.AccTrailer.encodeIxCertAccTrailer_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.encodeIxCertAccTrailer_injective

/-- info: 'Ix.Cert.Whir.AccTrailer.decodeIxFfiAccTrailer_encodeIxFfiAccTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.decodeIxFfiAccTrailer_encodeIxFfiAccTrailer

/-- info: 'Ix.Cert.Whir.AccTrailer.encodeIxFfiAccTrailer_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.encodeIxFfiAccTrailer_injective

/-- info: 'Ix.Cert.Whir.AccTrailer.accTrailer_prefix_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.accTrailer_prefix_disjoint

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_sound

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxFfiAcc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxFfiAcc_sound

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk

end Ix.Cert.Whir.AccTrailer
