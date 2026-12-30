import Ix.Address.B2M16
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.Whir.BoundVerifier

/-! # Ix 0.7 WHIR ACC `.ix.cert` & `.ixffi` Trailer Spec, Unified ELF64 Verifier & Proofs (`Ix.Cert.Whir.AccTrailer`)

Implements the pure-Lean, zero-FFI, Mathlib-free **Argument-Carrying Code (ACC)** trailer
formats, unified `ELF64 || 0xCC-sled || E9 24` container verification, and Option D2 v2
`CertiWHIR` (`F9 04` `< 512,000 B` Transparent / `F9 05` `< 560,000 B` ZOOK MSB ZK) verifiers
for Ix 0.7:

1. **`.ix.cert` WHIR ACC mode (`[0xE9, 0x24, 0x00, 0x06]`, `Ix.TagRegistry.ObjectTag.ixCertWhirAcc`):**
   - Fixed 230-byte header + zero-copy `ByteArray.extract` WHIR envelope slice (ZERO 560 KB
     linked-list copy on the `< 5 ms` verification hot path!).
   - Binds canonical `B2M16` statement
     `(binaryCoreB2M16, sourceRootB2M16, compilerProfileTag, seccompPolicy, abiTag)`
     via domain-separated `B2M16("IX-CERT-WHIR-ACC-STMT-V1\x00" ++ encodeStmt)` and
     canonical `W = 20` narrow claims row (`busCode = 0x43455254`).
   - Unified `ELF64 || 0xCC-sled || E9 24` verifier (`verifyIxCertAccElf`): extracts the
     `.ix.cert` section identically to `IxCC.X86.Exe.Thread.IxckShell.extractTrailerMultiPhdr`,
     enforces static `ET_EXEC`/`EM_X86_64`, zero `PT_DYNAMIC`/zero `PT_INTERP`, strict W^X,
     RX `PT_LOAD`, non-executable `PT_GNU_STACK`, unique `PT_NOTE` `B2M16` provenance, strict
     `0xCC` RX page-tail sled, hashes `B2M16(zeroShdr(core))`, enforces explicit pinned VK
     (`policy.expectedPinnedVk`) and certified bounded syscall/stack defaults (rejecting `u64::MAX`
     wildcards fail-closed), and verifies the Option D2 v2 `CertiWHIR` proof via live
     `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`.
2. **`.ixffi` WHIR ACC mode (`[0xE9, 0x25, 0x00, 0x06]`, `Ix.TagRegistry.ObjectTag.ixFfiWhirAcc`):**
   - Fixed 333-byte header + zero-copy `ByteArray.extract` WHIR envelope slice.
   - Binds canonical `B2M16` statement
     `(ffiExportDigest, abiSignatureDigest, sandboxManifestDigest, coreBinaryB2M16)`
     via domain-separated `B2M16("IX-FFI-WHIR-ACC-STMT-V1\x00" ++ encodeStmt)` and
     canonical `W = 20` narrow claims row (`busCode = 0x46464900`).
   - Enforces explicit pinned VK (`policy.expectedPinnedVk`) and verifies fail-closed via
     `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`.

Wire layout is **byte-for-byte identical** to `IxCC.Exe.Cert.WhirAcc`.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.AccTrailer

open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.TagRegistry
open Ix.Crypto.Blake2b512 (Digest64)

/-! ## 1. Wire Constants, Domain Separators & Certified Defaults -/

/-- Four-byte versioned magic for `.ix.cert` WHIR ACC (`[0xE9, 0x24, 0x00, 0x06]`). -/
def ixCertWhirAccMagicList : List UInt8 := [0xE9, 0x24, 0x00, 0x06]

/-- Four-byte versioned magic for `.ixffi` WHIR ACC (`[0xE9, 0x25, 0x00, 0x06]`). -/
def ixFfiWhirAccMagicList : List UInt8 := [0xE9, 0x25, 0x00, 0x06]

def ixCertWhirAccMagic : ByteArray := ByteArray.mk ixCertWhirAccMagicList.toArray
def ixFfiWhirAccMagic : ByteArray := ByteArray.mk ixFfiWhirAccMagicList.toArray

/-- Exact fixed byte length of the `.ix.cert` WHIR ACC prefix before `whirEnvelope`:
`magic(4) + mode(1) + pinnedVk(64) + stmt(153) + envLen(8) = 230` B. -/
def ixCertAccHeaderLen : Nat := 230

/-- Exact fixed byte length of the `.ixffi` WHIR ACC prefix before `whirEnvelope`:
`magic(4) + mode(1) + pinnedVk(64) + stmt(256) + envLen(8) = 333` B. -/
def ixFfiAccHeaderLen : Nat := 333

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

/-- Default pinned Option 1A inner VK for WHIR ACC verification (`hop25-tiling2-v7-a-vk64`). -/
def defaultAccPinnedVk : ByteArray :=
  PinnedAggrV7Program.hop25Tiling2V7A.vkDigest64.toBytes

/-- Certified ConIx post-seccomp allowed syscall mask (`write, madvise, clone, exit, futex, exit_group`;
strictly excludes `mprotect`, `openat`, `getrandom`, `execve`, and NEVER defaults to `u64::MAX`). -/
def defaultAccAllowedSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Certified default stack ceiling for `.ix.cert` WHIR ACC binaries (`16 MiB`; NEVER `u64::MAX`). -/
def defaultAccMaxStackBytes : UInt64 := 16777216

/-- Wildcard sentinel rejected fail-closed in production ACC admission policies. -/
def accWildcardU64 : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- True iff `bytes` begins with the 4-byte `.ix.cert` WHIR ACC prefix `[0xE9, 0x24, 0x00, 0x06]`. -/
def isIxCertWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x24 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

/-- True iff `bytes` begins with the 4-byte `.ixffi` WHIR ACC prefix `[0xE9, 0x25, 0x00, 0x06]`. -/
def isIxFfiWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x25 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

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
  env.get! 0 == 0xF9 &&
  env.get! 1 == expTag1 &&
  env.get! 2 == 0x00 &&
  env.get! 3 == 0x06 &&
  env.get! 11 == whirEnvelopeVersionV2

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

/-! ## 3. Canonical Binary Header Codecs & Exact Round-Trip Lemmas -/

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

private theorem optBind_some {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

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

private theorem decFixedBytes_size {n : Nat} {bs rest : List UInt8} {b : ByteArray}
    (h : decFixedBytes n bs = some (b, rest)) : b.size = n := by
  unfold decFixedBytes at h
  split at h
  · cases h
  · rename_i hnot
    cases h
    change (bs.take n).length = n
    rw [List.length_take]
    omega

private theorem extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract 0 a.size).size = a.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have hi : i < a.size := hi2
    change ((a ++ b).extract 0 a.size)[i]'hi1 = a[i]'hi
    rw [ByteArray.getElem_extract]
    simp only [Nat.zero_add]
    exact ByteArray.getElem_append_left hi

private theorem extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a.size + b.size)).size = b.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have hi : i < b.size := hi2
    change ((a ++ b).extract a.size (a.size + b.size))[i]'hi1 = b[i]'hi
    rw [ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_right (by omega)]
    simp [Nat.add_sub_cancel_left]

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

/-! ## 5. Zero-Copy Fixed-Header `.ix.cert` & `.ixffi` WHIR ACC Codecs -/

def encodeIxCertAccTrailerHeaderList (t : IxCertAccTrailer) : List UInt8 :=
  ixCertWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxCertAccStatementList t.statement ++
  encU64LE (UInt64.ofNat t.whirEnvelope.size)

/-- Canonical binary encoding of a `.ix.cert` WHIR ACC trailer (`[0xE9, 0x24, 0x00, 0x06]`).
Emits the exact 230-byte fixed header followed verbatim by `t.whirEnvelope`. -/
def encodeIxCertAccTrailer (t : IxCertAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxCertAccTrailerHeaderList t).toArray ++ t.whirEnvelope

private def parseIxCertAccHeaderBody (rest : List UInt8) :
    Option (ByteArray × IxCertAccStatement × UInt64 × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxCertAccStatementList r1
  let (envLen, r3) ← decU64LE r2
  pure (pinnedVkDigest64, statement, envLen, r3)

/-- Fail-closed zero-list-copy decoder for `.ix.cert` WHIR ACC trailers (`[0xE9, 0x24, 0x00, 0x06]`):
parses only the fixed 230-byte header and slices `whirEnvelope` directly via `ByteArray.extract`
(ZERO 560 KB `List UInt8` copy!). Rejects bad magic/version, PCC `E9 09`, `.ixffi` `E9 17`/`E9 25`,
retired `v6`, unbound `v1`, invalid mode, oversized proof, truncation, and trailing bytes. -/
def decodeIxCertAccTrailer (bytes : ByteArray) : Except String IxCertAccTrailer :=
  if bytes.size < ixCertAccHeaderLen then
    .error "ix.cert WHIR ACC: truncated trailer header (expected >= 230 bytes)"
  else
    let hdr := bytes.extract 0 ixCertAccHeaderLen
    match hdr.data.toList with
    | 0xE9 :: 0x24 :: 0x00 :: 0x06 :: modeByte :: rest =>
      match AccProofMode.ofUInt8? modeByte with
      | none => .error "ix.cert WHIR ACC: invalid proofMode byte (expected 0x04 F9 04 or 0x05 F9 05)"
      | some proofMode =>
        match parseIxCertAccHeaderBody rest with
        | some (pinnedVkDigest64, statement, envLen, []) =>
          if bytes.size != ixCertAccHeaderLen + envLen.toNat then
            .error "ix.cert WHIR ACC: envelope length mismatch (truncated or trailing bytes)"
          else
            let whirEnvelope := bytes.extract ixCertAccHeaderLen bytes.size
            if !whirEnvelopePrefixOk proofMode whirEnvelope then
              .error "ix.cert WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched Option D2 v2 WHIR envelope"
            else
              .ok { proofMode, pinnedVkDigest64, statement, whirEnvelope }
        | _ => .error "ix.cert WHIR ACC: malformed fixed header payload"
    | _ => .error "ix.cert WHIR ACC: bad magic/version (expected [0xE9, 0x24, 0x00, 0x06])"

def encodeIxFfiAccTrailerHeaderList (t : IxFfiAccTrailer) : List UInt8 :=
  ixFfiWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxFfiAccStatementList t.statement ++
  encU64LE (UInt64.ofNat t.whirEnvelope.size)

/-- Canonical binary encoding of a `.ixffi` WHIR ACC trailer (`[0xE9, 0x25, 0x00, 0x06]`).
Emits the exact 333-byte fixed header followed verbatim by `t.whirEnvelope`. -/
def encodeIxFfiAccTrailer (t : IxFfiAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxFfiAccTrailerHeaderList t).toArray ++ t.whirEnvelope

private def parseIxFfiAccHeaderBody (rest : List UInt8) :
    Option (ByteArray × IxFfiAccStatement × UInt64 × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxFfiAccStatementList r1
  let (envLen, r3) ← decU64LE r2
  pure (pinnedVkDigest64, statement, envLen, r3)

/-- Fail-closed zero-list-copy decoder for `.ixffi` WHIR ACC trailers (`[0xE9, 0x25, 0x00, 0x06]`):
parses only the fixed 333-byte header and slices `whirEnvelope` directly via `ByteArray.extract`. -/
def decodeIxFfiAccTrailer (bytes : ByteArray) : Except String IxFfiAccTrailer :=
  if bytes.size < ixFfiAccHeaderLen then
    .error "ixffi WHIR ACC: truncated trailer header (expected >= 333 bytes)"
  else
    let hdr := bytes.extract 0 ixFfiAccHeaderLen
    match hdr.data.toList with
    | 0xE9 :: 0x25 :: 0x00 :: 0x06 :: modeByte :: rest =>
      match AccProofMode.ofUInt8? modeByte with
      | none => .error "ixffi WHIR ACC: invalid proofMode byte (expected 0x04 F9 04 or 0x05 F9 05)"
      | some proofMode =>
        match parseIxFfiAccHeaderBody rest with
        | some (pinnedVkDigest64, statement, envLen, []) =>
          if bytes.size != ixFfiAccHeaderLen + envLen.toNat then
            .error "ixffi WHIR ACC: envelope length mismatch (truncated or trailing bytes)"
          else
            let whirEnvelope := bytes.extract ixFfiAccHeaderLen bytes.size
            if !whirEnvelopePrefixOk proofMode whirEnvelope then
              .error "ixffi WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched Option D2 v2 WHIR envelope"
            else
              .ok { proofMode, pinnedVkDigest64, statement, whirEnvelope }
        | _ => .error "ixffi WHIR ACC: malformed fixed header payload"
    | _ => .error "ixffi WHIR ACC: bad magic/version (expected [0xE9, 0x25, 0x00, 0x06])"

/-! ## 6. Unified `ELF64 || 0xCC-sled || E9 24` Container Extractor & Core Normalizer

Byte-for-byte mirror of `IxCC.X86.Exe.Cert.{zeroShdr, allByteInRange, attachTrailer}`,
`IxCC.X86.Exe.Thread.IxckShell.extractTrailerMultiPhdr`, and
`IxCC.Verifiers.ConIxVerify.{checkConIxElfLayout, extractB2m16NoteDigest}` so `ix verify`
verifies genuine `ELF64 || 0xCC-sled || E9 24` executables end-to-end with zero core-hash drift. -/

def elfPageSize : Nat := 0x1000
def elfTrapByte : UInt8 := 0xCC
def elfShdrEntrySize : Nat := 64
def elfShdrCount : Nat := 3
def elfShdrTableSize : Nat := 192
def elfMaxProgramHeaders : Nat := 256

def elfPtLoad : Nat := 1
def elfPtDynamic : Nat := 2
def elfPtInterp : Nat := 3
def elfPtNote : Nat := 4
def elfPtGnuStack : Nat := 0x6474e551

/-- Exact 20-byte `.shstrtab` contents: `"\x00.ix.cert\x00.shstrtab\x00"`. -/
def elfShstrtabBytes : ByteArray :=
  ByteArray.mk #[
    0x00,
    0x2e, 0x69, 0x78, 0x2e, 0x63, 0x65, 0x72, 0x74, 0x00,
    0x2e, 0x73, 0x68, 0x73, 0x74, 0x72, 0x74, 0x61, 0x62, 0x00
  ]

def elfAlignUp4096 (n : Nat) : Nat := ((n + 4095) / 4096) * 4096
def elfAlignUp8 (n : Nat) : Nat := ((n + 7) / 8) * 8
private def elfAligned4 (n : Nat) : Nat := ((n + 3) / 4) * 4

/-- True iff `bytes` begins with an ELF64 little-endian magic header (`0x7F 'E' 'L' 'F'`, class=2, data=1). -/
def isElf64Image (bytes : ByteArray) : Bool :=
  bytes.size ≥ 64 &&
  bytes.get! 0 == 0x7F && bytes.get! 1 == 0x45 &&
  bytes.get! 2 == 0x4C && bytes.get! 3 == 0x46 &&
  bytes.get! 4 == 2 && bytes.get! 5 == 1

/-- Zero ONLY the 12 ELF64 section-header pointer bytes `[40..48)` (`e_shoff`),
`[60..62)` (`e_shnum`), and `[62..64)` (`e_shstrndx`), matching `IxCC.X86.Exe.Cert.zeroShdr` bit-for-bit. -/
def zeroShdr (bytes : ByteArray) : ByteArray :=
  if bytes.size < 64 then bytes
  else
    bytes.extract 0 40 ++
      ByteArray.mk (Array.replicate 8 0) ++
      bytes.extract 48 60 ++
      ByteArray.mk (Array.replicate 4 0) ++
      bytes.extract 64 bytes.size

/-- Check that every byte in `bytes[lo .. hi)` equals `b`, matching `IxCC.X86.Exe.Cert.allByteInRange`. -/
def allByteInRange (bytes : ByteArray) (lo hi : Nat) (b : UInt8) : Bool :=
  if hi ≤ bytes.size && lo ≤ hi then
    (List.range (hi - lo)).all fun k => bytes[lo + k]? == some b
  else false

private def elfReadNatLE (bytes : ByteArray) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | count + 1 => do
      let lower ← elfReadNatLE bytes off count
      let byte ← bytes[off + count]?
      pure (lower + byte.toNat * 256 ^ count)

private def elfSlice (bytes : ByteArray) (off sz : Nat) : Option ByteArray :=
  if off + sz ≤ bytes.size then some (bytes.extract off (off + sz)) else none

private structure ElfPhdr where
  kind       : Nat
  flags      : Nat
  offset     : Nat
  address    : Nat
  physical   : Nat
  fileSize   : Nat
  memorySize : Nat
  alignment  : Nat
  deriving BEq, DecidableEq

private structure ElfShdr where
  nameOffset  : Nat
  sectionType : Nat
  flags       : Nat
  address     : Nat
  offset      : Nat
  size        : Nat
  link        : Nat
  info        : Nat
  alignment   : Nat
  entrySize   : Nat
  deriving BEq, DecidableEq

private structure ElfHeader where
  objectType       : Nat
  machine          : Nat
  programOffset    : Nat
  sectionOffset    : Nat
  programEntrySize : Nat
  programCount     : Nat
  sectionEntrySize : Nat
  sectionCount     : Nat
  sectionNames     : Nat
  deriving BEq, DecidableEq

private def parseElfHeader (bytes : ByteArray) : Option ElfHeader := do
  if !isElf64Image bytes then none
  else
    pure {
      objectType       := ← elfReadNatLE bytes 16 2
      machine          := ← elfReadNatLE bytes 18 2
      programOffset    := ← elfReadNatLE bytes 32 8
      sectionOffset    := ← elfReadNatLE bytes 40 8
      programEntrySize := ← elfReadNatLE bytes 54 2
      programCount     := ← elfReadNatLE bytes 56 2
      sectionEntrySize := ← elfReadNatLE bytes 58 2
      sectionCount     := ← elfReadNatLE bytes 60 2
      sectionNames     := ← elfReadNatLE bytes 62 2
    }

private def parseElfPhdr (bytes : ByteArray) (off : Nat) : Option ElfPhdr := do
  pure {
    kind       := ← elfReadNatLE bytes off 4
    flags      := ← elfReadNatLE bytes (off + 4) 4
    offset     := ← elfReadNatLE bytes (off + 8) 8
    address    := ← elfReadNatLE bytes (off + 16) 8
    physical   := ← elfReadNatLE bytes (off + 24) 8
    fileSize   := ← elfReadNatLE bytes (off + 32) 8
    memorySize := ← elfReadNatLE bytes (off + 40) 8
    alignment  := ← elfReadNatLE bytes (off + 48) 8
  }

private def parseElfShdr (bytes : ByteArray) (off : Nat) : Option ElfShdr := do
  pure {
    nameOffset  := ← elfReadNatLE bytes off 4
    sectionType := ← elfReadNatLE bytes (off + 4) 4
    flags       := ← elfReadNatLE bytes (off + 8) 8
    address     := ← elfReadNatLE bytes (off + 16) 8
    offset      := ← elfReadNatLE bytes (off + 24) 8
    size        := ← elfReadNatLE bytes (off + 32) 8
    link        := ← elfReadNatLE bytes (off + 40) 4
    info        := ← elfReadNatLE bytes (off + 44) 4
    alignment   := ← elfReadNatLE bytes (off + 48) 8
    entrySize   := ← elfReadNatLE bytes (off + 56) 8
  }

private def parseElfPrograms (bytes : ByteArray) (h : ElfHeader) : Option (List ElfPhdr) := do
  if !(h.programEntrySize == 56 && decide (h.programCount ≤ elfMaxProgramHeaders) &&
      decide (h.programOffset + 56 * h.programCount ≤ bytes.size)) then
    none
  else
    (List.range h.programCount).mapM fun i => parseElfPhdr bytes (h.programOffset + 56 * i)

private def isRxLoadSegment (coreSz : Nat) (ph : ElfPhdr) : Bool :=
  ph.kind == elfPtLoad &&
  (ph.flags &&& 1) != 0 &&
  (ph.flags &&& 4) != 0 &&
  (ph.flags &&& 2) == 0 &&
  ph.offset ≤ coreSz &&
  ph.fileSize ≤ coreSz - ph.offset &&
  ph.fileSize ≤ ph.memorySize

private def checkStaticWxElfLayout (coreSz : Nat) (h : ElfHeader) (programs : List ElfPhdr) : Bool :=
  h.objectType == 2 &&
  h.machine == 62 &&
  programs.all (fun p => p.kind != elfPtDynamic && p.kind != elfPtInterp && (p.flags &&& 3) != 3) &&
  programs.any (isRxLoadSegment coreSz) &&
  programs.any (fun p => p.kind == elfPtGnuStack && p.flags == 6)

/-- Parse a GNU 4-byte-aligned `PT_NOTE` carrying `"IXCC\0"` (`noteType = 0x43495801`) and
`"ixcc/x86-object-provenance/1\0\1" || digest64`, matching `IxCC.Verifiers.ConIxVerify.extractB2m16NoteDigest`.
Returns:
- `.ok none` if `0` `PT_NOTE` PHDRs exist,
- `.ok (some digest64)` if exactly `1` valid `PT_NOTE` PHDR exists,
- `.error _` if `> 1` `PT_NOTE` PHDRs exist or the `PT_NOTE` payload is malformed. -/
private def parseUniquePtNoteProvenance (core : ByteArray) (programs : List ElfPhdr) :
    Except String (Option ByteArray) :=
  match programs.filter (fun p => p.kind == elfPtNote) with
  | [] => .ok none
  | [ph] =>
    match elfSlice core ph.offset ph.fileSize with
    | none => .error "ix.cert ELF64: PT_NOTE out of core bounds"
    | some noteBytes =>
      let parsed : Option ByteArray := do
        let nameSize ← elfReadNatLE noteBytes 0 4
        let descSize ← elfReadNatLE noteBytes 4 4
        let noteType ← elfReadNatLE noteBytes 8 4
        let name ← elfSlice noteBytes 12 nameSize
        let desc ← elfSlice noteBytes (12 + elfAligned4 nameSize) descSize
        if !(12 + elfAligned4 nameSize + elfAligned4 descSize == noteBytes.size) then none
        let namePad ← elfSlice noteBytes (12 + nameSize) (elfAligned4 nameSize - nameSize)
        let descPad ← elfSlice noteBytes (12 + elfAligned4 nameSize + descSize)
          (elfAligned4 descSize - descSize)
        if !(namePad.data.all (· == 0) && descPad.data.all (· == 0)) then none
        if !(name == ByteArray.mk ("IXCC".toUTF8.data.push 0) && noteType == 0x43495801) then none
        let dom := "ixcc/x86-object-provenance/1".toUTF8
        if !((← elfSlice desc 0 dom.size) == dom) then none
        if !((← elfReadNatLE desc dom.size 1) == 0) then none
        if !((← elfReadNatLE desc (dom.size + 1) 1) == 1) then none
        if !(desc.size == dom.size + 66) then none
        elfSlice desc (dom.size + 2) 64
      match parsed with
      | some dig64 =>
        if dig64.size == 64 then .ok (some dig64)
        else .error "ix.cert ELF64: PT_NOTE provenance digest is not 64 bytes"
      | none => .error "ix.cert ELF64: malformed PT_NOTE IXCC provenance descriptor"
  | _ :: _ :: _ =>
    .error "ix.cert ELF64: duplicate (>1) PT_NOTE program headers rejected fail-closed"

/-- Extracted metadata from a validated `ELF64 || 0xCC-sled || .ix.cert` binary image. -/
structure ElfIxCertExtract where
  coreSize          : Nat
  trailerBytes      : ByteArray
  phdrCount         : Nat
  noteProvenance64? : Option ByteArray
  deriving BEq, DecidableEq, Inhabited

/-- Strictly parse, validate static W^X / zero-`PT_INTERP` / zero-`PT_DYNAMIC` / `0xCC` RX
page-tail sled / 3-entry flush SHT / unique `PT_NOTE`, and extract `(coreSize, trailerBytes,
phdrCount, noteProvenance64?)` from an `ELF64 || 0xCC-sled || .ix.cert` binary image. -/
def extractElfIxCertTrailer (image : ByteArray) : Except String ElfIxCertExtract := do
  let some h := parseElfHeader image
    | throw "ix.cert ELF64: unreadable ELF64 header"
  let some programs := parseElfPrograms image h
    | throw "ix.cert ELF64: unreadable ELF64 program headers"
  unless h.sectionEntrySize == elfShdrEntrySize do
    throw s!"ix.cert ELF64: e_shentsize = {h.sectionEntrySize}, expected 64"
  unless h.sectionCount == elfShdrCount do
    throw s!"ix.cert ELF64: e_shnum = {h.sectionCount}, expected 3"
  unless h.sectionNames == 2 do
    throw s!"ix.cert ELF64: e_shstrndx = {h.sectionNames}, expected 2"
  unless h.sectionOffset + elfShdrTableSize == image.size do
    throw "ix.cert ELF64: section header table does not end flush at EOF"
  let some ph0 := programs[0]?
    | throw "ix.cert ELF64: missing PT_LOAD[0]"
  unless ph0.kind == elfPtLoad && ph0.offset == 0 && ph0.fileSize == ph0.memorySize do
    throw "ix.cert ELF64: invalid PT_LOAD[0] segment"
  let coreSz := programs.foldl
    (fun acc ph => if ph.kind == elfPtLoad && 0 < ph.fileSize then max acc (ph.offset + ph.fileSize) else acc)
    ph0.fileSize
  unless 64 ≤ coreSz && coreSz ≤ image.size do
    throw "ix.cert ELF64: PT_LOAD coreSz out of range"
  unless checkStaticWxElfLayout coreSz h programs do
    throw "ix.cert ELF64: binary violates static ET_EXEC/EM_X86_64/W^X/zero-PT_INTERP/zero-PT_DYNAMIC/non-exec-stack layout"
  let pageEnd := elfAlignUp4096 coreSz
  unless pageEnd ≤ h.sectionOffset do
    throw "ix.cert ELF64: section table starts before pageEnd"
  let some s0 := parseElfShdr image h.sectionOffset
    | throw "ix.cert ELF64: missing section header 0"
  let some s1 := parseElfShdr image (h.sectionOffset + 64)
    | throw "ix.cert ELF64: missing section header 1"
  let some s2 := parseElfShdr image (h.sectionOffset + 128)
    | throw "ix.cert ELF64: missing section header 2"
  let nullShdr : ElfShdr := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  unless s0 == nullShdr do
    throw "ix.cert ELF64: section header 0 is not SHT_NULL"
  unless s1.nameOffset == 1 && s1.sectionType == 1 && s1.flags == 0 && s1.address == 0 &&
      s1.offset == pageEnd && s1.link == 0 && s1.info == 0 && s1.alignment == 8 &&
      s1.entrySize == 0 do
    throw "ix.cert ELF64: section header 1 (.ix.cert) violates non-alloc page-aligned layout"
  let certEnd := pageEnd + s1.size
  unless certEnd ≤ h.sectionOffset do
    throw "ix.cert ELF64: .ix.cert section extends past section header table"
  unless s2.nameOffset == 10 && s2.sectionType == 3 && s2.flags == 0 && s2.address == 0 &&
      s2.offset == certEnd && s2.size == elfShstrtabBytes.size && s2.link == 0 && s2.info == 0 &&
      s2.alignment == 1 && s2.entrySize == 0 do
    throw "ix.cert ELF64: section header 2 (.shstrtab) violates exact v1 layout"
  let shstrEnd := certEnd + elfShstrtabBytes.size
  unless h.sectionOffset == elfAlignUp8 shstrEnd do
    throw "ix.cert ELF64: e_shoff is not 8-byte aligned immediately after .shstrtab"
  unless allByteInRange image coreSz pageEnd elfTrapByte do
    throw "ix.cert ELF64: non-0xCC byte in RX page-tail sled (code smuggling rejected)"
  unless image.extract certEnd shstrEnd == elfShstrtabBytes do
    throw "ix.cert ELF64: .shstrtab bytes do not match exact v1 table"
  unless allByteInRange image shstrEnd h.sectionOffset 0 do
    throw "ix.cert ELF64: non-zero byte in section-header alignment padding"
  let core := image.extract 0 coreSz
  let noteProv? ← parseUniquePtNoteProvenance core programs
  pure {
    coreSize := coreSz
    trailerBytes := image.extract pageEnd certEnd
    phdrCount := programs.length
    noteProvenance64? := noteProv?
  }

/-- Validate a detached raw ELF64 core image (static W^X, zero `PT_INTERP`/zero `PT_DYNAMIC`,
RX `PT_LOAD`, non-exec `PT_GNU_STACK`, and unique `PT_NOTE` provenance). -/
def validateDetachedElfCore (core : ByteArray) : Except String (Nat × Option ByteArray) := do
  let some h := parseElfHeader core
    | throw "ix.cert ELF64: unreadable detached ELF64 core header"
  let some programs := parseElfPrograms core h
    | throw "ix.cert ELF64: unreadable detached ELF64 program headers"
  unless checkStaticWxElfLayout core.size h programs do
    throw "ix.cert ELF64: detached core violates static W^X / zero-PT_INTERP / zero-PT_DYNAMIC / non-exec-stack layout"
  let noteProv? ← parseUniquePtNoteProvenance core programs
  pure (programs.length, noteProv?)

private def encU16LE (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256)]

private def elfShdrBytes (nameOff sType flags addr off sz link info align entSz : Nat) : List UInt8 :=
  encU32LE (UInt32.ofNat nameOff) ++ encU32LE (UInt32.ofNat sType) ++
  encU64LE (UInt64.ofNat flags) ++ encU64LE (UInt64.ofNat addr) ++
  encU64LE (UInt64.ofNat off) ++ encU64LE (UInt64.ofNat sz) ++
  encU32LE (UInt32.ofNat link) ++ encU32LE (UInt32.ofNat info) ++
  encU64LE (UInt64.ofNat align) ++ encU64LE (UInt64.ofNat entSz)

/-- Attach a hardened `.ix.cert` v1 trailer (including `E9 24` WHIR ACC) to a static ELF64 core,
matching `IxCC.X86.Exe.Cert.attachTrailer` bit-for-bit (`patchShdr || 0xCC-sled || payload ||
.shstrtab || zero-pad || 3-entry SHT`). -/
def attachElfIxCertTrailer (core payload : ByteArray) : Except String ByteArray := do
  unless 64 ≤ core.size do
    throw "ix.cert ELF64: core smaller than 64-byte ELF64 header"
  unless zeroShdr core == core do
    throw "ix.cert ELF64: core already carries section header pointers"
  unless elfReadNatLE core 58 2 == some elfShdrEntrySize do
    throw "ix.cert ELF64: core e_shentsize != 64"
  let coreSz := core.size
  let pageEnd := elfAlignUp4096 coreSz
  let sled := ByteArray.mk (Array.replicate (pageEnd - coreSz) elfTrapByte)
  let shstrOff := pageEnd + payload.size
  let shstrEnd := shstrOff + elfShstrtabBytes.size
  let shoff := elfAlignUp8 shstrEnd
  let shPad := ByteArray.mk (Array.replicate (shoff - shstrEnd) 0)
  let s0 := elfShdrBytes 0 0 0 0 0 0 0 0 0 0
  let s1 := elfShdrBytes 1 1 0 0 pageEnd payload.size 0 0 8 0
  let s2 := elfShdrBytes 10 3 0 0 shstrOff elfShstrtabBytes.size 0 0 1 0
  let sht := ByteArray.mk (s0 ++ s1 ++ s2).toArray
  let patchedCore :=
    core.extract 0 40 ++
    ByteArray.mk (encU64LE (UInt64.ofNat shoff)).toArray ++
    core.extract 48 60 ++
    ByteArray.mk (encU16LE elfShdrCount ++ encU16LE 2).toArray ++
    core.extract 64 core.size
  pure (patchedCore ++ sled ++ payload ++ elfShstrtabBytes ++ shPad ++ sht)

/-! ## 7. Fail-Closed Production ACC Verifiers Wired onto `BoundVerifier` -/

/-- Strict fail-closed admission policy for `.ix.cert` WHIR ACC (`#1`) verification.
Defaults pin `hop25-tiling2-v7-a-vk64`, `seccompEnabled = true`, unique `PT_NOTE`, certified
ConIx syscall mask `0x3F`, and `16 MiB` stack ceiling (unconstrained `u64::MAX` wildcards
are unconditionally rejected!). -/
structure IxCertAccPolicy where
  requireZk                : Bool := false
  requireSeccomp           : Bool := true
  requireUniquePtNote      : Bool := true
  allowedSyscallMask       : UInt64 := defaultAccAllowedSyscallMask
  maxStackBytes            : UInt64 := defaultAccMaxStackBytes
  expectedSourceRoot?      : Option ByteArray := none
  expectedNoteRoot?        : Option ByteArray := none
  expectedCompilerProfile? : Option UInt32 := none
  expectedAbiTag?          : Option UInt32 := none
  /-- Explicit 64-byte pinned inner VK digest required (non-optional: an untrusted trailer
  cannot pick an arbitrary VK from the 5-program set!). -/
  expectedPinnedVk         : ByteArray := defaultAccPinnedVk
  deriving BEq, DecidableEq, Inhabited

/-- Verified output of `verifyIxCertAccWith` / `verifyIxCertAcc`. -/
structure VerifiedIxCertAcc where
  trailer           : IxCertAccTrailer
  statementDigest64 : ByteArray
  verifiedWhir      : VerifiedWhirV2Envelope

/-- Verified output of `verifyIxCertAccElfWith` / `verifyIxCertAccElf` on a complete
`ELF64 || 0xCC-sled || E9 24` executable image. -/
structure VerifiedIxCertAccElf where
  extract : ElfIxCertExtract
  acc     : VerifiedIxCertAcc

/-- Strict fail-closed admission policy for `.ixffi` WHIR ACC (`#2`) verification. -/
structure IxFfiAccPolicy where
  requireZk                : Bool := false
  expectedFfiExport?       : Option ByteArray := none
  expectedAbiSignature?    : Option ByteArray := none
  expectedSandboxManifest? : Option ByteArray := none
  /-- Explicit 64-byte pinned inner VK digest required (non-optional). -/
  expectedPinnedVk         : ByteArray := defaultAccPinnedVk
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

/-- Parameterized pure-Lean zero-FFI `.ix.cert` WHIR ACC verifier (`#1`) over normalized core bytes
(`zeroShdr(core)` for ELF64 binaries):
1. Decodes `IxCertAccTrailer` (`[0xE9, 0x24, 0x00, 0x06]`) fail-closed (zero-copy envelope slice);
2. Computes `B2M16(binaryCoreBytes)` and rejects any 1-bit binary tamper;
3. Enforces bounded `IxCertAccPolicy` (rejecting `u64::MAX` wildcards, pinning exact `expectedPinnedVk`,
   enforcing `requireZk`, `requireSeccomp`, `allowedSyscallMask`, `maxStackBytes`, optional metadata);
4. Encodes canonical `B2M16` statement digest into `ixCertAccClaimsBytes` (`busCode = 0x43455254`);
5. Runs `verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope true`
   (`requirePinnedVk := true`) and enforces exact mode match (`verifiedWhir.header.zk == trailer.proofMode.isZk`). -/
def verifyIxCertAccWith (backend : BoundHop4Backend)
    (trailerBytes binaryCoreBytes : ByteArray) (policy : IxCertAccPolicy := {}) :
    Except String VerifiedIxCertAcc := do
  let trailer ← decodeIxCertAccTrailer trailerBytes
  let actualCoreRoot := (Ix.Address.B2M16.root binaryCoreBytes).toBytes
  if actualCoreRoot != trailer.statement.binaryCoreB2M16 then
    throw "ix.cert WHIR ACC: binaryCoreB2M16 does not match B2M16(binaryCoreBytes)"
  if policy.allowedSyscallMask == accWildcardU64 then
    throw "ix.cert WHIR ACC: unconstrained u64::MAX allowedSyscallMask policy is refused"
  if policy.maxStackBytes == 0 || policy.maxStackBytes == accWildcardU64 then
    throw "ix.cert WHIR ACC: invalid or unconstrained u64::MAX maxStackBytes policy is refused"
  if trailer.pinnedVkDigest64 != policy.expectedPinnedVk then
    throw "ix.cert WHIR ACC: pinnedVkDigest64 does not match required pinned VK"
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

/-- Unified pure-Lean end-to-end verifier for a self-contained static
`ELF64 || 0xCC-sled || .ix.cert(E9 24 00 06)` executable:
1. Extracts `.ix.cert` (`E9 24`) via `extractElfIxCertTrailer` (enforcing static `ET_EXEC`/`EM_X86_64`,
   zero `PT_DYNAMIC`/zero `PT_INTERP`, W^X, RX `PT_LOAD`, non-exec `PT_GNU_STACK`, `0xCC` RX
   page-tail sled, flush 3-entry SHT, and unique `PT_NOTE` provenance);
2. Enforces `policy.requireUniquePtNote` and optional `policy.expectedNoteRoot?`;
3. Computes `zeroShdr (image.extract 0 ext.coreSize)` (`B2M16(zeroShdr(core))`, exact parity with
   `IxCC.Exe.Cert.WhirAcc.verifyIxCertAccAgainstElfWith`);
4. Verifies the Option D2 v2 `CertiWHIR` proof fail-closed via `verifyIxCertAccWith`. -/
def verifyIxCertAccElfWith (backend : BoundHop4Backend)
    (image : ByteArray) (policy : IxCertAccPolicy := {}) :
    Except String VerifiedIxCertAccElf := do
  let ext ← extractElfIxCertTrailer image
  if policy.requireUniquePtNote && ext.noteProvenance64?.isNone then
    throw "ix.cert ELF64 WHIR ACC: policy requires unique valid B2M16 PT_NOTE provenance"
  checkOptEq ext.noteProvenance64? (policy.expectedNoteRoot?.map some)
    "ix.cert ELF64 WHIR ACC: PT_NOTE provenance digest does not match expected claim digest"
  let normCore := zeroShdr (image.extract 0 ext.coreSize)
  let acc ← verifyIxCertAccWith backend ext.trailerBytes normCore policy
  pure { extract := ext, acc }

/-- Production end-to-end pure-Lean zero-FFI verifier for `ELF64 || 0xCC-sled || E9 24` binaries. -/
def verifyIxCertAccElf (image : ByteArray) (policy : IxCertAccPolicy := {}) :
    Except String VerifiedIxCertAccElf :=
  verifyIxCertAccElfWith defaultBoundHop4Backend image policy

/-- Unified pure-Lean verifier for a detached `.ix.cert` (`E9 24`) trailer paired with a raw
ELF64 core image (`coreBytes`): validates static W^X / zero-`PT_INTERP` / zero-`PT_DYNAMIC` /
non-exec stack / unique `PT_NOTE`, normalizes `zeroShdr coreBytes`, and runs `verifyIxCertAccWith`. -/
def verifyIxCertAccDetachedElfWith (backend : BoundHop4Backend)
    (trailerBytes coreBytes : ByteArray) (policy : IxCertAccPolicy := {}) :
    Except String VerifiedIxCertAcc := do
  let (_, noteProv?) ← validateDetachedElfCore coreBytes
  if policy.requireUniquePtNote && noteProv?.isNone then
    throw "ix.cert ELF64 WHIR ACC: policy requires unique valid B2M16 PT_NOTE provenance"
  checkOptEq noteProv? (policy.expectedNoteRoot?.map some)
    "ix.cert ELF64 WHIR ACC: PT_NOTE provenance digest does not match expected claim digest"
  verifyIxCertAccWith backend trailerBytes (zeroShdr coreBytes) policy

def verifyIxCertAccDetachedElf (trailerBytes coreBytes : ByteArray)
    (policy : IxCertAccPolicy := {}) : Except String VerifiedIxCertAcc :=
  verifyIxCertAccDetachedElfWith defaultBoundHop4Backend trailerBytes coreBytes policy

/-- Parameterized pure-Lean zero-FFI `.ixffi` WHIR ACC verifier (`#2`):
1. Decodes `IxFfiAccTrailer` (`[0xE9, 0x25, 0x00, 0x06]`) fail-closed (zero-copy envelope slice);
2. Computes `B2M16(coreBinaryBytes)` and rejects any 1-bit FFI binary tamper;
3. Enforces explicit pinned VK (`policy.expectedPinnedVk`) and `IxFfiAccPolicy`;
4. Encodes canonical `B2M16` FFI statement digest into `ixFfiAccClaimsBytes` (`busCode = 0x46464900`);
5. Runs `verifyBoundWhirEnvelopeV2With backend trailer.pinnedVkDigest64 claimsBytes trailer.whirEnvelope true`
   (`requirePinnedVk := true`) and enforces exact mode match (`verifiedWhir.header.zk == trailer.proofMode.isZk`). -/
def verifyIxFfiAccWith (backend : BoundHop4Backend)
    (trailerBytes coreBinaryBytes : ByteArray) (policy : IxFfiAccPolicy := {}) :
    Except String VerifiedIxFfiAcc := do
  let trailer ← decodeIxFfiAccTrailer trailerBytes
  let actualCoreRoot := (Ix.Address.B2M16.root coreBinaryBytes).toBytes
  if actualCoreRoot != trailer.statement.coreBinaryB2M16 then
    throw "ixffi WHIR ACC: coreBinaryB2M16 does not match B2M16(coreBinaryBytes)"
  if trailer.pinnedVkDigest64 != policy.expectedPinnedVk then
    throw "ixffi WHIR ACC: pinnedVkDigest64 does not match required pinned VK"
  if policy.requireZk && !trailer.proofMode.isZk then
    throw "ixffi WHIR ACC: policy requires F9 05 ZK proof mode"
  checkOptEq trailer.statement.ffiExportDigest policy.expectedFfiExport?
    "ixffi WHIR ACC: ffiExportDigest does not match policy"
  checkOptEq trailer.statement.abiSignatureDigest policy.expectedAbiSignature?
    "ixffi WHIR ACC: abiSignatureDigest does not match policy"
  checkOptEq trailer.statement.sandboxManifestDigest policy.expectedSandboxManifest?
    "ixffi WHIR ACC: sandboxManifestDigest does not match policy"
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

/-! ## 8. Formal Theorems (Zero `sorry`, Standard Axioms Only) -/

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

private theorem encodeIxCertAccTrailerHeaderList_length (t : IxCertAccTrailer) (hwf : t.wf) :
    (encodeIxCertAccTrailerHeaderList t).length = ixCertAccHeaderLen := by
  rcases hwf with ⟨hvk, ⟨h1, h2⟩, _, _⟩
  have hvkL : t.pinnedVkDigest64.data.toList.length = 64 := by rw [Array.length_toList]; exact hvk
  have h1L : t.statement.binaryCoreB2M16.data.toList.length = 64 := by rw [Array.length_toList]; exact h1
  have h2L : t.statement.sourceRootB2M16.data.toList.length = 64 := by rw [Array.length_toList]; exact h2
  unfold encodeIxCertAccTrailerHeaderList ixCertWhirAccMagicList encodeIxCertAccStatementList
    encodeSeccompPolicyList encBool encU32LE encU64LE ixCertAccHeaderLen
  simp [hvkL, h1L, h2L]

private theorem encodeIxFfiAccTrailerHeaderList_length (t : IxFfiAccTrailer) (hwf : t.wf) :
    (encodeIxFfiAccTrailerHeaderList t).length = ixFfiAccHeaderLen := by
  rcases hwf with ⟨hvk, ⟨h1, h2, h3, h4⟩, _, _⟩
  have hvkL : t.pinnedVkDigest64.data.toList.length = 64 := by rw [Array.length_toList]; exact hvk
  have h1L : t.statement.ffiExportDigest.data.toList.length = 64 := by rw [Array.length_toList]; exact h1
  have h2L : t.statement.abiSignatureDigest.data.toList.length = 64 := by rw [Array.length_toList]; exact h2
  have h3L : t.statement.sandboxManifestDigest.data.toList.length = 64 := by rw [Array.length_toList]; exact h3
  have h4L : t.statement.coreBinaryB2M16.data.toList.length = 64 := by rw [Array.length_toList]; exact h4
  unfold encodeIxFfiAccTrailerHeaderList ixFfiWhirAccMagicList encodeIxFfiAccStatementList
    encU64LE ixFfiAccHeaderLen
  simp [hvkL, h1L, h2L, h3L, h4L]

private theorem parseIxCertAccHeaderBody_encode (t : IxCertAccTrailer) (hwf : t.wf) :
    parseIxCertAccHeaderBody
      (t.pinnedVkDigest64.data.toList ++ (encodeIxCertAccStatementList t.statement ++
        encU64LE (UInt64.ofNat t.whirEnvelope.size))) =
      some (t.pinnedVkDigest64, t.statement, UInt64.ofNat t.whirEnvelope.size, []) := by
  rcases hwf with ⟨hvk, hst, _, _⟩
  unfold parseIxCertAccHeaderBody
  rw [decFixedBytes_append _ 64 hvk, optBind_some]; dsimp only
  rw [decodeIxCertAccStatementList_encode _ hst, optBind_some]; dsimp only
  have hu := decU64LE_encU64LE (UInt64.ofNat t.whirEnvelope.size) []
  rw [List.append_nil] at hu
  rw [hu, optBind_some]; rfl

private theorem parseIxFfiAccHeaderBody_encode (t : IxFfiAccTrailer) (hwf : t.wf) :
    parseIxFfiAccHeaderBody
      (t.pinnedVkDigest64.data.toList ++ (encodeIxFfiAccStatementList t.statement ++
        encU64LE (UInt64.ofNat t.whirEnvelope.size))) =
      some (t.pinnedVkDigest64, t.statement, UInt64.ofNat t.whirEnvelope.size, []) := by
  rcases hwf with ⟨hvk, hst, _, _⟩
  unfold parseIxFfiAccHeaderBody
  rw [decFixedBytes_append _ 64 hvk, optBind_some]; dsimp only
  rw [decodeIxFfiAccStatementList_encode _ hst, optBind_some]; dsimp only
  have hu := decU64LE_encU64LE (UInt64.ofNat t.whirEnvelope.size) []
  rw [List.append_nil] at hu
  rw [hu, optBind_some]; rfl

/-- **Theorem 1 (`decodeIxCertAccTrailer_encodeIxCertAccTrailer`):**
Exact canonical codec round-trip for every well-formed `.ix.cert` WHIR ACC trailer. -/
theorem decodeIxCertAccTrailer_encodeIxCertAccTrailer (t : IxCertAccTrailer) (hwf : t.wf) :
    decodeIxCertAccTrailer (encodeIxCertAccTrailer t) = .ok t := by
  have hsz := hwf.2.2.1
  have hpref := hwf.2.2.2
  have hHdrLen : (ByteArray.mk (encodeIxCertAccTrailerHeaderList t).toArray).size = ixCertAccHeaderLen := by
    change (encodeIxCertAccTrailerHeaderList t).length = ixCertAccHeaderLen
    exact encodeIxCertAccTrailerHeaderList_length t hwf
  have hTotalSize : (encodeIxCertAccTrailer t).size = ixCertAccHeaderLen + t.whirEnvelope.size := by
    unfold encodeIxCertAccTrailer
    rw [ByteArray.size_append, hHdrLen]
  have hnotlt : ¬(encodeIxCertAccTrailer t).size < ixCertAccHeaderLen := by omega
  have hExtHdr : (encodeIxCertAccTrailer t).extract 0 ixCertAccHeaderLen =
      ByteArray.mk (encodeIxCertAccTrailerHeaderList t).toArray := by
    unfold encodeIxCertAccTrailer
    rw [← hHdrLen]
    exact extract_append_left _ _
  have hExtEnv : (encodeIxCertAccTrailer t).extract ixCertAccHeaderLen (encodeIxCertAccTrailer t).size =
      t.whirEnvelope := by
    rw [hTotalSize]
    unfold encodeIxCertAccTrailer
    rw [← hHdrLen]
    exact extract_append_right _ _
  have hnat : (UInt64.ofNat t.whirEnvelope.size).toNat = t.whirEnvelope.size := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have hbody := parseIxCertAccHeaderBody_encode t hwf
  unfold decodeIxCertAccTrailer
  simp only [hnotlt, ↓reduceIte, hExtHdr]
  have hHdrList : encodeIxCertAccTrailerHeaderList t =
      0xE9 :: 0x24 :: 0x00 :: 0x06 :: t.proofMode.toUInt8 ::
        (t.pinnedVkDigest64.data.toList ++
          (encodeIxCertAccStatementList t.statement ++ encU64LE (UInt64.ofNat t.whirEnvelope.size))) := by
    unfold encodeIxCertAccTrailerHeaderList ixCertWhirAccMagicList
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  simp only [hHdrList, AccProofMode.ofUInt8?_toUInt8, hbody]
  have hEqSz : ((encodeIxCertAccTrailer t).size != ixCertAccHeaderLen + (UInt64.ofNat t.whirEnvelope.size).toNat) = false := by
    rw [hTotalSize, hnat]; exact bne_self_eq_false _
  simp only [hEqSz, Bool.false_eq_true, ↓reduceIte, hExtEnv, hpref, Bool.not_true]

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

/-- **Theorem 3 (`decodeIxFfiAccTrailer_encodeIxFfiAccTrailer`):**
Exact canonical codec round-trip for every well-formed `.ixffi` WHIR ACC trailer. -/
theorem decodeIxFfiAccTrailer_encodeIxFfiAccTrailer (t : IxFfiAccTrailer) (hwf : t.wf) :
    decodeIxFfiAccTrailer (encodeIxFfiAccTrailer t) = .ok t := by
  have hsz := hwf.2.2.1
  have hpref := hwf.2.2.2
  have hHdrLen : (ByteArray.mk (encodeIxFfiAccTrailerHeaderList t).toArray).size = ixFfiAccHeaderLen := by
    change (encodeIxFfiAccTrailerHeaderList t).length = ixFfiAccHeaderLen
    exact encodeIxFfiAccTrailerHeaderList_length t hwf
  have hTotalSize : (encodeIxFfiAccTrailer t).size = ixFfiAccHeaderLen + t.whirEnvelope.size := by
    unfold encodeIxFfiAccTrailer
    rw [ByteArray.size_append, hHdrLen]
  have hnotlt : ¬(encodeIxFfiAccTrailer t).size < ixFfiAccHeaderLen := by omega
  have hExtHdr : (encodeIxFfiAccTrailer t).extract 0 ixFfiAccHeaderLen =
      ByteArray.mk (encodeIxFfiAccTrailerHeaderList t).toArray := by
    unfold encodeIxFfiAccTrailer
    rw [← hHdrLen]
    exact extract_append_left _ _
  have hExtEnv : (encodeIxFfiAccTrailer t).extract ixFfiAccHeaderLen (encodeIxFfiAccTrailer t).size =
      t.whirEnvelope := by
    rw [hTotalSize]
    unfold encodeIxFfiAccTrailer
    rw [← hHdrLen]
    exact extract_append_right _ _
  have hnat : (UInt64.ofNat t.whirEnvelope.size).toNat = t.whirEnvelope.size := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hsz
  have hbody := parseIxFfiAccHeaderBody_encode t hwf
  unfold decodeIxFfiAccTrailer
  simp only [hnotlt, ↓reduceIte, hExtHdr]
  have hHdrList : encodeIxFfiAccTrailerHeaderList t =
      0xE9 :: 0x25 :: 0x00 :: 0x06 :: t.proofMode.toUInt8 ::
        (t.pinnedVkDigest64.data.toList ++
          (encodeIxFfiAccStatementList t.statement ++ encU64LE (UInt64.ofNat t.whirEnvelope.size))) := by
    unfold encodeIxFfiAccTrailerHeaderList ixFfiWhirAccMagicList
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  simp only [hHdrList, AccProofMode.ofUInt8?_toUInt8, hbody]
  have hEqSz : ((encodeIxFfiAccTrailer t).size != ixFfiAccHeaderLen + (UInt64.ofNat t.whirEnvelope.size).toNat) = false := by
    rw [hTotalSize, hnat]; exact bne_self_eq_false _
  simp only [hEqSz, Bool.false_eq_true, ↓reduceIte, hExtEnv, hpref, Bool.not_true]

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

private theorem decodeIxCertAccStatementList_wf {bs rest : List UInt8} {s : IxCertAccStatement}
    (h : decodeIxCertAccStatementList bs = some (s, rest)) : s.wf := by
  unfold decodeIxCertAccStatementList at h
  cases h1 : decFixedBytes 64 bs with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨b1, r1⟩
    rw [h1, optBind_some] at h; dsimp only at h
    cases h2 : decFixedBytes 64 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨b2, r2⟩
      rw [h2, optBind_some] at h; dsimp only at h
      cases h3 : decU32LE r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨b3, r3⟩
        rw [h3, optBind_some] at h; dsimp only at h
        cases h4 : decodeSeccompPolicyList r3 with
        | none => rw [h4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨b4, r4⟩
          rw [h4, optBind_some] at h; dsimp only at h
          cases h5 : decU32LE r4 with
          | none => rw [h5] at h; cases h
          | some p5 =>
            rcases p5 with ⟨b5, r5⟩
            rw [h5, optBind_some] at h
            cases h
            exact ⟨decFixedBytes_size h1, decFixedBytes_size h2⟩

private theorem decodeIxFfiAccStatementList_wf {bs rest : List UInt8} {s : IxFfiAccStatement}
    (h : decodeIxFfiAccStatementList bs = some (s, rest)) : s.wf := by
  unfold decodeIxFfiAccStatementList at h
  cases h1 : decFixedBytes 64 bs with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨b1, r1⟩
    rw [h1, optBind_some] at h; dsimp only at h
    cases h2 : decFixedBytes 64 r1 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨b2, r2⟩
      rw [h2, optBind_some] at h; dsimp only at h
      cases h3 : decFixedBytes 64 r2 with
      | none => rw [h3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨b3, r3⟩
        rw [h3, optBind_some] at h; dsimp only at h
        cases h4 : decFixedBytes 64 r3 with
        | none => rw [h4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨b4, r4⟩
          rw [h4, optBind_some] at h
          cases h
          exact ⟨decFixedBytes_size h1, decFixedBytes_size h2,
                 decFixedBytes_size h3, decFixedBytes_size h4⟩

/-- Kernel-checked: any trailer accepted by `decodeIxCertAccTrailer` satisfies full `IxCertAccTrailer.wf`
(including `statement.wf`: 64-byte `binaryCoreB2M16` and `sourceRootB2M16`). -/
theorem decodeIxCertAccTrailer_wf {bytes : ByteArray} {t : IxCertAccTrailer}
    (h : decodeIxCertAccTrailer bytes = .ok t) : t.wf := by
  unfold decodeIxCertAccTrailer at h
  split at h; · cases h
  rename_i hge
  dsimp only at h
  split at h
  · rename_i modeByte rest hhdr
    cases hm : AccProofMode.ofUInt8? modeByte with
    | none => rw [hm] at h; cases h
    | some proofMode =>
      rw [hm] at h; dsimp only at h
      cases hp : parseIxCertAccHeaderBody rest with
      | none => rw [hp] at h; cases h
      | some quad =>
        rcases quad with ⟨vk, st, envLen, tail⟩
        cases tail with
        | cons _ _ => rw [hp] at h; cases h
        | nil =>
          rw [hp] at h; dsimp only at h
          split at h; · cases h
          rename_i hSzEq
          split at h; · cases h
          rename_i hPref
          cases h
          unfold parseIxCertAccHeaderBody at hp
          cases hvk : decFixedBytes 64 rest with
          | none => rw [hvk] at hp; cases hp
          | some p1 =>
            rcases p1 with ⟨vk', r1⟩
            rw [hvk, optBind_some] at hp; dsimp only at hp
            cases hst : decodeIxCertAccStatementList r1 with
            | none => rw [hst] at hp; cases hp
            | some p2 =>
              rcases p2 with ⟨st', r2⟩
              rw [hst, optBind_some] at hp; dsimp only at hp
              cases hlen : decU64LE r2 with
              | none => rw [hlen] at hp; cases hp
              | some p3 =>
                rcases p3 with ⟨el', r3⟩
                rw [hlen, optBind_some] at hp
                cases hp
                have hSz : bytes.size = ixCertAccHeaderLen + el'.toNat := by
                  rw [bne_iff_ne] at hSzEq; exact Classical.not_not.mp hSzEq
                have hEnvSz : (bytes.extract ixCertAccHeaderLen bytes.size).size < accU64Limit := by
                  rw [ByteArray.size_extract, hSz, Nat.min_self, Nat.add_sub_cancel_left]
                  unfold accU64Limit
                  exact el'.toBitVec.isLt
                have hPrefT : whirEnvelopePrefixOk proofMode
                    (bytes.extract ixCertAccHeaderLen bytes.size) = true := by
                  cases hb : whirEnvelopePrefixOk proofMode
                      (bytes.extract ixCertAccHeaderLen bytes.size) with
                  | true => rfl
                  | false => rw [hb] at hPref; simp at hPref
                exact ⟨decFixedBytes_size hvk, decodeIxCertAccStatementList_wf hst, hEnvSz, hPrefT⟩
  · cases h

/-- Kernel-checked: any trailer accepted by `decodeIxFfiAccTrailer` satisfies full `IxFfiAccTrailer.wf`
(including `statement.wf`: all four 64-byte FFI digests). -/
theorem decodeIxFfiAccTrailer_wf {bytes : ByteArray} {t : IxFfiAccTrailer}
    (h : decodeIxFfiAccTrailer bytes = .ok t) : t.wf := by
  unfold decodeIxFfiAccTrailer at h
  split at h; · cases h
  rename_i hge
  dsimp only at h
  split at h
  · rename_i modeByte rest hhdr
    cases hm : AccProofMode.ofUInt8? modeByte with
    | none => rw [hm] at h; cases h
    | some proofMode =>
      rw [hm] at h; dsimp only at h
      cases hp : parseIxFfiAccHeaderBody rest with
      | none => rw [hp] at h; cases h
      | some quad =>
        rcases quad with ⟨vk, st, envLen, tail⟩
        cases tail with
        | cons _ _ => rw [hp] at h; cases h
        | nil =>
          rw [hp] at h; dsimp only at h
          split at h; · cases h
          rename_i hSzEq
          split at h; · cases h
          rename_i hPref
          cases h
          unfold parseIxFfiAccHeaderBody at hp
          cases hvk : decFixedBytes 64 rest with
          | none => rw [hvk] at hp; cases hp
          | some p1 =>
            rcases p1 with ⟨vk', r1⟩
            rw [hvk, optBind_some] at hp; dsimp only at hp
            cases hst : decodeIxFfiAccStatementList r1 with
            | none => rw [hst] at hp; cases hp
            | some p2 =>
              rcases p2 with ⟨st', r2⟩
              rw [hst, optBind_some] at hp; dsimp only at hp
              cases hlen : decU64LE r2 with
              | none => rw [hlen] at hp; cases hp
              | some p3 =>
                rcases p3 with ⟨el', r3⟩
                rw [hlen, optBind_some] at hp
                cases hp
                have hSz : bytes.size = ixFfiAccHeaderLen + el'.toNat := by
                  rw [bne_iff_ne] at hSzEq; exact Classical.not_not.mp hSzEq
                have hEnvSz : (bytes.extract ixFfiAccHeaderLen bytes.size).size < accU64Limit := by
                  rw [ByteArray.size_extract, hSz, Nat.min_self, Nat.add_sub_cancel_left]
                  unfold accU64Limit
                  exact el'.toBitVec.isLt
                have hPrefT : whirEnvelopePrefixOk proofMode
                    (bytes.extract ixFfiAccHeaderLen bytes.size) = true := by
                  cases hb : whirEnvelopePrefixOk proofMode
                      (bytes.extract ixFfiAccHeaderLen bytes.size) with
                  | true => rfl
                  | false => rw [hb] at hPref; simp at hPref
                exact ⟨decFixedBytes_size hvk, decodeIxFfiAccStatementList_wf hst, hEnvSz, hPrefT⟩
  · cases h

private theorem byteArray_extract_get01 {bs : ByteArray} {n : Nat} (hn : 2 ≤ n) (hsz : n ≤ bs.size) :
    (bs.extract 0 n).data[0]'(by change 0 < (bs.extract 0 n).size; rw [ByteArray.size_extract]; omega) =
      bs.data[0]'(by change 0 < bs.size; omega) ∧
    (bs.extract 0 n).data[1]'(by change 1 < (bs.extract 0 n).size; rw [ByteArray.size_extract]; omega) =
      bs.data[1]'(by change 1 < bs.size; omega) := by
  constructor
  · simp
  · simp

private theorem decodeIxCertAccTrailer_err_of_first_two {bs : ByteArray}
    (hbad : ∀ (h0 : 0 < bs.size) (h1 : 1 < bs.size), ¬(bs.data[0]'h0 = 0xE9 ∧ bs.data[1]'h1 = 0x24)) :
    (decodeIxCertAccTrailer bs).isOk = false := by
  unfold decodeIxCertAccTrailer
  split
  · rfl
  · rename_i hge
    dsimp only
    have hle : ixCertAccHeaderLen ≤ bs.size := by omega
    have h01 := byteArray_extract_get01 (n := ixCertAccHeaderLen) (by unfold ixCertAccHeaderLen; omega) hle
    split
    · rename_i m r hlist
      have hg0 : (bs.extract 0 ixCertAccHeaderLen).data[0]'(by
          change 0 < (bs.extract 0 ixCertAccHeaderLen).size
          rw [ByteArray.size_extract]; unfold ixCertAccHeaderLen at hle ⊢; omega) = 0xE9 := by
        change (bs.extract 0 ixCertAccHeaderLen).data.toList[0]'(by rw [Array.length_toList]; change 0 < (bs.extract 0 ixCertAccHeaderLen).size; rw [ByteArray.size_extract]; unfold ixCertAccHeaderLen at hle ⊢; omega) = 0xE9
        simp only [hlist]; rfl
      have hg1 : (bs.extract 0 ixCertAccHeaderLen).data[1]'(by
          change 1 < (bs.extract 0 ixCertAccHeaderLen).size
          rw [ByteArray.size_extract]; unfold ixCertAccHeaderLen at hle ⊢; omega) = 0x24 := by
        change (bs.extract 0 ixCertAccHeaderLen).data.toList[1]'(by rw [Array.length_toList]; change 1 < (bs.extract 0 ixCertAccHeaderLen).size; rw [ByteArray.size_extract]; unfold ixCertAccHeaderLen at hle ⊢; omega) = 0x24
        simp only [hlist]; rfl
      rw [h01.1] at hg0
      rw [h01.2] at hg1
      exact False.elim (hbad (by unfold ixCertAccHeaderLen at hle; omega) (by unfold ixCertAccHeaderLen at hle; omega) ⟨hg0, hg1⟩)
    · rfl

private theorem decodeIxFfiAccTrailer_err_of_first_two {bs : ByteArray}
    (hbad : ∀ (h0 : 0 < bs.size) (h1 : 1 < bs.size), ¬(bs.data[0]'h0 = 0xE9 ∧ bs.data[1]'h1 = 0x25)) :
    (decodeIxFfiAccTrailer bs).isOk = false := by
  unfold decodeIxFfiAccTrailer
  split
  · rfl
  · rename_i hge
    dsimp only
    have hle : ixFfiAccHeaderLen ≤ bs.size := by omega
    have h01 := byteArray_extract_get01 (n := ixFfiAccHeaderLen) (by unfold ixFfiAccHeaderLen; omega) hle
    split
    · rename_i m r hlist
      have hg0 : (bs.extract 0 ixFfiAccHeaderLen).data[0]'(by
          change 0 < (bs.extract 0 ixFfiAccHeaderLen).size
          rw [ByteArray.size_extract]; unfold ixFfiAccHeaderLen at hle ⊢; omega) = 0xE9 := by
        change (bs.extract 0 ixFfiAccHeaderLen).data.toList[0]'(by rw [Array.length_toList]; change 0 < (bs.extract 0 ixFfiAccHeaderLen).size; rw [ByteArray.size_extract]; unfold ixFfiAccHeaderLen at hle ⊢; omega) = 0xE9
        simp only [hlist]; rfl
      have hg1 : (bs.extract 0 ixFfiAccHeaderLen).data[1]'(by
          change 1 < (bs.extract 0 ixFfiAccHeaderLen).size
          rw [ByteArray.size_extract]; unfold ixFfiAccHeaderLen at hle ⊢; omega) = 0x25 := by
        change (bs.extract 0 ixFfiAccHeaderLen).data.toList[1]'(by rw [Array.length_toList]; change 1 < (bs.extract 0 ixFfiAccHeaderLen).size; rw [ByteArray.size_extract]; unfold ixFfiAccHeaderLen at hle ⊢; omega) = 0x25
        simp only [hlist]; rfl
      rw [h01.1] at hg0
      rw [h01.2] at hg1
      exact False.elim (hbad (by unfold ixFfiAccHeaderLen at hle; omega) (by unfold ixFfiAccHeaderLen at hle; omega) ⟨hg0, hg1⟩)
    · rfl

private theorem encCert_header_bytes (tc : IxCertAccTrailer) :
    4 ≤ (encodeIxCertAccTrailer tc).size ∧
    (∀ h0 : 0 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc)[0]'h0 = 0xE9) ∧
    (∀ h1 : 1 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc)[1]'h1 = 0x24) ∧
    (∀ h2 : 2 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc)[2]'h2 = 0x00) ∧
    (∀ h3 : 3 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc)[3]'h3 = 0x06) := by
  have hHdrSz : 4 ≤ (ByteArray.mk (encodeIxCertAccTrailerHeaderList tc).toArray).size := by
    change 4 ≤ (encodeIxCertAccTrailerHeaderList tc).length
    unfold encodeIxCertAccTrailerHeaderList ixCertWhirAccMagicList; simp
  have hsz : 4 ≤ (encodeIxCertAccTrailer tc).size := by
    unfold encodeIxCertAccTrailer; rw [ByteArray.size_append]; omega
  refine ⟨hsz, ?_, ?_, ?_, ?_⟩
  · intro h0; unfold encodeIxCertAccTrailer at h0 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h1; unfold encodeIxCertAccTrailer at h1 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h2; unfold encodeIxCertAccTrailer at h2 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h3; unfold encodeIxCertAccTrailer at h3 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl

private theorem encFfi_header_bytes (tf : IxFfiAccTrailer) :
    4 ≤ (encodeIxFfiAccTrailer tf).size ∧
    (∀ h0 : 0 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf)[0]'h0 = 0xE9) ∧
    (∀ h1 : 1 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf)[1]'h1 = 0x25) ∧
    (∀ h2 : 2 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf)[2]'h2 = 0x00) ∧
    (∀ h3 : 3 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf)[3]'h3 = 0x06) := by
  have hHdrSz : 4 ≤ (ByteArray.mk (encodeIxFfiAccTrailerHeaderList tf).toArray).size := by
    change 4 ≤ (encodeIxFfiAccTrailerHeaderList tf).length
    unfold encodeIxFfiAccTrailerHeaderList ixFfiWhirAccMagicList; simp
  have hsz : 4 ≤ (encodeIxFfiAccTrailer tf).size := by
    unfold encodeIxFfiAccTrailer; rw [ByteArray.size_append]; omega
  refine ⟨hsz, ?_, ?_, ?_, ?_⟩
  · intro h0; unfold encodeIxFfiAccTrailer at h0 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h1; unfold encodeIxFfiAccTrailer at h1 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h2; unfold encodeIxFfiAccTrailer at h2 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl
  · intro h3; unfold encodeIxFfiAccTrailer at h3 ⊢
    rw [ByteArray.getElem_append_left (by omega)]; rfl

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
    obtain ⟨hszC, _, hg1C, _, _⟩ := encCert_header_bytes tc
    obtain ⟨hszF, _, hg1F, _, _⟩ := encFfi_header_bytes tf
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : (encodeIxCertAccTrailer tc)[1]'(by omega) = (encodeIxFfiAccTrailer tf)[1]'(by omega) := by
        simp [h]
      rw [hg1C, hg1F] at h1
      cases h1
    · apply decodeIxFfiAccTrailer_err_of_first_two
      intro h0 h1 ⟨_, hb1⟩
      have := hg1C h1
      change (encodeIxCertAccTrailer tc).data[1]'h1 = 0x24 at this
      rw [this] at hb1; cases hb1
    · apply decodeIxCertAccTrailer_err_of_first_two
      intro h0 h1 ⟨_, hb1⟩
      have := hg1F h1
      change (encodeIxFfiAccTrailer tf).data[1]'h1 = 0x25 at this
      rw [this] at hb1; cases hb1
  · intro bs hbad
    cases bs with | mk arr =>
    cases arr with | mk l =>
    cases l with
    | nil =>
      exact ⟨decodeIxCertAccTrailer_err_of_first_two (fun h0 _ => by cases h0),
             decodeIxFfiAccTrailer_err_of_first_two (fun h0 _ => by cases h0)⟩
    | cons b0 r0 =>
      cases r0 with
      | nil =>
        exact ⟨decodeIxCertAccTrailer_err_of_first_two (fun _ h1 => by cases h1; rename_i h; cases h),
               decodeIxFfiAccTrailer_err_of_first_two (fun _ h1 => by cases h1; rename_i h; cases h)⟩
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
              simp only [hlt, ↓reduceDIte]; rfl
            unfold isWhirV1EnvelopePrefix isWhirPrefix at hv1
            rw [hb0] at hv1; simp at hv1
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
              simp only [hlt, ↓reduceDIte]; rfl
            unfold isWhirV1EnvelopePrefix isWhirPrefix at hv1
            rw [hb0] at hv1; simp at hv1
        exact ⟨decodeIxCertAccTrailer_err_of_first_two (fun _ _ h => hNot24 h),
               decodeIxFfiAccTrailer_err_of_first_two (fun _ _ h => hNot25 h)⟩
  · intro tc
    obtain ⟨hsz, g0, g1, g2, g3⟩ := encCert_header_bytes tc
    have h0 : 0 < (encodeIxCertAccTrailer tc).size := by omega
    have h1 : 1 < (encodeIxCertAccTrailer tc).size := by omega
    have h2 : 2 < (encodeIxCertAccTrailer tc).size := by omega
    have h3 : 3 < (encodeIxCertAccTrailer tc).size := by omega
    unfold peekHeaderProduction peekHeader Ix.IxVersion.ofBytesAt?
    simp [h0, h1, h3, g0 h0, g1 h1, g2 h2, g3 h3,
      isFrozenCoreNibble, decodeE9?, ObjectTag.isTestOnly, ObjectTag.isDeprecatedMigrationOnly,
      ObjectTag.carriesIxVersion, ObjectTag.bank, ObjectTag.securityLevel?,
      ObjectTag.toCryptoPayloadTag?, Ix.IxVersion.validateProduction, Ix.IxVersion.current,
      Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]
  · intro tf
    obtain ⟨hsz, g0, g1, g2, g3⟩ := encFfi_header_bytes tf
    have h0 : 0 < (encodeIxFfiAccTrailer tf).size := by omega
    have h1 : 1 < (encodeIxFfiAccTrailer tf).size := by omega
    have h2 : 2 < (encodeIxFfiAccTrailer tf).size := by omega
    have h3 : 3 < (encodeIxFfiAccTrailer tf).size := by omega
    unfold peekHeaderProduction peekHeader Ix.IxVersion.ofBytesAt?
    simp [h0, h1, h3, g0 h0, g1 h1, g2 h2, g3 h3,
      isFrozenCoreNibble, decodeE9?, ObjectTag.isTestOnly, ObjectTag.isDeprecatedMigrationOnly,
      ObjectTag.carriesIxVersion, ObjectTag.bank, ObjectTag.securityLevel?,
      ObjectTag.toCryptoPayloadTag?, Ix.IxVersion.validateProduction, Ix.IxVersion.current,
      Ix.IxVersion.MAJOR_CURRENT, Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

/-- **Theorem 5b (`ixCertAccClaimsBytes_disjoint_ixFfiAccClaimsBytes`):**
Domain-separated `W = 20` narrow claims for `.ix.cert` (`busCode = 0x43455254`) and `.ixffi`
(`busCode = 0x46464900`) are unconditionally disjoint across ALL statements (zero cross-domain replay). -/
theorem ixCertAccClaimsBytes_disjoint_ixFfiAccClaimsBytes
    (sc : IxCertAccStatement) (sf : IxFfiAccStatement)
    {bc bf : ByteArray}
    (hc : ixCertAccClaimsBytes sc = .ok bc)
    (hf : ixFfiAccClaimsBytes sf = .ok bf) :
    bc ≠ bf := by
  intro heq
  have h1 := narrowClaimsBytesOfDigest64_byte16 hc
  have h2 := narrowClaimsBytesOfDigest64_byte16 hf
  rw [heq] at h1
  rw [h1] at h2
  unfold IX_CERT_ACC_WHIR_BUS_CODE IX_FFI_ACC_WHIR_BUS_CODE at h2
  cases h2

/-- **Theorem 6 (`verifyIxCertAccWith_sound`):**
Soundness of `.ix.cert` WHIR ACC verification: acceptance implies canonical decode, full
`statement.wf`, exact `B2M16(binaryCoreBytes)` match, exact pinned VK equal to
`policy.expectedPinnedVk`, bounded non-wildcard syscall/stack policy, exact
`verifyBoundWhirEnvelopeV2With` acceptance (`requirePinnedVk := true`), exact mode & strict byte cap,
and exact `B2M16` statement claim digest binding! -/
theorem verifyIxCertAccWith_sound {backend : BoundHop4Backend}
    {trailerBytes binaryCoreBytes : ByteArray} {policy : IxCertAccPolicy} {res : VerifiedIxCertAcc}
    (hacc : verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy = .ok res) :
    decodeIxCertAccTrailer trailerBytes = .ok res.trailer ∧
    res.trailer.statement.wf ∧
    (Ix.Address.B2M16.root binaryCoreBytes).toBytes = res.trailer.statement.binaryCoreB2M16 ∧
    res.trailer.pinnedVkDigest64 = policy.expectedPinnedVk ∧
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
    have hWf := (decodeIxCertAccTrailer_wf hdec).2.1
    split at hacc; · cases hacc
    rename_i hCoreNe
    have hCoreEq : (Ix.Address.B2M16.root binaryCoreBytes).toBytes = trailer.statement.binaryCoreB2M16 := by
      rw [bne_iff_ne] at hCoreNe
      exact Classical.not_not.mp hCoreNe
    split at hacc; · cases hacc
    split at hacc; · cases hacc
    split at hacc; · cases hacc
    rename_i hVkNe
    have hVkPolicyEq : trailer.pinnedVkDigest64 = policy.expectedPinnedVk := by
      rw [bne_iff_ne] at hVkNe
      exact Classical.not_not.mp hVkNe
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
              refine ⟨rfl, hWf, hCoreEq, hVkPolicyEq, rfl, ?_, ?_,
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
Production `.ix.cert` WHIR ACC soundness: acceptance implies `statement.wf`, exact pinned VK
matching `policy.expectedPinnedVk`, and `verifyBoundWhirEnvelopeV2Bytes` acceptance with exact
mode & byte cap (`< 512,000 B` / `< 560,000 B`) and exact `B2M16` binary core + statement claim digest! -/
theorem verifyIxCertAcc_sound {trailerBytes binaryCoreBytes : ByteArray}
    {policy : IxCertAccPolicy} {res : VerifiedIxCertAcc}
    (hacc : verifyIxCertAcc trailerBytes binaryCoreBytes policy = .ok res) :
    decodeIxCertAccTrailer trailerBytes = .ok res.trailer ∧
    res.trailer.statement.wf ∧
    (Ix.Address.B2M16.root binaryCoreBytes).toBytes = res.trailer.statement.binaryCoreB2M16 ∧
    res.trailer.pinnedVkDigest64 = policy.expectedPinnedVk ∧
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
  obtain ⟨hdec, hwf, hcore, hvkPol, _, _, _, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBv, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩ :=
    verifyIxCertAccWith_sound hacc
  have hBytes : verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
      res.trailer.whirEnvelope = .ok res.verifiedWhir.header := by
    unfold verifyBoundWhirEnvelopeV2Bytes
    simp [bind, Except.bind, pure, Except.pure, hBv]
  exact ⟨hdec, hwf, hcore, hvkPol, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBytes, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩

/-- **Theorem 7b (`verifyIxCertAccElfWith_sound`):**
End-to-end soundness of `verifyIxCertAccElfWith` on `ELF64 || 0xCC-sled || E9 24`: acceptance
implies validated ELF64 + `0xCC`-sled + unique `PT_NOTE` extraction, exact
`B2M16(zeroShdr(image[0..coreSize)))` match, exact `policy.expectedPinnedVk` match, `statement.wf`,
and live `verifyBoundWhirEnvelopeV2With` acceptance! -/
theorem verifyIxCertAccElfWith_sound {backend : BoundHop4Backend}
    {image : ByteArray} {policy : IxCertAccPolicy} {res : VerifiedIxCertAccElf}
    (hacc : verifyIxCertAccElfWith backend image policy = .ok res) :
    extractElfIxCertTrailer image = .ok res.extract ∧
    (policy.requireUniquePtNote = true → res.extract.noteProvenance64?.isSome = true) ∧
    verifyIxCertAccWith backend res.extract.trailerBytes
      (zeroShdr (image.extract 0 res.extract.coreSize)) policy = .ok res.acc ∧
    res.acc.trailer.statement.wf ∧
    (Ix.Address.B2M16.root (zeroShdr (image.extract 0 res.extract.coreSize))).toBytes =
      res.acc.trailer.statement.binaryCoreB2M16 ∧
    res.acc.trailer.pinnedVkDigest64 = policy.expectedPinnedVk := by
  unfold verifyIxCertAccElfWith at hacc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hacc
  cases hext : extractElfIxCertTrailer image with
  | error _ => rw [hext] at hacc; cases hacc
  | ok ext =>
    rw [hext] at hacc; dsimp only at hacc
    split at hacc; · cases hacc
    rename_i hNoteOk
    cases hOptN : checkOptEq ext.noteProvenance64? (policy.expectedNoteRoot?.map some)
        "ix.cert ELF64 WHIR ACC: PT_NOTE provenance digest does not match expected claim digest" with
    | error _ => rw [hOptN] at hacc; cases hacc
    | ok _ =>
      rw [hOptN] at hacc; dsimp only at hacc
      cases hAcc : verifyIxCertAccWith backend ext.trailerBytes
          (zeroShdr (image.extract 0 ext.coreSize)) policy with
      | error _ => rw [hAcc] at hacc; cases hacc
      | ok acc =>
        rw [hAcc] at hacc
        cases hacc
        obtain ⟨_, hwf, hcore, hvkPol, _⟩ := verifyIxCertAccWith_sound hAcc
        refine ⟨rfl, ?_, hAcc, hwf, hcore, hvkPol⟩
        intro hreq
        cases hn : ext.noteProvenance64?
        · simp [hreq, hn] at hNoteOk
        · rfl

/-- **Theorem 7c (`verifyIxCertAccElf_sound`):**
Production end-to-end soundness of `verifyIxCertAccElf` on `ELF64 || 0xCC-sled || E9 24`:
acceptance implies `verifyBoundWhirEnvelopeV2Bytes` accepted with `B2M16(zeroShdr(core))`,
`policy.expectedPinnedVk`, `statement.wf`, exact mode cap, and exact statement claim digest! -/
theorem verifyIxCertAccElf_sound {image : ByteArray}
    {policy : IxCertAccPolicy} {res : VerifiedIxCertAccElf}
    (hacc : verifyIxCertAccElf image policy = .ok res) :
    extractElfIxCertTrailer image = .ok res.extract ∧
    res.acc.trailer.statement.wf ∧
    (Ix.Address.B2M16.root (zeroShdr (image.extract 0 res.extract.coreSize))).toBytes =
      res.acc.trailer.statement.binaryCoreB2M16 ∧
    res.acc.trailer.pinnedVkDigest64 = policy.expectedPinnedVk ∧
    ∃ claimsBytes expectedVk clBytes expectedCl,
      ixCertAccClaimsBytes res.acc.trailer.statement = .ok claimsBytes ∧
      verifyBoundWhirEnvelopeV2Bytes res.acc.trailer.pinnedVkDigest64 claimsBytes
        res.acc.trailer.whirEnvelope = .ok res.acc.verifiedWhir.header ∧
      res.acc.verifiedWhir.header.zk = res.acc.trailer.proofMode.isZk ∧
      res.acc.trailer.whirEnvelope.size < res.acc.trailer.proofMode.maxEnvelopeBytes ∧
      isPinnedAggrV7Vk64 res.acc.verifiedWhir.header.innerVkDigest64 = true ∧
      Digest64.ofBytes? res.acc.trailer.pinnedVkDigest64 = some expectedVk ∧
      res.acc.verifiedWhir.header.innerVkDigest64 = expectedVk ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Digest64.ofBytes? clBytes = some expectedCl ∧
      res.acc.verifiedWhir.header.claimDigest64 = expectedCl := by
  obtain ⟨hext, _, hAcc, hwf, hcore, hvkPol⟩ := verifyIxCertAccElfWith_sound hacc
  obtain ⟨_, _, _, _, rest⟩ := verifyIxCertAcc_sound hAcc
  exact ⟨hext, hwf, hcore, hvkPol, rest⟩

/-- **Theorem 8 (`verifyIxFfiAccWith_sound`):**
Soundness of `.ixffi` WHIR ACC verification: acceptance implies canonical decode, `statement.wf`,
exact `B2M16(coreBinaryBytes)` match, exact pinned VK equal to `policy.expectedPinnedVk`,
exact `verifyBoundWhirEnvelopeV2With` acceptance (`requirePinnedVk := true`), exact mode & strict
byte cap, and exact `B2M16` FFI statement claim digest binding! -/
theorem verifyIxFfiAccWith_sound {backend : BoundHop4Backend}
    {trailerBytes coreBinaryBytes : ByteArray} {policy : IxFfiAccPolicy} {res : VerifiedIxFfiAcc}
    (hacc : verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy = .ok res) :
    decodeIxFfiAccTrailer trailerBytes = .ok res.trailer ∧
    res.trailer.statement.wf ∧
    (Ix.Address.B2M16.root coreBinaryBytes).toBytes = res.trailer.statement.coreBinaryB2M16 ∧
    res.trailer.pinnedVkDigest64 = policy.expectedPinnedVk ∧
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
    have hWf := (decodeIxFfiAccTrailer_wf hdec).2.1
    split at hacc; · cases hacc
    rename_i hCoreNe
    have hCoreEq : (Ix.Address.B2M16.root coreBinaryBytes).toBytes = trailer.statement.coreBinaryB2M16 := by
      rw [bne_iff_ne] at hCoreNe
      exact Classical.not_not.mp hCoreNe
    split at hacc; · cases hacc
    rename_i hVkNe
    have hVkPolicyEq : trailer.pinnedVkDigest64 = policy.expectedPinnedVk := by
      rw [bne_iff_ne] at hVkNe
      exact Classical.not_not.mp hVkNe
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
              refine ⟨rfl, hWf, hCoreEq, hVkPolicyEq, rfl, ?_,
                ⟨claimsBytes, expectedVk, clBytes, expectedCl,
                  hCl, hBv, hModeEq, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩
              intro hzk
              cases hm : trailer.proofMode
              · simp [hzk, hm, AccProofMode.isZk] at hNotBadZk
              · rfl

/-- **Theorem 9 (`verifyIxFfiAcc_sound`):**
Production `.ixffi` WHIR ACC soundness: acceptance implies `statement.wf`, exact pinned VK
matching `policy.expectedPinnedVk`, and `verifyBoundWhirEnvelopeV2Bytes` acceptance with exact
mode & byte cap (`< 512,000 B` / `< 560,000 B`) and exact `B2M16` FFI binary + statement claim digest! -/
theorem verifyIxFfiAcc_sound {trailerBytes coreBinaryBytes : ByteArray}
    {policy : IxFfiAccPolicy} {res : VerifiedIxFfiAcc}
    (hacc : verifyIxFfiAcc trailerBytes coreBinaryBytes policy = .ok res) :
    decodeIxFfiAccTrailer trailerBytes = .ok res.trailer ∧
    res.trailer.statement.wf ∧
    (Ix.Address.B2M16.root coreBinaryBytes).toBytes = res.trailer.statement.coreBinaryB2M16 ∧
    res.trailer.pinnedVkDigest64 = policy.expectedPinnedVk ∧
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
  obtain ⟨hdec, hwf, hcore, hvkPol, _, _, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBv, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩ :=
    verifyIxFfiAccWith_sound hacc
  have hBytes : verifyBoundWhirEnvelopeV2Bytes res.trailer.pinnedVkDigest64 claimsBytes
      res.trailer.whirEnvelope = .ok res.verifiedWhir.header := by
    unfold verifyBoundWhirEnvelopeV2Bytes
    simp [bind, Except.bind, pure, Except.pure, hBv]
  exact ⟨hdec, hwf, hcore, hvkPol, ⟨claimsBytes, expectedVk, clBytes, expectedCl,
    hCl, hBytes, hMode, hlt, hpin, hVkOpt, hVkEq, hClV7, hClOpt, hClEq⟩⟩

/-- **Theorem 10 (`verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk`):**
Fail-closed tamper & wrong-VK rejection for `.ix.cert` WHIR ACC across ANY `BoundHop4Backend`. -/
theorem verifyIxCertAcc_rejects_binary_tamper_and_unpinned_vk (backend : BoundHop4Backend)
    (trailerBytes binaryCoreBytes : ByteArray) (policy : IxCertAccPolicy) :
    (∀ t, decodeIxCertAccTrailer trailerBytes = .ok t →
      ((Ix.Address.B2M16.root binaryCoreBytes).toBytes ≠ t.statement.binaryCoreB2M16 ∨
       t.pinnedVkDigest64 ≠ policy.expectedPinnedVk ∨
       (∀ d, Digest64.ofBytes? t.pinnedVkDigest64 = some d → isPinnedAggrV7Vk64 d = false)) →
      (verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy).isOk = false) := by
  intro t hdec hbad
  cases hres : verifyIxCertAccWith backend trailerBytes binaryCoreBytes policy with
  | error _ => rfl
  | ok res =>
    obtain ⟨hdec', _, hcore, hvkPol, _, _, _, ⟨_, expectedVk, _, _, _, _, _, _, hpin, hVkOpt, hVkEq, _, _, _⟩⟩ :=
      verifyIxCertAccWith_sound hres
    rw [hdec] at hdec'
    cases hdec'
    rcases hbad with hne | hvkne | hunpin
    · exact False.elim (hne hcore)
    · exact False.elim (hvkne hvkPol)
    · have hf := hunpin expectedVk hVkOpt
      rw [hVkEq] at hpin; rw [hpin] at hf; cases hf

/-- **Theorem 11 (`verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk`):**
Fail-closed tamper & wrong-VK rejection for `.ixffi` WHIR ACC across ANY `BoundHop4Backend`. -/
theorem verifyIxFfiAcc_rejects_binary_tamper_and_unpinned_vk (backend : BoundHop4Backend)
    (trailerBytes coreBinaryBytes : ByteArray) (policy : IxFfiAccPolicy) :
    (∀ t, decodeIxFfiAccTrailer trailerBytes = .ok t →
      ((Ix.Address.B2M16.root coreBinaryBytes).toBytes ≠ t.statement.coreBinaryB2M16 ∨
       t.pinnedVkDigest64 ≠ policy.expectedPinnedVk ∨
       (∀ d, Digest64.ofBytes? t.pinnedVkDigest64 = some d → isPinnedAggrV7Vk64 d = false)) →
      (verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy).isOk = false) := by
  intro t hdec hbad
  cases hres : verifyIxFfiAccWith backend trailerBytes coreBinaryBytes policy with
  | error _ => rfl
  | ok res =>
    obtain ⟨hdec', _, hcore, hvkPol, _, _, ⟨_, expectedVk, _, _, _, _, _, _, hpin, hVkOpt, hVkEq, _, _, _⟩⟩ :=
      verifyIxFfiAccWith_sound hres
    rw [hdec] at hdec'
    cases hdec'
    rcases hbad with hne | hvkne | hunpin
    · exact False.elim (hne hcore)
    · exact False.elim (hvkne hvkPol)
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

/-- info: 'Ix.Cert.Whir.AccTrailer.decodeIxCertAccTrailer_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.decodeIxCertAccTrailer_wf

/-- info: 'Ix.Cert.Whir.AccTrailer.decodeIxFfiAccTrailer_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.decodeIxFfiAccTrailer_wf

/-- info: 'Ix.Cert.Whir.AccTrailer.accTrailer_prefix_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.accTrailer_prefix_disjoint

/-- info: 'Ix.Cert.Whir.AccTrailer.ixCertAccClaimsBytes_disjoint_ixFfiAccClaimsBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.ixCertAccClaimsBytes_disjoint_ixFfiAccClaimsBytes

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxCertAcc_sound

/-- info: 'Ix.Cert.Whir.AccTrailer.verifyIxCertAccElf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.AccTrailer.verifyIxCertAccElf_sound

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
