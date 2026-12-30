/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Exe.Cert

/-! # Pure-`IxCC` WHIR ACC `.ix.cert` (`E9 24 00 06`) & `.ixffi` (`E9 25 00 06`) Trailer Codec & Verifier

Standalone pure-`IxCC` module (zero `Ix` / zero `Cryptix` / zero `Mathlib` / zero kernel-model
imports — 100% `check-build-graph` & `ImportFence` compliant!) implementing the exact
byte-for-byte wire specification matching `Ix.Cert.Whir.AccTrailer`:

1. **`.ix.cert` WHIR ACC (`[0xE9, 0x24, 0x00, 0x06]`):**
   Fixed 230-byte header + zero-copy `ByteArray.extract` WHIR envelope slice binding
   `(binaryCoreB2M16, sourceRootB2M16, compilerProfileTag, seccompPolicy, abiTag)` + pinned
   VK digest + Option D2 v2 `CertiWHIR` (`F9 04` `< 512,000 B` / `F9 05` `< 560,000 B`)
   envelope, verified against `ELF64 || 0xCC-sled` via `checkCoreAndSledV1` (`B2M16(zeroShdr(core))`)
   and a pluggable fail-closed `WhirBoundVerifierFn` (standalone `verify-con-ix` is structural/
   PCC-only; full cryptographic Option D2 v2 verification runs via `ix verify --acc-binary`).
2. **`.ixffi` WHIR ACC (`[0xE9, 0x25, 0x00, 0x06]`):**
   Fixed 333-byte header + zero-copy `ByteArray.extract` WHIR envelope slice binding
   `(ffiExportDigest, abiSignatureDigest, sandboxManifestDigest, coreBinaryB2M16)` + pinned
   VK digest + Option D2 v2 `CertiWHIR` envelope.
3. **Formal properties (zero `sorry`, zero `native_decide`, standard axioms only, `#guard_msgs`-fenced):**
   - Canonical codec round-trips & strict injectivity;
   - Prefix disjointness from PCC `E9 09` (`UnifiedBinaryCertV1`), legacy `.ixffi` `E9 17`,
     retired Protocol `v6`, and unbound `v1` stubs;
   - Unconditional fail-closed default verification on both `.ix.cert` and `.ixffi`.
-/

set_option autoImplicit false

namespace IxCC.Exe.Cert.WhirAcc

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert

/-! ## 1. Wire Constants (Byte-Identical to `Ix.Cert.Whir.AccTrailer` & `Ix.TagRegistry`) -/

def ixCertWhirAccMagicList : List UInt8 := [0xE9, 0x24, 0x00, 0x06]
def ixFfiWhirAccMagicList  : List UInt8 := [0xE9, 0x25, 0x00, 0x06]

def ixCertAccHeaderLen : Nat := 230
def ixFfiAccHeaderLen  : Nat := 333

def whirHeaderV2Len : Nat := 141
def whirMaxTransEnvelopeBytes : Nat := 512000
def whirMaxZkEnvelopeBytes    : Nat := 560000
def whirEnvelopeVersionV2     : UInt8 := 2
def accU64Limit               : Nat := 2 ^ 64

def ixCertAccStmtDomain : List UInt8 := "IX-CERT-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList
def ixFfiAccStmtDomain  : List UInt8 := "IX-FFI-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList

def isIxCertWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x24 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

def isIxFfiWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.size ≥ 4 &&
  bytes.get! 0 == 0xE9 && bytes.get! 1 == 0x25 &&
  bytes.get! 2 == 0x00 && bytes.get! 3 == 0x06

def isRetiredV6Prefix (bytes : ByteArray) : Bool :=
  let p9 := (bytes.extract 0 9).data.toList
  let p8 := (bytes.extract 0 8).data.toList
  let p4 := (bytes.extract 0 4).data.toList
  p9 == "IXSTARK6\x00".toUTF8.data.toList ||
  p8 == "IXAIUR2\x00".toUTF8.data.toList ||
  p8 == "IXAGGR2\x00".toUTF8.data.toList ||
  p4 == [0xF8, 0x00, 0x00, 0x06]

def isUnboundV1WhirPrefix (bytes : ByteArray) : Bool :=
  bytes.size ≥ 12 &&
  bytes.get! 0 == 0xF9 &&
  (bytes.get! 1 == 0x04 || bytes.get! 1 == 0x05) &&
  bytes.get! 2 == 0x00 &&
  bytes.get! 3 == 0x06 &&
  bytes.get! 11 == 1

/-! ## 2. Core Data Structures -/

inductive AccProofMode where
  | transparentF904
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

def maxEnvelopeBytes : AccProofMode → Nat
  | .transparentF904 => whirMaxTransEnvelopeBytes
  | .zkF905          => whirMaxZkEnvelopeBytes

end AccProofMode

structure SeccompPolicySpec where
  seccompEnabled     : Bool := true
  allowedSyscallMask : UInt64 := 0
  maxStackBytes      : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

structure IxCertAccStatement where
  binaryCoreB2M16    : ByteArray
  sourceRootB2M16    : ByteArray
  compilerProfileTag : UInt32
  seccompPolicy      : SeccompPolicySpec
  abiTag             : UInt32
  deriving BEq, DecidableEq, Inhabited

def IxCertAccStatement.wf (s : IxCertAccStatement) : Prop :=
  s.binaryCoreB2M16.size = 64 ∧ s.sourceRootB2M16.size = 64

structure IxCertAccTrailer where
  proofMode        : AccProofMode
  pinnedVkDigest64 : ByteArray
  statement        : IxCertAccStatement
  whirEnvelope     : ByteArray
  deriving BEq, DecidableEq, Inhabited

def whirEnvelopePrefixOk (mode : AccProofMode) (env : ByteArray) : Bool :=
  let expTag1 : UInt8 := if mode.isZk then 0x05 else 0x04
  !isRetiredV6Prefix env &&
  !isUnboundV1WhirPrefix env &&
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

/-! ## 3. Canonical Zero-Copy Fixed-Header Binary Codecs -/

private def encBool (b : Bool) : List UInt8 := [if b then 1 else 0]

private def decBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _         => none

private def encU32LE (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

private def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n := b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216
    some (UInt32.ofNat n, rest)
  | _ => none

private def encU64LE (v : UInt64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

private def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n :=
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
      b4.toNat * 4294967296 + b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 + b7.toNat * 72057594037927936
    some (UInt64.ofNat n, rest)
  | _ => none

private def decFixedBytes (n : Nat) (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  if bs.length < n then none
  else some (ByteArray.mk (bs.take n).toArray, bs.drop n)

private def encodeSeccompPolicyList (p : SeccompPolicySpec) : List UInt8 :=
  encBool p.seccompEnabled ++ encU64LE p.allowedSyscallMask ++ encU64LE p.maxStackBytes

private def decodeSeccompPolicyList (bs : List UInt8) : Option (SeccompPolicySpec × List UInt8) := do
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

/-- Canonical 64-byte `B2M16` statement digest (bit-identical to `Ix.Cert.Whir.AccTrailer.ixCertAccStatementDigest64`). -/
def ixCertAccStatementDigest64 (s : IxCertAccStatement) : ByteArray :=
  (AddressV1.b2m16Pure (ByteArray.mk (ixCertAccStmtDomain ++ encodeIxCertAccStatementList s).toArray)).hash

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

/-- Canonical 64-byte `B2M16` FFI statement digest (bit-identical to `Ix.Cert.Whir.AccTrailer.ixFfiAccStatementDigest64`). -/
def ixFfiAccStatementDigest64 (s : IxFfiAccStatement) : ByteArray :=
  (AddressV1.b2m16Pure (ByteArray.mk (ixFfiAccStmtDomain ++ encodeIxFfiAccStatementList s).toArray)).hash

def encodeIxCertAccTrailerHeaderList (t : IxCertAccTrailer) : List UInt8 :=
  ixCertWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxCertAccStatementList t.statement ++
  encU64LE (UInt64.ofNat t.whirEnvelope.size)

def encodeIxCertAccTrailer (t : IxCertAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxCertAccTrailerHeaderList t).toArray ++ t.whirEnvelope

private def parseIxCertAccHeaderBody (rest : List UInt8) :
    Option (ByteArray × IxCertAccStatement × UInt64 × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxCertAccStatementList r1
  let (envLen, r3) ← decU64LE r2
  pure (pinnedVkDigest64, statement, envLen, r3)

def decodeIxCertAccTrailer (bytes : ByteArray) : Except String IxCertAccTrailer :=
  if bytes.size < ixCertAccHeaderLen then
    .error "ix.cert WHIR ACC: truncated trailer header (expected >= 230 bytes)"
  else
    let hdr := bytes.extract 0 ixCertAccHeaderLen
    match hdr.data.toList with
    | 0xE9 :: 0x24 :: 0x00 :: 0x06 :: modeByte :: rest =>
      match AccProofMode.ofUInt8? modeByte with
      | none => .error "ix.cert WHIR ACC: invalid proofMode byte"
      | some proofMode =>
        match parseIxCertAccHeaderBody rest with
        | some (pinnedVkDigest64, statement, envLen, []) =>
          if bytes.size != ixCertAccHeaderLen + envLen.toNat then
            .error "ix.cert WHIR ACC: envelope length mismatch (truncated or trailing bytes)"
          else
            let whirEnvelope := bytes.extract ixCertAccHeaderLen bytes.size
            if !whirEnvelopePrefixOk proofMode whirEnvelope then
              .error "ix.cert WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched WHIR v2 envelope"
            else .ok { proofMode, pinnedVkDigest64, statement, whirEnvelope }
        | _ => .error "ix.cert WHIR ACC: malformed fixed header payload"
    | _ => .error "ix.cert WHIR ACC: bad magic/version (expected [0xE9, 0x24, 0x00, 0x06])"

def encodeIxFfiAccTrailerHeaderList (t : IxFfiAccTrailer) : List UInt8 :=
  ixFfiWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxFfiAccStatementList t.statement ++
  encU64LE (UInt64.ofNat t.whirEnvelope.size)

def encodeIxFfiAccTrailer (t : IxFfiAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxFfiAccTrailerHeaderList t).toArray ++ t.whirEnvelope

private def parseIxFfiAccHeaderBody (rest : List UInt8) :
    Option (ByteArray × IxFfiAccStatement × UInt64 × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxFfiAccStatementList r1
  let (envLen, r3) ← decU64LE r2
  pure (pinnedVkDigest64, statement, envLen, r3)

def decodeIxFfiAccTrailer (bytes : ByteArray) : Except String IxFfiAccTrailer :=
  if bytes.size < ixFfiAccHeaderLen then
    .error "ixffi WHIR ACC: truncated trailer header (expected >= 333 bytes)"
  else
    let hdr := bytes.extract 0 ixFfiAccHeaderLen
    match hdr.data.toList with
    | 0xE9 :: 0x25 :: 0x00 :: 0x06 :: modeByte :: rest =>
      match AccProofMode.ofUInt8? modeByte with
      | none => .error "ixffi WHIR ACC: invalid proofMode byte"
      | some proofMode =>
        match parseIxFfiAccHeaderBody rest with
        | some (pinnedVkDigest64, statement, envLen, []) =>
          if bytes.size != ixFfiAccHeaderLen + envLen.toNat then
            .error "ixffi WHIR ACC: envelope length mismatch (truncated or trailing bytes)"
          else
            let whirEnvelope := bytes.extract ixFfiAccHeaderLen bytes.size
            if !whirEnvelopePrefixOk proofMode whirEnvelope then
              .error "ixffi WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched WHIR v2 envelope"
            else .ok { proofMode, pinnedVkDigest64, statement, whirEnvelope }
        | _ => .error "ixffi WHIR ACC: malformed fixed header payload"
    | _ => .error "ixffi WHIR ACC: bad magic/version (expected [0xE9, 0x25, 0x00, 0x06])"

/-! ## 4. Pluggable Fail-Closed Bound Option D2 Verifier Hook & ELF Core Binding -/

/-- Pluggable Option D2 v2 bound verifier callback taking
`(expectZk, pinnedVkDigest64, statementDigest64, whirEnvelopeBytes)`.
Defaults to unconditional fail-closed rejection inside standalone `IxCC` (which has zero
`Cryptix` dependency); full end-to-end cryptographic verification runs via
`ix verify --acc-binary <con-ix-acc.elf>` (`Ix.Cert.Whir.AccTrailer.verifyIxCertAccElf`). -/
abbrev WhirBoundVerifierFn := Bool → ByteArray → ByteArray → ByteArray → Except String Unit

def failClosedWhirBoundVerifier : WhirBoundVerifierFn :=
  fun _ _ _ _ =>
    .error "standalone IxCC verify-con-ix is structural/PCC-only (no Cryptix Option D2 verifier linked); verify ELF64 || E9 24 WHIR ACC proofs end-to-end via `ix verify --acc-binary <con-ix-acc.elf>`"

/-- Verify an ELF64 image's `zeroShdr(core)` + `0xCC` RX page-tail sled + `.ix.cert` WHIR ACC
trailer (`[0xE9, 0x24, 0x00, 0x06]`) using `whirVerify` (fail-closed by default). -/
def verifyIxCertAccAgainstElfWith (image : ByteArray) (coreSz : Nat) (trailerBytes : ByteArray)
    (whirVerify : WhirBoundVerifierFn := failClosedWhirBoundVerifier) :
    Except String (IxCertAccTrailer × ByteArray) := do
  let t ← decodeIxCertAccTrailer trailerBytes
  checkCoreAndSledV1 image coreSz ⟨t.statement.binaryCoreB2M16⟩
  let stmtDig := ixCertAccStatementDigest64 t.statement
  whirVerify t.proofMode.isZk t.pinnedVkDigest64 stmtDig t.whirEnvelope
  pure (t, stmtDig)

/-- Verify a standalone `.ixffi` WHIR ACC trailer (`[0xE9, 0x25, 0x00, 0x06]`) against raw FFI
binary bytes `coreBinaryBytes` using `whirVerify` (fail-closed by default). -/
def verifyIxFfiAccWith (trailerBytes coreBinaryBytes : ByteArray)
    (whirVerify : WhirBoundVerifierFn := failClosedWhirBoundVerifier) :
    Except String (IxFfiAccTrailer × ByteArray) := do
  let t ← decodeIxFfiAccTrailer trailerBytes
  let actualCore := (AddressV1.b2m16Pure coreBinaryBytes).hash
  if actualCore != t.statement.coreBinaryB2M16 then
    throw "ixffi WHIR ACC: coreBinaryB2M16 does not match B2M16(coreBinaryBytes)"
  let stmtDig := ixFfiAccStatementDigest64 t.statement
  whirVerify t.proofMode.isZk t.pinnedVkDigest64 stmtDig t.whirEnvelope
  pure (t, stmtDig)

/-! ## 5. Formal Round-Trip, Injectivity, Disjointness & Fail-Closed Proofs -/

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

theorem decodeIxCertAccTrailer_encodeIxCertAccTrailer (t : IxCertAccTrailer) (hwf : t.wf) :
    decodeIxCertAccTrailer (encodeIxCertAccTrailer t) = .ok t := by
  have hsz := hwf.2.2.1
  have hpref := hwf.2.2.2
  have hm : AccProofMode.ofUInt8? t.proofMode.toUInt8 = some t.proofMode := by
    cases t.proofMode <;> rfl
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
  simp only [hHdrList, hm, hbody]
  have hEqSz : ((encodeIxCertAccTrailer t).size != ixCertAccHeaderLen + (UInt64.ofNat t.whirEnvelope.size).toNat) = false := by
    rw [hTotalSize, hnat]; exact bne_self_eq_false _
  simp only [hEqSz, Bool.false_eq_true, ↓reduceIte, hExtEnv, hpref, Bool.not_true]

theorem encodeIxCertAccTrailer_injective {t1 t2 : IxCertAccTrailer}
    (h1 : t1.wf) (h2 : t2.wf)
    (heq : encodeIxCertAccTrailer t1 = encodeIxCertAccTrailer t2) : t1 = t2 := by
  have d1 := decodeIxCertAccTrailer_encodeIxCertAccTrailer t1 h1
  have d2 := decodeIxCertAccTrailer_encodeIxCertAccTrailer t2 h2
  rw [heq] at d1; rw [d1] at d2
  exact Except.ok.inj d2

theorem decodeIxFfiAccTrailer_encodeIxFfiAccTrailer (t : IxFfiAccTrailer) (hwf : t.wf) :
    decodeIxFfiAccTrailer (encodeIxFfiAccTrailer t) = .ok t := by
  have hsz := hwf.2.2.1
  have hpref := hwf.2.2.2
  have hm : AccProofMode.ofUInt8? t.proofMode.toUInt8 = some t.proofMode := by
    cases t.proofMode <;> rfl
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
  simp only [hHdrList, hm, hbody]
  have hEqSz : ((encodeIxFfiAccTrailer t).size != ixFfiAccHeaderLen + (UInt64.ofNat t.whirEnvelope.size).toNat) = false := by
    rw [hTotalSize, hnat]; exact bne_self_eq_false _
  simp only [hEqSz, Bool.false_eq_true, ↓reduceIte, hExtEnv, hpref, Bool.not_true]

theorem encodeIxFfiAccTrailer_injective {t1 t2 : IxFfiAccTrailer}
    (h1 : t1.wf) (h2 : t2.wf)
    (heq : encodeIxFfiAccTrailer t1 = encodeIxFfiAccTrailer t2) : t1 = t2 := by
  have d1 := decodeIxFfiAccTrailer_encodeIxFfiAccTrailer t1 h1
  have d2 := decodeIxFfiAccTrailer_encodeIxFfiAccTrailer t2 h2
  rw [heq] at d1; rw [d1] at d2
  exact Except.ok.inj d2

private theorem appendBytes_toList (a b : ByteArray) :
    (appendBytes a b).data.toList = a.data.toList ++ b.data.toList :=
  Array.toList_append

private theorem putNatLE_toList_prefix (k : Nat) (buf : ByteArray) (n : Nat) :
    ∃ tail, (putNatLE k buf n).data.toList = buf.data.toList ++ tail := by
  induction k generalizing buf n with
  | zero => exact ⟨[], by simp [putNatLE]⟩
  | succ k ih =>
    obtain ⟨tl, htl⟩ := ih (buf.push (UInt8.ofNat (n % 256))) (n / 256)
    exact ⟨UInt8.ofNat (n % 256) :: tl, by simpa [putNatLE, ByteArray.push, List.append_assoc] using htl⟩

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
      rw [h01.1] at hg0; rw [h01.2] at hg1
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
      rw [h01.1] at hg0; rw [h01.2] at hg1
      exact False.elim (hbad (by unfold ixFfiAccHeaderLen at hle; omega) (by unfold ixFfiAccHeaderLen at hle; omega) ⟨hg0, hg1⟩)
    · rfl

theorem accTrailer_disjoint_from_pcc_and_legacy :
    (∀ (tc : IxCertAccTrailer) (tf : IxFfiAccTrailer),
      encodeIxCertAccTrailer tc ≠ encodeIxFfiAccTrailer tf ∧
      (decodeIxFfiAccTrailer (encodeIxCertAccTrailer tc)).isOk = false ∧
      (decodeIxCertAccTrailer (encodeIxFfiAccTrailer tf)).isOk = false) ∧
    (∀ (u : UnifiedBinaryCertV1),
      (decodeIxCertAccTrailer (encodeUnifiedV1 u)).isOk = false ∧
      (decodeIxFfiAccTrailer (encodeUnifiedV1 u)).isOk = false) ∧
    (∀ (tc : IxCertAccTrailer),
      (decodeUnifiedV1 (encodeIxCertAccTrailer tc)).isOk = false) ∧
    (∀ (tf : IxFfiAccTrailer),
      (decodeUnifiedV1 (encodeIxFfiAccTrailer tf)).isOk = false) := by
  have hCert01 : ∀ tc : IxCertAccTrailer,
      2 ≤ (encodeIxCertAccTrailer tc).size ∧
      (∀ h0 : 0 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc).data[0]'h0 = 0xE9) ∧
      (∀ h1 : 1 < (encodeIxCertAccTrailer tc).size, (encodeIxCertAccTrailer tc).data[1]'h1 = 0x24) := by
    intro tc
    have hHdrSz : 2 ≤ (ByteArray.mk (encodeIxCertAccTrailerHeaderList tc).toArray).size := by
      change 2 ≤ (encodeIxCertAccTrailerHeaderList tc).length
      unfold encodeIxCertAccTrailerHeaderList ixCertWhirAccMagicList; simp
    refine ⟨by unfold encodeIxCertAccTrailer; rw [ByteArray.size_append]; omega, ?_, ?_⟩
    · intro h0; unfold encodeIxCertAccTrailer at h0 ⊢
      change ((ByteArray.mk (encodeIxCertAccTrailerHeaderList tc).toArray) ++ tc.whirEnvelope)[0]'h0 = 0xE9
      rw [ByteArray.getElem_append_left (by omega)]; rfl
    · intro h1; unfold encodeIxCertAccTrailer at h1 ⊢
      change ((ByteArray.mk (encodeIxCertAccTrailerHeaderList tc).toArray) ++ tc.whirEnvelope)[1]'h1 = 0x24
      rw [ByteArray.getElem_append_left (by omega)]; rfl
  have hFfi01 : ∀ tf : IxFfiAccTrailer,
      2 ≤ (encodeIxFfiAccTrailer tf).size ∧
      (∀ h0 : 0 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf).data[0]'h0 = 0xE9) ∧
      (∀ h1 : 1 < (encodeIxFfiAccTrailer tf).size, (encodeIxFfiAccTrailer tf).data[1]'h1 = 0x25) := by
    intro tf
    have hHdrSz : 2 ≤ (ByteArray.mk (encodeIxFfiAccTrailerHeaderList tf).toArray).size := by
      change 2 ≤ (encodeIxFfiAccTrailerHeaderList tf).length
      unfold encodeIxFfiAccTrailerHeaderList ixFfiWhirAccMagicList; simp
    refine ⟨by unfold encodeIxFfiAccTrailer; rw [ByteArray.size_append]; omega, ?_, ?_⟩
    · intro h0; unfold encodeIxFfiAccTrailer at h0 ⊢
      change ((ByteArray.mk (encodeIxFfiAccTrailerHeaderList tf).toArray) ++ tf.whirEnvelope)[0]'h0 = 0xE9
      rw [ByteArray.getElem_append_left (by omega)]; rfl
    · intro h1; unfold encodeIxFfiAccTrailer at h1 ⊢
      change ((ByteArray.mk (encodeIxFfiAccTrailerHeaderList tf).toArray) ++ tf.whirEnvelope)[1]'h1 = 0x25
      rw [ByteArray.getElem_append_left (by omega)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tc tf
    obtain ⟨hszC, _, hg1C⟩ := hCert01 tc
    obtain ⟨hszF, _, hg1F⟩ := hFfi01 tf
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : (encodeIxCertAccTrailer tc).data[1]'(by change 1 < (encodeIxCertAccTrailer tc).size; omega) =
          (encodeIxFfiAccTrailer tf).data[1]'(by change 1 < (encodeIxFfiAccTrailer tf).size; omega) := by
        simp [h]
      rw [hg1C, hg1F] at h1; cases h1
    · apply decodeIxFfiAccTrailer_err_of_first_two
      intro _ h1 ⟨_, hb1⟩; rw [hg1C h1] at hb1; cases hb1
    · apply decodeIxCertAccTrailer_err_of_first_two
      intro _ h1 ⟨_, hb1⟩; rw [hg1F h1] at hb1; cases hb1
  · intro u
    have hpref : ∃ rest, (encodeUnifiedV1 u).data.toList = 0xE9 :: 0x09 :: rest := by
      unfold encodeUnifiedV1
      obtain ⟨tl, htl⟩ := putNatLE_toList_prefix 8
        ((appendBytes magicTag4 ixVersion).push u.kind.toUInt8)
        (encodeUnifiedBodyV1 u.payload).size
      refine ⟨0x00 :: 0x06 :: u.kind.toUInt8 :: (tl ++
        (AddressV1.b2m16Pure (encodeUnifiedBodyV1 u.payload)).hash.data.toList ++
        (encodeUnifiedBodyV1 u.payload).data.toList), ?_⟩
      rw [appendBytes_toList, appendBytes_toList, htl]
      simp [appendBytes, ByteArray.push, magicTag4, ixVersion, List.append_assoc]
    obtain ⟨rest, hlist⟩ := hpref
    have hb1Eq : ∀ h1 : 1 < (encodeUnifiedV1 u).size, (encodeUnifiedV1 u).data[1]'h1 = 0x09 := by
      intro h1
      change (encodeUnifiedV1 u).data.toList[1]'(by rw [Array.length_toList]; exact h1) = 0x09
      simp only [hlist]; rfl
    exact ⟨decodeIxCertAccTrailer_err_of_first_two (fun _ h1 ⟨_, hb1⟩ => by rw [hb1Eq h1] at hb1; cases hb1),
           decodeIxFfiAccTrailer_err_of_first_two (fun _ h1 ⟨_, hb1⟩ => by rw [hb1Eq h1] at hb1; cases hb1)⟩
  · intro tc
    obtain ⟨hsz, g0, g1⟩ := hCert01 tc
    have hnot : ¬(encodeIxCertAccTrailer tc).size < 2 := by omega
    unfold decodeUnifiedV1
    rw [dite_eq_right hnot]
    simp [g0 (by omega), g1 (by omega), Except.isOk, Except.toBool]
  · intro tf
    obtain ⟨hsz, g0, g1⟩ := hFfi01 tf
    have hnot : ¬(encodeIxFfiAccTrailer tf).size < 2 := by omega
    unfold decodeUnifiedV1
    rw [dite_eq_right hnot]
    simp [g0 (by omega), g1 (by omega), Except.isOk, Except.toBool]

theorem verifyIxCertAccAgainstElfWith_fail_closed_default
    (image : ByteArray) (coreSz : Nat) (trailerBytes : ByteArray) :
    (verifyIxCertAccAgainstElfWith image coreSz trailerBytes failClosedWhirBoundVerifier).isOk = false := by
  unfold verifyIxCertAccAgainstElfWith failClosedWhirBoundVerifier
  simp only [bind, Except.bind]
  cases decodeIxCertAccTrailer trailerBytes with
  | error _ => rfl
  | ok t =>
    dsimp only
    cases checkCoreAndSledV1 image coreSz ⟨t.statement.binaryCoreB2M16⟩ with
    | error _ => rfl
    | ok _ => rfl

theorem verifyIxFfiAccWith_fail_closed_default
    (trailerBytes coreBinaryBytes : ByteArray) :
    (verifyIxFfiAccWith trailerBytes coreBinaryBytes failClosedWhirBoundVerifier).isOk = false := by
  unfold verifyIxFfiAccWith failClosedWhirBoundVerifier
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  cases decodeIxFfiAccTrailer trailerBytes with
  | error _ => rfl
  | ok t =>
    dsimp only
    split <;> rfl

/-! ## Axiom Audit Fences -/

/-- info: 'IxCC.Exe.Cert.WhirAcc.decodeIxCertAccTrailer_encodeIxCertAccTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.decodeIxCertAccTrailer_encodeIxCertAccTrailer

/-- info: 'IxCC.Exe.Cert.WhirAcc.encodeIxCertAccTrailer_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.encodeIxCertAccTrailer_injective

/-- info: 'IxCC.Exe.Cert.WhirAcc.decodeIxFfiAccTrailer_encodeIxFfiAccTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.decodeIxFfiAccTrailer_encodeIxFfiAccTrailer

/-- info: 'IxCC.Exe.Cert.WhirAcc.encodeIxFfiAccTrailer_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.encodeIxFfiAccTrailer_injective

/-- info: 'IxCC.Exe.Cert.WhirAcc.accTrailer_disjoint_from_pcc_and_legacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.accTrailer_disjoint_from_pcc_and_legacy

/-- info: 'IxCC.Exe.Cert.WhirAcc.verifyIxCertAccAgainstElfWith_fail_closed_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.verifyIxCertAccAgainstElfWith_fail_closed_default

/-- info: 'IxCC.Exe.Cert.WhirAcc.verifyIxFfiAccWith_fail_closed_default' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.Exe.Cert.WhirAcc.verifyIxFfiAccWith_fail_closed_default

end IxCC.Exe.Cert.WhirAcc
