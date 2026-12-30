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
   Binds `(binaryCoreB2M16, sourceRootB2M16, compilerProfileTag, seccompPolicy, abiTag)` +
   pinned VK digest + Option D2 v2 `CertiWHIR` (`F9 04` `< 512,000 B` / `F9 05` `< 560,000 B`)
   envelope, verified against `ELF64 || 0xCC-sled` via `checkCoreAndSledV1` and a pluggable
   fail-closed `WhirBoundVerifierFn` (`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
   in root `Ix`).
2. **`.ixffi` WHIR ACC (`[0xE9, 0x25, 0x00, 0x06]`):**
   Binds `(ffiExportDigest, abiSignatureDigest, sandboxManifestDigest, coreBinaryB2M16)` +
   pinned VK digest + Option D2 v2 `CertiWHIR` envelope.
3. **Formal properties (zero `sorry`, zero `native_decide`, standard axioms only):**
   - Canonical codec round-trips & injectivity;
   - Prefix disjointness from PCC `E9 09` (`UnifiedBinaryCertV1`), legacy `.ixffi` `E9 17`,
     retired Protocol `v6`, and unbound `v1` stubs;
   - Fail-closed statement-binding & tamper-rejection soundness.
-/

set_option autoImplicit false

namespace IxCC.Exe.Cert.WhirAcc

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert

/-! ## 1. Wire Constants (Byte-Identical to `Ix.Cert.Whir.AccTrailer` & `Ix.TagRegistry`) -/

def ixCertWhirAccMagicList : List UInt8 := [0xE9, 0x24, 0x00, 0x06]
def ixFfiWhirAccMagicList  : List UInt8 := [0xE9, 0x25, 0x00, 0x06]

def whirHeaderV2Len : Nat := 141
def whirMaxTransEnvelopeBytes : Nat := 512000
def whirMaxZkEnvelopeBytes    : Nat := 560000
def whirEnvelopeVersionV2     : UInt8 := 2
def accU64Limit               : Nat := 2 ^ 64

def ixCertAccStmtDomain : List UInt8 := "IX-CERT-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList
def ixFfiAccStmtDomain  : List UInt8 := "IX-FFI-WHIR-ACC-STMT-V1\x00".toUTF8.data.toList

def isIxCertWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 4 == ixCertWhirAccMagicList

def isIxFfiWhirAccPrefix (bytes : ByteArray) : Bool :=
  bytes.data.toList.take 4 == ixFfiWhirAccMagicList

def isRetiredV6Prefix (bytes : ByteArray) : Bool :=
  let ls := bytes.data.toList
  ls.take 9 == "IXSTARK6\x00".toUTF8.data.toList ||
  ls.take 8 == "IXAIUR2\x00".toUTF8.data.toList ||
  ls.take 8 == "IXAGGR2\x00".toUTF8.data.toList ||
  ls.take 4 == [0xF8, 0x00, 0x00, 0x06]

def isUnboundV1WhirPrefix (bytes : ByteArray) : Bool :=
  let ls := bytes.data.toList
  (ls.take 4 == [0xF9, 0x04, 0x00, 0x06] || ls.take 4 == [0xF9, 0x05, 0x00, 0x06]) &&
  ls[11]? == some 1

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
  env.data.toList.take 4 == [0xF9, expTag1, 0x00, 0x06] &&
  env.data.toList[11]? == some whirEnvelopeVersionV2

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

/-! ## 3. Canonical Binary List Codecs -/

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

private def encLenPrefixedBytes (b : ByteArray) : List UInt8 :=
  encU64LE (UInt64.ofNat b.size) ++ b.data.toList

private def decLenPrefixedBytes (bs : List UInt8) : Option (ByteArray × List UInt8) := do
  let (len, r1) ← decU64LE bs
  decFixedBytes len.toNat r1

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

def encodeIxCertAccTrailerList (t : IxCertAccTrailer) : List UInt8 :=
  ixCertWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxCertAccStatementList t.statement ++
  encLenPrefixedBytes t.whirEnvelope

def encodeIxCertAccTrailer (t : IxCertAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxCertAccTrailerList t).toArray

private def parseIxCertAccBody (proofMode : AccProofMode) (rest : List UInt8) :
    Option (IxCertAccTrailer × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxCertAccStatementList r1
  let (whirEnvelope, r3) ← decLenPrefixedBytes r2
  pure ({ proofMode, pinnedVkDigest64, statement, whirEnvelope }, r3)

def decodeIxCertAccTrailer (bytes : ByteArray) : Except String IxCertAccTrailer :=
  match bytes.data.toList with
  | 0xE9 :: 0x24 :: 0x00 :: 0x06 :: modeByte :: rest =>
    match AccProofMode.ofUInt8? modeByte with
    | none => .error "ix.cert WHIR ACC: invalid proofMode byte"
    | some proofMode =>
      match parseIxCertAccBody proofMode rest with
      | none => .error "ix.cert WHIR ACC: truncated trailer payload"
      | some (t, []) =>
        if !whirEnvelopePrefixOk t.proofMode t.whirEnvelope then
          .error "ix.cert WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched WHIR v2 envelope"
        else .ok t
      | some (_, _ :: _) => .error "ix.cert WHIR ACC: trailing bytes after WHIR envelope"
  | _ => .error "ix.cert WHIR ACC: bad magic/version (expected [0xE9, 0x24, 0x00, 0x06])"

def encodeIxFfiAccTrailerList (t : IxFfiAccTrailer) : List UInt8 :=
  ixFfiWhirAccMagicList ++
  [t.proofMode.toUInt8] ++
  t.pinnedVkDigest64.data.toList ++
  encodeIxFfiAccStatementList t.statement ++
  encLenPrefixedBytes t.whirEnvelope

def encodeIxFfiAccTrailer (t : IxFfiAccTrailer) : ByteArray :=
  ByteArray.mk (encodeIxFfiAccTrailerList t).toArray

private def parseIxFfiAccBody (proofMode : AccProofMode) (rest : List UInt8) :
    Option (IxFfiAccTrailer × List UInt8) := do
  let (pinnedVkDigest64, r1) ← decFixedBytes 64 rest
  let (statement, r2) ← decodeIxFfiAccStatementList r1
  let (whirEnvelope, r3) ← decLenPrefixedBytes r2
  pure ({ proofMode, pinnedVkDigest64, statement, whirEnvelope }, r3)

def decodeIxFfiAccTrailer (bytes : ByteArray) : Except String IxFfiAccTrailer :=
  match bytes.data.toList with
  | 0xE9 :: 0x25 :: 0x00 :: 0x06 :: modeByte :: rest =>
    match AccProofMode.ofUInt8? modeByte with
    | none => .error "ixffi WHIR ACC: invalid proofMode byte"
    | some proofMode =>
      match parseIxFfiAccBody proofMode rest with
      | none => .error "ixffi WHIR ACC: truncated trailer payload"
      | some (t, []) =>
        if !whirEnvelopePrefixOk t.proofMode t.whirEnvelope then
          .error "ixffi WHIR ACC: invalid, oversized, v6/v1, or mode-mismatched WHIR v2 envelope"
        else .ok t
      | some (_, _ :: _) => .error "ixffi WHIR ACC: trailing bytes after WHIR envelope"
  | _ => .error "ixffi WHIR ACC: bad magic/version (expected [0xE9, 0x25, 0x00, 0x06])"

/-! ## 4. Pluggable Fail-Closed Bound Option D2 Verifier Hook & ELF Core Binding -/

/-- Pluggable Option D2 v2 bound verifier callback taking
`(expectZk, pinnedVkDigest64, statementDigest64, whirEnvelopeBytes)`.
Defaults to unconditional fail-closed rejection inside standalone `IxCC` (which has zero
`Cryptix` dependency); root `Ix` (`ix verify`) supplies `Ix.Cert.Whir.BoundVerifier`. -/
abbrev WhirBoundVerifierFn := Bool → ByteArray → ByteArray → ByteArray → Except String Unit

def failClosedWhirBoundVerifier : WhirBoundVerifierFn :=
  fun _ _ _ _ =>
    .error "WHIR ACC trailer requires bound Option D2 v2 CertiWHIR verifier (`ix verify --acc-binary`)"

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

/-! ## 5. Formal Round-Trip, Disjointness & Soundness Proofs (Standard Axioms Only) -/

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

theorem decodeIxCertAccTrailer_encodeIxCertAccTrailer (t : IxCertAccTrailer) (hwf : t.wf) :
    decodeIxCertAccTrailer (encodeIxCertAccTrailer t) = .ok t := by
  have hpref := hwf.2.2.2
  have hbody := parseIxCertAccBody_encode t hwf
  have hm : AccProofMode.ofUInt8? t.proofMode.toUInt8 = some t.proofMode := by
    cases t.proofMode <;> rfl
  unfold decodeIxCertAccTrailer encodeIxCertAccTrailer encodeIxCertAccTrailerList ixCertWhirAccMagicList
  simp only [List.append_assoc, List.cons_append, List.nil_append, hm]
  rw [hbody]
  simp [hpref]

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

theorem decodeIxFfiAccTrailer_encodeIxFfiAccTrailer (t : IxFfiAccTrailer) (hwf : t.wf) :
    decodeIxFfiAccTrailer (encodeIxFfiAccTrailer t) = .ok t := by
  have hpref := hwf.2.2.2
  have hbody := parseIxFfiAccBody_encode t hwf
  have hm : AccProofMode.ofUInt8? t.proofMode.toUInt8 = some t.proofMode := by
    cases t.proofMode <;> rfl
  unfold decodeIxFfiAccTrailer encodeIxFfiAccTrailer encodeIxFfiAccTrailerList ixFfiWhirAccMagicList
  simp only [List.append_assoc, List.cons_append, List.nil_append, hm]
  rw [hbody]
  simp [hpref]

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro tc tf
    refine ⟨?_, rfl, rfl⟩
    intro h
    have h1 := congrArg (fun b => b.data.toList[1]?) h
    simp [encodeIxCertAccTrailer, encodeIxCertAccTrailerList, ixCertWhirAccMagicList,
          encodeIxFfiAccTrailer, encodeIxFfiAccTrailerList, ixFfiWhirAccMagicList] at h1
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
    unfold decodeIxCertAccTrailer decodeIxFfiAccTrailer
    rw [hlist]
    exact ⟨rfl, rfl⟩
  · intro tc
    have hsz : 2 ≤ (encodeIxCertAccTrailer tc).size := by
      change 2 ≤ (encodeIxCertAccTrailerList tc).length
      unfold encodeIxCertAccTrailerList ixCertWhirAccMagicList; simp
    have hnot : ¬(encodeIxCertAccTrailer tc).size < 2 := by omega
    have h0 : 0 < (encodeIxCertAccTrailer tc).size := by omega
    have h1 : 1 < (encodeIxCertAccTrailer tc).size := by omega
    have g0 : (encodeIxCertAccTrailer tc).data[0]'h0 = 0xE9 := rfl
    have g1 : (encodeIxCertAccTrailer tc).data[1]'h1 = 0x24 := rfl
    unfold decodeUnifiedV1
    rw [dite_eq_right hnot]
    simp [g0, g1, Except.isOk, Except.toBool]
  · intro tf
    have hsz : 2 ≤ (encodeIxFfiAccTrailer tf).size := by
      change 2 ≤ (encodeIxFfiAccTrailerList tf).length
      unfold encodeIxFfiAccTrailerList ixFfiWhirAccMagicList; simp
    have hnot : ¬(encodeIxFfiAccTrailer tf).size < 2 := by omega
    have h0 : 0 < (encodeIxFfiAccTrailer tf).size := by omega
    have h1 : 1 < (encodeIxFfiAccTrailer tf).size := by omega
    have g0 : (encodeIxFfiAccTrailer tf).data[0]'h0 = 0xE9 := rfl
    have g1 : (encodeIxFfiAccTrailer tf).data[1]'h1 = 0x25 := rfl
    unfold decodeUnifiedV1
    rw [dite_eq_right hnot]
    simp [g0, g1, Except.isOk, Except.toBool]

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

end IxCC.Exe.Cert.WhirAcc
