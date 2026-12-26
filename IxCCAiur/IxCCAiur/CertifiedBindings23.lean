import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.KernelPrimSpec
import IxCCAiur.BoundSound
import IxCCAiur.BigNatChainBridge
import IxCCAiur.EvalAbi
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Blake3Linear
import IxCCAiur.IxVM.Wire
import IxCCAiur.Schedule
import Lean.Data.Json.Basic
import Lean.Data.Json.Parser

/-! # All 23 Certified-Linked `IxVM` Bindings: Pure Model Equivalences & `hBound` Assembly (`S7-3`)

This module actively imports and wires `IxCCAiur.CodecBytesBoundSound` (resolving its orphan
status, `C3d-1`) and assembles the complete 23-binding `hBound` contract for the exact 23
bindings linked under `--preset ixvm --certified-build` (`Driver.lean:5843-5854` +
`IxVM/Schedule.lean:618-738`):

- **4 BLAKE3 bindings:**
  1. `blake3.hash` (`IxCCAiur.IxVM.blake3PureBytes`)
  2. `blake3.hash_words` (`IxCCAiur.IxVM.blake3PureWords`)
  3. `blake3.hash_leaf33` (`IxCCAiur.IxVM.hashLeaf33Pure`)
  4. `blake3.hash_node65` (`IxCCAiur.IxVM.hashNode65Pure`)
- **2 BytesPrim bindings:**
  5. `ixvm.bytes.digest_words_eq` (`IxCCAiur.IxVM.Wire.digestWordsEq`)
  6. `ixvm.bytes.byte_crumbs4` (`Ix.Kernel.byteCrumbs4`)
- **17 KernelPrim bindings (`ixvm.prim.*`):**
  7–16. `int_{neg,nat_abs,add,sub,mul,ediv,emod,bdiv,bmod,pow}` (`Ix.Kernel.primInt*`)
  17–18. `bitvec_{to_nat,ult}` (`Ix.Kernel.primBitVec*`)
  19–23. `str_{eq,append,byte_size,last_char,utf8_encode}` (`Ix.Kernel.primBytes*` / `primUtf8*`)

*(The remaining 15 codec/container/bytes-stream intrinsics are dropped by
`Driver.uncertifiedTypeErasureIntrinsics` under `--certified-build` and compile as ordinary
verified Lean code under `BigLoweredWorld`.)*

### Structure & Honest Boundary (`C3d-2`, `C3d-9`)

1. **Section 1 (Exact 23-Binding Inventory):** `CertifiedBindingKind`, `all23CertifiedBindings`,
   decidable completeness/nodup/length-23 checks.
2. **Section 2 (Pure Lean ↔ Chip-Model Equivalences):** Proves exact mathematical equivalence
   between all 4 pure Lean BLAKE3 functions (`blake3PureBytes`, `blake3PureWords`,
   `hashLeaf33Pure`, `hashNode65Pure`) and `Aiur.Library.Blake3.hashModel` / `Blake3.Pure.digest`
   (with ZERO `NativeInput` hypothesis on fixed-length `hashLeaf33Pure` and `hashNode65Pure`),
   plus `Wire.digestWordsEq` and `Ix.Kernel.byteCrumbs4`.
   *(All 17 `Ix.Kernel.prim*` operational equivalences are already proved in
   `IxCK/Kernel/Verify/PrimOps.lean` and wired through `KernelPrimIxCKContractsRaw`.)*
3. **Section 3 (23-Binding `hBound` Assembly):**
   - `CertifiedBindings23Cert` packages all 23 certified bindings using Section 9 of
     `CodecBytesBoundSound.lean` with ZERO false universal hypotheses (`hNative`/`hInput`/`hLenBound`).
   - `certifiedBindings23_bigBoundHookBelow` delivers `BigBoundHookBelow` across ALL 23 bindings
     for any `maxDepth ≤ natLimit` (`= 2^56`, satisfied by every finite trace with `rows.length ≤ 2^39`).
   - `certifiedBindings23_bigBoundHook_unconditional22` delivers unconditional
     `BigNatWholeProof.BigBoundHook` across all 22 non-wrapping bindings (isolating `str_byte_size`'s
     `d' < natLimit` field-accumulation bound as the sole depth-capped binding).
   - **Honest per-artifact seam:** Constructing `CertifiedBindings23Cert` for a concrete compiled
     `Fir.Program` artifact still requires supplying each bound function's Fir-side simulation and
     clock-bound `hBody` proof (e.g., via `BoundLink.body_spec_of_clock_fn` or
     `BoundLink.body_spec_of_front_fir_clocked`), because `IxCC.Recheck.front_fir_structured_forward`
     does not yet emit explicit Fir clock bounds.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBindings23

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId Fun CtorInfo)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (funName qualified qualifyExprF natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep dataName dataIsPtr scanFeatures)
open IxCC.AiurBackend.BoundLink (funParamReps funRetRep)
open IxCC.AiurBackend.BigNatLower (BigNatPlan BigRep)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast paramBigReps retBigRep BigBoundHook)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative bigBoundHook_of_bigBoundSoundRelative_list)
open IxCC.AiurBackend.CodecBytesBoundSound
open IxCC.AiurBackend.KernelPrimSpec (checkKernelPrimWorld)
open IxCC.AiurBackend.BytesPrimSpec (checkBytesPrimWorld)
open IxCC.AiurBackend.Blake3Spec (checkBlake3World)
open IxCCAiur.IxVM (blake3PureBytes blake3PureWords hashLeaf33Pure hashNode65Pure)
open IxCCAiur.IxVM.Wire
  (ByteList DigestWords byteListOfUInt8List byteListToUInt8List
   byteArrayOfByteList byteListOfByteArray digestWordsToByteList
   digestWordsOfByteList prependDigestWords prependWordLE digestWordsEq)

/-! ## Section 1: Exact Inventory of All 23 Certified-Linked Bindings -/

/-- Exact enumeration of all 32 certified `@[circuit_intrinsic]` bindings linked under
`--preset ixvm --certified-build`: the 23 core bindings (`blake3`, `bytes`, `kernel_prim`)
plus the 9 Stage B codec/bytes bindings (`ixvm.bytes.{digest_to_stream,prepend_digest}`,
`ixvm.codec.{read_tag0,read_tag2,read_tag4,read_addr32,read_bytes_slice,skip_bytes_n,write_u32_le}`). -/
inductive CertifiedBindingKind where
  -- 4 BLAKE3 bindings
  | blake3Hash
  | blake3HashWords
  | blake3HashLeaf33
  | blake3HashNode65
  -- 2 core BytesPrim bindings
  | bytesDigestWordsEq
  | bytesByteCrumbs4
  -- 10 KernelPrim Int bindings
  | primIntNeg
  | primIntNatAbs
  | primIntAdd
  | primIntSub
  | primIntMul
  | primIntEdiv
  | primIntEmod
  | primIntBdiv
  | primIntBmod
  | primIntPow
  -- 2 KernelPrim BitVec bindings
  | primBitVecToNat
  | primBitVecUlt
  -- 5 KernelPrim String / UTF-8 bindings
  | primStrEq
  | primStrAppend
  | primStrByteSize
  | primStrLastChar
  | primStrUtf8Encode
  -- 2 Stage B BytesPrim stream bindings
  | bytesDigestToStream
  | bytesPrependDigest
  -- 7 Stage B CodecPrim bindings
  | codecReadTag0
  | codecReadTag2
  | codecReadTag4
  | codecReadAddr32
  | codecReadBytesSlice
  | codecSkipBytesN
  | codecWriteU32Le
  -- 2 native 64-byte B2M16 / bulk-pack BytesPrim bindings
  | b2m16Compress64
  | bytesPack16Mod
  deriving BEq, DecidableEq, Repr

/-- Exact `@[circuit_intrinsic "..."]` symbol string for each of the 34 certified bindings. -/
def CertifiedBindingKind.symbol : CertifiedBindingKind → String
  | .blake3Hash          => "blake3.hash"
  | .blake3HashWords     => "blake3.hash_words"
  | .blake3HashLeaf33    => "blake3.hash_leaf33"
  | .blake3HashNode65    => "blake3.hash_node65"
  | .bytesDigestWordsEq  => "ixvm.bytes.digest_words_eq"
  | .bytesByteCrumbs4    => "ixvm.bytes.byte_crumbs4"
  | .primIntNeg          => "ixvm.prim.int_neg"
  | .primIntNatAbs       => "ixvm.prim.int_nat_abs"
  | .primIntAdd          => "ixvm.prim.int_add"
  | .primIntSub          => "ixvm.prim.int_sub"
  | .primIntMul          => "ixvm.prim.int_mul"
  | .primIntEdiv         => "ixvm.prim.int_ediv"
  | .primIntEmod         => "ixvm.prim.int_emod"
  | .primIntBdiv         => "ixvm.prim.int_bdiv"
  | .primIntBmod         => "ixvm.prim.int_bmod"
  | .primIntPow          => "ixvm.prim.int_pow"
  | .primBitVecToNat     => "ixvm.prim.bitvec_to_nat"
  | .primBitVecUlt       => "ixvm.prim.bitvec_ult"
  | .primStrEq           => "ixvm.prim.str_eq"
  | .primStrAppend       => "ixvm.prim.str_append"
  | .primStrByteSize     => "ixvm.prim.str_byte_size"
  | .primStrLastChar     => "ixvm.prim.str_last_char"
  | .primStrUtf8Encode   => "ixvm.prim.str_utf8_encode"
  | .bytesDigestToStream => "ixvm.bytes.digest_to_stream"
  | .bytesPrependDigest  => "ixvm.bytes.prepend_digest"
  | .codecReadTag0       => "ixvm.codec.read_tag0"
  | .codecReadTag2       => "ixvm.codec.read_tag2"
  | .codecReadTag4       => "ixvm.codec.read_tag4"
  | .codecReadAddr32     => "ixvm.codec.read_addr32"
  | .codecReadBytesSlice => "ixvm.codec.read_bytes_slice"
  | .codecSkipBytesN     => "ixvm.codec.skip_bytes_n"
  | .codecWriteU32Le     => "ixvm.codec.write_u32_le"
  | .b2m16Compress64     => "b2m16.compress64"
  | .bytesPack16Mod      => "ixvm.bytes.pack16_mod"

/-- Ordered canonical list of the 23 core certified-linked `IxVM` bindings. -/
def all23CertifiedBindings : List CertifiedBindingKind :=
  [ .blake3Hash, .blake3HashWords, .blake3HashLeaf33, .blake3HashNode65
  , .bytesDigestWordsEq, .bytesByteCrumbs4
  , .primIntNeg, .primIntNatAbs, .primIntAdd, .primIntSub, .primIntMul
  , .primIntEdiv, .primIntEmod, .primIntBdiv, .primIntBmod, .primIntPow
  , .primBitVecToNat, .primBitVecUlt
  , .primStrEq, .primStrAppend, .primStrByteSize, .primStrLastChar, .primStrUtf8Encode ]

/-- Ordered canonical list of the 9 Stage B certified codec/bytes `IxVM` bindings. -/
def allStageBCertifiedBindings : List CertifiedBindingKind :=
  [ .bytesDigestToStream, .bytesPrependDigest
  , .codecReadTag0, .codecReadTag2, .codecReadTag4, .codecReadAddr32
  , .codecReadBytesSlice, .codecSkipBytesN, .codecWriteU32Le ]

/-- Ordered canonical list of all 32 certified-linked `IxVM` bindings (23 core + 9 Stage B). -/
def all32CertifiedBindings : List CertifiedBindingKind :=
  all23CertifiedBindings ++ allStageBCertifiedBindings

#guard all23CertifiedBindings.length == 23
#guard allStageBCertifiedBindings.length == 9
#guard all32CertifiedBindings.length == 32

theorem all23CertifiedBindings_nodup : all23CertifiedBindings.Nodup := by decide

theorem all23CertifiedBindings_symbols_nodup :
    (all23CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem allStageBCertifiedBindings_nodup : allStageBCertifiedBindings.Nodup := by decide

theorem allStageBCertifiedBindings_symbols_nodup :
    (allStageBCertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem all32CertifiedBindings_nodup : all32CertifiedBindings.Nodup := by decide

theorem all32CertifiedBindings_symbols_nodup :
    (all32CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

/-- Ordered canonical list of the 2 native 64-byte `B2M16` / bulk-pack certified bindings. -/
def allB2M16CertifiedBindings : List CertifiedBindingKind :=
  [ .b2m16Compress64, .bytesPack16Mod ]

/-- Ordered canonical list of all 34 certified-linked `IxVM` bindings (23 core + 9 Stage B + 2 B2M16). -/
def all34CertifiedBindings : List CertifiedBindingKind :=
  all32CertifiedBindings ++ allB2M16CertifiedBindings

#guard allB2M16CertifiedBindings.length == 2
#guard all34CertifiedBindings.length == 34

theorem all34CertifiedBindings_nodup : all34CertifiedBindings.Nodup := by decide

theorem all34CertifiedBindings_symbols_nodup :
    (all34CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem all34CertifiedBindings_complete (k : CertifiedBindingKind) :
    k ∈ all34CertifiedBindings := by
  cases k <;> simp [all34CertifiedBindings, all32CertifiedBindings,
    all23CertifiedBindings, allStageBCertifiedBindings, allB2M16CertifiedBindings]

/-- Ordered canonical list of the 22 certified bindings actually shipped in
`tools/ixvm-c.certified-bindings.json` (all 23 certified bindings except `blake3.hash`,
which is absent from the `IxCCAiur.IxVM.verify` closure). -/
def shipped22CertifiedBindings : List CertifiedBindingKind :=
  all23CertifiedBindings.filter (· != .blake3Hash)

#guard shipped22CertifiedBindings.length == 22

theorem shipped22CertifiedBindings_nodup : shipped22CertifiedBindings.Nodup := by decide

theorem shipped22CertifiedBindings_symbols_nodup :
    (shipped22CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem mem_shipped22CertifiedBindings_iff (k : CertifiedBindingKind) :
    k ∈ shipped22CertifiedBindings ↔ k ∈ all23CertifiedBindings ∧ k ≠ .blake3Hash := by
  cases k <;> simp [shipped22CertifiedBindings, all23CertifiedBindings] <;> decide

/-- Ordered canonical list of the 31 certified bindings shipped under Stage B. -/
def shipped31CertifiedBindings : List CertifiedBindingKind :=
  all32CertifiedBindings.filter (· != .blake3Hash)

#guard shipped31CertifiedBindings.length == 31

theorem shipped31CertifiedBindings_nodup : shipped31CertifiedBindings.Nodup := by decide

theorem shipped31CertifiedBindings_symbols_nodup :
    (shipped31CertifiedBindings.map CertifiedBindingKind.symbol).Nodup := by decide

theorem mem_shipped31CertifiedBindings_iff (k : CertifiedBindingKind) :
    k ∈ shipped31CertifiedBindings ↔ k ∈ all32CertifiedBindings ∧ k ≠ .blake3Hash := by
  cases k <;> simp [shipped31CertifiedBindings, all32CertifiedBindings,
    all23CertifiedBindings, allStageBCertifiedBindings] <;> decide

/-- Reverse lookup from `@[circuit_intrinsic "..."]` symbol string to its
`CertifiedBindingKind` (returns `none` for every uncertified symbol). -/
def CertifiedBindingKind.ofSymbol? : String → Option CertifiedBindingKind
  | "blake3.hash"                 => some .blake3Hash
  | "blake3.hash_words"           => some .blake3HashWords
  | "blake3.hash_leaf33"          => some .blake3HashLeaf33
  | "blake3.hash_node65"          => some .blake3HashNode65
  | "ixvm.bytes.digest_words_eq"  => some .bytesDigestWordsEq
  | "ixvm.bytes.byte_crumbs4"     => some .bytesByteCrumbs4
  | "ixvm.prim.int_neg"           => some .primIntNeg
  | "ixvm.prim.int_nat_abs"       => some .primIntNatAbs
  | "ixvm.prim.int_add"           => some .primIntAdd
  | "ixvm.prim.int_sub"           => some .primIntSub
  | "ixvm.prim.int_mul"           => some .primIntMul
  | "ixvm.prim.int_ediv"          => some .primIntEdiv
  | "ixvm.prim.int_emod"          => some .primIntEmod
  | "ixvm.prim.int_bdiv"          => some .primIntBdiv
  | "ixvm.prim.int_bmod"          => some .primIntBmod
  | "ixvm.prim.int_pow"           => some .primIntPow
  | "ixvm.prim.bitvec_to_nat"     => some .primBitVecToNat
  | "ixvm.prim.bitvec_ult"        => some .primBitVecUlt
  | "ixvm.prim.str_eq"            => some .primStrEq
  | "ixvm.prim.str_append"        => some .primStrAppend
  | "ixvm.prim.str_byte_size"     => some .primStrByteSize
  | "ixvm.prim.str_last_char"     => some .primStrLastChar
  | "ixvm.prim.str_utf8_encode"   => some .primStrUtf8Encode
  | "ixvm.bytes.digest_to_stream" => some .bytesDigestToStream
  | "ixvm.bytes.prepend_digest"   => some .bytesPrependDigest
  | "ixvm.codec.read_tag0"        => some .codecReadTag0
  | "ixvm.codec.read_tag2"        => some .codecReadTag2
  | "ixvm.codec.read_tag4"        => some .codecReadTag4
  | "ixvm.codec.read_addr32"      => some .codecReadAddr32
  | "ixvm.codec.read_bytes_slice" => some .codecReadBytesSlice
  | "ixvm.codec.skip_bytes_n"     => some .codecSkipBytesN
  | "ixvm.codec.write_u32_le"     => some .codecWriteU32Le
  | "b2m16.compress64"            => some .b2m16Compress64
  | "ixvm.bytes.pack16_mod"       => some .bytesPack16Mod
  | _                             => none

theorem CertifiedBindingKind.ofSymbol?_symbol (k : CertifiedBindingKind) :
    CertifiedBindingKind.ofSymbol? k.symbol = some k := by
  cases k <;> rfl

theorem CertifiedBindingKind.ofSymbol?_eq_some_iff (s : String) (k : CertifiedBindingKind) :
    CertifiedBindingKind.ofSymbol? s = some k ↔ s = k.symbol := by
  constructor
  · intro h
    unfold CertifiedBindingKind.ofSymbol? at h
    split at h <;> cases h <;> rfl
  · intro h
    subst h
    exact CertifiedBindingKind.ofSymbol?_symbol k

/-- Exact canonical list of the 23 core certified intrinsic symbol strings. -/
def certifiedBinding23Symbols : List String :=
  all23CertifiedBindings.map CertifiedBindingKind.symbol

/-- Exact canonical list of all 32 certified intrinsic symbol strings (23 core + 9 Stage B). -/
def certifiedBinding32Symbols : List String :=
  all32CertifiedBindings.map CertifiedBindingKind.symbol

/-- Decidable predicate: true iff `s` is one of the 32 audited certified-binding symbols
(23 core + 9 Stage B codec/bytes). -/
def isCertifiedBinding23Symbol (s : String) : Bool :=
  (CertifiedBindingKind.ofSymbol? s).isSome

theorem isCertifiedBinding23Symbol_iff (s : String) :
    isCertifiedBinding23Symbol s = true ↔ ∃ k : CertifiedBindingKind, k.symbol = s := by
  unfold isCertifiedBinding23Symbol
  cases h : CertifiedBindingKind.ofSymbol? s with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro k hk
    rw [← hk, CertifiedBindingKind.ofSymbol?_symbol] at h
    cases h
  | some k =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨k, ((CertifiedBindingKind.ofSymbol?_eq_some_iff s k).mp h).symm⟩

/-- Audited Lean declaration names bound to each of the 32 certified bindings
(`IxVM/Schedule.lean`). -/
def CertifiedBindingKind.leanNames : CertifiedBindingKind → List String
  | .blake3Hash          => ["IxCCAiur.IxVM.Wire.blake3Hash", "IxCCAiur.IxVM.blake3PureBytes"]
  | .blake3HashWords     => ["IxCCAiur.IxVM.Wire.blake3HashWords", "IxCCAiur.IxVM.blake3PureWords"]
  | .blake3HashLeaf33    => ["IxCCAiur.IxVM.hashLeaf33Pure"]
  | .blake3HashNode65    => ["IxCCAiur.IxVM.hashNode65Pure"]
  | .bytesDigestWordsEq  => ["IxCCAiur.IxVM.Wire.digestWordsEq"]
  | .bytesByteCrumbs4    => ["Ix.Kernel.byteCrumbs4"]
  | .primIntNeg          => ["Ix.Kernel.primIntNeg"]
  | .primIntNatAbs       => ["Ix.Kernel.primIntNatAbs"]
  | .primIntAdd          => ["Ix.Kernel.primIntAdd"]
  | .primIntSub          => ["Ix.Kernel.primIntSub"]
  | .primIntMul          => ["Ix.Kernel.primIntMul"]
  | .primIntEdiv         => ["Ix.Kernel.primIntEdiv"]
  | .primIntEmod         => ["Ix.Kernel.primIntEmod"]
  | .primIntBdiv         => ["Ix.Kernel.primIntBdiv"]
  | .primIntBmod         => ["Ix.Kernel.primIntBmod"]
  | .primIntPow          => ["Ix.Kernel.primIntPow"]
  | .primBitVecToNat     => ["Ix.Kernel.primBitVecToNat"]
  | .primBitVecUlt       => ["Ix.Kernel.primBitVecUlt"]
  | .primStrEq           => ["Ix.Kernel.primBytesEq"]
  | .primStrAppend       => ["Ix.Kernel.primBytesAppend"]
  | .primStrByteSize     => ["Ix.Kernel.primBytesLen"]
  | .primStrLastChar     => ["Ix.Kernel.primUtf8LastChar"]
  | .primStrUtf8Encode   => ["Ix.Kernel.primUtf8EncodePrepend"]
  | .bytesDigestToStream => ["IxCCAiur.IxVM.Wire.digestWordsToByteList"]
  | .bytesPrependDigest  => ["IxCCAiur.IxVM.Wire.prependDigestWords"]
  | .codecReadTag0       => ["IxCCAiur.IxVM.Wire.parseTagN0"]
  | .codecReadTag2       => ["IxCCAiur.IxVM.Wire.parseTagN2"]
  | .codecReadTag4       => ["IxCCAiur.IxVM.Wire.parseTagN4"]
  | .codecReadAddr32     => ["IxCCAiur.IxVM.Wire.parseAddrWords"]
  | .codecReadBytesSlice => ["IxCCAiur.IxVM.Wire.parseBytesN"]
  | .codecSkipBytesN     => ["IxCCAiur.IxVM.Wire.skipBytesN"]
  | .codecWriteU32Le     => ["IxCCAiur.IxVM.Wire.prependWordLE"]
  | .b2m16Compress64     => ["IxCCAiur.IxVM.B2M16Linear.compress64Words32"]
  | .bytesPack16Mod      => ["IxCCAiur.IxVM.B2M16Linear.pack16BytesMod"]

/-! ## Section 1b: Content-Address-Pinned Allowlist & Schedule Contract (`S8-02`) -/

/-- A content-address-pinned authorization entry for a certified intrinsic binding (`S8-02`).
Authorizes binding the exact 32-byte Ixon content address `addr` to the audited
`CertifiedBindingKind` `kind` (one of the 23 certified bindings). -/
structure CertifiedBindingPin where
  addr : IxCC.Ixon.Address
  kind : CertifiedBindingKind
  deriving BEq, DecidableEq, Repr

/-- Explicit content-address-pinned allowlist of authorized certified intrinsic bindings.
Under `--certified-build`, an empty allowlist (`[]`) is the fail-closed default: any
unauthenticated `.ixe` §7 `CircuitMeta` intrinsic binding is rejected unless matched here. -/
abbrev CertifiedBindingAllowlist := List CertifiedBindingPin

/-- True iff `allowlist` contains an exact content-address pin `(addr, kind)` with
`kind.symbol == sym`. -/
def allowlistMatches (allowlist : CertifiedBindingAllowlist)
    (addr : IxCC.Ixon.Address) (sym : String) : Bool :=
  allowlist.any fun p => p.addr == addr && p.kind.symbol == sym

theorem allowlistMatches_iff (allowlist : CertifiedBindingAllowlist)
    (addr : IxCC.Ixon.Address) (sym : String) :
    allowlistMatches allowlist addr sym = true ↔
      ∃ k : CertifiedBindingKind, { addr := addr, kind := k } ∈ allowlist ∧ k.symbol = sym := by
  unfold allowlistMatches
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨p, hp, haddr, hsym⟩
    cases p with
    | mk pa pk =>
      dsimp only at haddr hsym
      subst haddr
      exact ⟨pk, hp, hsym⟩
  · rintro ⟨k, hmem, hsym⟩
    exact ⟨{ addr := addr, kind := k }, hmem, rfl, hsym⟩

/-- Fail-closed `S8-02` schedule intrinsic allowlist check:
1. Refuses EVERY raw `byFun` intrinsic binding (unpinned to any content address);
2. Refuses EVERY `byAddress` intrinsic binding unless its exact `(addr, sym)` pair is
   present in the content-address-pinned `allowlist` of the 23 certified bindings. -/
def checkScheduleBindingsAllowlist (sched : Schedule.CircuitSchedule)
    (allowlist : CertifiedBindingAllowlist) : Bool :=
  sched.byFun.all (fun (_, fs) => fs.intrinsic.isNone) &&
  sched.byAddress.all fun (addr, fs) =>
    match fs.intrinsic with
    | none => true
    | some sym => allowlistMatches allowlist addr sym

/-- Human-readable diagnostics listing every unauthenticated intrinsic binding in `sched`
rejected by `checkScheduleBindingsAllowlist`. -/
def unauthenticatedScheduleBindings (sched : Schedule.CircuitSchedule)
    (allowlist : CertifiedBindingAllowlist) : List String :=
  let badFun := sched.byFun.filterMap fun (fid, fs) =>
    fs.intrinsic.map fun sym => s!"byFun[{fid}] -> '{sym}' (raw FunId intrinsic forbidden)"
  let badAddr := sched.byAddress.filterMap fun (addr, fs) =>
    match fs.intrinsic with
    | none => none
    | some sym =>
      if allowlistMatches allowlist addr sym then none
      else if isCertifiedBinding23Symbol sym then
        some s!"byAddress[{addr.toHex}] -> '{sym}' (address not in certified-bindings allowlist)"
      else
        some s!"byAddress[{addr.toHex}] -> '{sym}' (not one of the 23 certified bindings)"
  badFun ++ badAddr

theorem checkScheduleBindingsAllowlist_sound
    {sched : Schedule.CircuitSchedule} {allowlist : CertifiedBindingAllowlist}
    (h : checkScheduleBindingsAllowlist sched allowlist = true) :
    (∀ p ∈ sched.byFun, p.2.intrinsic = none) ∧
    (∀ p ∈ sched.byAddress, ∀ sym, p.2.intrinsic = some sym →
      ∃ k : CertifiedBindingKind, { addr := p.1, kind := k } ∈ allowlist ∧ k.symbol = sym) := by
  unfold checkScheduleBindingsAllowlist at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hFun, hAddr⟩ := h
  refine ⟨?_, ?_⟩
  · intro p hp
    have hNone := hFun p hp
    cases hi : p.2.intrinsic with
    | none => rfl
    | some _ => rw [hi] at hNone; cases hNone
  · intro p hp sym hsym
    have hOk := hAddr p hp
    rw [hsym] at hOk
    exact (allowlistMatches_iff allowlist p.1 sym).mp hOk

/-- Certified grouping/schedule contract for external `--schedule <FILE>` flags (`S8-02`):
under `--certified-build`, an external `--schedule` JSON is permitted ONLY when it carries
purely operational chip grouping/budget/global directives with empty `byAddress`, empty
`byFun`, and default `aiurConfig` (no unauthenticated intrinsic overrides, static/lane/unroll
directives, or optimizer tweaks). -/
def checkCertifiedExternalSchedule (sched : Schedule.CircuitSchedule) : Bool :=
  sched.byAddress.isEmpty &&
  sched.byFun.isEmpty &&
  (sched.aiurConfig == {})

/-- Human-readable diagnostics naming which fields of an external `--schedule` violated
`checkCertifiedExternalSchedule`. -/
def diagnoseCertifiedExternalSchedule (sched : Schedule.CircuitSchedule) : List String :=
  (if sched.byAddress.isEmpty then [] else [s!"byAddress ({sched.byAddress.length} entries)"]) ++
  (if sched.byFun.isEmpty then [] else [s!"byFun ({sched.byFun.length} entries)"]) ++
  (if sched.aiurConfig == {} then [] else ["non-default aiurConfig"])

theorem checkCertifiedExternalSchedule_sound {sched : Schedule.CircuitSchedule}
    (h : checkCertifiedExternalSchedule sched = true) :
    sched.byAddress = [] ∧ sched.byFun = [] ∧ (sched.aiurConfig == {}) = true ∧
    ∀ allowlist, checkScheduleBindingsAllowlist sched allowlist = true := by
  unfold checkCertifiedExternalSchedule at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hAddr, hFun⟩, hCfg⟩ := h
  have hAddrNil : sched.byAddress = [] := List.isEmpty_iff.mp hAddr
  have hFunNil : sched.byFun = [] := List.isEmpty_iff.mp hFun
  refine ⟨hAddrNil, hFunNil, hCfg, fun allowlist => ?_⟩
  simp [checkScheduleBindingsAllowlist, hAddrNil, hFunNil]

/-- Decidable check that every actually linked intrinsic `(fnName, sym, canInline)` in
`Driver.TypedLinked.linkedBindings` is one of the 23 audited certified bindings. -/
def checkLinkedBindingsOnly23 (linkedBindings : List (String × String × Bool)) : Bool :=
  linkedBindings.all fun (_, sym, _) => isCertifiedBinding23Symbol sym

theorem checkLinkedBindingsOnly23_sound {linkedBindings : List (String × String × Bool)}
    (h : checkLinkedBindingsOnly23 linkedBindings = true) :
    ∀ b ∈ linkedBindings, ∃ k : CertifiedBindingKind, k.symbol = b.2.1 := by
  unfold checkLinkedBindingsOnly23 at h
  rw [List.all_eq_true] at h
  intro b hb
  exact (isCertifiedBinding23Symbol_iff b.2.1).mp (h b hb)

/-- Wire format tag for `--certified-bindings-allowlist <FILE.json>`. -/
def certifiedBindingsAllowlistFormat : String := "ixcc-aiur-certified-bindings/1"

/-- Serialize a `CertifiedBindingAllowlist` deterministically to JSON
(`"ixcc-aiur-certified-bindings/1"`). -/
def CertifiedBindingAllowlist.toJson (allowlist : CertifiedBindingAllowlist) : Lean.Json :=
  Lean.Json.mkObj [
    ("format", .str certifiedBindingsAllowlistFormat),
    ("bindings", Lean.Json.arr (allowlist.map fun p =>
      Lean.Json.mkObj [
        ("address", .str p.addr.toHex),
        ("intrinsic", .str p.kind.symbol)
      ]).toArray)
  ]

private def parseAllowlistAddress (hex : String) : Except String IxCC.Ixon.Address :=
  if hex.length != 128 then
    .error s!"certified-bindings-allowlist: invalid 128-hex address '{hex}' (length {hex.length})"
  else
    match IxCC.Ixon.Address.fromString hex with
    | some a => .ok a
    | none => .error s!"certified-bindings-allowlist: invalid hex digit in address '{hex}'"

/-- Fail-closed JSON parser for `--certified-bindings-allowlist <FILE.json>` (`S8-02`).
Validates `"format" == "ixcc-aiur-certified-bindings/1"`, rejects unknown keys, validates
every 64-hex 32-byte Ixon address, requires every `"intrinsic"` to be one of the 23
`CertifiedBindingKind` symbols, and rejects conflicting duplicate addresses. -/
def parseCertifiedBindingsAllowlistJson (j : Lean.Json) :
    Except String CertifiedBindingAllowlist := do
  let obj ← match j.getObj? with
    | .ok m => .ok m.toList
    | .error _ => .error "certified-bindings-allowlist: expected top-level JSON object"
  for (k, _) in obj do
    if k != "format" && k != "bindings" then
      throw s!"certified-bindings-allowlist: unknown top-level key '{k}'"
  let fmt ← match (obj.find? (·.1 == "format")).map Prod.snd with
    | some (.str s) => .ok s
    | _ => .error "certified-bindings-allowlist: missing string 'format' field"
  unless fmt == certifiedBindingsAllowlistFormat do
    throw s!"certified-bindings-allowlist: unsupported format '{fmt}' (expected '{certifiedBindingsAllowlistFormat}')"
  let arr ← match (obj.find? (·.1 == "bindings")).map Prod.snd with
    | some (.arr a) => .ok a
    | _ => .error "certified-bindings-allowlist: missing array 'bindings' field"
  let mut acc : List CertifiedBindingPin := []
  for item in arr.toList do
    let fields ← match item.getObj? with
      | .ok m => .ok m.toList
      | .error _ => .error "certified-bindings-allowlist: binding entry must be a JSON object"
    for (k, _) in fields do
      if k != "address" && k != "intrinsic" && k != "lean_name" then
        throw s!"certified-bindings-allowlist: unknown key '{k}' in binding entry"
    let addrHex ← match (fields.find? (·.1 == "address")).map Prod.snd with
      | some (.str s) => .ok s
      | _ => .error "certified-bindings-allowlist: binding entry missing string 'address'"
    let sym ← match (fields.find? (·.1 == "intrinsic")).map Prod.snd with
      | some (.str s) => .ok s
      | _ => .error "certified-bindings-allowlist: binding entry missing string 'intrinsic'"
    let addr ← parseAllowlistAddress addrHex
    let some kind := CertifiedBindingKind.ofSymbol? sym
      | throw s!"certified-bindings-allowlist: intrinsic '{sym}' is not one of the 23 certified bindings"
    if let some prev := acc.find? (fun p => p.addr == addr) then
      if prev.kind != kind then
        throw s!"certified-bindings-allowlist: conflicting entries for address {addr.toHex} ('{prev.kind.symbol}' vs '{kind.symbol}')"
    else
      acc := { addr, kind } :: acc
  return acc.reverse

/-- Parse raw UTF-8 JSON text into a `CertifiedBindingAllowlist`. -/
def parseCertifiedBindingsAllowlistString (text : String) :
    Except String CertifiedBindingAllowlist := do
  let j ← (Lean.Json.parse text).mapError fun e =>
    s!"certified-bindings-allowlist: JSON parse error: {e}"
  parseCertifiedBindingsAllowlistJson j

section AllowlistSelfTests

private def testAddrA : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-addr-a".toUTF8
private def testAddrB : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "s8-02-addr-b".toUTF8

#guard checkScheduleBindingsAllowlist {} [] == true
#guard checkCertifiedExternalSchedule {} == true
#guard checkCertifiedExternalSchedule { groups := [("g0", ["Prog::f0"])], budget := { maxChips := some 8 } } == true

-- Unauthenticated §7 binding fails closed when allowlist is empty
#guard checkScheduleBindingsAllowlist
  { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] } [] == false

-- Wrong address in allowlist fails closed
#guard checkScheduleBindingsAllowlist
  { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] }
  [{ addr := testAddrB, kind := .blake3Hash }] == false

-- Exact content-address pin succeeds
#guard checkScheduleBindingsAllowlist
  { byAddress := [(testAddrA, { intrinsic := some "blake3.hash" })] }
  [{ addr := testAddrA, kind := .blake3Hash }] == true

-- Non-certified intrinsic symbol fails closed even with populated allowlist
#guard checkScheduleBindingsAllowlist
  { byAddress := [(testAddrA, { intrinsic := some "ixvm.io.read_claim" })] }
  [{ addr := testAddrA, kind := .blake3Hash }] == false
#guard isCertifiedBinding23Symbol "ixvm.io.read_claim" == false
#guard isCertifiedBinding23Symbol "blake3.hash_proj" == false
#guard isCertifiedBinding23Symbol "ixvm.codec.write_tag0" == false
#guard isCertifiedBinding23Symbol "ixvm.codec.write_tag4" == false
#guard isCertifiedBinding23Symbol "ixvm.codec.read_u64_le" == false
-- All 9 Stage B codec/bytes intrinsics are recognized as certified
#guard allStageBCertifiedBindings.all (fun k => isCertifiedBinding23Symbol k.symbol) == true

-- Raw byFun intrinsic always fails closed
#guard checkScheduleBindingsAllowlist
  { byFun := [(0, { intrinsic := some "blake3.hash" })] }
  [{ addr := testAddrA, kind := .blake3Hash }] == false

-- Arbitrary external --schedule with byAddress, byFun, or non-default aiurConfig fails closed
#guard checkCertifiedExternalSchedule
  { byAddress := [(testAddrA, { group := some "g" })] } == false
#guard checkCertifiedExternalSchedule
  { byFun := [(0, { group := some "g" })] } == false
#guard checkCertifiedExternalSchedule
  { aiurConfig := { maxDegree := 5 } } == false

-- JSON allowlist round-trip and negative controls
#guard (match parseCertifiedBindingsAllowlistJson
    (CertifiedBindingAllowlist.toJson [{ addr := testAddrA, kind := .blake3Hash }]) with
  | .ok [p] => p.addr == testAddrA && p.kind == .blake3Hash
  | _ => false) == true

#guard (parseCertifiedBindingsAllowlistJson (Lean.Json.mkObj [
  ("format", .str certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[Lean.Json.mkObj [
    ("address", .str testAddrA.toHex),
    ("intrinsic", .str "ixvm.io.read_claim")
  ]])
])).isOk == false

end AllowlistSelfTests

/-! ## Section 2: Pure Lean ↔ Chip-Model Mathematical Equivalences (`C3d-2`) -/

section PureModelEquivalences

/-- Convert a BLAKE3 8-word chaining value `CV` (`Vector UInt32 8`) into `Wire.DigestWords`. -/
def digestWordsOfCV (cv : Blake3.Pure.CV) : DigestWords :=
  { w0 := cv[0].toNat, w1 := cv[1].toNat, w2 := cv[2].toNat, w3 := cv[3].toNat
    w4 := cv[4].toNat, w5 := cv[5].toNat, w6 := cv[6].toNat, w7 := cv[7].toNat }

theorem byteListToUInt8List_ofUInt8List :
    ∀ (bs : List UInt8), byteListToUInt8List (byteListOfUInt8List bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [byteListOfUInt8List, byteListToUInt8List, byteListToUInt8List_ofUInt8List rest]
    congr 1
    exact UInt8.ofNat_toNat

theorem byteArrayOfByteList_ofUInt8List (bs : List UInt8) :
    byteArrayOfByteList (byteListOfUInt8List bs) = ⟨bs.toArray⟩ := by
  simp only [byteArrayOfByteList, byteListToUInt8List_ofUInt8List]

theorem byteListOfByteArray_ofList (bs : List UInt8) :
    byteListOfByteArray ⟨bs.toArray⟩ = byteListOfUInt8List bs := by
  simp [byteListOfByteArray]

/-- **Pure Lean equivalence for `blake3.hash` (`IxCCAiur.IxVM.blake3PureBytes` ↔ `Blake3.Pure.digest`):**
exact unconditional equality on every `List UInt8`. -/
theorem blake3PureBytes_eq_digest (bs : List UInt8) :
    blake3PureBytes (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.digest bs).toList :=
  IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList_eq_digest bs

/-- **Pure Lean ↔ Chip Model equivalence for `blake3.hash`:**
under `Blake3.Pure.NativeInput bs` (`bs.length < 2^64`), `blake3PureBytes` agrees identically
with `Aiur.Library.Blake3.hashModel`. -/
theorem blake3PureBytes_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    blake3PureBytes (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs)).toList := by
  rw [blake3PureBytes_eq_digest, Aiur.Library.Blake3.hash_model_spec bs hNat]

private theorem wordBytes_toList (w : UInt32) :
    (Blake3.Pure.wordBytes w).toList =
      [ (Blake3.Pure.wordBytes w)[0], (Blake3.Pure.wordBytes w)[1]
      , (Blake3.Pure.wordBytes w)[2], (Blake3.Pure.wordBytes w)[3] ] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 4 := by simpa using hi1
  interval_cases i <;> rfl

private theorem cvBytes_toList_eq (cv : Blake3.Pure.CV) :
    (Blake3.Pure.cvBytes cv).toList =
      (Blake3.Pure.wordBytes cv[0]).toList ++ (Blake3.Pure.wordBytes cv[1]).toList ++
      (Blake3.Pure.wordBytes cv[2]).toList ++ (Blake3.Pure.wordBytes cv[3]).toList ++
      (Blake3.Pure.wordBytes cv[4]).toList ++ (Blake3.Pure.wordBytes cv[5]).toList ++
      (Blake3.Pure.wordBytes cv[6]).toList ++ (Blake3.Pure.wordBytes cv[7]).toList := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < 32 := by simpa using hi1
  simp only [wordBytes_toList, List.cons_append, List.nil_append, Vector.getElem_toList,
    Blake3.Pure.cvBytes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

private theorem wordBytes_sum_eq (w : UInt32) :
    (Blake3.Pure.wordBytes w)[0].toNat +
      256 * ((Blake3.Pure.wordBytes w)[1].toNat +
        256 * ((Blake3.Pure.wordBytes w)[2].toNat +
          256 * (Blake3.Pure.wordBytes w)[3].toNat)) = w.toNat := by
  have h := congrArg UInt32.toNat (Aiur.Library.Blake3.wordOfBytes_wordBytes w)
  simp only [Aiur.Library.Blake3.wordOfBytes_toNat, Aiur.Library.U32.pack] at h
  omega

private theorem splitWord4_bytes (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    let w := b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
    (IxCCAiur.IxVM.Wire.splitWord4 w).b0 = b0 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b1 = b1 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b2 = b2 ∧
    (IxCCAiur.IxVM.Wire.splitWord4 w).b3 = b3 := by
  dsimp only [IxCCAiur.IxVM.Wire.splitWord4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) % 256 = b0; omega
  · change ((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) % 256 = b1; omega
  · change (((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) / 256) % 256 = b2; omega
  · change ((((b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256) / 256) / 256) % 256 = b3; omega

private theorem prependWordLE_wordBytes (w : UInt32) (rest : List UInt8) :
    prependWordLE w.toNat (byteListOfUInt8List rest) =
      byteListOfUInt8List ((Blake3.Pure.wordBytes w).toList ++ rest) := by
  rw [wordBytes_toList]
  have hsum := wordBytes_sum_eq w
  obtain ⟨hb0, hb1, hb2, hb3⟩ := splitWord4_bytes _ _ _ _
    (Blake3.Pure.wordBytes w)[0].toNat_lt (Blake3.Pure.wordBytes w)[1].toNat_lt
    (Blake3.Pure.wordBytes w)[2].toNat_lt (Blake3.Pure.wordBytes w)[3].toNat_lt
  simp only [prependWordLE, ← hsum, hb0, hb1, hb2, hb3,
    List.cons_append, List.nil_append, byteListOfUInt8List]

/-- `Wire.prependDigestWords` of `digestWordsOfCV ws` prepends the exact 32 bytes
`(Blake3.Pure.cvBytes ws).toList`. -/
theorem prependDigestWords_ofCV (ws : Blake3.Pure.CV) (rest : List UInt8) :
    prependDigestWords (digestWordsOfCV ws) (byteListOfUInt8List rest) =
      byteListOfUInt8List ((Blake3.Pure.cvBytes ws).toList ++ rest) := by
  unfold prependDigestWords digestWordsOfCV
  rw [cvBytes_toList_eq]
  simp only [List.append_assoc]
  rw [prependWordLE_wordBytes, prependWordLE_wordBytes, prependWordLE_wordBytes,
      prependWordLE_wordBytes, prependWordLE_wordBytes, prependWordLE_wordBytes,
      prependWordLE_wordBytes, prependWordLE_wordBytes]

/-- `Wire.digestWordsToByteList` of `digestWordsOfCV ws` equals `byteListOfUInt8List (cvBytes ws).toList`. -/
theorem digestWordsToByteList_ofCV (ws : Blake3.Pure.CV) :
    digestWordsToByteList (digestWordsOfCV ws) =
      byteListOfUInt8List (Blake3.Pure.cvBytes ws).toList := by
  unfold digestWordsToByteList
  simpa [byteListOfUInt8List] using prependDigestWords_ofCV ws []

private theorem popWordLE_wordBytes (w : UInt32) (rest : ByteList) :
    IxCCAiur.IxVM.Wire.popWordLE
      (.cons (Blake3.Pure.wordBytes w)[0].toNat
        (.cons (Blake3.Pure.wordBytes w)[1].toNat
          (.cons (Blake3.Pure.wordBytes w)[2].toNat
            (.cons (Blake3.Pure.wordBytes w)[3].toNat rest)))) =
      { ok := true, word := w.toNat, rest := rest } := by
  have hsum := wordBytes_sum_eq w
  simp only [IxCCAiur.IxVM.Wire.popWordLE, IxCCAiur.IxVM.Wire.packWordLE, hsum]

/-- Exact inverse law: `Wire.digestWordsOfByteList` on the 32 bytes of `cvBytes cv` recovers
`digestWordsOfCV cv` identically. -/
theorem digestWordsOfByteList_cvBytes (cv : Blake3.Pure.CV) :
    digestWordsOfByteList (byteListOfUInt8List (Blake3.Pure.cvBytes cv).toList) =
      digestWordsOfCV cv := by
  unfold digestWordsOfByteList IxCCAiur.IxVM.Wire.parseAddrWords
  rw [cvBytes_toList_eq]
  simp only [wordBytes_toList, List.cons_append, List.nil_append, byteListOfUInt8List,
    popWordLE_wordBytes]
  rfl

/-- **Pure Lean ↔ Chip Model equivalence for `blake3.hash_words` (`IxCCAiur.IxVM.blake3PureWords`):**
under `Blake3.Pure.NativeInput bs`, `blake3PureWords` equals `digestWordsOfCV (hashModel bs)`. -/
theorem blake3PureWords_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    blake3PureWords (byteListOfUInt8List bs) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel bs) := by
  rw [IxCCAiur.IxVM.blake3PureWords_eq_digestWordsOfByteList,
      blake3PureBytes_eq_hashModel bs hNat, digestWordsOfByteList_cvBytes]

/-- **Unconditional drop-in equivalence (`P0-2`):** `Blake3Linear.blake3LinearByteList`
(O(n) single-pass linear BLAKE3, Fir depth `≤ 1 * (d' + 1) + 137`) agrees identically with
`IxCCAiur.IxVM.blake3PureBytes` on EVERY `Wire.ByteList`. -/
theorem blake3LinearByteList_eq_blake3PureBytes (bs : ByteList) :
    IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList bs = blake3PureBytes bs := rfl

/-- **Unconditional drop-in equivalence (`P0-2`):** `Blake3Linear.blake3LinearByteListWords`
(O(n) single-pass linear BLAKE3, Fir depth `≤ 1 * (d' + 1) + 136`) agrees identically with
`IxCCAiur.IxVM.blake3PureWords` on EVERY `Wire.ByteList`. -/
theorem blake3LinearByteListWords_eq_blake3PureWords (bs : ByteList) :
    IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords bs = blake3PureWords bs := rfl

/-- **Linear Pure BLAKE3 ↔ Chip Model equivalence for `blake3.hash`:**
under `Blake3.Pure.NativeInput bs`, `blake3LinearByteList` agrees with `Aiur.Library.Blake3.hashModel`. -/
theorem blake3LinearByteList_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList (byteListOfUInt8List bs) =
      byteListOfUInt8List (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs)).toList := by
  rw [blake3LinearByteList_eq_blake3PureBytes]
  exact blake3PureBytes_eq_hashModel bs hNat

/-- **Linear Pure BLAKE3 ↔ Chip Model equivalence for `blake3.hash_words`:**
under `Blake3.Pure.NativeInput bs`, `blake3LinearByteListWords` agrees with `Aiur.Library.Blake3.hashModel`. -/
theorem blake3LinearByteListWords_eq_hashModel (bs : List UInt8) (hNat : Blake3.Pure.NativeInput bs) :
    IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords (byteListOfUInt8List bs) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel bs) := by
  rw [blake3LinearByteListWords_eq_blake3PureWords]
  exact blake3PureWords_eq_hashModel bs hNat

/-- **Unconditional Pure Lean ↔ Chip Model equivalence for `blake3.hash_leaf33`
(`IxCCAiur.IxVM.hashLeaf33Pure` ↔ `BytesPrim::blake3_hash_leaf33`):**
requires ZERO `NativeInput` hypothesis (33 < 2^64 is proved unconditionally). -/
theorem hashLeaf33Pure_eq_hashModel (ws : Vector UInt32 8) :
    hashLeaf33Pure (digestWordsOfCV ws) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)) := by
  unfold hashLeaf33Pure
  rw [digestWordsToByteList_ofCV]
  change blake3PureWords (byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)) = _
  exact blake3PureWords_eq_hashModel _ (by show ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList).length < 2 ^ 64; simp)

/-- **Unconditional Pure Lean ↔ Chip Model equivalence for `blake3.hash_node65`
(`IxCCAiur.IxVM.hashNode65Pure` ↔ `BytesPrim::blake3_hash_node65`):**
requires ZERO `NativeInput` hypothesis (65 < 2^64 is proved unconditionally). -/
theorem hashNode65Pure_eq_hashModel (wsL wsR : Vector UInt32 8) :
    hashNode65Pure (digestWordsOfCV wsL) (digestWordsOfCV wsR) =
      digestWordsOfCV (Aiur.Library.Blake3.hashModel
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))) := by
  unfold hashNode65Pure
  rw [digestWordsToByteList_ofCV, prependDigestWords_ofCV]
  change blake3PureWords
    (byteListOfUInt8List ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))) = _
  exact blake3PureWords_eq_hashModel _
    (by show ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)).length < 2 ^ 64; simp)

/-- **Pure Lean equivalence for `ixvm.bytes.digest_words_eq` (`Wire.digestWordsEq`):**
reflects exact structural equality `decide (a = b)`. -/
theorem digestWordsEq_eq_decide (a b : DigestWords) :
    digestWordsEq a b = decide (a = b) := by
  cases a with | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  cases b with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
  apply Bool.eq_iff_iff.mpr
  simp only [digestWordsEq, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq,
    DigestWords.mk.injEq, and_assoc]

/-- **Pure Lean equivalence for `ixvm.bytes.byte_crumbs4` (`Ix.Kernel.byteCrumbs4`):**
definitional 2-bit crumb decomposition with every crumb strictly `< 4`. -/
theorem byteCrumbs4_spec (b : UInt8) :
    Ix.Kernel.byteCrumbs4 b =
      ⟨b.toNat % 4, (b.toNat / 4) % 4, (b.toNat / 16) % 4, (b.toNat / 64) % 4⟩ ∧
    (Ix.Kernel.byteCrumbs4 b).c0 < 4 ∧ (Ix.Kernel.byteCrumbs4 b).c1 < 4 ∧
    (Ix.Kernel.byteCrumbs4 b).c2 < 4 ∧ (Ix.Kernel.byteCrumbs4 b).c3 < 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (unfold Ix.Kernel.byteCrumbs4; dsimp only; omega)

end PureModelEquivalences

/-! ## Section 3: Complete 23-Binding `hBound` Assembly (`C3d-1` + `C3d-2` + `C3d-4` + `C3d-5` + `C3d-6`) -/

section Assembly23

variable {F : Type} [Field F] [DecidableEq F]

/-- Per-binding entry pairing one of the 23 `CertifiedBindingKind`s with its compiled `FunId`,
target chip symbol, and certified soundness proof at `(slope, slack, maxDepth)`. -/
structure CertifiedBindingEntry (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) (kind : CertifiedBindingKind) where
  fid : FunId
  chip : String
  soundBelow : BigBoundSoundRelativeBelow P cert plan s.world fid chip slope slack maxDepth

/-- Certified binding certificate bundle for `--preset ixvm --certified-build` (supports both
the 22-binding shipped closure in `tools/ixvm-c.certified-bindings.json` where `blake3.hash` is
absent, and full 23-binding closures where `blake3.hash` is also present):
explicitly carries the 3 decidable library world checks, `maxDepth ≤ natLimit` (`= 2^56`),
an optional `blake3.hash` entry (`bBlake3Hash?`), and certified `BigBoundSoundRelativeBelow`
proofs for all 22 always-present bindings (3 BLAKE3 + 2 BytesPrim + 17 KernelPrim). -/
structure CertifiedBindings23Cert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack maxDepth : Nat) where
  hMaxDepth : maxDepth ≤ natLimit
  hBlake3World : checkBlake3World s = true
  hBytesPrimWorld : checkBytesPrimWorld s = true
  hKernelPrimWorld : checkKernelPrimWorld s = true
  -- Optional blake3.hash binding (absent in the shipped 22-binding IxVM closure)
  bBlake3Hash?      : Option (CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash) := none
  -- 3 always-present BLAKE3 bindings
  bBlake3HashWords  : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords
  bBlake3HashLeaf33 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33
  bBlake3HashNode65 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65
  -- 2 BytesPrim bindings
  bDigestWordsEq    : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq
  bByteCrumbs4      : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4
  -- 10 KernelPrim Int bindings
  bIntNeg           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg
  bIntNatAbs        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs
  bIntAdd           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd
  bIntSub           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub
  bIntMul           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul
  bIntEdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv
  bIntEmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod
  bIntBdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv
  bIntBmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod
  bIntPow           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow
  -- 2 KernelPrim BitVec bindings
  bBitVecToNat      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat
  bBitVecUlt        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt
  -- 5 KernelPrim String / UTF-8 bindings
  bStrEq            : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq
  bStrAppend        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend
  bStrByteSize      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize
  bStrLastChar      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar
  bStrUtf8Encode    : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode

/-- Construct a full 23-binding `CertifiedBindings23Cert` including `blake3.hash`. -/
def CertifiedBindings23Cert.of23 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (hMaxDepth : maxDepth ≤ natLimit)
    (hBlake3World : checkBlake3World s = true)
    (hBytesPrimWorld : checkBytesPrimWorld s = true)
    (hKernelPrimWorld : checkKernelPrimWorld s = true)
    (bBlake3Hash       : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash)
    (bBlake3HashWords  : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords)
    (bBlake3HashLeaf33 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33)
    (bBlake3HashNode65 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65)
    (bDigestWordsEq    : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq)
    (bByteCrumbs4      : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4)
    (bIntNeg           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg)
    (bIntNatAbs        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs)
    (bIntAdd           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd)
    (bIntSub           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub)
    (bIntMul           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul)
    (bIntEdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv)
    (bIntEmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod)
    (bIntBdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv)
    (bIntBmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod)
    (bIntPow           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow)
    (bBitVecToNat      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat)
    (bBitVecUlt        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt)
    (bStrEq            : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq)
    (bStrAppend        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend)
    (bStrByteSize      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize)
    (bStrLastChar      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar)
    (bStrUtf8Encode    : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode) :
    CertifiedBindings23Cert P cert plan s slope slack maxDepth :=
  { hMaxDepth, hBlake3World, hBytesPrimWorld, hKernelPrimWorld
    bBlake3Hash? := some bBlake3Hash
    bBlake3HashWords, bBlake3HashLeaf33, bBlake3HashNode65
    bDigestWordsEq, bByteCrumbs4
    bIntNeg, bIntNatAbs, bIntAdd, bIntSub, bIntMul, bIntEdiv, bIntEmod, bIntBdiv, bIntBmod, bIntPow
    bBitVecToNat, bBitVecUlt
    bStrEq, bStrAppend, bStrByteSize, bStrLastChar, bStrUtf8Encode }

/-- Construct the shipped 22-binding `CertifiedBindings23Cert` matching
`tools/ixvm-c.certified-bindings.json` (where `blake3.hash` is absent: `bBlake3Hash? := none`). -/
def CertifiedBindings23Cert.of22NoBlake3Hash {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (hMaxDepth : maxDepth ≤ natLimit)
    (hBlake3World : checkBlake3World s = true)
    (hBytesPrimWorld : checkBytesPrimWorld s = true)
    (hKernelPrimWorld : checkKernelPrimWorld s = true)
    (bBlake3HashWords  : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords)
    (bBlake3HashLeaf33 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33)
    (bBlake3HashNode65 : CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65)
    (bDigestWordsEq    : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq)
    (bByteCrumbs4      : CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4)
    (bIntNeg           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg)
    (bIntNatAbs        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs)
    (bIntAdd           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd)
    (bIntSub           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub)
    (bIntMul           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul)
    (bIntEdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv)
    (bIntEmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod)
    (bIntBdiv          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv)
    (bIntBmod          : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod)
    (bIntPow           : CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow)
    (bBitVecToNat      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat)
    (bBitVecUlt        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt)
    (bStrEq            : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq)
    (bStrAppend        : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend)
    (bStrByteSize      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize)
    (bStrLastChar      : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar)
    (bStrUtf8Encode    : CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode) :
    CertifiedBindings23Cert P cert plan s slope slack maxDepth :=
  { hMaxDepth, hBlake3World, hBytesPrimWorld, hKernelPrimWorld
    bBlake3Hash? := none
    bBlake3HashWords, bBlake3HashLeaf33, bBlake3HashNode65
    bDigestWordsEq, bByteCrumbs4
    bIntNeg, bIntNatAbs, bIntAdd, bIntSub, bIntMul, bIntEdiv, bIntEmod, bIntBdiv, bIntBmod, bIntPow
    bBitVecToNat, bBitVecUlt
    bStrEq, bStrAppend, bStrByteSize, bStrLastChar, bStrUtf8Encode }

/-- Lookup the certified entry (if present) for any `k : CertifiedBindingKind`. -/
def CertifiedBindings23Cert.entryOf? {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    (k : CertifiedBindingKind) → Option (CertifiedBindingEntry P cert plan s slope slack maxDepth k)
  | .blake3Hash         => c.bBlake3Hash?
  | .blake3HashWords    => some c.bBlake3HashWords
  | .blake3HashLeaf33   => some c.bBlake3HashLeaf33
  | .blake3HashNode65   => some c.bBlake3HashNode65
  | .bytesDigestWordsEq => some c.bDigestWordsEq
  | .bytesByteCrumbs4   => some c.bByteCrumbs4
  | .primIntNeg         => some c.bIntNeg
  | .primIntNatAbs      => some c.bIntNatAbs
  | .primIntAdd         => some c.bIntAdd
  | .primIntSub         => some c.bIntSub
  | .primIntMul         => some c.bIntMul
  | .primIntEdiv        => some c.bIntEdiv
  | .primIntEmod        => some c.bIntEmod
  | .primIntBdiv        => some c.bIntBdiv
  | .primIntBmod        => some c.bIntBmod
  | .primIntPow         => some c.bIntPow
  | .primBitVecToNat    => some c.bBitVecToNat
  | .primBitVecUlt      => some c.bBitVecUlt
  | .primStrEq          => some c.bStrEq
  | .primStrAppend      => some c.bStrAppend
  | .primStrByteSize    => some c.bStrByteSize
  | .primStrLastChar    => some c.bStrLastChar
  | .primStrUtf8Encode  => some c.bStrUtf8Encode
  | _                   => none

/-- Present `(FunId × String)` binding table extracted from `CertifiedBindings23Cert`
(length 22 when `bBlake3Hash? = none`, length 23 when `bBlake3Hash? = some _`). -/
def CertifiedBindings23Cert.bindings23 {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) : List (FunId × String) :=
  all23CertifiedBindings.filterMap fun k =>
    (c.entryOf? k).map fun e => (e.fid, e.chip)

theorem CertifiedBindings23Cert.bindings23_length {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    c.bindings23.length = if c.bBlake3Hash?.isSome then 23 else 22 := by
  cases h : c.bBlake3Hash? <;>
    simp [CertifiedBindings23Cert.bindings23, CertifiedBindings23Cert.entryOf?,
      all23CertifiedBindings, h]

theorem CertifiedBindings23Cert.bindings23_length_of_some {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth)
    (h : c.bBlake3Hash?.isSome = true) :
    c.bindings23.length = 23 := by
  rw [c.bindings23_length, h]; rfl

theorem CertifiedBindings23Cert.bindings23_length_of_none {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth)
    (h : c.bBlake3Hash? = none) :
    c.bindings23.length = 22 := by
  rw [c.bindings23_length, h]; rfl

/-- **Master Certified-Bindings `hBound` Theorem (`certifiedBindings23_hBoundBelow`):**
every `(g, chip)` in the present certified table (22 or 23 entries) satisfies
`BigBoundSoundRelativeBelow` at `(slope, slack, maxDepth)` with zero false universal hypotheses. -/
theorem certifiedBindings23_hBoundBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    ∀ g chip, (g, chip) ∈ c.bindings23 →
      BigBoundSoundRelativeBelow P cert plan s.world g chip slope slack maxDepth := by
  intro g chip hmem
  obtain ⟨k, _, hkEq⟩ := List.mem_filterMap.mp hmem
  cases he : c.entryOf? k with
  | none => rw [he] at hkEq; cases hkEq
  | some e =>
    rw [he] at hkEq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hkEq
    obtain ⟨rfl, rfl⟩ := hkEq
    exact e.soundBelow

/-- **Master Certified-Bindings `BigBoundHookBelow` Assembly (`certifiedBindings23_bigBoundHookBelow`):**
delivers the depth-capped BigNat bound-function hook across all present certified-linked bindings
(22 or 23) for any `maxDepth ≤ natLimit` (`= 2^56`, automatically satisfied by every finite proof
trace whose row count satisfies `rows.length ≤ 2^39`). -/
theorem certifiedBindings23_bigBoundHookBelow {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth) :
    BigBoundHookBelow P cert plan s.world (c.bindings23.map Prod.fst) (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_of_list (certifiedBindings23_hBoundBelow c)

/-- **Subset-Generalized `BigBoundHookBelow` Assembly (`certifiedBindings23_bigBoundHookBelow_of_subset`):**
replaces rigid ordered-list equality `c.bindings23.map Prod.fst = boundFids` with the subset
hypothesis `∀ fid ∈ boundFids, fid ∈ c.bindings23.map Prod.fst`, supporting both 22-binding
shipped closures (without `blake3.hash`) and 23-binding closures in any FunId order. -/
theorem certifiedBindings23_bigBoundHookBelow_of_subset {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack maxDepth : Nat}
    (c : CertifiedBindings23Cert P cert plan s slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings23.map Prod.fst) :
    BigBoundHookBelow P cert plan s.world boundFids (some (slope, slack)) maxDepth :=
  fun f hf => certifiedBindings23_bigBoundHookBelow c f (hSub f hf)

end Assembly23

/-! ### Section 3b: World Transport for Certified `InlineFuse` (`unfusedWorldExcept`) -/

/-- Pure `List Char` check for `"Blake3::"`, `"BytesPrim::"`, `"KernelPrim::"`, or `"IxCodec::"`
library symbols (reduces cleanly under `decide`, matching `InlineFuseProof.isProgQName` /
`isU32LibQName`). -/
def isCertifiedLibQName (nm : String) : Bool :=
  nm.toList.take 8 == "Blake3::".toList ||
  nm.toList.take 11 == "BytesPrim::".toList ||
  nm.toList.take 12 == "KernelPrim::".toList ||
  nm.toList.take 9 == "IxCodec::".toList

theorem isProgQName_false_of_certifiedLib {nm : String} (h : isCertifiedLibQName nm = true) :
    InlineFuseProof.isProgQName nm = false := by
  unfold isCertifiedLibQName at h
  unfold InlineFuseProof.isProgQName
  cases hl : nm.toList with
  | nil => decide
  | cons c _ =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | h2) | h3) | h4
    · have hc : c = 'B' := by have := congrArg List.head? h1; simpa [List.take] using this
      subst hc; simp [List.take]
    · have hc : c = 'B' := by have := congrArg List.head? h2; simpa [List.take] using this
      subst hc; simp [List.take]
    · have hc : c = 'K' := by have := congrArg List.head? h3; simpa [List.take] using this
      subst hc; simp [List.take]
    · have hc : c = 'I' := by have := congrArg List.head? h4; simpa [List.take] using this
      subst hc; simp [List.take]

theorem head?_ne_dollar_of_certifiedLib {nm : String} (h : isCertifiedLibQName nm = true) :
    nm.toList.head? ≠ some '$' := by
  unfold isCertifiedLibQName at h
  cases hl : nm.toList with
  | nil => simp
  | cons c _ =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | h2) | h3) | h4
    · have hc : c = 'B' := by have := congrArg List.head? h1; simpa [List.take] using this
      simp [hc]
    · have hc : c = 'B' := by have := congrArg List.head? h2; simpa [List.take] using this
      simp [hc]
    · have hc : c = 'K' := by have := congrArg List.head? h3; simpa [List.take] using this
      simp [hc]
    · have hc : c = 'I' := by have := congrArg List.head? h4; simpa [List.take] using this
      simp [hc]

section WorldTransport23

variable {F : Type} [Field F] [DecidableEq F]

/-- Transport any `"Blake3::"`, `"BytesPrim::"`, or `"KernelPrim::"` `WorldHasFn` from
`s.world` to `unfusedWorldExcept skip s.world fnsRun` whenever `skip` contains no certified
library name (`skip.all (!isCertifiedLibQName ·) = true`). -/
theorem worldHasFn_unfusedWorldExcept_certifiedLib {skip : List String} (s : Generic.Source F)
    (fnsRun : List Lower.Fn) {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hlibNm : isCertifiedLibQName nm = true)
    (hskip : skip.all (fun x => !isCertifiedLibQName x) = true)
    (hwf : WorldHasFn s.world nm ps body) :
    WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun) nm ps body := by
  have hnp := isProgQName_false_of_certifiedLib hlibNm
  have hnd := head?_ne_dollar_of_certifiedLib hlibNm
  have hns : skip.contains nm = false := by
    cases hc : skip.contains nm with
    | false => rfl
    | true =>
      have h1 := List.all_eq_true.mp hskip nm (List.contains_iff_mem.mp hc)
      rw [hlibNm] at h1
      cases h1
  intro args types locals expr hprep
  rw [← InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fnsRun hnp args,
      InlineFuseDriverBridge.stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
        skip s.world hnd hns args] at hprep
  exact hwf args types locals expr hprep

/-- Exact-depth backward `EvalFnN` transport for any `"Blake3::"`, `"BytesPrim::"`, or
`"KernelPrim::"` chip from `unfusedWorldExcept skip s.world fnsRun` back to `s.world`. -/
theorem evalFnN_unfusedWorldExcept_to_source_certifiedLib {skip : List String}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    {d : Nat} {nm : String} (hlibNm : isCertifiedLibQName nm = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      d nm args h r h') :
    Backward.EvalFnN s.world d nm args h r h' :=
  InlineFuseDriverBridge.evalFnN_unfusedWorldExcept_to_source hlib fnsRun
    (isProgQName_false_of_certifiedLib hlibNm) ev

/-- General exact-depth world transport for `BigBoundSoundRelativeBelow`. -/
theorem BigBoundSoundRelativeBelow.of_worldTransfer
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {w1 w2 : World F} {g : FunId} {chip : String} {slope slack maxDepth : Nat}
    (hb : BigBoundSoundRelativeBelow P cert plan w1 g chip slope slack maxDepth)
    (hchipTr : ∀ d' < maxDepth, ∀ ws h r h',
      Backward.EvalFnN w2 d' chip ws h r h' → Backward.EvalFnN w1 d' chip ws h r h')
    (hredW2 : ∀ d' < maxDepth, ∀ ws h r h',
      Backward.EvalFnN w2 d' (qualified (funName g)) ws h r h' →
      Backward.EvalFnN w2 d' chip ws h r h') :
    BigBoundSoundRelativeBelow P cert plan w2 g chip slope slack maxDepth := by
  obtain ⟨firSpec, hchip, hbody, _⟩ := hb
  exact ⟨firSpec,
    fun fd hfun d' hd vs ws h r h' hbtvrs hvsOk ev =>
      hchip fd hfun d' hd vs ws h r h' hbtvrs hvsOk (hchipTr d' hd ws h r h' ev),
    hbody, hredW2⟩

/-- Transport a certified-library `BigBoundSoundRelativeBelow` (`Blake3::*`, `BytesPrim::*`, or
`KernelPrim::*`) from `s.world` to `unfusedWorldExcept skip s.world fnsRun`. -/
theorem bigBoundSoundRelativeBelow_unfusedWorldExcept_certifiedLib
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {fnsRun : List Lower.Fn}
    {g : FunId} {chip : String} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hlibChip : isCertifiedLibQName chip = true)
    (hb : BigBoundSoundRelativeBelow P cert plan s.world g chip slope slack maxDepth)
    (hredW2 : ∀ d' < maxDepth, ∀ ws h r h',
      Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        d' (qualified (funName g)) ws h r h' →
      Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
        d' chip ws h r h') :
    BigBoundSoundRelativeBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fnsRun)
      g chip slope slack maxDepth :=
  BigBoundSoundRelativeBelow.of_worldTransfer hb
    (fun _ _ _ _ _ _ ev => evalFnN_unfusedWorldExcept_to_source_certifiedLib hlib hlibChip ev)
    hredW2

/-- General exact-depth world transport for `BigBoundHookBelow`. -/
theorem BigBoundHookBelow.of_worldTransfer
    {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {w1 w2 : World F} {boundFids : List FunId} {oB : Option (Nat × Nat)} {maxDepth : Nat}
    (hHook : BigBoundHookBelow P cert plan w1 boundFids oB maxDepth)
    (hTr : ∀ f ∈ boundFids, ∀ d' < maxDepth, ∀ ws h r h',
      Backward.EvalFnN w2 d' (qualified (funName f)) ws h r h' →
      Backward.EvalFnN w1 d' (qualified (funName f)) ws h r h') :
    BigBoundHookBelow P cert plan w2 boundFids oB maxDepth :=
  fun f hf fd hfun hsz d' hd vs ws h r h' hbtvrs hvsOk ev =>
    hHook f hf fd hfun hsz d' hd vs ws h r h' hbtvrs hvsOk (hTr f hf d' hd ws h r h' ev)

/-- **Certified `InlineFuse` 23-Binding World Transport (`certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept`):**
Lifts `CertifiedBindings23Cert` from `sPruned.world` to
`unfusedWorldExcept skip sPruned.world fnsRun` under `checkLibNoProgCallsExcept skip sPruned = true`,
supporting both direct certified-library chips (`Blake3::*`, `BytesPrim::*`, `KernelPrim::*`,
transported via `evalFnN_unfusedWorldExcept_to_source_certifiedLib`) and wrapper chips transferred
back to `sPruned.world`. -/
theorem certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sPruned : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip sPruned = true)
    (c : CertifiedBindings23Cert P cert plan sPruned slope slack maxDepth)
    (hEntryTr : ∀ g chip, (g, chip) ∈ c.bindings23 →
      (isCertifiedLibQName chip = true ∧
        ∀ d' < maxDepth, ∀ ws h r h',
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
            d' chip ws h r h') ∨
      (∀ d' < maxDepth, ∀ ws h r h',
        Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
          d' (qualified (funName g)) ws h r h' →
        Backward.EvalFnN sPruned.world d' chip ws h r h')) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
      (c.bindings23.map Prod.fst) (some (slope, slack)) maxDepth := by
  intro f hf fd hfun _ d' hdLt vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, hchip, hbody, _⟩ := certifiedBindings23_hBoundBelow c g chip hmem
  have evChipS : Backward.EvalFnN sPruned.world d' chip ws h r h' := by
    rcases hEntryTr g chip hmem with ⟨hlibChip, hredW2⟩ | hdirect
    · exact evalFnN_unfusedWorldExcept_to_source_certifiedLib hlib hlibChip
        (hredW2 d' hdLt ws h r h' evN)
    · exact hdirect d' hdLt ws h r h' evN
  obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk evChipS
  obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
  exact ⟨k, v, hk, hrun, hbtvr⟩

/-- Subset-generalized `InlineFuse` world transport for `BigBoundHookBelow`. -/
theorem certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_subset
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sPruned : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip sPruned = true)
    (c : CertifiedBindings23Cert P cert plan sPruned slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings23.map Prod.fst)
    (hEntryTr : ∀ g chip, (g, chip) ∈ c.bindings23 →
      (isCertifiedLibQName chip = true ∧
        ∀ d' < maxDepth, ∀ ws h r h',
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
            d' (qualified (funName g)) ws h r h' →
          Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
            d' chip ws h r h') ∨
      (∀ d' < maxDepth, ∀ ws h r h',
        Backward.EvalFnN (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
          d' (qualified (funName g)) ws h r h' →
        Backward.EvalFnN sPruned.world d' chip ws h r h')) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
      boundFids (some (slope, slack)) maxDepth :=
  fun f hf =>
    certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept hlib c hEntryTr f (hSub f hf)

end WorldTransport23

/-- Check structurally that `args` is the exact parameter variable list `[.var p0, ..., .var pk]`
matching `paramNames`. -/
def isParamVarArgs : List String → List Lower.Expr → Bool
  | [], [] => true
  | p :: ps, .var q :: es => (q == p) && isParamVarArgs ps es
  | _, _ => false

/-- Check that `f` is a direct forwarding stub to a certified library chip `chip`
(`Blake3::*`, `BytesPrim::*`, or `KernelPrim::*`) with distinct parameter names and body
`chip(p0, ..., pk)` (zero type args, either `some []` or `none`). -/
def isCertifiedLibForwardingStub (chip : String) (f : Lower.Fn) : Bool :=
  isCertifiedLibQName chip &&
  decide (f.params.map Prod.fst).Nodup &&
  match f.body with
  | .call nm (some []) args => nm == chip && isParamVarArgs (f.params.map Prod.fst) args
  | .call nm none args => nm == chip && isParamVarArgs (f.params.map Prod.fst) args
  | _ => false

/-- Decidable forwarding-stub checker for `certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept`:
verifies that `fnsRun` has distinct function names (`(fnsRun.map (·.name)).Nodup`) and that every
`(g, chip)` in `bindings` has a matching function `f` in `fnsRun` (`f.name == funName g`) whose body
forwards directly to the certified library chip `chip`. -/
def checkCertifiedBindings23EntryStubs (fnsRun : List Lower.Fn)
    (bindings : List (FunId × String)) : Bool :=
  decide (fnsRun.map (·.name)).Nodup &&
  bindings.all fun (g, chip) =>
    match fnsRun.find? (fun f => f.name == funName g) with
    | some f => isCertifiedLibForwardingStub chip f
    | none => false

private theorem isParamVarArgs_eq :
    ∀ {ps : List String} {es : List Lower.Expr},
      isParamVarArgs ps es = true → es = ps.map (Aiur.Generic.Expr.var (α := Nat))
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, e :: _, h => by
    cases e with
    | var _ =>
      simp only [isParamVarArgs, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, htl⟩ := h
      rw [isParamVarArgs_eq htl]
      rfl
    | _ => cases h

private theorem hasDoubleColon_append_of_left :
    ∀ {xs ys : List Char}, Lower.hasDoubleColon xs = true → Lower.hasDoubleColon (xs ++ ys) = true
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | _ :: _ :: _, _, h => by
    simp only [Lower.hasDoubleColon, List.cons_append, Bool.or_eq_true] at h ⊢
    rcases h with hEq | htl
    · exact Or.inl hEq
    · exact Or.inr (hasDoubleColon_append_of_left htl)

theorem qualifyName_of_certifiedLib {nm : String} (h : isCertifiedLibQName nm = true) :
    Lower.qualifyName nm = nm := by
  unfold Lower.qualifyName
  have hdc : Lower.hasDoubleColon nm.toList = true := by
    unfold isCertifiedLibQName at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h1 | h2) | h3) | h4
    · rw [← List.take_append_drop 8 nm.toList, h1]
      exact hasDoubleColon_append_of_left (by decide)
    · rw [← List.take_append_drop 11 nm.toList, h2]
      exact hasDoubleColon_append_of_left (by decide)
    · rw [← List.take_append_drop 12 nm.toList, h3]
      exact hasDoubleColon_append_of_left (by decide)
    · rw [← List.take_append_drop 9 nm.toList, h4]
      exact hasDoubleColon_append_of_left (by decide)
  simp only [hdc, ↓reduceIte]

private theorem map_qualifyExpr_var (ps : List String) :
    (ps.map (Aiur.Generic.Expr.var (α := Nat))).map Lower.qualifyExpr =
      ps.map (Aiur.Generic.Expr.var (α := Nat)) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, ih]
    rw [Lower.qualifyExpr]

private theorem map_exprMap_var (F : Type) [NatCast F] (ps : List String) :
    (ps.map (Aiur.Generic.Expr.var (α := Nat))).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      ps.map (Aiur.Generic.Expr.var (α := F)) := by
  induction ps with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, ih]
    rw [Aiur.Generic.Expr.map]

private theorem qualifyExprF_call_paramVars (F : Type) [NatCast F]
    {chip : String} (hlib : isCertifiedLibQName chip = true)
    (ts : Option (List Aiur.Generic.Ty)) (hts : ts = some [] ∨ ts = none)
    (ps : List String) :
    qualifyExprF F (.call chip ts (ps.map (Aiur.Generic.Expr.var (α := Nat)))) =
      .call chip ts (ps.map (Aiur.Generic.Expr.var (α := F))) := by
  unfold qualifyExprF
  rw [Lower.qualifyExpr, qualifyName_of_certifiedLib hlib, map_qualifyExpr_var]
  rw [Aiur.Generic.Expr.map, map_exprMap_var]
  rcases hts with rfl | rfl <;> rfl

section WorldTransport23Check

variable {F : Type} [Field F] [DecidableEq F]

private theorem evalFnN_forwardingStub_step {world : World F}
    {depth : Nat} {stubName targetName : String} {paramNames : List String}
    {ts : Option (List Aiur.Generic.Ty)} (hts : ts = some [] ∨ ts = none)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnd : paramNames.Nodup)
    (hStub : WorldHasFn world stubName paramNames
      (.call targetName ts (paramNames.map .var)))
    (ev : Backward.EvalFnN world depth stubName args h r h') :
    ∃ d', d' < depth ∧ Backward.EvalFnN world d' targetName args h r h' := by
  have hplain : Lower.isPlainExpr
      (Aiur.Generic.Expr.call (α := F) targetName ts (paramNames.map .var)) = true :=
    Lower.isPlainList_iff.mpr fun _ hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  obtain ⟨hLen, evBody⟩ := Backward.evalFnN_plain_inv hStub hplain ev
  obtain ⟨d', _, _, hlt, hArgs, hCal⟩ :
      ∃ d' vs hm, d' < depth ∧
        Backward.EvalArgsN world depth [] (paramNames.zip args) (paramNames.map .var) h vs hm ∧
        Backward.EvalFnN world d' targetName vs hm r h' := by
    cases evBody with
    | call hlt hargs hcal =>
      rcases hts with rfl | rfl
      · simp only [instanceName, Option.getD_some, List.map_nil, Instance.symbol, List.isEmpty_nil,
          ↓reduceIte] at hcal
        exact ⟨_, _, _, hlt, hargs, hcal⟩
      · simp only [instanceName, Option.getD_none, List.map_nil, Instance.symbol, List.isEmpty_nil,
          ↓reduceIte] at hcal
        exact ⟨_, _, _, hlt, hargs, hcal⟩
  have hevalVars : ∀ (ps : List String) (ws : List (SourceValue F)) (locals : Environment F Nat)
      {vs' : List (SourceValue F)} {h0 h1 : Heap F},
      (hlen : ps.length = ws.length) →
      (∀ i (hi : i < ps.length),
        locals.find? (·.1 == ps[i]) = some (ps[i], ws[i]'(hlen ▸ hi))) →
      Backward.EvalArgsN world depth [] locals (ps.map .var) h0 vs' h1 →
      vs' = ws ∧ h1 = h0 := by
    intro ps
    induction ps with
    | nil =>
      intro ws _ _ _ _ hlen _ hA
      cases ws with
      | nil => cases hA; exact ⟨rfl, rfl⟩
      | cons _ _ => cases hlen
    | cons p rest ih =>
      intro ws locals _ _ _ hlen hlook hA
      cases ws with
      | nil => cases hlen
      | cons w wtl =>
        cases hA with
        | cons ehd etl =>
          have hp0 : locals.find? (·.1 == p) = some (p, w) := hlook 0 (by simp)
          obtain ⟨rfl, rfl⟩ := KernelPrimSpec.evalExprN_var_eq hp0 ehd
          have hlen' : rest.length = wtl.length := by simpa using hlen
          have hlook' : ∀ i (hi : i < rest.length),
              locals.find? (·.1 == rest[i]) = some (rest[i], wtl[i]'(hlen' ▸ hi)) :=
            fun i hi => hlook (i + 1) (Nat.succ_lt_succ hi)
          obtain ⟨rfl, rfl⟩ := ih wtl locals hlen' hlook' etl
          exact ⟨rfl, rfl⟩
  have hzipLook : ∀ (ps : List String) (ws : List (SourceValue F)),
      ps.Nodup → (hlen : ps.length = ws.length) →
      ∀ i (hi : i < ps.length),
        (ps.zip ws).find? (·.1 == ps[i]) = some (ps[i], ws[i]'(hlen ▸ hi)) := by
    intro ps
    induction ps with
    | nil => intro _ _ _ _ hi; cases hi
    | cons p rest ih =>
      intro ws hnd' hlen i hi
      cases ws with
      | nil => cases hlen
      | cons _ wtl =>
        rw [List.nodup_cons] at hnd'
        cases i with
        | zero => simp
        | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          have hlen' : rest.length = wtl.length := by simpa using hlen
          have hne : p ≠ rest[j] := fun heq => hnd'.1 (heq ▸ List.getElem_mem hj)
          simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ]
          rw [beq_false_of_ne hne]
          exact ih wtl hnd'.2 hlen' j hj
  obtain ⟨rfl, rfl⟩ := hevalVars paramNames args (paramNames.zip args) hLen.symm
    (hzipLook paramNames args hnd hLen.symm) hArgs
  exact ⟨d', hlt, hCal⟩

/-- General certified `InlineFuse` world transport for any `(FunId × String)` certified-library
binding list whose entries satisfy `BigBoundSoundRelativeBelow` in `sPruned.world` and pass
`checkCertifiedBindings23EntryStubs` (covering `"Blake3::"`, `"BytesPrim::"`, `"KernelPrim::"`,
and `"IxCodec::"`). -/
theorem bigBoundHookBelow_unfusedWorldExcept_of_check
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sPruned : Generic.Source F} {fnsRun : List Lower.Fn}
    {bindings : List (FunId × String)} {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip sPruned = true)
    (hBound : ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelativeBelow P cert plan sPruned.world g chip slope slack maxDepth)
    (hStubs : checkCertifiedBindings23EntryStubs fnsRun bindings = true) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
      (bindings.map Prod.fst) (some (slope, slack)) maxDepth := by
  unfold checkCertifiedBindings23EntryStubs at hStubs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hStubs
  obtain ⟨hNdFns, hAll⟩ := hStubs
  have hHasFns :
      InlineFuseProof.WorldHasFns
        (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun) fnsRun :=
    InlineFuseProof.overlayWorld_hasFns
      (InlineFuseDriverBridge.stripProgAndSkipWorld skip sPruned.world) hNdFns
  intro f hf fd hfun _ d' hdLt vs ws h r h' hbtvrs hvsOk evN
  obtain ⟨⟨g, chip⟩, hmem, rfl⟩ := List.mem_map.mp hf
  obtain ⟨_, hchip, hbody, _⟩ := hBound g chip hmem
  have hEntry := hAll (g, chip) hmem
  dsimp only at hEntry
  cases hfind : fnsRun.find? (fun f => f.name == funName g) with
  | none =>
    rw [hfind] at hEntry
    cases hEntry
  | some f' =>
    rw [hfind] at hEntry
    dsimp only at hEntry
    have hfMem : f' ∈ fnsRun := List.mem_of_find?_eq_some hfind
    have hfName : f'.name = funName g :=
      beq_iff_eq.mp (by simpa using List.find?_some hfind)
    unfold isCertifiedLibForwardingStub at hEntry
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEntry
    obtain ⟨⟨hLibChip, hNdParams⟩, hBodyChk⟩ := hEntry
    have hWf : WorldHasFn (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
        (qualified (funName g)) (f'.params.map Prod.fst) (qualifyExprF F f'.body) := by
      rw [← hfName]
      exact hHasFns f' hfMem
    have hStep : ∃ ts' : Option (List Aiur.Generic.Ty), (ts' = some [] ∨ ts' = none) ∧
        qualifyExprF F f'.body =
          .call chip ts' ((f'.params.map Prod.fst).map (Aiur.Generic.Expr.var (α := F))) := by
      cases hbodyFn : f'.body with
      | call _ ts _ =>
        rw [hbodyFn] at hBodyChk
        cases ts with
        | none =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hBodyChk
          obtain ⟨rfl, hArgs⟩ := hBodyChk
          exact ⟨none, Or.inr rfl, by
            rw [isParamVarArgs_eq hArgs]
            exact qualifyExprF_call_paramVars F hLibChip none (Or.inr rfl) _⟩
        | some l =>
          cases l with
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hBodyChk
            obtain ⟨rfl, hArgs⟩ := hBodyChk
            exact ⟨some [], Or.inl rfl, by
              rw [isParamVarArgs_eq hArgs]
              exact qualifyExprF_call_paramVars F hLibChip (some []) (Or.inl rfl) _⟩
          | cons _ _ => cases hBodyChk
      | _ =>
        rw [hbodyFn] at hBodyChk
        cases hBodyChk
    obtain ⟨_, hts, hQual⟩ := hStep
    rw [hQual] at hWf
    obtain ⟨_, hlt, evSub⟩ := evalFnN_forwardingStub_step hts hNdParams hWf evN
    have evChipS : Backward.EvalFnN sPruned.world d' chip ws h r h' :=
      evalFnN_unfusedWorldExcept_to_source_certifiedLib hlib hLibChip
        (evSub.mono (Nat.le_of_lt hlt))
    obtain ⟨v, hspec, hbtvr⟩ := hchip fd hfun d' hdLt vs ws h r h' hbtvrs hvsOk evChipS
    obtain ⟨k, hk, hrun⟩ := hbody d' vs v hspec
    exact ⟨k, v, hk, hrun, hbtvr⟩

/-- **Decidable Forwarding-Stub Soundness for Certified `InlineFuse` (`unfusedWorldExcept`):**
Discharges the `hEntryTr` forwarding-stub hypothesis of
`certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept` completely from the decidable check
`checkCertifiedBindings23EntryStubs fnsRun c.bindings23 = true`, leaving zero manual entry-transfer
obligation. -/

theorem certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sPruned : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip sPruned = true)
    (c : CertifiedBindings23Cert P cert plan sPruned slope slack maxDepth)
    (hStubs : checkCertifiedBindings23EntryStubs fnsRun c.bindings23 = true) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
      (c.bindings23.map Prod.fst) (some (slope, slack)) maxDepth :=
  bigBoundHookBelow_unfusedWorldExcept_of_check hlib (certifiedBindings23_hBoundBelow c) hStubs

/-- Subset-generalized decidable forwarding-stub soundness for certified `InlineFuse`. -/
theorem certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset
    {skip : List String} {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {sPruned : Generic.Source F} {fnsRun : List Lower.Fn}
    {slope slack maxDepth : Nat}
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip sPruned = true)
    (c : CertifiedBindings23Cert P cert plan sPruned slope slack maxDepth)
    {boundFids : List FunId}
    (hSub : ∀ fid ∈ boundFids, fid ∈ c.bindings23.map Prod.fst)
    (hStubs : checkCertifiedBindings23EntryStubs fnsRun c.bindings23 = true) :
    BigBoundHookBelow P cert plan
      (InlineFuseDriverBridge.unfusedWorldExcept skip sPruned.world fnsRun)
      boundFids (some (slope, slack)) maxDepth :=
  fun f hf =>
    certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check hlib c hStubs f (hSub f hf)

end WorldTransport23Check

section EntryStubCheckSelfTests

private def mkEntryStubFn (g : FunId) (ps : List String) (body : Lower.Expr) : Lower.Fn where
  name := funName g
  params := ps.map (·, .field)
  result := .field
  body := body

#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"])]
  [(0, "Blake3::hash")] == true
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 1 ["a", "b"] (.call "KernelPrim::int_add" none [.var "a", .var "b"])]
  [(1, "KernelPrim::int_add")] == true
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 0 ["x"] (.call "Prog::foo" (some []) [.var "x"])]
  [(0, "Prog::foo")] == false
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 1 ["a", "b"] (.call "KernelPrim::int_add" (some []) [.var "b", .var "a"])]
  [(1, "KernelPrim::int_add")] == false
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 1 ["a", "a"] (.call "KernelPrim::int_add" (some []) [.var "a", .var "a"])]
  [(1, "KernelPrim::int_add")] == false
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some [.field]) [.var "x"])]
  [(0, "Blake3::hash")] == false
#guard checkCertifiedBindings23EntryStubs
  [mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"]),
   mkEntryStubFn 0 ["x"] (.call "Blake3::hash" (some []) [.var "x"])]
  [(0, "Blake3::hash")] == false
#guard checkCertifiedBindings23EntryStubs [] [(0, "Blake3::hash")] == false

end EntryStubCheckSelfTests

section Assembly23

variable {F : Type} [Field F] [DecidableEq F]

/-- Unconditional 22-binding companion bundle covering all 22 certified bindings whose chips
require NO depth cap (all 4 BLAKE3 in `hashModel` form, both BytesPrim, and all 16 KernelPrim
other than `ixvm.prim.str_byte_size`), producing `BigNatWholeProof.BigBoundHook` directly. -/
structure CertifiedBindings22UnconditionalCert (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (s : Generic.Source F) (slope slack : Nat) where
  hBlake3World : checkBlake3World s = true
  hBytesPrimWorld : checkBytesPrimWorld s = true
  hKernelPrimWorld : checkKernelPrimWorld s = true
  entries : List (FunId × String)
  hLen : entries.length = 22
  hAll : ∀ g chip, (g, chip) ∈ entries →
    BigBoundSoundRelative P cert plan s.world g chip slope slack

/-- **Master 22-Binding Unconditional `BigNatWholeProof.BigBoundHook` Assembly:**
composes directly with `BigNatWholeProof` (`BigBoundHook ... (some (slope, slack))`) without
modifying `BigNatWholeProof.lean`, isolating `ixvm.prim.str_byte_size`'s `d' < natLimit`
field-wrap bound as the sole depth-capped binding in `certifiedBindings23_bigBoundHookBelow`. -/
theorem certifiedBindings23_bigBoundHook_unconditional22 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {slope slack : Nat}
    (c : CertifiedBindings22UnconditionalCert P cert plan s slope slack) :
    BigBoundHook P cert plan s.world (c.entries.map Prod.fst) (some (slope, slack)) :=
  bigBoundHook_of_bigBoundSoundRelative_list c.hAll

/-- Construct a full 23-binding `CertifiedBindings23Cert` entry from any unconditional
`BigBoundSoundRelative` proof (used for the 20–22 non-depth-capped bindings). -/
def CertifiedBindingEntry.ofUnconditional {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {s : Generic.Source F} {slope slack maxDepth : Nat} {k : CertifiedBindingKind}
    (fid : FunId) (chip : String)
    (h : BigBoundSoundRelative P cert plan s.world fid chip slope slack) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth k :=
  { fid, chip, soundBelow := BigBoundSoundRelative.toBelow maxDepth h }

/-- Construct the `.blake3Hash` certified entry directly from Section 9's repaired certified-linker
template (`blake3_hash_certified_bigBoundSoundRelativeBelow`, ZERO false `hNative`). -/
def CertifiedBindingEntry.ofBlake3HashCertified {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := blake3_hash_certified_bigBoundSoundRelativeBelow
      (le_trans hMax (by unfold natLimit; omega)) fc hchk hslots sIn LOut hwf hParam hRet hBody }

/-- Construct the `.blake3HashWords` certified entry directly from Section 9's repaired
certified-linker template (`blake3_hash_words_certified_bigBoundSoundRelativeBelow`, ZERO false `hInput`). -/
def CertifiedBindingEntry.ofBlake3HashWordsCertified {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [v0] = .ok (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := blake3_hash_words_certified_bigBoundSoundRelativeBelow
      (le_trans hMax (by unfold natLimit; omega)) fc hchk hslots sIn hlay hUnboxed hwf hParam hRet hBody }

/-- Construct the `.primStrByteSize` certified entry directly from Section 9's repaired `.bigNat`
adapted template (`kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow`, ZERO false `hLenBound`). -/
def CertifiedBindingEntry.ofStrByteSizeBigNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := kernelPrim_str_byte_size_bigNat_adapted_bigBoundSoundRelativeBelow
      hMax fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA hwf hParam hRet hBody }

/-- Construct the `.blake3Hash` certified entry at `(slope, slack)` from any tighter linear
clock bound `(linSlope, linSlack)` (such as `Blake3Linear`'s proven `(0, 137) ≤ (63, 256)`). -/
def CertifiedBindingEntry.ofBlake3HashCertifiedLinear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {linSlope linSlack slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hSlope : linSlope ≤ slope) (hSlack : linSlack ≤ slack)
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → d' < maxDepth →
      ∃ k, k ≤ (linSlope + 1) * (d' + 1) + linSlack ∧
        IxCC.Fir.run P k g [v0] = .ok (firByteList cNil cCons (Blake3.Pure.digest bytes).toList)) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash :=
  CertifiedBindingEntry.ofBlake3HashCertified hMax fc hchk hslots sIn LOut hwf hParam hRet
    fun d' v0 bytes hfir hlen hlt =>
      let ⟨k, hk, hrun⟩ := hBody d' v0 bytes hfir hlen hlt
      ⟨k, Nat.le_trans hk (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hSlope 1)) hSlack), hrun⟩

/-- Construct the `.blake3HashWords` certified entry at `(slope, slack)` from any tighter linear
clock bound `(linSlope, linSlack)` (such as `Blake3Linear`'s proven `(0, 136) ≤ (63, 256)`). -/
def CertifiedBindingEntry.ofBlake3HashWordsCertifiedLinear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {linSlope linSlack slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hSlope : linSlope ≤ slope) (hSlack : linSlack ≤ slack)
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ d' v0 bytes, sIn.firBytes v0 bytes →
      bytes.length ≤ 64 * (d' + 1) → Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes →
      ∃ k, k ≤ (linSlope + 1) * (d' + 1) + linSlack ∧
        IxCC.Fir.run P k g [v0] = .ok (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords :=
  CertifiedBindingEntry.ofBlake3HashWordsCertified hMax fc hchk hslots sIn hlay hUnboxed hwf hParam hRet
    fun d' v0 bytes hfir hlen hnat hcv =>
      let ⟨k, hk, hrun⟩ := hBody d' v0 bytes hfir hlen hnat hcv
      ⟨k, Nat.le_trans hk (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hSlope 1)) hSlack), hrun⟩

private theorem byteListLen_ofUInt8List :
    ∀ (bs : List UInt8), IxCCAiur.IxVM.Wire.byteListLen (byteListOfUInt8List bs) = bs.length
  | [] => rfl
  | _ :: rest => by
    simp only [byteListOfUInt8List, IxCCAiur.IxVM.Wire.byteListLen, List.length_cons,
      byteListLen_ofUInt8List rest]

/-- **Concrete `Blake3Linear` → `CertifiedBindingEntry` Bridge for `blake3.hash` (`P1-1`):**
connects `Blake3Linear.blake3LinearByteList_firDepth_below_natLimit` (`k ≤ (0 + 1) * (d' + 1) + 137`)
and `Blake3Linear.blake3LinearByteList_eq_digest` directly into `CertifiedBindings23Cert` for any
budget with `137 ≤ slack` (e.g. `(slope = 63, slack = 256)`). The caller supplies ONLY a depth-free
`IxCC.Fir.run` simulation against `Blake3Linear.blake3LinearByteList` at its exact proved Fir call
depth `blake3LinearByteListFirDepth`. -/
def CertifiedBindingEntry.ofBlake3HashFromBlake3Linear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idxNil idxCons : Nat}
    {cNil cCons : CtorInfo} {eNil eCons : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack)
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (LOut : DataByteListLayout P cert dOut cNil cCons idxNil idxCons eNil eCons)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_fs")
        (.call "Blake3::address_to_fields" (some [])
          [.call "Blake3::digest_bytes" (some [])
            [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]]])
        (qualifyExprF F (WitnessIO.fields32ToDataByteListExpr LOut.toWitnessDesc "_b3_fs"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      IxCC.Fir.run P
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListFirDepth (byteListOfUInt8List bytes)) g [v0] =
        .ok (firByteList cNil cCons
          (byteListToUInt8List (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList (byteListOfUInt8List bytes))))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3Hash :=
  CertifiedBindingEntry.ofBlake3HashCertifiedLinear (linSlope := 0) (linSlack := 137)
    (Nat.zero_le slope) hSlack hMax fc hchk hslots sIn LOut hwf hParam hRet
    fun d' v0 bytes hfir hlen hlt => by
      refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListFirDepth (byteListOfUInt8List bytes), ?_, ?_⟩
      · exact IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList_firDepth_below_natLimit
          d' (byteListOfUInt8List bytes)
          (by rw [byteListLen_ofUInt8List]; exact hlen)
          (lt_of_lt_of_le hlt hMax)
      · have hrun := hSim v0 bytes hfir
        rw [IxCCAiur.IxVM.Blake3Linear.blake3LinearByteList_eq_digest,
            byteListToUInt8List_ofUInt8List] at hrun
        exact hrun

private theorem evalArgs_index_list_cb23 {world : World F} {locals : Environment F Nat}
    {nm : String} {xs : List (SourceValue F)}
    (hlook : locals.find? (·.1 == nm) = some (nm, .tuple xs)) :
    ∀ {is : List Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      (∀ i ∈ is, i < xs.length) →
      EvalArgs world [] locals (is.map fun i => Aiur.Generic.Expr.index (.var nm) i) h vs h' →
      h' = h ∧ vs = is.map (fun i => xs.getD i (.tuple []))
  | [], _, _, _, _, .nil => ⟨rfl, rfl⟩
  | i :: rest, _, _, _, hlt, .cons evI tl => by
    obtain ⟨h1, evV, hproj⟩ := Gadgets.evalExpr_index_inv evI
    obtain ⟨rfl, rfl⟩ := Blake3Spec.evalExpr_var_eq hlook evV
    have hi : i < xs.length := hlt i List.mem_cons_self
    simp only [projectValue, List.getElem?_eq_getElem hi, pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list_cb23 hlook (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) tl
    exact ⟨rfl, by simp [List.getD_eq_getElem?_getD, hi]⟩

private theorem evalExpr_construct_some_nil_inv_cb23 {world : World F} {locals : Environment F Nat}
    {en ctor : String} {args : List (Aiur.Generic.Expr F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.construct en (some []) ctor args) h r h') :
    ∃ vs, EvalArgs world [] locals args h vs h' ∧ r = .construct en ctor vs := by
  cases ev with
  | construct hargs =>
    refine ⟨_, hargs, ?_⟩
    simp [instanceName, Instance.symbol]

private theorem hasDoubleColon_dataName_cb23 (d : Nat) :
    Lower.hasDoubleColon (dataName d).toList = false := by
  have hAux : ∀ cs : List Char, (∀ c ∈ cs, c ≠ ':') → Lower.hasDoubleColon cs = false := by
    intro cs hne
    induction cs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b bs =>
        unfold Lower.hasDoubleColon
        have ha : a ≠ ':' := hne a List.mem_cons_self
        have hba : (a == ':') = false := beq_false_of_ne ha
        simp only [hba, Bool.false_and]
        exact ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))
  have hDigit : ∀ k : Nat, k < 10 → k.digitChar ≠ ':' := by
    intro k hk; interval_cases k <;> decide
  have hNatDigits : ∀ n : Nat, ∀ c ∈ Lower.natDigits n, c ≠ ':' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      unfold Lower.natDigits
      split
      · intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        exact hDigit n (by omega)
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hl | hr
        · exact ih (n / 10) (by omega) c hl
        · simp only [List.mem_singleton] at hr
          subst hr
          exact hDigit (n % 10) (Nat.mod_lt n (by omega))
  apply hAux
  intro c hc
  simp only [dataName, String.toList_ofList, List.mem_cons] at hc
  rcases hc with rfl | hd
  · decide
  · exact hNatDigits d c hd

/-- **Concrete `Blake3Linear` → `CertifiedBindingEntry` Bridge for `blake3.hash_words` (`P1-1`):**
connects `Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit`
(`k ≤ (0 + 1) * (d' + 1) + 136`) and `blake3LinearByteListWords_eq_hashModel` directly into
`CertifiedBindings23Cert` for any budget with `136 ≤ slack` (e.g. `(slope = 63, slack = 256)`). -/
def CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (hSlack : 136 ≤ slack)
    (hMax : maxDepth ≤ natLimit)
    (fc : TypedGadgets.FieldCompatible64 F) (hchk : checkBlake3World s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (sIn : StreamInBridge P cert s.world rIn)
    (hlay : BoundLink.DigestWordsLayout P cert dOut cOut idx entry b)
    (hUnboxed : dataIsPtr P cert (scanFeatures P) dOut = false)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr
          { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idx cOut.key } "_b3_ws"))))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : ∀ v0 (bytes : List UInt8), sIn.firBytes v0 bytes →
      IxCC.Fir.run P
        (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes)) g [v0] =
        .ok (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords (byteListOfUInt8List bytes))))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashWords := by
  refine { fid := g, chip := qualified (funName g), soundBelow := ?_ }
  have lib := Blake3Spec.blake3LibraryWorld_of_check hchk
  have hb3 := Blake3Spec.Blake3Contracts.ofCheck64 fc hchk
  let dDesc : WitnessIO.DigestWordsDesc :=
    { enumName := dataName dOut, mkCtor := Lower.ctorNameOf idx cOut.key }
  refine ⟨fun d' vs v =>
      ∃ v0 bytes, vs = [v0] ∧ sIn.firBytes v0 bytes ∧
        bytes.length ≤ 64 * (d' + 1) ∧ d' < maxDepth ∧
        Blake3.Pure.NativeInput bytes ∧
        v = BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
    fun fd hfun d' hdLt vs ws h r h' hbtvrs _ evN => ?_,
    fun d' _ _ ⟨v0, bytes, hvs, hfb, hlen, hdLt, hnat, hv⟩ => ?_,
    fun _ _ _ _ _ _ ev => ev⟩
  · have htvrs := hslots.params_to_tvr fd hfun h vs ws hbtvrs
    rw [hParam fd hfun] at htvrs
    cases htvrs with | cons htvr0 t0 =>
    cases t0
    have hplainOut : Lower.isPlainExpr (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws")) = true := by
      rw [Lower.isPlainExpr_qualifyExprF]
      exact WitnessIO.isPlainExpr_fields8ToDigestWordsExpr dDesc "_b3_ws"
    have hplain : Lower.isPlainExpr (.letValue (.bind "_b3_ws")
        (.call "Blake3::pack_digest" (some [])
          [.call "Blake3::hash" (some []) [sIn.unwrapExpr argNm]])
        (qualifyExprF F (WitnessIO.fields8ToDigestWordsExpr dDesc "_b3_ws"))) = true := by
      simp [Lower.isPlainExpr, Lower.isPlainList, sIn.isPlain_unwrap, hplainOut]
    obtain ⟨_, evBody⟩ := Backward.evalFnN_plain_inv hwf hplain evN
    obtain ⟨vWs, h1, evCall, evOut⟩ := Backward.evalExprN_let_bind_inv evBody
    obtain ⟨_, vHash, _, _, evHash, calPack⟩ := KernelPrimSpec.evalExprN_call1_inv evCall
    obtain ⟨dHash, vStream, _, hltHash, evUnwrap, calHash⟩ := KernelPrimSpec.evalExprN_call1_inv evHash
    obtain ⟨_, bytes, hfb, hStream⟩ := sIn.eval_unwrap argNm [(argNm, _)] (by simp) htvr0 evUnwrap.toEvalExpr
    have hLenBound : bytes.length ≤ 64 * (d' + 1) := by
      have hB := eval_blake3_hash_N_bound lib hStream calHash
      omega
    have hNat : Blake3.Pure.NativeInput bytes := by
      show bytes.length < 2 ^ 64
      have hnl : maxDepth ≤ 2 ^ 56 := hMax
      omega
    obtain ⟨_, rfl, _⟩ := hb3.hash_digest hStream hNat calHash.toEvalFn
    obtain ⟨rfl, rfl⟩ := hb3.pack_digest calPack.toEvalFn
    have hno : Lower.hasDoubleColon (dataName dOut).toList = false := hasDoubleColon_dataName_cb23 dOut
    have evOutE := evOut.toEvalExpr
    simp only [WitnessIO.fields8ToDigestWordsExpr, qualifyExprF, Lower.qualifyExpr, Lower.vE,
      Aiur.Generic.Expr.map, List.map_map, Function.comp_def,
      Lower.qualifyName, hno, Bool.false_eq_true, ↓reduceIte] at evOutE
    obtain ⟨vsC, hargs, rfl⟩ := evalExpr_construct_some_nil_inv_cb23 evOutE
    set xs : List (SourceValue F) :=
      (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field
    have hxsLen : xs.length = 8 := by simp [xs]
    obtain ⟨rfl, rfl⟩ := evalArgs_index_list_cb23 (nm := "_b3_ws") (xs := xs) (by simp)
      (fun i hi => by simp only [List.mem_range] at hi; omega) hargs
    have hListEq : ((List.range 8).map fun i => xs.getD i (.tuple [])) = xs := by
      apply List.ext_getElem (by simp [hxsLen])
      intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD, hi2]
    rw [hListEq]
    have htvrOut := BoundLink.TVR_firDigestWords_unboxed hlay hUnboxed h' (Aiur.Library.Blake3.hashModel bytes)
    rw [← hRet] at htvrOut
    exact ⟨BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel bytes),
      ⟨_, bytes, rfl, hfb, hLenBound, hdLt, hNat, rfl⟩, hslots.ret_to_btvr h' _ _ htvrOut⟩
  · subst hvs; subst hv
    refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth (byteListOfUInt8List bytes), ?_, ?_⟩
    · have hB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit
        d' (byteListOfUInt8List bytes)
        (by rw [byteListLen_ofUInt8List]; exact hlen)
        (lt_of_lt_of_le hdLt hMax)
      have hMul : (0 + 1) * (d' + 1) ≤ (slope + 1) * (d' + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.zero_le slope) 1)
      omega
    · have hrun := hSim v0 bytes hfb
      have hEq := blake3LinearByteListWords_eq_hashModel bytes hnat
      rw [hEq] at hrun
      change IxCC.Fir.run P _ g _ =
        .ok (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV (Aiur.Library.Blake3.hashModel bytes)))) at hrun
      rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hrun
      exact hrun

/-- Construct the `.blake3HashLeaf33` certified entry (`BytesPrim::blake3_hash_leaf33`, O(1)). -/
def CertifiedBindingEntry.ofBlake3HashLeaf33 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {dNm : String}
    {slope slack maxDepth : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
          .ok (BoundLink.firDigestWords cOut
            (Aiur.Library.Blake3.hashModel ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33 :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (bytesPrim_blake3_hash_leaf33_bigBoundSoundRelative fc (BytesPrimSpec.BytesPrimContracts.ofCheck fc hchk) hslots hIn hOut hwf hParam hRet hBody
      (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- **Concrete `Blake3Linear` → `CertifiedBindingEntry` Bridge for `blake3.hash_leaf33` (`P1-1`):**
discharges the constant clock bound `k ≤ 137 ≤ slack` automatically from
`Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 0` (`33 ≤ 64 * 1`). -/
def CertifiedBindingEntry.ofBlake3HashLeaf33FromBlake3Linear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {dNm : String}
    {slope slack maxDepth : Nat} {dIn idxIn bIn dOut idxOut bOut : Nat}
    {cIn cOut : CtorInfo} {eIn eOut : IxCC.Lam.CtorInfo}
    (hSlack : 137 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hIn : DigestWordsInLayout P cert dIn cIn idxIn eIn bIn)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [dNm]
      (unpackDigestWordsBody dIn (Lower.ctorNameOf idxIn cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) "d" (.var dNm) fun ed =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_leaf33" (some []) [ed])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : ∀ (c' : CtorInfo) (ws : Vector UInt32 8), c'.key = cIn.key →
      let bs := byteListOfUInt8List ((0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList)
      IxCC.Fir.run P (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs) g
        [firDigestWordsNat c' (ws.toList.map UInt32.toNat)] =
        .ok (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords bs)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashLeaf33 :=
  CertifiedBindingEntry.ofBlake3HashLeaf33 fc hchk hslots hIn hOut hwf hParam hRet
    fun c' ws hk => by
      let u8s : List UInt8 := (0 : UInt8) :: (Blake3.Pure.cvBytes ws).toList
      let bs : ByteList := byteListOfUInt8List u8s
      refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs, ?_, ?_⟩
      · have hB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 0 bs
          (by dsimp only [bs, u8s]; rw [byteListLen_ofUInt8List]; simp)
          (by decide)
        omega
      · have hrun := hSim c' ws hk
        have hEq := blake3LinearByteListWords_eq_hashModel u8s (by show u8s.length < 2 ^ 64; simp [u8s])
        dsimp only [bs] at hrun ⊢
        rw [hEq] at hrun
        change IxCC.Fir.run P _ g _ =
          .ok (BoundLink.firDigestWords cOut
            (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
              (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV (Aiur.Library.Blake3.hashModel u8s)))) at hrun
        rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hrun
        exact hrun

/-- Construct the `.blake3HashNode65` certified entry (`BytesPrim::blake3_hash_node65`, O(1)). -/
def CertifiedBindingEntry.ofBlake3HashNode65 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {lNm rNm : String}
    {slope slack maxDepth : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g
          [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
           firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
          .ok (BoundLink.firDigestWords cOut (Aiur.Library.Blake3.hashModel
            ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65 :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (bytesPrim_blake3_hash_node65_bigBoundSoundRelative fc (BytesPrimSpec.BytesPrimContracts.ofCheck fc hchk) hslots hL hR hOut hlr hrFresh
      hwf hParam hRet hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- **Concrete `Blake3Linear` → `CertifiedBindingEntry` Bridge for `blake3.hash_node65` (`P1-1`):**
discharges the constant clock bound `k ≤ 138 ≤ slack` automatically from
`Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 1` (`65 ≤ 64 * 2`). -/
def CertifiedBindingEntry.ofBlake3HashNode65FromBlake3Linear {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {lNm rNm : String}
    {slope slack maxDepth : Nat} {dL idxL bL dR idxR bR dOut idxOut bOut : Nat}
    {cL cR cOut : CtorInfo} {eL eR eOut : IxCC.Lam.CtorInfo}
    (hSlack : 138 ≤ slack)
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hL : DigestWordsInLayout P cert dL cL idxL eL bL)
    (hR : DigestWordsInLayout P cert dR cR idxR eR bR)
    (hOut : BoundLink.DigestWordsLayout P cert dOut cOut idxOut eOut bOut)
    (hlr : lNm ≠ rNm)
    (hrFresh : rNm ∉ (List.range 8).map fun i => s!"_bp_{"l"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [lNm, rNm]
      (unpackDigestWordsBody dL (Lower.ctorNameOf idxL cL.key)
        (dataIsPtr P cert (scanFeatures P) dL) "l" (.var lNm) fun el =>
       unpackDigestWordsBody dR (Lower.ctorNameOf idxR cR.key)
        (dataIsPtr P cert (scanFeatures P) dR) "r" (.var rNm) fun er =>
       packDigestWordsBody dOut (Lower.ctorNameOf idxOut cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::blake3_hash_node65" (some []) [el, er])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dL, .data dR])
    (hRet : funRetRep P cert g = .data dOut)
    (hSim : ∀ (cL' cR' : CtorInfo) (wsL wsR : Vector UInt32 8),
      cL'.key = cL.key → cR'.key = cR.key →
      let bs := byteListOfUInt8List
        ((1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList))
      IxCC.Fir.run P (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs) g
        [firDigestWordsNat cL' (wsL.toList.map UInt32.toNat),
         firDigestWordsNat cR' (wsR.toList.map UInt32.toNat)] =
        .ok (BoundLink.firDigestWords cOut
          (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
            (IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords bs)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .blake3HashNode65 :=
  CertifiedBindingEntry.ofBlake3HashNode65 fc hchk hslots hL hR hOut hlr hrFresh hwf hParam hRet
    fun cL' cR' wsL wsR hkL hkR => by
      let u8s : List UInt8 :=
        (1 : UInt8) :: ((Blake3.Pure.cvBytes wsL).toList ++ (Blake3.Pure.cvBytes wsR).toList)
      let bs : ByteList := byteListOfUInt8List u8s
      refine ⟨IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWordsFirDepth bs, ?_, ?_⟩
      · have hB := IxCCAiur.IxVM.Blake3Linear.blake3LinearByteListWords_firDepth_below_natLimit 1 bs
          (by dsimp only [bs, u8s]; rw [byteListLen_ofUInt8List]; simp)
          (by decide)
        omega
      · have hrun := hSim cL' cR' wsL wsR hkL hkR
        have hEq := blake3LinearByteListWords_eq_hashModel u8s (by show u8s.length < 2 ^ 64; simp [u8s])
        dsimp only [bs] at hrun ⊢
        rw [hEq] at hrun
        change IxCC.Fir.run P _ g _ =
          .ok (BoundLink.firDigestWords cOut
            (IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords
              (IxCCAiur.IxVM.Blake3Linear.digestWordsOfCV (Aiur.Library.Blake3.hashModel u8s)))) at hrun
        rw [IxCCAiur.IxVM.Blake3Linear.cvOfDigestWords_digestWordsOfCV] at hrun
        exact hrun

/-- Construct the `.bytesDigestWordsEq` certified entry (`BytesPrim::digest_words_eq`, O(1)). -/
def CertifiedBindingEntry.ofDigestWordsEq {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rBool : Rep} {dIn idx b : Nat} {cIn : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : DigestWordsInLayout P cert dIn cIn idx entry b)
    (LBool : BoolOutLayout P cert rBool)
    (hab : aNm ≠ bNm)
    (hbFresh : bNm ∉ (List.range 8).map fun i => s!"_bp_{"a"}_{i}")
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bytesDigestWordsEqBody (F := F) LBool dIn (Lower.ctorNameOf idx cIn.key)
        (dataIsPtr P cert (scanFeatures P) dIn) aNm bNm))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [.data dIn, .data dIn])
    (hRet : funRetRep P cert g = rBool)
    (hBody : ∀ (cA cB : CtorInfo) (nsA nsB : List Nat),
      cA.key = cIn.key → cB.key = cIn.key → nsA.length = 8 → nsB.length = 8 →
      (∀ x ∈ nsA, x < min b natLimit) → (∀ x ∈ nsB, x < min b natLimit) →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [firDigestWordsNat cA nsA, firDigestWordsNat cB nsB] =
          .ok (LBool.firBool (decide (nsA = nsB)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesDigestWordsEq :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (bytesPrim_digest_words_eq_bigBoundSoundRelative fc (BytesPrimSpec.BytesPrimContracts.ofCheck fc hchk) hslots hlay LBool hab hbFresh
      hwf hParam hRet hBody (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- Construct the `.bytesByteCrumbs4` certified entry (`BytesPrim::byte_crumbs4`, O(1)). -/
def CertifiedBindingEntry.ofByteCrumbs4 {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {argNm : String}
    {slope slack maxDepth : Nat} {rIn : Rep} {dOut idx b : Nat} {cOut : CtorInfo}
    {entry : IxCC.Lam.CtorInfo}
    (fc : Gadgets.FieldCompatible F) (hchk : checkBytesPrimWorld s = true)
    (hslots : BigSlotBridge (F := F) P cert plan g)
    (hlay : QuadFieldLayout P cert dOut cOut idx entry b)
    (hIn : rIn = .w8 ∨ ∃ bIn, rIn = .nat bIn)
    (hwf : WorldHasFn s.world (qualified (funName g)) [argNm]
      (wrapQuadBody (F := F) dOut (Lower.ctorNameOf idx cOut.key)
        (dataIsPtr P cert (scanFeatures P) dOut)
        (.call "BytesPrim::byte_crumbs4" (some []) [.var argNm])))
    (hParam : ∀ fd, P.fun? g = some fd → funParamReps P cert g fd = [rIn])
    (hRet : funRetRep P cert g = .data dOut)
    (hBody : ∀ (n : Nat), n < 256 →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat n)] =
          .ok (firQuad4 cOut (n % 4) ((n / 4) % 4) ((n / 16) % 4) ((n / 64) % 4))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .bytesByteCrumbs4 :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (bytesPrim_byte_crumbs4_bigBoundSoundRelative fc (BytesPrimSpec.BytesPrimContracts.ofCheck fc hchk) hslots hlay hIn hwf hParam hRet hBody
      (fun d' _ _ _ _ ev => ⟨d', Nat.le_refl _, ev⟩))

/-- Construct the `.primIntNeg` certified entry (`KernelPrim::int_neg`, O(1)). -/
def CertifiedBindingEntry.ofIntNeg {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_neg" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (iA.firOut (Ix.Kernel.primIntNeg a))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNeg :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_neg_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hwf hParam hRet hBody)

/-- Construct the `.primIntNatAbs` certified entry (`KernelPrim::int_nat_abs`, O(1)). -/
def CertifiedBindingEntry.ofIntNatAbs {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth : Nat} {rInt rOut : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan s.world rOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (iA.unwrapWrap aNm (lOut.wrapExpr (.call "KernelPrim::int_nat_abs" (some []) [iA.argExpr aNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ vA a, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primIntNatAbs a)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntNatAbs :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_nat_abs_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA lOut hwf hParam hRet hBody)

/-- Construct the `.primIntAdd` certified entry (`KernelPrim::int_add`, O(1)). -/
def CertifiedBindingEntry.ofIntAdd {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_add" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntAdd a b))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntAdd :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_add_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hab hFreshB hDisjAB hFreshA
      hwf hParam hRet hBody)

/-- Construct the `.primIntSub` certified entry (`KernelPrim::int_sub`, O(1)). -/
def CertifiedBindingEntry.ofIntSub {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_sub" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntSub a b))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntSub :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_sub_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hab hFreshB hDisjAB hFreshA
      hwf hParam hRet hBody)

/-- Construct the `.primIntMul` certified entry (`KernelPrim::int_mul`, O(1)). -/
def CertifiedBindingEntry.ofIntMul {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_mul" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntMul a b))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntMul :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_mul_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hab hFreshB hDisjAB hFreshA
      hwf hParam hRet hBody)

/-- Construct the `.primIntEdiv` certified entry (`KernelPrim::int_ediv`, O(1)). -/
def CertifiedBindingEntry.ofIntEdiv {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_ediv" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEdiv a b))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEdiv :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_ediv_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hab hFreshB hDisjAB hFreshA
      hwf hParam hRet hBody)

/-- Construct the `.primIntEmod` certified entry (`KernelPrim::int_emod`, O(1)). -/
def CertifiedBindingEntry.ofIntEmod {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rInt : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (hab : aNm ≠ bNm) (hFreshB : bNm ∉ iA.boundNames aNm)
    (hDisjAB : ∀ x ∈ iA.boundNames aNm, x ∉ iA.boundNames bNm)
    (hFreshA : aNm ∉ iA.boundNames bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (iA.unwrapWrap aNm (iA.unwrapWrap bNm
        (iA.wrapResultExpr (.call "KernelPrim::int_emod" (some []) [iA.argExpr aNm, iA.argExpr bNm])))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rInt])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA vB a b, iA.firSignedNat vA a → iA.firSignedNat vB b →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, vB] = .ok (iA.firOut (Ix.Kernel.primIntEmod a b))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntEmod :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_emod_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA hab hFreshB hDisjAB hFreshA
      hwf hParam hRet hBody)

/-- Construct the `.primIntBdiv` certified entry (`KernelPrim::int_bdiv`, O(1)). -/
def CertifiedBindingEntry.ofIntBdiv {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bdiv" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBdiv a m))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBdiv :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_bdiv_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA lIn ham hFreshM
      hwf hParam hRet hBody)

/-- Construct the `.primIntBmod` certified entry (`KernelPrim::int_bmod`, O(1)). -/
def CertifiedBindingEntry.ofIntBmod {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm mNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (ham : aNm ≠ mNm) (hFreshM : mNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, mNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_bmod" (some []) [iA.argExpr aNm, lIn.unwrapExpr mNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a m, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat m)] = .ok (iA.firOut (Ix.Kernel.primIntBmod a m))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntBmod :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_bmod_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA lIn ham hFreshM
      hwf hParam hRet hBody)

/-- Construct the `.primIntPow` certified entry (`KernelPrim::int_pow`, O(1)). -/
def CertifiedBindingEntry.ofIntPow {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm eNm : String}
    {slope slack maxDepth : Nat} {rInt rLimb : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (iA : SignedNatBigAdapter (F := F) P cert plan s.world rInt)
    (lIn : LimbsBigInAdapter (F := F) P cert plan s.world rLimb)
    (hae : aNm ≠ eNm) (hFreshE : eNm ∉ iA.boundNames aNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, eNm]
      (iA.unwrapWrap aNm (iA.wrapResultExpr (.call "KernelPrim::int_pow" (some []) [iA.argExpr aNm, lIn.unwrapExpr eNm]))))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rInt, rLimb])
    (hRet : retBigRep cert plan (bigFast P cert) g = rInt)
    (hBody : ∀ vA a e, iA.firSignedNat vA a →
      ∃ k, k ≤ slack ∧ IxCC.Fir.run P k g [vA, .lit (.nat e)] = .ok (iA.firOut (Ix.Kernel.primIntPow a e))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primIntPow :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_int_pow_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) iA lIn hae hFreshE
      hwf hParam hRet hBody)

/-- Construct the `.primBitVecToNat` certified entry (`KernelPrim::bitvec_to_nat`, O(1)). -/
def CertifiedBindingEntry.ofBitVecToNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {wNm nNm : String}
    {slope slack maxDepth : Nat} {rW rN rOut : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) P cert plan s.world rW)
    (lN : LimbsBigInAdapter (F := F) P cert plan s.world rN)
    (lOut : LimbsBigOutAdapter (F := F) P cert plan s.world rOut)
    (hwn : wNm ≠ nNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, nNm]
      (lOut.wrapExpr (.call "KernelPrim::bitvec_to_nat" (some []) [lW.unwrapExpr wNm, lN.unwrapExpr nNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rN])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w n,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat n)] = .ok (.lit (.nat (Ix.Kernel.primBitVecToNat w n)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecToNat :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_bitvec_to_nat_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) lW lN lOut hwn hwf hParam hRet hBody)

/-- Construct the `.primBitVecUlt` certified entry (`KernelPrim::bitvec_ult`, O(1)). -/
def CertifiedBindingEntry.ofBitVecUlt {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {wNm lNm rNm : String}
    {slope slack maxDepth : Nat} {rW rL rR rOut : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (lW : LimbsBigInAdapter (F := F) P cert plan s.world rW)
    (lL : LimbsBigInAdapter (F := F) P cert plan s.world rL)
    (lR : LimbsBigInAdapter (F := F) P cert plan s.world rR)
    (bOut : BoolBigOutAdapter (F := F) P cert plan s.world rOut)
    (hwl : wNm ≠ lNm) (hwr : wNm ≠ rNm) (hlr : lNm ≠ rNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [wNm, lNm, rNm]
      (bOut.wrapExpr (.call "KernelPrim::bitvec_ult" (some [])
        [lW.unwrapExpr wNm, lL.unwrapExpr lNm, lR.unwrapExpr rNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rW, rL, rR])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ w l r_,
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [.lit (.nat w), .lit (.nat l), .lit (.nat r_)] =
          .ok (bOut.firBool (Ix.Kernel.primBitVecUlt w l r_))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primBitVecUlt :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_bitvec_ult_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) lW lL lR bOut hwl hwr hlr
      hwf hParam hRet hBody)

/-- Construct the `.primStrEq` certified entry (`KernelPrim::bytestream_eq`). -/
def CertifiedBindingEntry.ofStrEq {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream rOut : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (bOut : BoolBigOutAdapter (F := F) P cert plan s.world rOut)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (bOut.wrapExpr (.call "KernelPrim::bytestream_eq" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rOut)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      KernelPrimSpec.bytesCommonPrefixLen sa sb ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (bOut.firBool (Ix.Kernel.primBytesEq sa sb))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrEq :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_str_eq_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA bOut hab hwf hParam hRet hBody)

/-- Construct the `.primStrAppend` certified entry (`KernelPrim::bytestream_concat`). -/
def CertifiedBindingEntry.ofStrAppend {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm bNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hab : aNm ≠ bNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm, bNm]
      (sA.wrapExpr (.call "KernelPrim::bytestream_concat" (some []) [sA.unwrapExpr aNm, sA.unwrapExpr bNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ d' vA vB sa sb, sA.firBytes vA sa → sA.firBytes vB sb →
      sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA, vB] = .ok (sA.firOut (Ix.Kernel.primBytesAppend sa sb))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrAppend :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_str_append_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA hab hwf hParam hRet hBody)

/-- Construct the `.primStrByteSize` certified entry in `.base (.nat bOut)` representation. -/
def CertifiedBindingEntry.ofStrByteSizeField {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (hMax : maxDepth ≤ min bOut natLimit)
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::bytestream_len" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA sa, sA.firBytes vA sa → sa.length ≤ d' →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primBytesLen sa)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrByteSize :=
  { fid := g
    chip := qualified (funName g)
    soundBelow := kernelPrim_str_byte_size_field_adapted_bigBoundSoundRelativeBelow
      hMax fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA hwf hParam hRet hBody }

/-- Construct the `.primStrLastChar` certified entry in `.base (.nat bOut)` representation. -/
def CertifiedBindingEntry.ofStrLastChar {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth bOut : Nat} {rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hbOut : 1114112 ≤ bOut)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .base (.nat bOut))
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_str_last_char_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA hbOut hwf hParam hRet hBody)

/-- Construct the `.primStrLastChar` certified entry in `.bigNat` representation. -/
def CertifiedBindingEntry.ofStrLastCharBigNat {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {aNm : String}
    {slope slack maxDepth : Nat} {rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hwf : WorldHasFn s.world (qualified (funName g)) [aNm]
      (.call "KernelPrim::klimbs_of_field" (some [])
        [.call "KernelPrim::utf8_last_codepoint" (some []) [sA.unwrapExpr aNm]]))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (hBody : ∀ d' vA bs, sA.firBytes vA bs →
      (∃ cs : List Char, cs.flatMap String.utf8EncodeChar = bs ∧ cs.length ≤ d' ∧ bs.length ≤ 4 * d') →
      ∃ k, k ≤ (slope + 1) * (d' + 1) + slack ∧
        IxCC.Fir.run P k g [vA] = .ok (.lit (.nat (Ix.Kernel.primUtf8LastChar bs)))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrLastChar :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_str_last_char_bigNat_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) sA hwf hParam hRet hBody)

/-- Construct the `.primStrUtf8Encode` certified entry (`KernelPrim::utf8_encode_prepend`, O(1)). -/
def CertifiedBindingEntry.ofStrUtf8Encode {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {s : Generic.Source F} {g : FunId} {cpNm tlNm : String}
    {slope slack maxDepth : Nat} {rCh rStream : BigRep}
    (fc : Gadgets.FieldCompatible F) (hchk : checkKernelPrimWorld s = true)
    (cA : CharBigInAdapter (F := F) P cert plan s.world rCh)
    (sA : ByteStreamBigAdapter (F := F) P cert plan s.world rStream)
    (hct : cpNm ≠ tlNm)
    (hwf : WorldHasFn s.world (qualified (funName g)) [cpNm, tlNm]
      (sA.wrapExpr (.call "KernelPrim::utf8_encode_prepend" (some []) [cA.unwrapExpr cpNm, sA.unwrapExpr tlNm])))
    (hParam : ∀ fd, P.fun? g = some fd → paramBigReps cert plan (bigFast P cert) g fd = [rCh, rStream])
    (hRet : retBigRep cert plan (bigFast P cert) g = rStream)
    (hBody : ∀ vCh vTl (ch : Char) bs, cA.firChar vCh ch → sA.firBytes vTl bs →
      ∃ k, k ≤ slack ∧
        IxCC.Fir.run P k g [vCh, vTl] = .ok (sA.firOut (Ix.Kernel.primUtf8EncodePrepend ch.toNat bs))) :
    CertifiedBindingEntry P cert plan s slope slack maxDepth .primStrUtf8Encode :=
  CertifiedBindingEntry.ofUnconditional g (qualified (funName g))
    (kernelPrim_str_utf8_encode_adapted_bigBoundSoundRelative fc (KernelPrimSpec.kernelPrimWorld_of_check fc hchk) cA sA hct hwf hParam hRet hBody)

end Assembly23

/-! ## Section 4: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashCertified

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashWordsCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashWordsCertified

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrByteSizeBigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrByteSizeBigNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.checkScheduleBindingsAllowlist_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkScheduleBindingsAllowlist_sound

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.checkCertifiedExternalSchedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCertifiedExternalSchedule_sound

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.checkLinkedBindingsOnly23_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkLinkedBindingsOnly23_sound

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.blake3LinearByteList_eq_blake3PureBytes' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3LinearByteList_eq_blake3PureBytes

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.blake3LinearByteListWords_eq_blake3PureWords' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms blake3LinearByteListWords_eq_blake3PureWords

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashCertifiedLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashCertifiedLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashWordsCertifiedLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashWordsCertifiedLinear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashFromBlake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashFromBlake3Linear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashWordsFromBlake3Linear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashLeaf33FromBlake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashLeaf33FromBlake3Linear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBlake3HashNode65FromBlake3Linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBlake3HashNode65FromBlake3Linear

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofDigestWordsEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofDigestWordsEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofByteCrumbs4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofByteCrumbs4

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofIntPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofIntPow

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBitVecToNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBitVecToNat

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofBitVecUlt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofBitVecUlt

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrEq

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert.of22NoBlake3Hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindings23Cert.of22NoBlake3Hash

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindings23Cert.bindings23_length_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindings23Cert.bindings23_length_of_none

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.certifiedBindings23_bigBoundHookBelow_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings23_bigBoundHookBelow_of_subset

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrAppend

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrLastChar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrLastChar

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingEntry.ofStrUtf8Encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedBindingEntry.ofStrUtf8Encode

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check

end IxCC.AiurBackend.CertifiedBindings23
