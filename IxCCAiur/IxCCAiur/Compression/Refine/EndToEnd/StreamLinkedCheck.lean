import IxCCAiur.Compression.Refine.EndToEnd.StreamPack16Adapter
import IxCCAiur.Compression.Refine.EndToEnd.StreamBitVecCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamCodecs
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashCallerCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamHashChecks
import IxCCAiur.Compression.Refine.EndToEnd.StreamIntCheck
import IxCCAiur.Compression.Refine.EndToEnd.StreamStringCheck
import IxCCAiur.ScalarGuard
import IxCCAiur.BytesPrimCore
import IxCCAiur.CodecPrimCore

/-! Check the complete pinned binding set on the driver's own linked program.
The stage witnesses and wrapper checks all use the same pre-fusion functions.

Preserves `pinnedIds` / `checkLinked` for backward-compatible closure manifests,
and provides the live Ix 0.6 29-binding `B2M16` checker (`shipped29B2M16Bindings`,
`shipped29B2M16Symbols`, `checkLinkedB2M16_29`, `checkLinkedB2M16_29_sound`) matching
`tools/ixvm-c.certified-bindings.json` and `tools/ixvm-c.pin.json` (including
`b2m16.compress64` and `ixvm.bytes.pack16_mod`, zero `blake3.*`). -/
set_option autoImplicit false

namespace IxCC.AiurBackend.StreamBindings

open Lower (funName)
open StructuredEntry (functionsOnly)
open StreamElimStageB (computeStageABWitnesses)

def pinnedIds : List IxCC.Fir.FunId :=
  [12, 13, 17, 50, 107, 120, 123, 124, 187, 242, 245, 246, 424, 425, 686, 687,
   800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 900, 902]

def checkLinked (l : Driver.TypedLinked) : Bool :=
  let P := functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  l.boundFunIds == pinnedIds &&
  ScalarEncoder.checkPins P CodecCheck.cf CodecCheck.ct &&
  BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions &&
  ScalarGuard.checkProgram P 900 CodecCheck.ct.key &&
  match l.loweredRaw?, l.loweredPreFuse?, l.paramsDesc? with
  | some lp, some run, some desc =>
    let fns := run.program.functions
    let s := l.prepared.environment.source
    let d := desc.byteListDesc
    let w := computeStageABWitnesses s lp fns d (l.boundFunIds.map funName)
    (l.boundFunIds.all fun g => lp.program.functions.any (fun f => f.name == funName g)) &&
    (w.2.2.2.2.1.any fun spec => StreamHashWords.check P cert plan d spec 13 StreamHashWords.pinned) &&
    CodecCheck.checkAll P cert plan d w.2.2.2.2.2 &&
    StringCheck.checkSource s [l.entry] P cert plan fns &&
    IntCheck.check P cert plan fns &&
    BitVecCheck.check774 P cert plan fns && BitVecCheck.check775 P cert plan fns &&
    ByteCheck.check P cert plan fns 12 && ByteCheck.check P cert plan fns 187 &&
    HashCallerCheck.check P cert plan fns 123 && HashCallerCheck.check P cert plan fns 124
  | _, _, _ => false

/-! ## Live Ix 0.6 29-Binding `B2M16` Linked-Program Gate -/

/-- Exact ordered list of the 29 audited live `B2M16` certified bindings shipped in
`tools/ixvm-c.certified-bindings.json` (including `b2m16.compress64` and `ixvm.bytes.pack16_mod`,
with zero retired `blake3.*` or `ixvm.bytes.digest_to_stream` bindings). -/
def shipped29B2M16Bindings : List CertifiedBindings23.CertifiedBindingKind :=
  [ .b2m16Compress64
  , .bytesByteCrumbs4
  , .bytesDigestWordsEq
  , .bytesPack16Mod
  , .bytesPrependDigest
  , .codecReadAddr32
  , .codecReadBytesSlice
  , .codecReadTag0
  , .codecReadTag2
  , .codecReadTag4
  , .codecSkipBytesN
  , .codecWriteU32Le
  , .primBitVecToNat
  , .primBitVecUlt
  , .primIntAdd
  , .primIntBdiv
  , .primIntBmod
  , .primIntEdiv
  , .primIntEmod
  , .primIntMul
  , .primIntNatAbs
  , .primIntNeg
  , .primIntPow
  , .primIntSub
  , .primStrAppend
  , .primStrByteSize
  , .primStrEq
  , .primStrLastChar
  , .primStrUtf8Encode ]

/-- Exact 29 intrinsic symbols for the live `B2M16` `ixvm-c` closure. -/
def shipped29B2M16Symbols : List String :=
  shipped29B2M16Bindings.map CertifiedBindings23.CertifiedBindingKind.symbol

/-- Map a live 29-binding `B2M16` intrinsic symbol to its `CertifiedBindingKind`
(rejecting retired `blake3.*` and `ixvm.bytes.digest_to_stream`). -/
def shipped29B2M16KindOfSymbol : String → Option CertifiedBindings23.CertifiedBindingKind
  | "b2m16.compress64"          => some .b2m16Compress64
  | "ixvm.bytes.byte_crumbs4"   => some .bytesByteCrumbs4
  | "ixvm.bytes.digest_words_eq" => some .bytesDigestWordsEq
  | "ixvm.bytes.pack16_mod"     => some .bytesPack16Mod
  | "ixvm.bytes.prepend_digest" => some .bytesPrependDigest
  | "ixvm.codec.read_addr32"    => some .codecReadAddr32
  | "ixvm.codec.read_bytes_slice" => some .codecReadBytesSlice
  | "ixvm.codec.read_tag0"      => some .codecReadTag0
  | "ixvm.codec.read_tag2"      => some .codecReadTag2
  | "ixvm.codec.read_tag4"      => some .codecReadTag4
  | "ixvm.codec.skip_bytes_n"   => some .codecSkipBytesN
  | "ixvm.codec.write_u32_le"   => some .codecWriteU32Le
  | "ixvm.prim.bitvec_to_nat"   => some .primBitVecToNat
  | "ixvm.prim.bitvec_ult"      => some .primBitVecUlt
  | "ixvm.prim.int_add"         => some .primIntAdd
  | "ixvm.prim.int_bdiv"        => some .primIntBdiv
  | "ixvm.prim.int_bmod"        => some .primIntBmod
  | "ixvm.prim.int_ediv"        => some .primIntEdiv
  | "ixvm.prim.int_emod"        => some .primIntEmod
  | "ixvm.prim.int_mul"         => some .primIntMul
  | "ixvm.prim.int_nat_abs"     => some .primIntNatAbs
  | "ixvm.prim.int_neg"         => some .primIntNeg
  | "ixvm.prim.int_pow"         => some .primIntPow
  | "ixvm.prim.int_sub"         => some .primIntSub
  | "ixvm.prim.str_append"      => some .primStrAppend
  | "ixvm.prim.str_byte_size"   => some .primStrByteSize
  | "ixvm.prim.str_eq"          => some .primStrEq
  | "ixvm.prim.str_last_char"   => some .primStrLastChar
  | "ixvm.prim.str_utf8_encode" => some .primStrUtf8Encode
  | _                           => none

/-- Expected FIR parameter arity for each of the 29 live `B2M16` bindings
(`b2m16.compress64` = 9, `ixvm.bytes.pack16_mod` = 16, etc.). -/
def expectedB2M16BindingArity : String → Option Nat
  | "b2m16.compress64"          => some 9
  | "ixvm.bytes.byte_crumbs4"   => some 1
  | "ixvm.bytes.digest_words_eq" => some 2
  | "ixvm.bytes.pack16_mod"     => some 16
  | "ixvm.bytes.prepend_digest" => some 2
  | "ixvm.codec.read_addr32"    => some 1
  | "ixvm.codec.read_bytes_slice" => some 2
  | "ixvm.codec.read_tag0"      => some 1
  | "ixvm.codec.read_tag2"      => some 1
  | "ixvm.codec.read_tag4"      => some 1
  | "ixvm.codec.skip_bytes_n"   => some 2
  | "ixvm.codec.write_u32_le"   => some 2
  | "ixvm.prim.bitvec_to_nat"   => some 2
  | "ixvm.prim.bitvec_ult"      => some 3
  | "ixvm.prim.int_add"         => some 2
  | "ixvm.prim.int_bdiv"        => some 2
  | "ixvm.prim.int_bmod"        => some 2
  | "ixvm.prim.int_ediv"        => some 2
  | "ixvm.prim.int_emod"        => some 2
  | "ixvm.prim.int_mul"         => some 2
  | "ixvm.prim.int_nat_abs"     => some 1
  | "ixvm.prim.int_neg"         => some 1
  | "ixvm.prim.int_pow"         => some 2
  | "ixvm.prim.int_sub"         => some 2
  | "ixvm.prim.str_append"      => some 2
  | "ixvm.prim.str_byte_size"   => some 1
  | "ixvm.prim.str_eq"          => some 2
  | "ixvm.prim.str_last_char"   => some 1
  | "ixvm.prim.str_utf8_encode" => some 2
  | _                           => none

/-- Resolve the scheduled intrinsic name of a bound FIR function `g` using `src`. -/
def boundFunIntrinsic? (src : IxCC.Src.Program) (l : Driver.TypedLinked)
    (g : IxCC.Fir.FunId) : Option String :=
  match l.firWork.fun? g with
  | some fd => (l.resolvedSched.forFun g (Driver.funAddress? src fd)).intrinsic
  | none => none

/-- Check one bound FIR function `g` against the 29-binding `B2M16` allowlist:
its intrinsic is live (non-BLAKE3), its canonical 128-hex `B2M16` Ixon address matches
`CertifiedBuild.isCanonicalCertifiedBindingPin`, its parameter indices match `List.range arity`,
and its lowered symbol exists in `lp.program.functions`. For the sixteen-byte packer,
check the executable FIR body and its result constructor as well. -/
def checkBoundFunB2M16 (src : IxCC.Src.Program) (l : Driver.TypedLinked)
    (lp : TypedLower.LoweredProgram) (g : IxCC.Fir.FunId) : Bool :=
  match l.firWork.fun? g with
  | none => false
  | some fd =>
    let addr? := Driver.funAddress? src fd
    match (l.resolvedSched.forFun g addr?).intrinsic with
    | none => false
    | some sym =>
      match shipped29B2M16KindOfSymbol sym, expectedB2M16BindingArity sym, addr? with
      | some kind, some arity, some addr =>
        CertifiedBuild.isCanonicalCertifiedBindingPin addr kind &&
        (fd.params.map Prod.fst == List.range arity) &&
        lp.program.functions.any (fun f => f.name == funName g) &&
        (sym != "ixvm.bytes.pack16_mod" || (Pack16.checkedResult fd.body).isSome)
      | _, _, _ => false

/-- Check the unmodified pre-fusion packing wrapper at every selected ID. -/
def Pack16.checkAdapters (src : IxCC.Src.Program) (l : Driver.TypedLinked) : Bool :=
  l.loweredPreFuse?.any fun pre => l.boundFunIds.all fun fid =>
    boundFunIntrinsic? src l fid != some "ixvm.bytes.pack16_mod" ||
      Pack16.checkUnfused (StructuredEntry.functionsOnly l.firWork) l.lowered.cert
        l.bigNatPlan pre.program.functions fid

/-- **Live Ix 0.6 29-binding `B2M16` linked-program check (`checkLinkedB2M16_29`):**
FunId-polymorphic executable gate verifying the exact 29 live `B2M16` certified bindings
(including `b2m16.compress64` and `ixvm.bytes.pack16_mod`, zero `blake3.*`), canonical 128-hex
`B2M16` binding addresses, `ScalarGuard` on the resolved `ixvm.prim.str_utf8_encode` binding,
`BytesPrimWorld` (including `b2m16_compress64` and `pack_16bytes_mod`), `KernelPrimWorld`,
`CodecPrimWorld`, `IxVMIO`, and `checkLibNoProgCallsExcept [l.entry]`. -/
def checkLinkedB2M16_29 (src : IxCC.Src.Program) (l : Driver.TypedLinked) : Bool :=
  let P := functionsOnly l.firWork
  l.boundFunIds.length == 29 &&
  Lower.allDistinct l.boundFunIds &&
  l.byteListElimFired &&
  BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions &&
  Pack16.checkAdapters src l &&
  match l.loweredRaw?, l.loweredPreFuse?, l.paramsDesc? with
  | some lp, some _, some _ =>
    let s := l.prepared.environment.source
    let strUtf8Ok :=
      match l.boundFunIds.find? (fun g => boundFunIntrinsic? src l g == some "ixvm.prim.str_utf8_encode"),
            P.known.boolTrue with
      | some gid, some ctKey => ScalarGuard.checkProgram P gid ctKey
      | _, _ => false
    l.boundFunIds.all (checkBoundFunB2M16 src l lp) &&
    shipped29B2M16Symbols.all (fun sym =>
      l.boundFunIds.any (fun g => boundFunIntrinsic? src l g == some sym)) &&
    strUtf8Ok &&
    BytesPrimSpec.checkBytesPrimWorld s &&
    KernelPrimSpec.checkKernelPrimWorld s &&
    CodecPrimSpec.checkCodecPrimWorld s &&
    WitnessIO.checkIxvmIOFunctions s &&
    InlineFuseDriverBridge.checkLibNoProgCallsExcept [l.entry] s
  | _, _, _ => false

theorem shipped29B2M16Bindings_length : shipped29B2M16Bindings.length = 29 := by decide

theorem shipped29B2M16Bindings_nodup : shipped29B2M16Bindings.Nodup := by decide

theorem shipped29B2M16Symbols_length : shipped29B2M16Symbols.length = 29 := by decide

theorem shipped29B2M16Symbols_nodup : shipped29B2M16Symbols.Nodup := by decide

theorem shipped29B2M16Symbols_no_blake3 :
    ∀ s ∈ shipped29B2M16Symbols, s.toList.take 7 ≠ "blake3.".toList := by decide

theorem shipped29B2M16Bindings_has_b2m16 :
    .b2m16Compress64 ∈ shipped29B2M16Bindings ∧
    .bytesPack16Mod ∈ shipped29B2M16Bindings := by
  simp [shipped29B2M16Bindings]

theorem shipped29B2M16Bindings_all_canonicalPinned :
    ∀ k ∈ shipped29B2M16Bindings,
      (CertifiedBuild.certifiedBindingCanonicalAddressHex? k).isSome = true := by decide

/-- Unpack every live 29-binding `B2M16` structural and world invariant enforced by
`checkLinkedB2M16_29 src l = true`. -/
theorem checkLinkedB2M16_29_sound {src : IxCC.Src.Program} {l : Driver.TypedLinked}
    (h : checkLinkedB2M16_29 src l = true) :
    l.boundFunIds.length = 29 ∧
    l.byteListElimFired = true ∧
    BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true ∧
    (∀ sym ∈ shipped29B2M16Symbols, ∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some sym) ∧
    (∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some "b2m16.compress64") ∧
    (∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some "ixvm.bytes.pack16_mod") ∧
    BytesPrimSpec.checkBytesPrimWorld l.prepared.environment.source = true ∧
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true ∧
    CodecPrimSpec.checkCodecPrimWorld l.prepared.environment.source = true ∧
    WitnessIO.checkIxvmIOFunctions l.prepared.environment.source = true ∧
    InlineFuseDriverBridge.checkLibNoProgCallsExcept [l.entry] l.prepared.environment.source = true := by
  unfold checkLinkedB2M16_29 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, _hnd⟩, hble⟩, hbpLib⟩, _adapter⟩, hrest⟩ := h
  cases hraw : l.loweredRaw? with
  | none => rw [hraw] at hrest; exact nomatch hrest
  | some lp =>
    rw [hraw] at hrest
    cases hpre : l.loweredPreFuse? with
    | none => rw [hpre] at hrest; exact nomatch hrest
    | some run =>
      rw [hpre] at hrest
      cases hdesc : l.paramsDesc? with
      | none => rw [hdesc] at hrest; exact nomatch hrest
      | some desc =>
        rw [hdesc] at hrest
        simp only [Bool.and_eq_true] at hrest
        obtain ⟨⟨⟨⟨⟨⟨⟨_hAllBound, hCov⟩, _hStr⟩, hBP⟩, hKP⟩, hCP⟩, hIO⟩, hLib⟩ := hrest
        have hCovSpec : ∀ sym ∈ shipped29B2M16Symbols,
            ∃ g ∈ l.boundFunIds, boundFunIntrinsic? src l g = some sym := by
          intro sym hsym
          have hany := (List.all_eq_true.mp hCov) sym hsym
          obtain ⟨g, hg, hbeq⟩ := List.any_eq_true.mp hany
          exact ⟨g, hg, beq_iff_eq.mp hbeq⟩
        exact ⟨hlen, hble, hbpLib, hCovSpec,
          hCovSpec "b2m16.compress64" (by decide),
          hCovSpec "ixvm.bytes.pack16_mod" (by decide),
          hBP, hKP, hCP, hIO, hLib⟩

/-- info: 'IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkLinkedB2M16_29_sound

end IxCC.AiurBackend.StreamBindings
