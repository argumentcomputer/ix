import IxCC.Incremental.Codec
import IxCC.Incremental.AnfCodec
import IxCC.Incremental.BuildDigest
import IxCC.Anf.Convert
import IxCC.Lir.Opt.Check
import IxCC.Lir.Opt.Driver
import IxCC.Own.Plain.CopyGate
import IxCC.Xv.XlSemantics
import IxCC.Xv.Stacking.Frame
import IxCC.X86.ExternBlob

/-!
# Content-Addressed `B2M16` Cache Keys & Domain Separation (`IxCC.Incremental.Key`)

Every incremental compilation cache key is a 64-byte `B2M16` (`BLAKE2b-512`)
digest over a canonically length-delimited preimage binding:
1. Compiler/pass schema version (`schemaVersion`) and domain-separation tag (`ArtifactKind`),
2. All semantic compilation flags (`CompileFlags`: `IsaTarget`, `opt`, `allowRbp`,
   `packedExports`, `natCells`, `relaxShort`, `alignLoops`, `externsEnabled`,
   `copyGateHash`, `denyHash`),
3. Complete compiler build & pass-parameter fingerprint (`PassParams`: `compilerTag`,
   all `Lir.Opt` pass fuel & block-cap constants, and `AnfCodec` depth limits),
4. Canonical serialization of the function's input IR plus its exact transitive
   callee ABI / call-summary / clobber / extern-blob / arity dependencies.

**Proved Theorems (zero `sorry`, standard axioms only):**
- `preimage_injective`: exact unconditional injectivity of `(ArtifactKind × CompileFlags × ByteArray) → ByteArray`,
- `domain_separation`, `flag_separation`, `payload_separation`,
- `deriveKey_deterministic` & `deriveKey_size`,
- `backendFunc_isa_separation`, `backendFunc_allowRbp_separation`,
  `backendFunc_copyGate_separation`, `backendFunc_denyHash_separation`,
  `backendFunc_passParams_separation`, `backendFunc_input_separation`,
  and `xvSelect_func_separation`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Key

open IxCC.Crypto.B2M16
open IxCC.Lir (VReg Label FunId)
open IxCC.Lir.Opt.TraceCodec
  (Put Dec enc Reads Appends fail
   putByte getByte putNat getNat getNatSpec putWord getWord putBool getBool
   putList getList putOption getOption putPair getPair
   natFits listFits
   putByte_eq size_enc_putByte getByte_reads putNat_eq size_enc_putNat_pos
   getNat_reads getNatSpec_reads
   appends_putByte appends_putNat appends_putWord appends_putBool
   appends_putList appends_putOption appends_putPair
   getWord_reads getBool_reads getList_reads getOption_reads getPair_reads)
open IxCC.Incremental.Codec
  (ArtifactKind schemaVersion decodeExact decodeExact_of_reads enc_injective_of_reads
   lirFuncFits
   putBytes getBytes getBytesSpec appends_putBytes getBytes_reads getBytesSpec_reads
   putString getString getStringSpec appends_putString getString_reads getStringSpec_reads
   putConv getConv appends_putConv getConv_reads
   putLirFunc getLirFunc appends_putLirFunc getLirFunc_reads
   putGpr getGpr appends_putGpr getGpr_reads
   putIsaTarget getIsaTarget appends_putIsaTarget getIsaTarget_reads
   putXvFunc getXvFunc appends_putXvFunc getXvFunc_reads)

/-- 64-byte content-addressed `B2M16` cache key. -/
abbrev CacheKey := Digest64

/-- Automatic compile-time compiler build & schema fingerprint string, binding the schema
version, automatic build-time `B2M16` compiler-closure digest (`BuildDigest.compilerBuildDigest`),
trace-codec format tag, LEB128 caps, and stacking constants so reusing `--cache-dir` across any
compiler/lowering/codegen edit automatically invalidates stale artifacts without manual bumps. -/
def defaultCompilerTag : String :=
  s!"ixcc-0.7-par-inc/schema={schemaVersion.toNat}/build={BuildDigest.compilerBuildDigest}/\
    trace={Lir.Opt.TraceCodec.formatTag}/natMax={Lir.Opt.TraceCodec.maxNatBytes}/\
    bigNatMax={Lir.Opt.TraceCodec.maxBigNatBytes}/maxFrame={Xv.Stacking.maxFrame}/\
    slack={Xv.Stacking.slack}"

/-- Canonical 128-hex-char `B2M16` digest of a `Lir.Opt.CopyDeny` table. -/
def copyDenyHash (deny : Lir.Opt.CopyDeny) : String :=
  let rows := deny.toList.map fun (k, s) => (k, s.toList.map Prod.fst)
  (root (enc (putList (putPair putNat (putList putNat))) rows)).toHex

/-- Canonical 128-hex-char `B2M16` digest of an empty `Lir.Opt.CopyDeny` (`.leaf`). -/
def defaultDenyHash : String := copyDenyHash .leaf

/-- Canonical 128-hex-char `B2M16` digest of an `Own.Plain.CopyGate.Gate` (`DefAsserts` map). -/
def copyGateHash (gate : Own.Plain.CopyGate.Gate) : String :=
  let putRow : Src.CId × _root_.Ixon.DefAsserts → Put := fun (c, a) out =>
    putBool a.unboxed
      (putBool a.inPlace
        (putBool a.boundedStack
          (putNat (Own.Plain.CopyGate.allocRank a.alloc)
            (putNat c out))))
  (root (enc (putList putRow) gate.toList)).toHex

/-- Canonical 128-hex-char `B2M16` digest of an empty `Own.Plain.CopyGate.Gate` (`.leaf`). -/
def defaultCopyGateHash : String := copyGateHash .leaf

/-- All compiler build-version and pass fuel/cap parameters bound into every cache key.
Changing any pass fuel, block/size/growth cap, depth cap, or `compilerTag` automatically
invalidates all cache keys. -/
structure PassParams where
  compilerTag : String := defaultCompilerTag
  maxLocalOptBlocks : Nat := Lir.Opt.maxLocalOptBlocks
  repairRounds : Nat := Lir.Opt.repairRounds
  mergeJumpFuel : Nat := Lir.Opt.mergeJumpFuel
  mergeJumpPassFuel : Nat := Lir.Opt.mergeJumpPassFuel
  versionOddFuncFuel : Nat := Lir.Opt.versionOddFuncFuel
  tailInlineFuel : Nat := Lir.Opt.tailInlineFuel
  helperInlineFuel : Nat := Lir.Opt.helperInlineFuel
  versionOddFuel : Nat := Lir.Opt.versionOddFuel
  ifConvFuel : Nat := Lir.Opt.ifConvFuel
  selfInlineFuel : Nat := Lir.Opt.selfInlineFuel
  selfInlineMaxBlocks : Nat := Lir.Opt.selfInlineMaxBlocks
  maxLoopLeafCallerBlocks : Nat := Lir.Opt.maxLoopLeafCallerBlocks
  tagUnswitchMaxLoopBlocks : Nat := Lir.Opt.TagUnswitch.maxLoopBlocks
  tagUnswitchMaxRegionBlocks : Nat := Lir.Opt.TagUnswitch.maxRegionBlocks
  tagUnswitchMaxEntryBlocks : Nat := Lir.Opt.TagUnswitch.maxEntryBlocks
  tagUnswitchMaxRegionTotal : Nat := Lir.Opt.TagUnswitch.maxRegionTotal
  tagUnswitchMaxGuards : Nat := Lir.Opt.TagUnswitch.maxGuards
  tagUnswitchMaxGrowth : Nat := Lir.Opt.TagUnswitch.maxGrowth
  unrollFuel : Nat := Lir.Opt.unrollFuel
  postUnrollFuel : Nat := Lir.Opt.postUnrollFuel
  sinkLoadFuel : Nat := Lir.Opt.sinkLoadFuel
  sinkLoadPassFuel : Nat := Lir.Opt.sinkLoadPassFuel
  stripMine4Fuel : Nat := Lir.Opt.stripMine4Fuel
  maxKeyDepth : Nat := AnfCodec.maxKeyDepth
  maxAnfDepth : Nat := AnfCodec.maxAnfDepth
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Canonical list of all 25 `Nat` pass fuel & block/size/growth cap fields of `PassParams`. -/
def PassParams.natFields (p : PassParams) : List Nat :=
  [ p.maxLocalOptBlocks, p.repairRounds, p.mergeJumpFuel, p.mergeJumpPassFuel,
    p.versionOddFuncFuel, p.tailInlineFuel, p.helperInlineFuel, p.versionOddFuel,
    p.ifConvFuel, p.selfInlineFuel, p.selfInlineMaxBlocks, p.maxLoopLeafCallerBlocks,
    p.tagUnswitchMaxLoopBlocks, p.tagUnswitchMaxRegionBlocks, p.tagUnswitchMaxEntryBlocks,
    p.tagUnswitchMaxRegionTotal, p.tagUnswitchMaxGuards, p.tagUnswitchMaxGrowth,
    p.unrollFuel, p.postUnrollFuel, p.sinkLoadFuel, p.sinkLoadPassFuel,
    p.stripMine4Fuel, p.maxKeyDepth, p.maxAnfDepth ]

def putPassParams (p : PassParams) : Put := fun out =>
  putNat p.maxAnfDepth
    (putNat p.maxKeyDepth
      (putNat p.stripMine4Fuel
        (putNat p.sinkLoadPassFuel
          (putNat p.sinkLoadFuel
            (putNat p.postUnrollFuel
              (putNat p.unrollFuel
                (putNat p.tagUnswitchMaxGrowth
                  (putNat p.tagUnswitchMaxGuards
                    (putNat p.tagUnswitchMaxRegionTotal
                      (putNat p.tagUnswitchMaxEntryBlocks
                        (putNat p.tagUnswitchMaxRegionBlocks
                          (putNat p.tagUnswitchMaxLoopBlocks
                            (putNat p.maxLoopLeafCallerBlocks
                              (putNat p.selfInlineMaxBlocks
                                (putNat p.selfInlineFuel
                                  (putNat p.ifConvFuel
                                    (putNat p.versionOddFuel
                                      (putNat p.helperInlineFuel
                                        (putNat p.tailInlineFuel
                                          (putNat p.versionOddFuncFuel
                                            (putNat p.mergeJumpPassFuel
                                              (putNat p.mergeJumpFuel
                                                (putNat p.repairRounds
                                                  (putNat p.maxLocalOptBlocks
                                                    (putString p.compilerTag out)))))))))))))))))))))))))

/-- Specification-only decoder for `PassParams` (used solely as left-inverse witness in
`preimage_injective`). -/
def getPassParamsSpec : Dec PassParams := do
  let compilerTag ← getStringSpec
  let maxLocalOptBlocks ← getNatSpec
  let repairRounds ← getNatSpec
  let mergeJumpFuel ← getNatSpec
  let mergeJumpPassFuel ← getNatSpec
  let versionOddFuncFuel ← getNatSpec
  let tailInlineFuel ← getNatSpec
  let helperInlineFuel ← getNatSpec
  let versionOddFuel ← getNatSpec
  let ifConvFuel ← getNatSpec
  let selfInlineFuel ← getNatSpec
  let selfInlineMaxBlocks ← getNatSpec
  let maxLoopLeafCallerBlocks ← getNatSpec
  let tagUnswitchMaxLoopBlocks ← getNatSpec
  let tagUnswitchMaxRegionBlocks ← getNatSpec
  let tagUnswitchMaxEntryBlocks ← getNatSpec
  let tagUnswitchMaxRegionTotal ← getNatSpec
  let tagUnswitchMaxGuards ← getNatSpec
  let tagUnswitchMaxGrowth ← getNatSpec
  let unrollFuel ← getNatSpec
  let postUnrollFuel ← getNatSpec
  let sinkLoadFuel ← getNatSpec
  let sinkLoadPassFuel ← getNatSpec
  let stripMine4Fuel ← getNatSpec
  let maxKeyDepth ← getNatSpec
  let maxAnfDepth ← getNatSpec
  pure { compilerTag, maxLocalOptBlocks, repairRounds, mergeJumpFuel, mergeJumpPassFuel,
         versionOddFuncFuel, tailInlineFuel, helperInlineFuel, versionOddFuel, ifConvFuel,
         selfInlineFuel, selfInlineMaxBlocks, maxLoopLeafCallerBlocks,
         tagUnswitchMaxLoopBlocks, tagUnswitchMaxRegionBlocks, tagUnswitchMaxEntryBlocks,
         tagUnswitchMaxRegionTotal, tagUnswitchMaxGuards, tagUnswitchMaxGrowth,
         unrollFuel, postUnrollFuel, sinkLoadFuel, sinkLoadPassFuel,
         stripMine4Fuel, maxKeyDepth, maxAnfDepth }

theorem appends_putPassParams : Appends putPassParams := by
  intro p out
  unfold enc putPassParams
  repeat rw [putNat_eq]
  rw [appends_putString, appends_putString p.compilerTag .empty]
  simp only [ByteArray.empty_append, ByteArray.append_assoc]

theorem getPassParamsSpec_reads (p : PassParams) :
    Reads getPassParamsSpec p (enc putPassParams p) := by
  obtain ⟨compilerTag, maxLocalOptBlocks, repairRounds, mergeJumpFuel, mergeJumpPassFuel,
          versionOddFuncFuel, tailInlineFuel, helperInlineFuel, versionOddFuel, ifConvFuel,
          selfInlineFuel, selfInlineMaxBlocks, maxLoopLeafCallerBlocks,
          tagUnswitchMaxLoopBlocks, tagUnswitchMaxRegionBlocks, tagUnswitchMaxEntryBlocks,
          tagUnswitchMaxRegionTotal, tagUnswitchMaxGuards, tagUnswitchMaxGrowth,
          unrollFuel, postUnrollFuel, sinkLoadFuel, sinkLoadPassFuel,
          stripMine4Fuel, maxKeyDepth, maxAnfDepth⟩ := p
  have he : enc putPassParams
      { compilerTag, maxLocalOptBlocks, repairRounds, mergeJumpFuel, mergeJumpPassFuel,
        versionOddFuncFuel, tailInlineFuel, helperInlineFuel, versionOddFuel, ifConvFuel,
        selfInlineFuel, selfInlineMaxBlocks, maxLoopLeafCallerBlocks,
        tagUnswitchMaxLoopBlocks, tagUnswitchMaxRegionBlocks, tagUnswitchMaxEntryBlocks,
        tagUnswitchMaxRegionTotal, tagUnswitchMaxGuards, tagUnswitchMaxGrowth,
        unrollFuel, postUnrollFuel, sinkLoadFuel, sinkLoadPassFuel,
        stripMine4Fuel, maxKeyDepth, maxAnfDepth } =
      enc putString compilerTag ++ (enc putNat maxLocalOptBlocks ++ (enc putNat repairRounds ++
      (enc putNat mergeJumpFuel ++ (enc putNat mergeJumpPassFuel ++ (enc putNat versionOddFuncFuel ++
      (enc putNat tailInlineFuel ++ (enc putNat helperInlineFuel ++ (enc putNat versionOddFuel ++
      (enc putNat ifConvFuel ++ (enc putNat selfInlineFuel ++ (enc putNat selfInlineMaxBlocks ++
      (enc putNat maxLoopLeafCallerBlocks ++ (enc putNat tagUnswitchMaxLoopBlocks ++
      (enc putNat tagUnswitchMaxRegionBlocks ++ (enc putNat tagUnswitchMaxEntryBlocks ++
      (enc putNat tagUnswitchMaxRegionTotal ++ (enc putNat tagUnswitchMaxGuards ++
      (enc putNat tagUnswitchMaxGrowth ++ (enc putNat unrollFuel ++ (enc putNat postUnrollFuel ++
      (enc putNat sinkLoadFuel ++ (enc putNat sinkLoadPassFuel ++ (enc putNat stripMine4Fuel ++
      (enc putNat maxKeyDepth ++ enc putNat maxAnfDepth)))))))))))))))))))))))) := by
    unfold enc putPassParams
    dsimp only
    repeat rw [putNat_eq]
    rw [appends_putString]
    simp only [ByteArray.empty_append, ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getStringSpec_reads compilerTag) ?_
  refine Reads.bind (getNatSpec_reads maxLocalOptBlocks) ?_
  refine Reads.bind (getNatSpec_reads repairRounds) ?_
  refine Reads.bind (getNatSpec_reads mergeJumpFuel) ?_
  refine Reads.bind (getNatSpec_reads mergeJumpPassFuel) ?_
  refine Reads.bind (getNatSpec_reads versionOddFuncFuel) ?_
  refine Reads.bind (getNatSpec_reads tailInlineFuel) ?_
  refine Reads.bind (getNatSpec_reads helperInlineFuel) ?_
  refine Reads.bind (getNatSpec_reads versionOddFuel) ?_
  refine Reads.bind (getNatSpec_reads ifConvFuel) ?_
  refine Reads.bind (getNatSpec_reads selfInlineFuel) ?_
  refine Reads.bind (getNatSpec_reads selfInlineMaxBlocks) ?_
  refine Reads.bind (getNatSpec_reads maxLoopLeafCallerBlocks) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxLoopBlocks) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxRegionBlocks) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxEntryBlocks) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxRegionTotal) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxGuards) ?_
  refine Reads.bind (getNatSpec_reads tagUnswitchMaxGrowth) ?_
  refine Reads.bind (getNatSpec_reads unrollFuel) ?_
  refine Reads.bind (getNatSpec_reads postUnrollFuel) ?_
  refine Reads.bind (getNatSpec_reads sinkLoadFuel) ?_
  refine Reads.bind (getNatSpec_reads sinkLoadPassFuel) ?_
  refine Reads.bind (getNatSpec_reads stripMine4Fuel) ?_
  refine Reads.bind (getNatSpec_reads maxKeyDepth) ?_
  have h := Reads.bind
    (k := fun md => (Pure.pure
      { compilerTag, maxLocalOptBlocks, repairRounds, mergeJumpFuel, mergeJumpPassFuel,
        versionOddFuncFuel, tailInlineFuel, helperInlineFuel, versionOddFuel, ifConvFuel,
        selfInlineFuel, selfInlineMaxBlocks, maxLoopLeafCallerBlocks,
        tagUnswitchMaxLoopBlocks, tagUnswitchMaxRegionBlocks, tagUnswitchMaxEntryBlocks,
        tagUnswitchMaxRegionTotal, tagUnswitchMaxGuards, tagUnswitchMaxGrowth,
        unrollFuel, postUnrollFuel, sinkLoadFuel, sinkLoadPassFuel,
        stripMine4Fuel, maxKeyDepth, maxAnfDepth := md } : Dec PassParams))
    (getNatSpec_reads maxAnfDepth) (Reads.pure _)
  rw [ByteArray.append_empty] at h
  exact h

/-- All compiler/pass configuration flags that can affect lowered IR, register allocation,
stacking, or code generation. Every flag, copy-gate/deny digest, and pass-parameter tuple
is bound into every cache key. -/
structure CompileFlags where
  isa : Option Xv.Select.IsaTarget := none
  opt : Bool := true
  allowRbp : Bool := false
  packedExports : Bool := false
  natCells : Bool := true
  relaxShort : Bool := true
  alignLoops : Bool := true
  externsEnabled : Bool := false
  copyGateHash : String := defaultCopyGateHash
  denyHash : String := defaultDenyHash
  passParams : PassParams := {}
  deriving DecidableEq, BEq, Repr, Inhabited

def putCompileFlags (f : CompileFlags) : Put := fun out =>
  putPassParams f.passParams
    (putString f.denyHash
      (putString f.copyGateHash
        (putBool f.externsEnabled
          (putBool f.alignLoops
            (putBool f.relaxShort
              (putBool f.natCells
                (putBool f.packedExports
                  (putBool f.allowRbp
                    (putBool f.opt
                      (putOption putIsaTarget f.isa out))))))))))

/-- Specification-only decoder for `CompileFlags` (used solely as left-inverse witness in
`preimage_injective`). -/
def getCompileFlagsSpec : Dec CompileFlags := do
  let isa ← getOption getIsaTarget
  let opt ← getBool
  let allowRbp ← getBool
  let packedExports ← getBool
  let natCells ← getBool
  let relaxShort ← getBool
  let alignLoops ← getBool
  let externsEnabled ← getBool
  let copyGateHash ← getStringSpec
  let denyHash ← getStringSpec
  let passParams ← getPassParamsSpec
  pure { isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled,
         copyGateHash, denyHash, passParams }

theorem appends_putCompileFlags : Appends putCompileFlags := by
  intro f out
  show putPassParams f.passParams (putString f.denyHash (putString f.copyGateHash
    (putBool f.externsEnabled (putBool f.alignLoops (putBool f.relaxShort (putBool f.natCells
    (putBool f.packedExports (putBool f.allowRbp (putBool f.opt
      (putOption putIsaTarget f.isa out)))))))))) =
    out ++ putPassParams f.passParams (putString f.denyHash (putString f.copyGateHash
    (putBool f.externsEnabled (putBool f.alignLoops (putBool f.relaxShort (putBool f.natCells
    (putBool f.packedExports (putBool f.allowRbp (putBool f.opt
      (putOption putIsaTarget f.isa .empty))))))))))
  rw [appends_putPassParams, appends_putPassParams f.passParams _,
      appends_putString, appends_putString f.denyHash _,
      appends_putString, appends_putString f.copyGateHash _,
      appends_putBool, appends_putBool f.externsEnabled _,
      appends_putBool, appends_putBool f.alignLoops _,
      appends_putBool, appends_putBool f.relaxShort _,
      appends_putBool, appends_putBool f.natCells _,
      appends_putBool, appends_putBool f.packedExports _,
      appends_putBool, appends_putBool f.allowRbp _,
      appends_putBool, appends_putBool f.opt _,
      appends_putOption appends_putIsaTarget, appends_putOption appends_putIsaTarget f.isa .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getCompileFlagsSpec_reads (f : CompileFlags) :
    Reads getCompileFlagsSpec f (enc putCompileFlags f) := by
  obtain ⟨isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled,
          copyGateHash, denyHash, passParams⟩ := f
  have he : enc putCompileFlags
      { isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled,
        copyGateHash, denyHash, passParams } =
      enc (putOption putIsaTarget) isa ++ (enc putBool opt ++ (enc putBool allowRbp ++
        (enc putBool packedExports ++ (enc putBool natCells ++ (enc putBool relaxShort ++
          (enc putBool alignLoops ++ (enc putBool externsEnabled ++
            (enc putString copyGateHash ++ (enc putString denyHash ++ enc putPassParams passParams))))))))) := by
    show putPassParams passParams (putString denyHash (putString copyGateHash
      (putBool externsEnabled (putBool alignLoops (putBool relaxShort (putBool natCells
      (putBool packedExports (putBool allowRbp (putBool opt
        (putOption putIsaTarget isa .empty)))))))))) = _
    rw [appends_putPassParams, appends_putString, appends_putString,
        appends_putBool, appends_putBool, appends_putBool, appends_putBool,
        appends_putBool, appends_putBool, appends_putBool,
        appends_putOption appends_putIsaTarget, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getOption_reads appends_putIsaTarget isa fun t _ => getIsaTarget_reads t) ?_
  refine Reads.bind (getBool_reads opt) ?_
  refine Reads.bind (getBool_reads allowRbp) ?_
  refine Reads.bind (getBool_reads packedExports) ?_
  refine Reads.bind (getBool_reads natCells) ?_
  refine Reads.bind (getBool_reads relaxShort) ?_
  refine Reads.bind (getBool_reads alignLoops) ?_
  refine Reads.bind (getBool_reads externsEnabled) ?_
  refine Reads.bind (getStringSpec_reads copyGateHash) ?_
  refine Reads.bind (getStringSpec_reads denyHash) ?_
  have h := Reads.bind
    (k := fun pp => (Pure.pure (CompileFlags.mk isa opt allowRbp packedExports natCells relaxShort
      alignLoops externsEnabled copyGateHash denyHash pp) : Dec CompileFlags))
    (getPassParamsSpec_reads passParams) (Reads.pure _)
  rw [ByteArray.append_empty] at h
  exact h

/-! ## Domain-Separated Key Preimage & Injectivity Proofs -/

def putArtifactKind (k : ArtifactKind) : Put := putByte k.toUInt8

def getArtifactKind : Dec ArtifactKind := do
  match ArtifactKind.ofUInt8? (← getByte) with
  | some k => pure k
  | none => fail

theorem appends_putArtifactKind : Appends putArtifactKind :=
  fun k out => putByte_eq k.toUInt8 out

theorem getArtifactKind_reads (k : ArtifactKind) :
    Reads getArtifactKind k (enc putArtifactKind k) := by
  have hk : Reads (match ArtifactKind.ofUInt8? k.toUInt8 with | some x => pure x | none => fail)
      k .empty := by
    rw [ArtifactKind.ofUInt8?_toUInt8]; exact Reads.pure k
  have h := Reads.bind
    (k := fun b => match ArtifactKind.ofUInt8? b with | some x => pure x | none => fail)
    (getByte_reads k.toUInt8) hk
  rw [ByteArray.append_empty] at h; exact h

/-- Canonical domain-separated preimage encoder binding:
`domainTag || schemaVersion || kind || flags || lengthPrefixedPayload`. -/
def putKeyPreimage (x : ArtifactKind × CompileFlags × ByteArray) : Put := fun out =>
  putBytes x.2.2
    (putCompileFlags x.2.1
      (putArtifactKind x.1
        (putNat schemaVersion.toNat
          (putString x.1.domainTag out))))

/-- Specification-only left-inverse decoder for `putKeyPreimage` (never called at runtime;
proves unconditional injectivity of `preimage`). -/
def getKeyPreimageSpec : Dec (ArtifactKind × CompileFlags × ByteArray) := do
  let domTag ← getStringSpec
  let ver ← getNatSpec
  if ver != schemaVersion.toNat then fail
  let kind ← getArtifactKind
  if domTag != kind.domainTag then fail
  let flags ← getCompileFlagsSpec
  let payload ← getBytesSpec
  pure (kind, flags, payload)

theorem getKeyPreimageSpec_reads (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    Reads getKeyPreimageSpec (k, f, p) (enc putKeyPreimage (k, f, p)) := by
  have he : enc putKeyPreimage (k, f, p) =
      enc putString k.domainTag ++ (enc putNat schemaVersion.toNat ++
        (enc putArtifactKind k ++ (enc putCompileFlags f ++ enc putBytes p))) := by
    show putBytes p (putCompileFlags f (putArtifactKind k
      (putNat schemaVersion.toNat (putString k.domainTag .empty)))) = _
    rw [appends_putBytes, appends_putCompileFlags, appends_putArtifactKind,
        putNat_eq, appends_putString, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getStringSpec_reads k.domainTag) ?_
  refine Reads.bind (getNatSpec_reads schemaVersion.toNat) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Reads.bind (getArtifactKind_reads k) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Reads.bind (getCompileFlagsSpec_reads f) ?_
  have hp := Reads.bind
    (k := fun bs => (Pure.pure (k, f, bs) : Dec (ArtifactKind × CompileFlags × ByteArray)))
    (getBytesSpec_reads p) (Reads.pure _)
  rw [ByteArray.append_empty] at hp
  exact hp

/-- Canonical preimage bytes for `(kind, flags, payload)`. -/
def preimage (kind : ArtifactKind) (flags : CompileFlags) (payload : ByteArray) : ByteArray :=
  enc putKeyPreimage (kind, flags, payload)

/-- Content-addressed 64-byte `B2M16` cache key for `(kind, flags, payload)`. -/
def deriveKey (kind : ArtifactKind) (flags : CompileFlags) (payload : ByteArray) : CacheKey :=
  root (preimage kind flags payload)

/-- **Exact preimage injectivity**: two preimages are byte-identical if and only if their
domain kind, compilation flags (including `copyGateHash`, `denyHash`, and `PassParams`),
and canonical payloads are all equal. -/
theorem preimage_injective {k₁ k₂ : ArtifactKind} {f₁ f₂ : CompileFlags} {p₁ p₂ : ByteArray}
    (h : preimage k₁ f₁ p₁ = preimage k₂ f₂ p₂) :
    k₁ = k₂ ∧ f₁ = f₂ ∧ p₁ = p₂ := by
  have heq : (k₁, f₁, p₁) = (k₂, f₂, p₂) :=
    enc_injective_of_reads (fun ⟨k, f, p⟩ => getKeyPreimageSpec_reads k f p) h
  cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- **Domain separation**: distinct artifact kinds never share a preimage. -/
theorem domain_separation {k₁ k₂ : ArtifactKind} (hne : k₁ ≠ k₂)
    (f₁ f₂ : CompileFlags) (p₁ p₂ : ByteArray) :
    preimage k₁ f₁ p₁ ≠ preimage k₂ f₂ p₂ :=
  fun h => hne (preimage_injective h).1

/-- **Flag separation**: distinct compiler flags never share a preimage. -/
theorem flag_separation (k : ArtifactKind) {f₁ f₂ : CompileFlags} (hne : f₁ ≠ f₂)
    (p₁ p₂ : ByteArray) :
    preimage k f₁ p₁ ≠ preimage k f₂ p₂ :=
  fun h => hne (preimage_injective h).2.1

/-- **Payload separation**: distinct canonical inputs never share a preimage. -/
theorem payload_separation (k : ArtifactKind) (f : CompileFlags) {p₁ p₂ : ByteArray}
    (hne : p₁ ≠ p₂) :
    preimage k f p₁ ≠ preimage k f p₂ :=
  fun h => hne (preimage_injective h).2.2

/-- **Key determinism**: identical inputs always yield the identical `B2M16` key. -/
theorem deriveKey_deterministic (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    deriveKey k f p = root (preimage k f p) := rfl

/-- Every derived key serializes to exact 64 bytes (`512` bits). -/
theorem deriveKey_size (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    (deriveKey k f p).toBytes.size = 64 :=
  Digest64.toBytes_size _

/-! ## Deterministic Callee & Dependency Extractors -/

private def sortDedupNat (xs : List Nat) : List Nat :=
  let sorted := xs.mergeSort (· ≤ ·)
  let rec dedup : List Nat → List Nat
    | [] => []
    | [a] => [a]
    | a :: b :: rest => if a == b then dedup (b :: rest) else a :: dedup (b :: rest)
  dedup sorted

/-- Sorted, deduplicated list of all `FunId`s called or tail-called by `f`. -/
def lirFuncCallees (f : Lir.Func) : List FunId :=
  let raw := f.blocks.foldl (init := ([] : List FunId)) fun acc b =>
    let acc1 := b.body.foldl (init := acc) fun a s =>
      match s with
      | .call _ g _ => g :: a
      | _ => a
    match b.term with
    | .tail g _ => g :: acc1
    | _ => acc1
  sortDedupNat raw

/-- Sorted, deduplicated list of all `FunId`s called or tail-called by Xv function `f`. -/
def xvFuncCallees (f : Xv.Func VReg) : List FunId :=
  let raw := f.blocks.foldl (init := ([] : List FunId)) fun acc b =>
    let acc1 := b.body.foldl (init := acc) fun a i =>
      match i with
      | .call g _ _ => g :: a
      | _ => a
    match b.term with
    | .tail g _ => g :: acc1
    | _ => acc1
  sortDedupNat raw

/-- Sorted, deduplicated list of all `.externCall id` slot indices referenced by `f`. -/
def xvFuncExternIds (f : Xv.Func VReg) : List Nat :=
  let raw := f.blocks.foldl (init := ([] : List Nat)) fun acc b =>
    b.body.foldl (init := acc) fun a i =>
      match i with
      | .externCall id _ _ => id :: a
      | _ => a
  sortDedupNat raw

mutual
/-- Collect all `Lam.GlobalId`s referenced inside a `Lam.Term`. -/
private def lamTermGlobalsAcc (acc : List Lam.GlobalId) : Lam.Term → List Lam.GlobalId
  | .glob g => g :: acc
  | .lam _ _ b => lamTermGlobalsAcc acc b
  | .app f a _ => lamTermGlobalsAcc (lamTermGlobalsAcc acc f) a
  | .letE _ v b => lamTermGlobalsAcc (lamTermGlobalsAcc acc v) b
  | .con _ fs => lamTermListGlobalsAcc acc fs
  | .case s alts dflt =>
      let a1 := lamTermGlobalsAcc acc s
      let a2 := lamAltListGlobalsAcc a1 alts
      match dflt with
      | some d => lamTermGlobalsAcc a2 d
      | none => a2
  | .proj _ _ s => lamTermGlobalsAcc acc s
  | .prim _ as => lamTermListGlobalsAcc acc as
  | .tick t => lamTermGlobalsAcc acc t
  | .var _ | .lit _ | .box | .trap => acc
  termination_by structural t => t

private def lamTermListGlobalsAcc (acc : List Lam.GlobalId) :
    List Lam.Term → List Lam.GlobalId
  | [] => acc
  | t :: ts => lamTermListGlobalsAcc (lamTermGlobalsAcc acc t) ts
  termination_by structural ts => ts

private def lamAltListGlobalsAcc (acc : List Lam.GlobalId) :
    List Lam.Alt → List Lam.GlobalId
  | [] => acc
  | .mk _ _ b :: rest => lamAltListGlobalsAcc (lamTermGlobalsAcc acc b) rest
  termination_by structural as => as
end

/-- Sorted, deduplicated list of all `Lam.GlobalId`s referenced by `t`. -/
def lamTermGlobals (t : Lam.Term) : List Lam.GlobalId :=
  sortDedupNat (lamTermGlobalsAcc [] t)

/-- Callee ABI summary `(params.length, results, conv)` for a given list of `FunId`s in `p`. -/
def calleeIfacesFor (p : Lir.Program) (callees : List FunId) :
    List (FunId × Option (Nat × Nat × Lir.Conv)) :=
  callees.map fun g =>
    (g, p.funcs[g]?.map fun c => (c.params.length, c.results, c.conv))

/-- Callee ABI summary `(params.length, results, conv)` for every callee of `f` in `p`. -/
def calleeIfacesOf (p : Lir.Program) (f : Lir.Func) :
    List (FunId × Option (Nat × Nat × Lir.Conv)) :=
  calleeIfacesFor p (lirFuncCallees f)

/-- Callee `CallSummary.odd` indices for a given list of `FunId`s. -/
def calleeSumsFor (sums : Array (Option Lir.Opt.CallSummary)) (callees : List FunId) :
    List (FunId × Option (List Nat)) :=
  callees.map fun g =>
    (g, (sums[g]?).join.map (·.odd))

/-- Callee `CallSummary.odd` indices for every callee of `f`. -/
def calleeSumsOf (sums : Array (Option Lir.Opt.CallSummary)) (f : Lir.Func) :
    List (FunId × Option (List Nat)) :=
  calleeSumsFor sums (lirFuncCallees f)

/-- Callee clobber register lists for every callee `g` in `callees`. -/
def calleeClobbersOf (env : Xv.Xl.Env) (callees : List FunId) :
    List (FunId × List X86.GPR) :=
  callees.map fun g => (g, env.clobbers g)

/-- Cryptographic digest and ABI descriptor for every `.externCall id` used by an Xv function. -/
def externDepsOf (externs : Array X86.ExternBlob) (extIds : List Nat) :
    List (Nat × Option (ByteArray × X86.ExternAbi × Nat)) :=
  extIds.map fun id =>
    (id, externs[id]?.map fun b => (ByteArray.mk b.codeHash64.toArray, b.abi, b.retOffset))

/-! ## Canonical Encoders for Key Payloads -/

def putCalleeIface : FunId × Option (Nat × Nat × Lir.Conv) → Put :=
  putPair putNat (putOption (putPair putNat (putPair putNat putConv)))

def putCalleeSum : FunId × Option (List Nat) → Put :=
  putPair putNat (putOption (putList putNat))

def putCalleeClobber : FunId × List X86.GPR → Put :=
  putPair putNat (putList putGpr)

def putExternAbi (a : X86.ExternAbi) : Put := fun out =>
  putBool a.ctRequired
    (putWord a.isaFeatureMask
      (putWord a.maxStackBytes
        (putByte a.retRegs
          (putByte a.stackParamWords
            (putByte a.argRegMask
              (putByte a.regArity out))))))

def putExternDep : Nat × Option (ByteArray × X86.ExternAbi × Nat) → Put :=
  putPair putNat (putOption (putPair putBytes (putPair putExternAbi putNat)))

/-- Payload for per-function `Lir.Opt` passes without call summaries (`runLocal`, `runLoopVersion`,
`runStripMine`). Binds exact function IR + callee ABI interfaces. -/
def lirFuncIfacePayload (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv))) : ByteArray :=
  enc (putPair putLirFunc (putList putCalleeIface)) (f, ifaces)

/-- Payload for per-function `Lir.Opt` passes with call summaries (`runLocalAtWithSums`,
`slowExitStep`, `mergeJumpAt`, `mergeJumpOnlyAt`). Binds exact function IR + callee ABI interfaces
+ callee call summaries + whether `SumsOverCap` guarantees empty `localSums` across single-function
edits (`overCap`). -/
def lirFuncSumsPayload (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv)))
    (sums : List (FunId × Option (List Nat)))
    (overCap : Bool := false) : ByteArray :=
  enc (putPair putLirFunc (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool)))
    (f, ifaces, sums, overCap)

/-- Payload for `tailLoopAt` (also binds `fi` because self-tail-calls target `fi`, plus `overCap`). -/
def lirTailLoopPayload (fi : FunId) (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv)))
    (sums : List (FunId × Option (List Nat)))
    (overCap : Bool := false) : ByteArray :=
  enc (putPair putNat (putPair putLirFunc
      (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool))))
    (fi, f, ifaces, sums, overCap)

/-- Payload for standalone `Xv.Select` cache (`Lir.Func → Xv.Func VReg`). -/
def xvSelectPayload (f : Lir.Func) : ByteArray :=
  enc putLirFunc f

/-- Payload for `Xv.Alloc` + `Xv.Stacking` cache (`Xv.Func VReg` + callee clobbers + extern deps). -/
def xvAllocStackPayload (f : Xv.Func VReg)
    (clobbers : List (FunId × List X86.GPR))
    (externDeps : List (Nat × Option (ByteArray × X86.ExternAbi × Nat))) : ByteArray :=
  enc (putPair putXvFunc (putPair (putList putCalleeClobber) (putList putExternDep)))
    (f, clobbers, externDeps)

/-- Payload for combined per-function Back-End cache (`Select` + `Alloc` + `Stacking`, when no
extern blobs apply to the program): binds exact `Lir.Func` + callee clobber sets. -/
def backendFuncPayload (f : Lir.Func)
    (clobbers : List (FunId × List X86.GPR)) : ByteArray :=
  enc (putPair putLirFunc (putList putCalleeClobber)) (f, clobbers)

/-- Payload for Stage-1 Front-End / ANF per-constant delta cache:
binds `(constAddr?, eqnAddr?, depArities, canonical Lam.Global)`. -/
def anfConstPayload (constAddr? eqnAddr? : Option ByteArray)
    (depArities : List (Lam.GlobalId × Option Nat)) (gl : Lam.Global) : ByteArray :=
  let putOptBytes := putOption putBytes
  let putDep := putPair putNat (putOption putNat)
  let out0 := putOptBytes constAddr? .empty
  let out1 := putOptBytes eqnAddr? out0
  let out2 := putList putDep depArities out1
  AnfCodec.putLamGlobal gl out2

/-! ## `FunId`-Shift-Invariant Alpha-Normalization (`AlphaFunMap`) -/

/-- Canonical `FunId` alpha-renaming map for a `Lir.Func` or `Xv.Func`:
maps every distinct callee `FunId` encountered in deterministic block/statement order to a
contiguous slot `0, 1, 2, ...` (reserving slot `0` for `self?` when self-recursion matters),
and erases diagnostic `Func.name`. Makes content-addressed cache keys and stored artifacts
100% invariant under global `FunId` renumbering when 1 constant is edited in a content-addressed
`.ixe` closure. -/
structure AlphaFunMap where
  slots : Array FunId := #[]
  toSlot : Src.NatMap Nat := .leaf
  deriving Inhabited

namespace AlphaFunMap

def addFun (m : AlphaFunMap) (g : FunId) : AlphaFunMap :=
  if m.toSlot.contains g then m
  else { slots := m.slots.push g, toSlot := m.toSlot.insert g m.slots.size }

def addLirFunc (m : AlphaFunMap) (f : Lir.Func) : AlphaFunMap :=
  f.blocks.foldl (init := m) fun m0 b =>
    let m1 := b.body.foldl (init := m0) fun m' s =>
      match s with
      | .call _ g _ => m'.addFun g
      | _ => m'
    match b.term with
    | .tail g _ => m1.addFun g
    | _ => m1

def addXvFunc (m : AlphaFunMap) (f : Xv.Func VReg) : AlphaFunMap :=
  f.blocks.foldl (init := m) fun m0 b =>
    let m1 := b.body.foldl (init := m0) fun m' i =>
      match i with
      | .call g _ _ => m'.addFun g
      | _ => m'
    match b.term with
    | .tail g _ => m1.addFun g
    | _ => m1

def ofLirFunc (self? : Option FunId) (f : Lir.Func) : AlphaFunMap :=
  let m0 := match self? with | some fi => ({} : AlphaFunMap).addFun fi | none => {}
  m0.addLirFunc f

def ofLirPair (caller callee : Lir.Func) : AlphaFunMap :=
  (({} : AlphaFunMap).addLirFunc caller).addLirFunc callee

def ofXvFunc (f : Xv.Func VReg) : AlphaFunMap :=
  ({} : AlphaFunMap).addXvFunc f

def mapLirStmt? (mapFn : FunId → Option FunId) : Lir.Stmt → Option Lir.Stmt
  | .call rs g as => do let g' ← mapFn g; pure (.call rs g' as)
  | s => some s

def mapLirTerm? (mapFn : FunId → Option FunId) : Lir.Term → Option Lir.Term
  | .tail g as => do let g' ← mapFn g; pure (.tail g' as)
  | t => some t

def mapLirBlock? (mapFn : FunId → Option FunId) (b : Lir.Block) : Option Lir.Block := do
  let body ← b.body.mapM (mapLirStmt? mapFn)
  let term ← mapLirTerm? mapFn b.term
  pure { b with body, term }

def mapLirFunc? (newName : String) (mapFn : FunId → Option FunId) (f : Lir.Func) : Option Lir.Func := do
  let blocks ← f.blocks.mapM (mapLirBlock? mapFn)
  pure { f with name := newName, blocks }

def normLirFunc? (m : AlphaFunMap) (f : Lir.Func) : Option Lir.Func :=
  mapLirFunc? "" (fun g => m.toSlot.get? g) f

def normLirFunc (m : AlphaFunMap) (f : Lir.Func) : Lir.Func :=
  (m.normLirFunc? f).getD { f with name := "" }

def denormLirFunc? (origName : String) (m : AlphaFunMap) (fNorm : Lir.Func) : Option Lir.Func :=
  mapLirFunc? origName (fun k => m.slots[k]?) fNorm

def mapXvInst? (mapFn : FunId → Option FunId) : Xv.Inst VReg → Option (Xv.Inst VReg)
  | .call g as rs => do let g' ← mapFn g; pure (.call g' as rs)
  | i => some i

def mapXvTerm? (mapFn : FunId → Option FunId) : Xv.Term VReg → Option (Xv.Term VReg)
  | .tail g as => do let g' ← mapFn g; pure (.tail g' as)
  | t => some t

def mapXvBlock? (mapFn : FunId → Option FunId) (b : Xv.Block VReg) : Option (Xv.Block VReg) := do
  let body ← b.body.mapM (mapXvInst? mapFn)
  let term ← mapXvTerm? mapFn b.term
  pure { b with body, term }

def mapXvFunc? (newName : String) (mapFn : FunId → Option FunId) (f : Xv.Func VReg) :
    Option (Xv.Func VReg) := do
  let blocks ← f.blocks.mapM (mapXvBlock? mapFn)
  pure { f with name := newName, blocks }

def normXvFunc? (m : AlphaFunMap) (f : Xv.Func VReg) : Option (Xv.Func VReg) :=
  mapXvFunc? "" (fun g => m.toSlot.get? g) f

def normXvFunc (m : AlphaFunMap) (f : Xv.Func VReg) : Xv.Func VReg :=
  (m.normXvFunc? f).getD { f with name := "" }

def denormXvFunc? (origName : String) (m : AlphaFunMap) (fNorm : Xv.Func VReg) :
    Option (Xv.Func VReg) :=
  mapXvFunc? origName (fun k => m.slots[k]?) fNorm

/-- Canonical slot-indexed callee ABI summaries `(slot, (params, results, conv))`. -/
def calleeIfaces (m : AlphaFunMap) (p : Lir.Program) :
    List (FunId × Option (Nat × Nat × Lir.Conv)) :=
  (List.range m.slots.size).map fun k =>
    let g := m.slots[k]!
    (k, p.funcs[g]?.map fun c => (c.params.length, c.results, c.conv))

/-- Canonical slot-indexed callee `CallSummary.odd` indices. -/
def calleeSums (m : AlphaFunMap) (sums : Array (Option Lir.Opt.CallSummary)) :
    List (FunId × Option (List Nat)) :=
  (List.range m.slots.size).map fun k =>
    let g := m.slots[k]!
    (k, (sums[g]?).join.map (·.odd))

/-- Canonical slot-indexed callee clobber lists. -/
def calleeClobbers (m : AlphaFunMap) (env : Xv.Xl.Env) :
    List (FunId × List X86.GPR) :=
  (List.range m.slots.size).map fun k =>
    (k, env.clobbers m.slots[k]!)

end AlphaFunMap

/-! ## High-Level Key Builders (`FunId`-Shift-Invariant) -/

def lirLocalKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirLocal flags (lirFuncIfacePayload (m.normLirFunc f) (m.calleeIfaces p))

def lirLocalSumsKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirLocalSums flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums))

def lirSlowExitKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirSlowExit flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def lirMergeJumpKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirMergeJump flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def lirMergeJumpOnlyKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirMergeJumpOnly flags (lirFuncIfacePayload (m.normLirFunc f) (m.calleeIfaces p))

def lirTailLoopKey (flags : CompileFlags) (p : Lir.Program) (fi : FunId) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc (some fi) f
  deriveKey .lirTailLoop flags
    (lirTailLoopPayload 0 (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def lirLoopVersionKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirLoopVersion flags (lirFuncIfacePayload (m.normLirFunc f) (m.calleeIfaces p))

def lirStripMineKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirStripMine flags (lirFuncIfacePayload (m.normLirFunc f) (m.calleeIfaces p))

def lirVerOddFnKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (oddParams : List VReg) (sums : Array (Option Lir.Opt.CallSummary))
    (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  let payload := enc
    (putPair putLirFunc (putPair (putList putNat)
      (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool))))
    (m.normLirFunc f, oddParams, m.calleeIfaces p, m.calleeSums sums, overCap)
  deriveKey .lirVerOddFn flags payload

def lirInlHelpKey (flags : CompileFlags) (p : Lir.Program) (caller : Lir.Func)
    (blk pos : Nat) (callee : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirPair caller callee
  let payload := enc
    (putPair putLirFunc (putPair putNat (putPair putNat (putPair putLirFunc
      (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool))))))
    (m.normLirFunc caller, blk, pos, m.normLirFunc callee, m.calleeIfaces p, m.calleeSums sums, overCap)
  deriveKey .lirInlHelp flags payload

def lirVerOddKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirVerOdd flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def lirIfConvKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) (b : Label)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  let payload := enc
    (putPair putNat (putPair putLirFunc
      (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool))))
    (b, m.normLirFunc f, m.calleeIfaces p, m.calleeSums sums, overCap)
  deriveKey .lirIfConv flags payload

def lirInlSelfKey (flags : CompileFlags) (p : Lir.Program) (fi : FunId) (f : Lir.Func)
    (blk pos : Nat) (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc (some fi) f
  let payload := enc
    (putPair putNat (putPair putNat (putPair putNat (putPair putLirFunc
      (putPair (putList putCalleeIface) (putPair (putList putCalleeSum) putBool))))))
    (0, blk, pos, m.normLirFunc f, m.calleeIfaces p, m.calleeSums sums, overCap)
  deriveKey .lirInlSelf flags payload

def lirUnrollKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirUnroll flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def lirSinkLoadKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) (overCap : Bool := false) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .lirSinkLoad flags
    (lirFuncSumsPayload (m.normLirFunc f) (m.calleeIfaces p) (m.calleeSums sums) overCap)

def xvSelectKey (flags : CompileFlags) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .xvSelect flags (xvSelectPayload (m.normLirFunc f))

def xvAllocStackKey (flags : CompileFlags) (env : Xv.Xl.Env) (externs : Array X86.ExternBlob)
    (f : Xv.Func VReg) : CacheKey :=
  let m := AlphaFunMap.ofXvFunc f
  let es := externDepsOf externs (xvFuncExternIds f)
  deriveKey .xvAllocStack flags (xvAllocStackPayload (m.normXvFunc f) (m.calleeClobbers env) es)

def backendFuncKey (flags : CompileFlags) (env : Xv.Xl.Env) (f : Lir.Func) : CacheKey :=
  let m := AlphaFunMap.ofLirFunc none f
  deriveKey .backendFunc flags (backendFuncPayload (m.normLirFunc f) (m.calleeClobbers env))

/-- Resolve the originating `Src.CId` of a `Key.GKey`, if any. -/
def rootCIdOfGKey : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ | .recStar c _ => some c
  | .spec g _ | .worker g _ | .lam g _ | .entry g _ => rootCIdOfGKey g
  | .wrapper .. | .dispatch _ => none

/-- Resolve the equation/csimp/case/primitive theorem `Ixon.Address` bound to `c` in `src.table`,
exhaustively covering every `Src.Resolve` constructor. -/
def tableBindingAddr? (src : Src.Program) (c : Src.CId) : Option ByteArray :=
  match src.table.resolve.get? c with
  | none => none
  | some (.prim _) => none
  | some (.eqn thm _) => (src.entry? thm).map (·.addr.hash)
  | some (.csimp _ _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.case rec) => (src.entry? rec).map (·.addr.hash)
  | some (.word _ _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.array _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.limb _ thm) => (src.entry? thm).map (·.addr.hash)

def anfConstKey (flags : CompileFlags) (src : Src.Program) (arities : Anf.Convert.Arities)
    (gl : Lam.Global) : CacheKey :=
  let cid? := rootCIdOfGKey gl.key
  let constAddr? := cid?.bind fun c => (src.entry? c).map (·.addr.hash)
  let eqnAddr? := cid?.bind (tableBindingAddr? src)
  let depArities := (lamTermGlobals gl.body).map fun g => (g, arities.get? g)
  deriveKey .anfConst flags (anfConstPayload constAddr? eqnAddr? depArities gl)

/-! ## Additional Preimage Non-Collision Theorems for Key Builders -/

private theorem appends_putCalleeClobber : Appends putCalleeClobber :=
  appends_putPair appends_putNat (appends_putList appends_putGpr)

private theorem size_enc_putCalleeClobber_pos (p : FunId × List X86.GPR) :
    0 < (enc putCalleeClobber p).size := by
  show 0 < (putList putGpr p.2 (putNat p.1 .empty)).size
  rw [appends_putList appends_putGpr, putNat_eq, ByteArray.empty_append, ByteArray.size_append]
  have := size_enc_putNat_pos p.1
  omega

private def getCalleeClobber : Dec (FunId × List X86.GPR) :=
  getPair getNat (getList getGpr)

def calleeClobberFits (p : FunId × List X86.GPR) : Bool :=
  natFits p.1 && natFits p.2.length

private theorem getCalleeClobber_reads (p : FunId × List X86.GPR)
    (hfit : calleeClobberFits p = true) :
    Reads getCalleeClobber p (enc putCalleeClobber p) := by
  simp only [calleeClobberFits, Bool.and_eq_true] at hfit
  exact getPair_reads appends_putNat (appends_putList appends_putGpr) p
    (getNat_reads p.1 hfit.1)
    (getList_reads appends_putGpr p.2 hfit.2
      (fun r _ => by rw [Codec.size_enc_putGpr]; omega) (fun r _ => getGpr_reads r))

theorem backendFuncPayload_injective {f₁ f₂ : Lir.Func}
    {c₁ c₂ : List (FunId × List X86.GPR)}
    (hf₁ : lirFuncFits f₁ = true) (hf₂ : lirFuncFits f₂ = true)
    (hc₁ : listFits calleeClobberFits c₁ = true) (hc₂ : listFits calleeClobberFits c₂ = true)
    (h : backendFuncPayload f₁ c₁ = backendFuncPayload f₂ c₂) :
    f₁ = f₂ ∧ c₁ = c₂ := by
  have hdec : ∀ (f : Lir.Func) (cs : List (FunId × List X86.GPR)),
      lirFuncFits f = true → listFits calleeClobberFits cs = true →
      decodeExact (getPair getLirFunc (getList getCalleeClobber)) (backendFuncPayload f cs) =
        some (f, cs) := fun f cs hf hc => by
    simp only [listFits, Bool.and_eq_true] at hc
    exact decodeExact_of_reads <|
      getPair_reads appends_putLirFunc (appends_putList appends_putCalleeClobber)
        (f, cs) (getLirFunc_reads f hf)
        (getList_reads appends_putCalleeClobber cs hc.1
          (fun x _ => size_enc_putCalleeClobber_pos x)
          (fun x hx => getCalleeClobber_reads x (List.all_eq_true.1 hc.2 x hx)))
  have h1 := hdec f₁ c₁ hf₁ hc₁
  have h2 := hdec f₂ c₂ hf₂ hc₂
  rw [h] at h1
  have heq : (f₁, c₁) = (f₂, c₂) := Option.some.inj (h1.symm.trans h2)
  cases heq
  exact ⟨rfl, rfl⟩

/-- Changing the target `IsaTarget` always changes the back-end preimage. -/
theorem backendFunc_isa_separation {flags₁ flags₂ : CompileFlags}
    (hisa : flags₁.isa ≠ flags₂.isa)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hisa (by rw [heq])) _ _

/-- Changing `allowRbp` always changes the back-end preimage. -/
theorem backendFunc_allowRbp_separation {flags₁ flags₂ : CompileFlags}
    (hrbp : flags₁.allowRbp ≠ flags₂.allowRbp)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hrbp (by rw [heq])) _ _

/-- Changing `copyGateHash` always changes the cache preimage. -/
theorem backendFunc_copyGate_separation {flags₁ flags₂ : CompileFlags}
    (hcg : flags₁.copyGateHash ≠ flags₂.copyGateHash)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hcg (by rw [heq])) _ _

/-- Changing `denyHash` always changes the cache preimage. -/
theorem backendFunc_denyHash_separation {flags₁ flags₂ : CompileFlags}
    (hd : flags₁.denyHash ≠ flags₂.denyHash)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hd (by rw [heq])) _ _

/-- Changing any compiler version tag or pass fuel/cap parameter always changes the preimage. -/
theorem backendFunc_passParams_separation {flags₁ flags₂ : CompileFlags}
    (hp : flags₁.passParams ≠ flags₂.passParams)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hp (by rw [heq])) _ _

/-- Changing the function body OR any callee's clobber set always changes the back-end preimage. -/
theorem backendFunc_input_separation (flags : CompileFlags)
    {f₁ f₂ : Lir.Func} {c₁ c₂ : List (FunId × List X86.GPR)}
    (hf₁ : lirFuncFits f₁ = true) (hf₂ : lirFuncFits f₂ = true)
    (hc₁ : listFits calleeClobberFits c₁ = true) (hc₂ : listFits calleeClobberFits c₂ = true)
    (hne : f₁ ≠ f₂ ∨ c₁ ≠ c₂) :
    preimage .backendFunc flags (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags (backendFuncPayload f₂ c₂) := by
  intro h
  have hp := (preimage_injective h).2.2
  have ⟨hf, hc⟩ := backendFuncPayload_injective hf₁ hf₂ hc₁ hc₂ hp
  rcases hne with hfn | hcn
  · exact hfn hf
  · exact hcn hc

/-- Changing `Lir.Func` always changes the standalone `Xv.Select` preimage. -/
theorem xvSelect_func_separation (flags : CompileFlags) {f₁ f₂ : Lir.Func}
    (hf₁ : lirFuncFits f₁ = true) (hf₂ : lirFuncFits f₂ = true) (hne : f₁ ≠ f₂) :
    preimage .xvSelect flags (xvSelectPayload f₁) ≠
    preimage .xvSelect flags (xvSelectPayload f₂) := by
  intro h
  have hp := (preimage_injective h).2.2
  have h1 := decodeExact_of_reads (getLirFunc_reads f₁ hf₁)
  have h2 := decodeExact_of_reads (getLirFunc_reads f₂ hf₂)
  rw [show enc putLirFunc f₁ = enc putLirFunc f₂ from hp] at h1
  exact hne (Option.some.inj (h1.symm.trans h2))

end IxCC.Incremental.Key
