import Aiur.Trace.Export
import IxCC.Recheck.Proof.StructuredFront
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatChainBridge
import IxCCAiur.StreamElimStageBBridge
import IxCCAiur.IxVM.Soundness
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.PartitionGlue
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Binding.Witness
import Ix.Cert.Aggr.CompiledLeaf

/-! # End-to-End Compiled `IxVM` Soundness Chain (`IxCCAiur.IxVMCertChain`)

Assembles the end-to-end soundness theorems **`ixvmC_sound`**,
**`ixvmC_sound_of_compileAndReplayParCertified`**, **`ixvmC_sound_inlineFuse`** (and its
`skip`-exempting companion **`ixvmC_sound_inlineFuse_except`**), **`ixvmC_sound_consumer_ref`**,
multi-leaf partition gluing, compiled-leaf recursive aggregation, and the IxCK 108-role reference
target satisfiability witness:

1. **Structured parameter & run-scoped collision bridges (`toPureVerifyParams`, `CollidesWith`,
   `suppliedBlobBytes`, `runHashedCollision_of_collidesWith`):**
   lossless conversion between `ParamsEntry.VerifyParams` (`List UInt8`) and
   `IxCCAiur.IxVM.VerifyParams` (`Wire.ByteList`), automatic `WireLift.ByteListOk`, exact
   equivalence between `IxCCAiur.IxVM.blake3PureWords` and `Address.blake3Pure`, and
   Goldilocks `ZMod` 64-byte digest recovery (`d = goldilocksAddr64 d0..d15`). All collision disjuncts are
   strictly run-scoped to the witness `p` actually hashed by the accepted run (no global
   `Blake3Collision` existential).
2. **Non-empty `BigNatPlan` ↔ `ParamsDesc` bridge (`paramsBigRepClean`, `btvr_of_tvr_closed`):**
   computable check ensuring the 7 `VerifyParams` wrapper types, 16 digest arguments, and `Nat`
   return of `root` stay at their base representations under `(cert, plan)`, lifting
   `ParamsEntry.paramsAndDigest_to_tvrs_valsOk` into `BTVRs` and composing
   `ParamsEntry.paramsEntry_eval_root_N` + `BigNatChainBridge` with call-depth-relative
   `BigBoundSoundRelative` and constructor-depth-relative `BigPtrEqClockBudgetRelative` (with
   constructor depth bounded via trace-ROM pigeonhole `romValDepthBound`) + `FirChain` under an
   explicit arithmetic `hfuel` bound (discharged automatically via parametric `(rowCap, slopeCap, slackCap)`
   row-cap budgets or the `minFuel ≥ 2^55` specialization; note `hSlackCap` depends on the trace ROM's
   `romValDepthBound` whenever `ptrSlope > 0` and is purely static when `ptrSlope = 0`).
3. **Depth-bounded `InlineFuseDriverBridge` composition (`ixvmIOWorld_unfusedWorld`,
   `ixvmIOWorld_unfusedWorldExcept`, `evalFnN_alias_step`,
   `paramsEntry_inlineFuse_big_bound_firChain`, `paramsEntry_inlineFuse_except_big_bound_firChain`):**
   transfers `WitnessIO.IxVMIOWorld` and `ParamsReadersWorld` onto `unfusedWorld` /
   `unfusedWorldExcept skip` and composes depth-bounded `inlineFuse_driver_entry_backward_bounded`
   / `_except_bounded` (under `U32WorldSpecBounded`) + thin passthrough alias peeling (supporting
   canonical `"IxVM::verify_claim"` entries forwarding to `Prog::<entryName>`) + relative-bound
   `BigNat` + `FirChain`, eliminating the universal `hclock` hypothesis from the fused pipeline.
4. **Parametric translator agreement (`CD3RootAgreement`) & `IxCC.Recheck.StructuredFront`:**
   connects `Fir.run front.fir k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1))`
   to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.lo.w0 ... d.hi.w7 = 1` via
   `IxCC.Recheck.verify_of_fir_run_one`.
5. **Top-level end-to-end headlines (`ixvmC_sound`, `ixvmC_sound_of_rowCap`, `ixvmC_sound_of_minFuel55`,
   `ixvmC_sound_of_compileAndReplayParCertified`, `ixvmC_sound_inlineFuse`,
   `ixvmC_sound_inlineFuse_of_rowCap`, `ixvmC_sound_inlineFuse_of_minFuel55`,
   `ixvmC_sound_inlineFuse_except`, `ixvmC_sound_inlineFuse_except_of_rowCap`,
   `ixvmC_sound_inlineFuse_except_of_minFuel55`, `ixvmC_sound_inlineFuse_except_alias`,
   `ixvmC_sound_consumer_ref`):**
   conditional on their explicit compiler, precompile-contract (`BigBoundSoundRelative`,
   `BigPtrEqClockBudgetRelative`, `U32WorldSpecBounded`), translator (`CD3RootAgreement`), and
   `hfuel` hypotheses, lift an accepted Goldilocks grouped depth-checked trace to
   `∃ p, IxVMKernelConclusion V p (goldilocksAddr64 d0..d15)` — directly wiring
   `IxCCAiur.IxVM.VerifySemantics.{verify_selfContained_semantic,verify_contains_semantic}` so
   `IxVMKernelConclusion` is strictly non-vacuous (`env.consts ≠ []` plus full claim-tied
   semantics) at the top-level headline (with `ixvmC_sound_consumer_ref` binding
   `IxVMKernelConclusion` on `p` in BOTH branches).
6. **Multi-leaf gluing, compiled-leaf aggregation, & IxCK reference target witness:**
   - `ixvmC_partition_glued_sound`: connects `Ix.Kernel.PartitionSchedule` to a glued model and
     consistency;
   - `compiledLeafSound_of_ixvmC` & `ixvmC_aggregated_root_sharded_model`: instantiates
     run-scoped `CompiledLeafSound cfg (IxVMLeafRunOk V) (IxVMLeafVerdict V)` and discharges
     `compiledLeaf_aggregated_root_sharded_model` with concrete `SeedStoredAt` coverage and
     `RunOrViewCollision`;
   - `ixvmC_partition_glued_of_runOk` & `ixvmC_compiled_partition_glued_sound`: constructs
     `IxCCAiur.IxVM.PartitionGlue.VerifiedPartition` directly from accepted compiled-circuit leaf
     proofs (`ixvmC_sound` + `CompiledLeafCircuitWitness`) and invokes
     `PartitionGlue.gluePartition_discharges_coherence` (universal models across every
     `SetTheory W`, `X_final.consts ≠ []`, concrete non-vacuous `PartitionSeedCovered`, strictly
     run-scoped `HashedCollision`);
   - `ixvmC_binding_108_nonvacuous`: re-exports `Ix.Kernel.Binding.binding_108_witness`, an IxCK
     native-rule specification satisfiability witness over synthetic addresses (does not
     instantiate `ixvmC_sound`'s compiler/circuit hypotheses).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

universe w u

namespace IxCC.AiurBackend.IxVMCertChain

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId CtorInfo evalCall)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert ValOk ValsOk)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit moduleName qualified funName ctorNameOf)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
  (Rep Features scanFeatures repOf dataName dataQName dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.TypedBackward
  (TVR TVRDataFields TVRs TypedLoweredWorld coreProgram natCoreProgram dummyEnc
   typed_backward_sound_bounded typed_backward_sound)
open IxCC.AiurBackend.WitnessIO
  (IxVMIOWorld WitnessByteContracts DataByteListDesc
   streamToDataByteListName streamToDataByteListBody
   streamToDataByteListFn)
open IxCC.AiurBackend.ParamsEntry
  (ParamsDesc ParamsReadersWorld ParamsStreamReadersWorld VerifyParams
   addr64ToNats addr64ToFields addr64AllLt32
   firEncParams firEncAddr64Args paramsEntryParamNames
   paramsEntryBody paramsEntryFn paramsEntryStreamBody paramsEntryStreamFn
   checkU32Name checkU32Body checkU32Fn
   readDigestName readDigestBody readDigestFn
   readKeyedBytesName readKeyedBytesBody readKeyedBytesFn
   readKeyedBytesStreamName readKeyedBytesStreamBody readKeyedBytesStreamFn
   readKeyedTagsName readKeyedTagsBody readKeyedTagsFn
   readParamsName readParamsBody readParamsFn
   readParamsStreamName readParamsStreamBody readParamsStreamFn
   paramsEntry_eval_root_N paramsEntry_stream_eval_root_N
   paramsAndDigest_to_tvrs_valsOk)
open IxCC.AiurBackend.FirPassCompose (FirChain evalCall_firChain)
open IxCC.AiurBackend.BigNatLower
  (BigNatPlan BigRep FastRepEnv lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields BTVRs bigFast bigDataFieldRep bigDataFieldNeedsPtr
   paramBigReps retBigRep bigCoreProgram coreProgram_of_bigCoreProgram_empty
   BigLoweredWorld BigPtrEqClockBudgetRelative firValCtorDepth isUnboundFnName)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative
   bigPtrEqClockBudgetRelative_to_ptrEqClockBudget
   typed_backward_sound_big_bound_nonempty_relative
   bigLoweredWorld_unfusedWorld bigLoweredWorld_unfusedWorldExcept
   romValDepthBound btvr_firValCtorDepth_le_romValDepthBound
   decodedTraceROM groupedCircuitDepth
   prepared_depth_grouped_activated_heap_sound_bounded_cells)
open IxCC.AiurBackend.InlineFuseProof
  (isFieldOnlyTy WorldHasFns overlayWorld overlayWorld_hasFns isProgQName
   checkInlineFuseSideCond checkInlineFuseSideCond_sound)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (checkInlineFuseDriver checkInlineFuseDriverExcept checkTypedTier
   checkLibNoProgCalls checkLibNoProgCallsExcept checkNoCallsTo
   unfusedWorld unfusedWorldExcept stripProgWorld stripProgAndSkipWorld
   stripBogusProgDollar
   stripBogusProgDollar_prepare_of_noDollar stripBogusProgDollar_prepare_nonProg
   stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped
   stripBogusProgDollarAndSkip_prepare_nonProg
   evalFn_unfusedWorld_to_source evalFn_unfusedWorldExcept_to_source
   U32WorldSpecBounded inlineFuseDepthBound
   inlineFuse_driver_entry_backward_bounded inlineFuse_driver_entry_backward_except_bounded)
open IxCCAiur.IxVM.Wire (Addr64)

/-- Goldilocks base field (`p = 2^64 - 2^32 + 1`). -/
abbrev G : Type := Aiur.Library.U32.Goldilocks.F

/-! ## Section 1: Pure `VerifyParams`, BLAKE3 Collision & `Aiur.Represents` Bridges -/

/-- Lossless conversion from `ParamsEntry.VerifyParams` (`List UInt8` channels) into
`IxCCAiur.IxVM.VerifyParams` (`Wire.ByteList` channels). -/
def toPureVerifyParams (p : ParamsEntry.VerifyParams) : IxCCAiur.IxVM.VerifyParams :=
  { claim  := IxCCAiur.IxVM.Wire.byteListOfUInt8List p.claim
    consts := p.consts.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)
    blobs  := p.blobs.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)
    roles  := p.roles.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)
    trees  := p.trees.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2)
    hints  := p.hints
    advice := p.advice.map fun kv => (kv.1, IxCCAiur.IxVM.Wire.byteListOfUInt8List kv.2) }

/-- The claim bytes of `toPureVerifyParams p` are always valid `< 256` bytes. -/
theorem byteListOk_toPureVerifyParams_claim (p : ParamsEntry.VerifyParams) :
    IxCCAiur.IxVM.WireLift.ByteListOk (toPureVerifyParams p).claim :=
  IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List p.claim

/-- Every byte channel (`claim`, `consts`, `blobs`, `roles`, `trees`, `advice`) of
`toPureVerifyParams p` automatically satisfies `PartitionGlue.ParamsByteListOk` (all bytes `< 256`). -/
theorem paramsByteListOk_toPureVerifyParams (p : ParamsEntry.VerifyParams) :
    IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk (toPureVerifyParams p) := by
  refine ⟨IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List p.claim, ?_, ?_, ?_, ?_, ?_⟩
  · intro kv hkv
    obtain ⟨kv', _, rfl⟩ := List.mem_map.mp hkv
    exact IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List kv'.2
  · intro kv hkv
    obtain ⟨kv', _, rfl⟩ := List.mem_map.mp hkv
    exact IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List kv'.2
  · intro kv hkv
    obtain ⟨kv', _, rfl⟩ := List.mem_map.mp hkv
    exact IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List kv'.2
  · intro kv hkv
    obtain ⟨kv', _, rfl⟩ := List.mem_map.mp hkv
    exact IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List kv'.2
  · intro kv hkv
    obtain ⟨kv', _, rfl⟩ := List.mem_map.mp hkv
    exact IxCCAiur.IxVM.WireLift.byteListOk_ofUInt8List kv'.2

/-- `IxCCAiur.IxVM.b2m16PureAddr64` coincides with `WireLift.addr64OfAddress` of
`Address.blake3Pure` (`Address.b2m16Pure`, 64 B) on the decoded `ByteArray`. -/
theorem b2m16PureAddr64_eq_addr64OfAddress (bs : IxCCAiur.IxVM.Wire.ByteList) :
    IxCCAiur.IxVM.b2m16PureAddr64 bs =
      IxCCAiur.IxVM.WireLift.addr64OfAddress
        (Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs)) :=
  IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress bs

/-- Matching `b2m16PureAddr64 bs` against a 64-byte `Address` yields exact
`Address.blake3Pure` (`Address.b2m16Pure`) equality on `byteArrayOfByteList bs`. -/
theorem addressBlake3_eq_of_b2m16PureAddr64_eq {bs : IxCCAiur.IxVM.Wire.ByteList}
    {a : Address} (hsz : a.hash.size = 64)
    (heq : IxCCAiur.IxVM.b2m16PureAddr64 bs = IxCCAiur.IxVM.WireLift.addr64OfAddress a) :
    Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs) = a :=
  IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq hsz heq

/-- All byte blobs supplied by a prover in `IxCCAiur.IxVM.VerifyParams`. -/
def allSuppliedBlobs (p : IxCCAiur.IxVM.VerifyParams) : List IxCCAiur.IxVM.Wire.ByteList :=
  p.claim :: (p.consts.map Prod.snd ++ p.blobs.map Prod.snd ++ p.roles.map Prod.snd ++
    p.trees.map Prod.snd ++ p.advice.map Prod.snd)

/-- Explicit run-scoped 512-bit `B2M16` collision (`packDigest16F (Address.blake3Pure _)`)
between a prover-supplied byte string in `p` and a consumer reference byte string `refBytes`. -/
def CollidesWith (p : IxCCAiur.IxVM.VerifyParams) (refBytes : ByteArray) : Prop :=
  ∃ raw ∈ allSuppliedBlobs p,
    IxCCAiur.IxVM.Wire.byteArrayOfByteList raw ≠ refBytes ∧
    Ix.Cert.Aggr.CompiledLeaf.packDigest16F
        (Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw)) =
      Ix.Cert.Aggr.CompiledLeaf.packDigest16F (Address.blake3Pure refBytes)

/-- Decoded `ByteArray` list of every prover-supplied byte blob in `p` (claim + tables). -/
def suppliedBlobBytes (p : IxCCAiur.IxVM.VerifyParams) : List ByteArray :=
  (allSuppliedBlobs p).map IxCCAiur.IxVM.Wire.byteArrayOfByteList

/-- `suppliedBlobBytes p` coincides element-for-element with `PartitionGlue.paramsHashedBytes p`. -/
theorem suppliedBlobBytes_eq_paramsHashedBytes (p : IxCCAiur.IxVM.VerifyParams) :
    suppliedBlobBytes p = IxCCAiur.IxVM.PartitionGlue.paramsHashedBytes p := by
  simp only [suppliedBlobBytes, allSuppliedBlobs, IxCCAiur.IxVM.PartitionGlue.paramsHashedBytes,
    List.map_cons, List.map_append, List.map_map]
  rfl

/-- Any collision in `CollidesWith p refBytes` witnesses a run-scoped `RunHashedCollision`
between `suppliedBlobBytes p` and `[refBytes]` (strictly tied to the witness `p`, with no
global `Blake3Collision` escape). -/
theorem runHashedCollision_of_collidesWith {p : IxCCAiur.IxVM.VerifyParams}
    {refBytes : ByteArray} (hc : CollidesWith p refBytes) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision (suppliedBlobBytes p) [refBytes] := by
  obtain ⟨raw, hmem, hne, heq⟩ := hc
  exact ⟨IxCCAiur.IxVM.Wire.byteArrayOfByteList raw,
    List.mem_map.mpr ⟨raw, hmem, rfl⟩,
    refBytes, List.mem_append_right _ List.mem_cons_self, hne, heq⟩

/-- If `b2m16PureAddr64 p.claim` matches `addr64OfAddress (Address.blake3Pure refBytes)`,
then either `byteArrayOfByteList p.claim = refBytes` or `CollidesWith p refBytes`. -/
theorem claim_eq_or_collides {p : IxCCAiur.IxVM.VerifyParams} {refBytes : ByteArray}
    (hhash : IxCCAiur.IxVM.b2m16PureAddr64 p.claim =
      IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refBytes)) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refBytes ∨ CollidesWith p refBytes := by
  by_cases hEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refBytes
  · exact Or.inl hEq
  · refine Or.inr ⟨p.claim, List.mem_cons_self, hEq, ?_⟩
    exact congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F
      (addressBlake3_eq_of_b2m16PureAddr64_eq (Address.b2m16Pure_size refBytes) hhash)

/-- An Aiur source value representing the empty tuple `.tuple []` is itself `.tuple []`. -/
theorem represents_tuple_nil_eq {F : Type} {rom : Aiur.ROM F} {heap : Heap F}
    {v : SourceValue F} (h : Aiur.Represents rom heap v (.tuple [])) :
    v = .tuple [] := by
  cases h with
  | tuple items => cases items; rfl

/-- Canonical 64-byte `Addr64` reconstructed from 16 Goldilocks field elements. -/
def goldilocksAddr64 (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G) : Addr64 :=
  { lo := { w0 := d0.val, w1 := d1.val, w2 := d2.val, w3 := d3.val,
            w4 := d4.val, w5 := d5.val, w6 := d6.val, w7 := d7.val }
    hi := { w0 := d8.val, w1 := d9.val, w2 := d10.val, w3 := d11.val,
            w4 := d12.val, w5 := d13.val, w6 := d14.val, w7 := d15.val } }

private theorem goldilocks_val_eq_of_lt32 {n : Nat} {x : G}
    (hn : n < 2 ^ 32) (hx : x = (n : G)) : x.val = n := by
  subst hx
  exact ZMod.val_natCast_of_lt (Nat.lt_trans hn (by decide))

/-- Recover exact `Addr64` identity `d = goldilocksAddr64 d0..d15` from
`[d0..d15] = addr64ToFields d` and `addr64AllLt32 d`. -/
theorem addr64_eq_goldilocks {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {d : Addr64}
    (hds : [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] =
      addr64ToFields (F := G) d)
    (hlt : addr64AllLt32 d) :
    d = goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 ∧
    addr64AllLt32 (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩⟩ := hlt
  simp only [addr64ToFields, addr64ToNats, List.map, List.cons.injEq, and_true] at hds
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hds
  have v0 := goldilocks_val_eq_of_lt32 h0 e0
  have v1 := goldilocks_val_eq_of_lt32 h1 e1
  have v2 := goldilocks_val_eq_of_lt32 h2 e2
  have v3 := goldilocks_val_eq_of_lt32 h3 e3
  have v4 := goldilocks_val_eq_of_lt32 h4 e4
  have v5 := goldilocks_val_eq_of_lt32 h5 e5
  have v6 := goldilocks_val_eq_of_lt32 h6 e6
  have v7 := goldilocks_val_eq_of_lt32 h7 e7
  have v8 := goldilocks_val_eq_of_lt32 h8 e8
  have v9 := goldilocks_val_eq_of_lt32 h9 e9
  have v10 := goldilocks_val_eq_of_lt32 h10 e10
  have v11 := goldilocks_val_eq_of_lt32 h11 e11
  have v12 := goldilocks_val_eq_of_lt32 h12 e12
  have v13 := goldilocks_val_eq_of_lt32 h13 e13
  have v14 := goldilocks_val_eq_of_lt32 h14 e14
  have v15 := goldilocks_val_eq_of_lt32 h15 e15
  have hd : d = goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 := by
    cases d with
    | mk lo hi =>
      cases lo; cases hi
      simp only [goldilocksAddr64, Addr64.mk.injEq,
        IxCCAiur.IxVM.Wire.DigestWords.mk.injEq] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 ⊢
      exact ⟨⟨v0.symm, v1.symm, v2.symm, v3.symm, v4.symm, v5.symm, v6.symm, v7.symm⟩,
             ⟨v8.symm, v9.symm, v10.symm, v11.symm, v12.symm, v13.symm, v14.symm, v15.symm⟩⟩
  exact ⟨hd, hd ▸ ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩⟩⟩

/-- Convert a 64-byte `Address` into 16 Goldilocks field elements matching `addr64OfAddress`. -/
def addressToGoldilocksWords (a : Address) : Fin 16 → G :=
  let d := IxCCAiur.IxVM.WireLift.addr64OfAddress a
  fun i =>
    match i.val with
    | 0 => (d.lo.w0 : G)  | 1 => (d.lo.w1 : G)  | 2 => (d.lo.w2 : G)  | 3 => (d.lo.w3 : G)
    | 4 => (d.lo.w4 : G)  | 5 => (d.lo.w5 : G)  | 6 => (d.lo.w6 : G)  | 7 => (d.lo.w7 : G)
    | 8 => (d.hi.w0 : G)  | 9 => (d.hi.w1 : G)  | 10 => (d.hi.w2 : G) | 11 => (d.hi.w3 : G)
    | 12 => (d.hi.w4 : G) | 13 => (d.hi.w5 : G) | 14 => (d.hi.w6 : G) | _ => (d.hi.w7 : G)

/-- For any 64-byte `Address`, `goldilocksAddr64` of `addressToGoldilocksWords a`
recovers `WireLift.addr64OfAddress a` exactly. -/
theorem goldilocksAddr64_addressToGoldilocksWords {a : Address} (hsz : a.hash.size = 64) :
    let ws := addressToGoldilocksWords a
    goldilocksAddr64 (ws 0) (ws 1) (ws 2) (ws 3) (ws 4) (ws 5) (ws 6) (ws 7)
      (ws 8) (ws 9) (ws 10) (ws 11) (ws 12) (ws 13) (ws 14) (ws 15) =
      IxCCAiur.IxVM.WireLift.addr64OfAddress a := by
  have hok := IxCCAiur.IxVM.WireLift.addr64Ok_ofAddress hsz
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩⟩ := hok
  dsimp only [addressToGoldilocksWords, goldilocksAddr64]
  cases hd : IxCCAiur.IxVM.WireLift.addr64OfAddress a with
  | mk lo hi =>
    cases lo with
    | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
      cases hi with
      | mk w8 w9 w10 w11 w12 w13 w14 w15 =>
        rw [hd] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        have v0 := goldilocks_val_eq_of_lt32 h0 (rfl : ((w0 : G) = (w0 : G)))
        have v1 := goldilocks_val_eq_of_lt32 h1 (rfl : ((w1 : G) = (w1 : G)))
        have v2 := goldilocks_val_eq_of_lt32 h2 (rfl : ((w2 : G) = (w2 : G)))
        have v3 := goldilocks_val_eq_of_lt32 h3 (rfl : ((w3 : G) = (w3 : G)))
        have v4 := goldilocks_val_eq_of_lt32 h4 (rfl : ((w4 : G) = (w4 : G)))
        have v5 := goldilocks_val_eq_of_lt32 h5 (rfl : ((w5 : G) = (w5 : G)))
        have v6 := goldilocks_val_eq_of_lt32 h6 (rfl : ((w6 : G) = (w6 : G)))
        have v7 := goldilocks_val_eq_of_lt32 h7 (rfl : ((w7 : G) = (w7 : G)))
        have v8 := goldilocks_val_eq_of_lt32 h8 (rfl : ((w8 : G) = (w8 : G)))
        have v9 := goldilocks_val_eq_of_lt32 h9 (rfl : ((w9 : G) = (w9 : G)))
        have v10 := goldilocks_val_eq_of_lt32 h10 (rfl : ((w10 : G) = (w10 : G)))
        have v11 := goldilocks_val_eq_of_lt32 h11 (rfl : ((w11 : G) = (w11 : G)))
        have v12 := goldilocks_val_eq_of_lt32 h12 (rfl : ((w12 : G) = (w12 : G)))
        have v13 := goldilocks_val_eq_of_lt32 h13 (rfl : ((w13 : G) = (w13 : G)))
        have v14 := goldilocks_val_eq_of_lt32 h14 (rfl : ((w14 : G) = (w14 : G)))
        have v15 := goldilocks_val_eq_of_lt32 h15 (rfl : ((w15 : G) = (w15 : G)))
        change Addr64.mk
          ⟨(w0 : G).val, (w1 : G).val, (w2 : G).val, (w3 : G).val,
           (w4 : G).val, (w5 : G).val, (w6 : G).val, (w7 : G).val⟩
          ⟨(w8 : G).val, (w9 : G).val, (w10 : G).val, (w11 : G).val,
           (w12 : G).val, (w13 : G).val, (w14 : G).val, (w15 : G).val⟩ = _
        simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]

/-! ## Section 2: `ParamsDesc` ↔ `BTVR` Bridge for Non-Empty `BigNatPlan` -/

/-- Closed list of the 7 `VerifyParams` data IDs in a `ParamsDesc`. -/
def paramsDataIds (desc : ParamsDesc) : List Nat :=
  [desc.bytes.dataId, desc.digest.dataId, desc.bytesPair.dataId,
   desc.bytesList.dataId, desc.tagsPair.dataId, desc.tagsList.dataId,
   desc.params.dataId]

/-- Decidable check that a closed set `dids` of data IDs is completely untouched by
`BigNatPlan` upgrades and agrees with `bigFast P cert` on boxing, field representations,
and field pointer flags. -/
def dataIdsBigClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dids : List Nat) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dids.all fun d =>
    match cert.data? d with
    | none => false
    | some D =>
      (fast.isPtrData d == dataIsPtr P cert feat d) &&
      D.ctors.zipIdx.all fun ((_, fl), ci) =>
        fl.zipIdx.all fun (sh, fi) =>
          !(plan.isBigDataField d ci fi) &&
          (fast.repOf sh == repOf P cert feat sh) &&
          (fast.dataFieldNeedsPtr d (fast.repOf sh) ==
            dataFieldNeedsPtr P cert feat d (repOf P cert feat sh)) &&
          match repOf P cert feat sh with
          | .data d' => dids.any (· == d')
          | _ => true

/-- Decidable check that the 7 `VerifyParams` wrapper types, all parameters of `root`, and
the return value of `root` remain at their base representations under `(cert, plan)` even
when `plan` is non-empty on internal kernel arithmetic. -/
def paramsBigRepClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (desc : ParamsDesc) (root : FunId) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dataIdsBigClean P cert plan (paramsDataIds desc) &&
  match P.fun? root with
  | none => false
  | some fd =>
    (fd.params.map Prod.fst).all (fun p =>
      !(plan.isBigVar root p) &&
      (fast.repOf ((cert.fn root).var p) == repOf P cert feat ((cert.fn root).var p))) &&
    !(plan.isBigRet root) &&
    (fast.repOf (cert.fn root).ret == repOf P cert feat (cert.fn root).ret)

/-- Membership closure predicate for representations over a clean data-ID set `dids`. -/
def CleanRep (dids : List Nat) : Rep → Prop
  | .data d => d ∈ dids
  | _ => True

private theorem dataIdsBigClean_isPtr {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {dids : List Nat}
    (hclean : dataIdsBigClean P cert plan dids = true)
    {d : Nat} (hdMem : d ∈ dids) {D : DataDecl CtorKey} (hD : cert.data? d = some D) :
    (bigFast P cert).isPtrData d = dataIsPtr P cert (scanFeatures P) d := by
  unfold dataIdsBigClean at hclean
  have h1 := List.all_eq_true.mp hclean d hdMem
  rw [hD] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1.1

private theorem dataIdsBigClean_field {P : Program} {cert : ShapeCert}
    {plan : BigNatPlan} {dids : List Nat}
    (hclean : dataIdsBigClean P cert plan dids = true)
    {d ci fi : Nat} {D : DataDecl CtorKey} {k : CtorKey} {fl : List Shape} {sh : Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D)
    (hci : D.ctors[ci]? = some (k, fl)) (hfi : fl[fi]? = some sh) :
    plan.isBigDataField d ci fi = false ∧
    (bigFast P cert).repOf sh = repOf P cert (scanFeatures P) sh ∧
    (bigFast P cert).dataFieldNeedsPtr d ((bigFast P cert).repOf sh) =
      dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) ∧
    CleanRep dids (repOf P cert (scanFeatures P) sh) := by
  unfold dataIdsBigClean at hclean
  have h1 := List.all_eq_true.mp hclean d hdMem
  rw [hD] at h1
  simp only [Bool.and_eq_true] at h1
  have hciLt : ci < D.ctors.length := (List.getElem?_eq_some_iff.mp hci).1
  have hciGet := (List.getElem?_eq_some_iff.mp hci).2
  have hmemC : ((k, fl), ci) ∈ D.ctors.zipIdx := by
    have hz : (D.ctors.zipIdx)[ci]? = some ((k, fl), ci) := by simp [hciLt, hciGet]
    exact List.mem_of_getElem? hz
  have hfiLt : fi < fl.length := (List.getElem?_eq_some_iff.mp hfi).1
  have hfiGet := (List.getElem?_eq_some_iff.mp hfi).2
  have hmemF : (sh, fi) ∈ fl.zipIdx := by
    have hz : (fl.zipIdx)[fi]? = some (sh, fi) := by simp [hfiLt, hfiGet]
    exact List.mem_of_getElem? hz
  have h2 := List.all_eq_true.mp h1.2 ((k, fl), ci) hmemC
  have h3 := List.all_eq_true.mp h2 (sh, fi) hmemF
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
  refine ⟨h3.1.1.1, h3.1.1.2, h3.1.2, ?_⟩
  have hcl := h3.2
  cases hr : repOf P cert (scanFeatures P) sh with
  | data d' =>
    rw [hr] at hcl
    obtain ⟨x, hxMem, hxEq⟩ := List.any_eq_true.mp hcl
    have hEq : x = d' := beq_iff_eq.mp hxEq
    subst hEq
    exact hxMem
  | _ => trivial

section BigParamsBridge

variable {F : Type} [Field F]

mutual

/-- Lift `TVR` to `BTVR (.base r)` for any representation `r` closed over a
`dataIdsBigClean` set `dids`, supporting arbitrary non-empty `BigNatPlan`. -/
theorem btvr_of_tvr_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : dataIdsBigClean P cert plan dids = true) :
    ∀ {r : Rep} {v : Fir.Val} {w : SourceValue F},
      CleanRep dids r →
      TVR P cert (scanFeatures P) h r v w →
      BTVR P cert plan (bigFast P cert) h (.base r) v w
  | _, _, _, _, .irr => .irr
  | _, _, _, _, .nat hs => .nat hs
  | _, _, _, _, .w8 hs => .w8 hs
  | _, _, _, _, .w16 hs => .w16 hs
  | _, _, _, _, .w32 hw => .w32 hw
  | _, _, _, _, .w64 hw => .w64 hw
  | _, _, _, _, .enumVal henum hmem hi hk ha => .enumVal henum hmem hi hk ha
  | .data d, _, _, hdMem, .dataVal hnp hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hnp' : (bigFast P cert).isPtrData d = false :=
      (dataIdsBigClean_isPtr hclean hdMem hD).trans hnp
    exact .dataVal hnp' hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | .data d, _, _, hdMem, .dataPtrVal hp hat hD hct hi hk ha hfl hfs => by
    obtain ⟨ci, hci⟩ := List.mem_iff_getElem?.mp hct
    have hp' : (bigFast P cert).isPtrData d = true :=
      (dataIdsBigClean_isPtr hclean hdMem hD).trans hp
    exact .dataPtrVal hp' hat hD hci hi hk ha hfl
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci (fi := 0) (by simp) hfs)
  | _, _, _, _, .obj hvr => .obj (BVR.ofVR hvr)

/-- Field-list companion to `btvr_of_tvr_closed`. -/
theorem btvrDataFields_of_tvr_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : dataIdsBigClean P cert plan dids = true)
    {d ci : Nat} {D : DataDecl CtorKey} {k : CtorKey} {flAll : List Shape}
    (hdMem : d ∈ dids) (hD : cert.data? d = some D) (hci : D.ctors[ci]? = some (k, flAll)) :
    ∀ {fl : List Shape} {fi : Nat}, flAll.drop fi = fl →
      {vs : List Fir.Val} → {ws : List (SourceValue F)} →
      TVRDataFields P cert (scanFeatures P) h d fl vs ws →
      BTVRDataFields P cert plan (bigFast P cert) h d ci fi fl vs ws
  | [], _, _, _, _, .nil => .nil
  | sh :: sht, fi, hdrop, _, _, .consInline hnp hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have h1 : flAll.drop (fi + 1) = (flAll.drop fi).drop 1 := by
        simp [List.drop_drop]
      rw [hdrop] at h1
      exact h1
    obtain ⟨hnotBig, hrepEq, hptrEq, hshClean⟩ :=
      dataIdsBigClean_field hclean hdMem hD hci hfi
    have hbigRep : bigDataFieldRep plan (bigFast P cert) d ci fi sh =
        .base (repOf P cert (scanFeatures P) sh) := by
      unfold bigDataFieldRep
      rw [hrepEq]
      cases repOf P cert (scanFeatures P) sh with
      | nat _ => simp [hnotBig]
      | _ => rfl
    have hneeds : bigDataFieldNeedsPtr (bigFast P cert) d
        (bigDataFieldRep plan (bigFast P cert) d ci fi sh) =
        dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) := by
      rw [hbigRep]
      simp only [bigDataFieldNeedsPtr]
      rw [← hptrEq, hrepEq]
    exact .consInline (hneeds.trans hnp)
      (hbigRep ▸ btvr_of_tvr_closed hclean hshClean hd)
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci hdrop' tl)
  | sh :: sht, fi, hdrop, _, _, .consPtr hp hat hd tl => by
    have hfi : flAll[fi]? = some sh := by
      have h0 : (flAll.drop fi)[0]? = some sh := by rw [hdrop]; rfl
      simpa [List.getElem?_drop] using h0
    have hdrop' : flAll.drop (fi + 1) = sht := by
      have h1 : flAll.drop (fi + 1) = (flAll.drop fi).drop 1 := by
        simp [List.drop_drop]
      rw [hdrop] at h1
      exact h1
    obtain ⟨hnotBig, hrepEq, hptrEq, hshClean⟩ :=
      dataIdsBigClean_field hclean hdMem hD hci hfi
    have hbigRep : bigDataFieldRep plan (bigFast P cert) d ci fi sh =
        .base (repOf P cert (scanFeatures P) sh) := by
      unfold bigDataFieldRep
      rw [hrepEq]
      cases repOf P cert (scanFeatures P) sh with
      | nat _ => simp [hnotBig]
      | _ => rfl
    have hneeds : bigDataFieldNeedsPtr (bigFast P cert) d
        (bigDataFieldRep plan (bigFast P cert) d ci fi sh) =
        dataFieldNeedsPtr P cert (scanFeatures P) d (repOf P cert (scanFeatures P) sh) := by
      rw [hbigRep]
      simp only [bigDataFieldNeedsPtr]
      rw [← hptrEq, hrepEq]
    exact .consPtr (hneeds.trans hp) hat
      (hbigRep ▸ btvr_of_tvr_closed hclean hshClean hd)
      (btvrDataFields_of_tvr_closed hclean hdMem hD hci hdrop' tl)

end

private theorem btvrs_of_tvrs_closed {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {dids : List Nat} {h : Heap F}
    (hclean : dataIdsBigClean P cert plan dids = true) :
    ∀ {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)},
      (∀ r ∈ rs, CleanRep dids r) →
      TVRs P cert (scanFeatures P) h rs vs ws →
      BTVRs P cert plan (bigFast P cert) h (rs.map BigRep.base) vs ws
  | [], [], [], _, .nil => .nil
  | r :: _rs, _ :: _, _ :: _, hcl, .cons hd tl =>
    .cons (btvr_of_tvr_closed hclean (hcl r List.mem_cons_self) hd)
      (btvrs_of_tvrs_closed hclean (fun r' hr' => hcl r' (List.mem_cons_of_mem _ hr')) tl)

/-- Lift `paramsAndDigest_to_tvrs_valsOk` into `BTVRs` for arbitrary (empty or non-empty)
`BigNatPlan` under `paramsBigRepClean = true`. -/
theorem paramsAndDigest_to_btvrs_valsOk {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {root : FunId} {fd : Fun} (hfun : P.fun? root = some fd)
    {desc : ParamsDesc} (hdesc : desc.matches P cert root = true)
    (hclean : paramsBigRepClean P cert plan desc root = true)
    {h : Heap F} {p : ParamsEntry.VerifyParams} {vp : SourceValue F} {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : ParamsEntry.ParamsRel desc h p vp) (hDig : addr64AllLt32 d) :
    BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) root fd)
      (firEncParams P desc p :: firEncAddr64Args d)
      (vp :: (addr64ToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncAddr64Args d) ∧
    retBigRep cert plan (bigFast P cert) root =
      .base (repOf P cert (scanFeatures P) (cert.fn root).ret) ∧
    (repOf P cert (scanFeatures P) (cert.fn root).ret).isFieldNat = true := by
  obtain ⟨htvrs, hvalsOk, hretFn⟩ :=
    paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hParams hDig
  unfold paramsBigRepClean at hclean
  dsimp only at hclean
  rw [hfun] at hclean
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hclean
  obtain ⟨hDidsClean, ⟨hParamAll, hNotBigRet⟩, hRetRepEq⟩ := hclean
  have hParamEq :
      paramBigReps cert plan (bigFast P cert) root fd =
        ((fd.params.map Prod.fst).map fun x =>
          repOf P cert (scanFeatures P) ((cert.fn root).var x)).map BigRep.base := by
    unfold paramBigReps
    simp only [List.map_map]
    apply List.map_congr_left
    intro pr hpr
    have hx : pr.1 ∈ fd.params.map Prod.fst := List.mem_map.mpr ⟨pr, hpr, rfl⟩
    have hxClean := List.all_eq_true.mp hParamAll pr.1 hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hxClean
    dsimp only [Function.comp]
    rw [hxClean.2]
    cases repOf P cert (scanFeatures P) ((cert.fn root).var pr.1) with
    | nat _ => simp [hxClean.1]
    | _ => rfl
  have hCleanParams : ∀ r ∈ ((fd.params.map Prod.fst).map fun x =>
      repOf P cert (scanFeatures P) ((cert.fn root).var x)),
      CleanRep (paramsDataIds desc) r := by
    unfold ParamsDesc.matches at hdesc
    dsimp only at hdesc
    rw [hfun] at hdesc
    simp only [Bool.and_eq_true, beq_iff_eq] at hdesc
    obtain ⟨_, ⟨hVarEq, _⟩, hMatch⟩ := hdesc
    have hMapEq : ((fd.params.map Prod.fst).map fun x =>
        repOf P cert (scanFeatures P) ((cert.fn root).var x)) =
        (cert.fn root).params.map (repOf P cert (scanFeatures P)) := by
      rw [← hVarEq]
      simp only [List.map_map]
      rfl
    rw [hMapEq]
    cases hps : (cert.fn root).params with
    | nil => rw [hps] at hMatch; cases hMatch
    | cons shP rest0 =>
      rw [hps] at hMatch
      rcases rest0 with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7,
        _ | ⟨s8, _ | ⟨s9, _ | ⟨s10, _ | ⟨s11, _ | ⟨s12, _ | ⟨s13, _ | ⟨s14, _ | ⟨s15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · cases hMatch
      · simp only [Bool.and_eq_true] at hMatch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩,
          hs8⟩, hs9⟩, hs10⟩, hs11⟩, hs12⟩, hs13⟩, hs14⟩, hs15⟩ := hMatch
        have hU32Clean : ∀ s, ParamsEntry.u32ShapeOk P cert (scanFeatures P) s = true →
            CleanRep (paramsDataIds desc) (repOf P cert (scanFeatures P) s) := by
          intro s hs
          unfold ParamsEntry.u32ShapeOk at hs
          cases s with
          | nat =>
            have heq : repOf P cert (scanFeatures P) .nat = .nat natLimit :=
              of_decide_eq_true hs
            rw [heq]; trivial
          | natLt b =>
            have heq : repOf P cert (scanFeatures P) (.natLt b) = .nat b :=
              (of_decide_eq_true hs).2
            rw [heq]; trivial
          | _ => cases hs
        have hPRep : repOf P cert (scanFeatures P) shP = .data desc.params.dataId := by
          unfold ParamsEntry.dataShapeOk at hP
          exact (of_decide_eq_true hP).2
        intro r hr
        simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hPRep]; simp [CleanRep, paramsDataIds]
        · exact hU32Clean _ hs0
        · exact hU32Clean _ hs1
        · exact hU32Clean _ hs2
        · exact hU32Clean _ hs3
        · exact hU32Clean _ hs4
        · exact hU32Clean _ hs5
        · exact hU32Clean _ hs6
        · exact hU32Clean _ hs7
        · exact hU32Clean _ hs8
        · exact hU32Clean _ hs9
        · exact hU32Clean _ hs10
        · exact hU32Clean _ hs11
        · exact hU32Clean _ hs12
        · exact hU32Clean _ hs13
        · exact hU32Clean _ hs14
        · exact hU32Clean _ hs15
      · cases hMatch
  have hRetEq : retBigRep cert plan (bigFast P cert) root =
      .base (repOf P cert (scanFeatures P) (cert.fn root).ret) := by
    unfold retBigRep
    rw [hRetRepEq]
    cases repOf P cert (scanFeatures P) (cert.fn root).ret with
    | nat _ => simp [hNotBigRet]
    | _ => rfl
  refine ⟨?_, hvalsOk, hRetEq, hretFn⟩
  rw [hParamEq]
  exact btvrs_of_tvrs_closed hDidsClean hCleanParams htvrs

/-- Invert `BTVR` on a single-field `Nat` return equal to `.field 1` to `v = .lit (.nat 1)`. -/
theorem btvr_fieldNat_eq_one {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {fast : FastRepEnv} {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : Fir.Val}
    (hfn : retR.isFieldNat = true)
    (hbtvr : BTVR P cert plan fast h (.base retR) v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  cases retR with
  | nat b =>
    generalize hbr : (BigRep.base (.nat b)) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | nat hsmall =>
      rename_i b' n
      cases hbr
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_of_lt_of_le hsmall (Nat.min_le_right b natLimit)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w8 =>
    generalize hbr : (BigRep.base .w8) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w8 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | w16 =>
    generalize hbr : (BigRep.base .w16) = br at hbtvr
    generalize hw : (Aiur.Value.field (1 : F) : SourceValue F) = w at hbtvr
    cases hbtvr with
    | w16 hsmall =>
      rename_i n
      injection hw with hF
      have hnLt : n < natLimit := Nat.lt_trans hsmall (by decide)
      have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
      subst hn1
      rfl
    | _ => cases hbr
  | _ => cases hfn

/-- Invert `TVR` on a single-field `Nat` return equal to `.field 1` to `v = .lit (.nat 1)`. -/
theorem tvr_fieldNat_eq_one_cc {P : Program} {cert : ShapeCert} {feat : Features}
    {h : Heap F} (fc : FieldCompatible64 F) {retR : Rep} {v : Fir.Val}
    (hfn : retR.isFieldNat = true)
    (htvr : TVR P cert feat h retR v (.field (1 : F))) :
    v = .lit (.nat 1) := by
  obtain ⟨n, _, hnLt, rfl, hEqF⟩ := htvr.fieldNat_inv hfn
  injection hEqF with hF
  have h1Lt : 1 < natLimit := by decide
  have h1Cast : (1 : F) = ((1 : Nat) : F) := by simp
  have hn1 : n = 1 := fc.natCast_inj56 hnLt h1Lt (hF.symm.trans h1Cast)
  subst hn1
  rfl

/-- **Call-Depth-Relative `ParamsEntry` + `BigNat` + `BigBoundSoundRelative` + `FirChain` Bridge:**
Composes `ParamsEntry.paramsEntry_eval_root_N` with `BigNatChainBridge` (supporting BOTH
non-empty `BigNatPlan` with call-depth-relative `BigBoundSoundRelative` precompiles AND empty
`BigNatPlan`) and `FirPassCompose.FirChain`, using constructor-depth-relative
`BigPtrEqClockBudgetRelative` over a final-heap constructor-depth cap `hcap` and an explicit
arithmetic `hfuel` bound (no universal `hclock` and no uniform `B` cap). -/
theorem paramsEntry_backward_big_bound_firChain_bounded [DecidableEq F]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {world : World F}
    (fc : FieldCompatible64 F)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan world (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld world)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    {entryName : String}
    (hentry : WorldHasFn world entryName paramsEntryParamNames
      (Lower.qualifyExprF F (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld world desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat} {ds : List F} {h' : Heap F}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      ds = addr64ToFields d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_relative fc lw hemp hbc hbud hcap (hBound hemp)
          hfun hsz (Heap.Extends.refl h') hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hrun4⟩
    | true =>
      have hbindNil : bindings = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap) htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
      subst hv1
      have hdLe : depth ≤ (bindSlope + 1) * depth :=
        Nat.le_mul_of_pos_left depth (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hrun4⟩
  obtain ⟨k, hk, hrun4⟩ := hStep
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  have hmin0 : evalCall P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) =
      .ok (.lit (.nat 1)) :=
    (IxCC.Fir.evalCall_agrees P0 hkMin root _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4,
    by rw [IxCC.Fir.run_eq]; exact h0,
    by rw [IxCC.Fir.run_eq]; exact hmin0⟩

end BigParamsBridge

/-! ## Section 3: Depth-Bounded `InlineFuseDriverBridge` + `IxVMIOWorld` + `ParamsEntry` Transfer -/

section InlineFuseParams

variable {F : Type} [Field F] [DecidableEq F]

private theorem unpack_checkInlineFuseDriver_cc {sPruned : Generic.Source F} {roots : List String}
    {lpRun : LoweredProgram} (h : checkInlineFuseDriver sPruned roots lpRun = true) :
    checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true ∧
    checkTypedTier sPruned lpRun.tier = true ∧
    InlineFuseDriverBridge.checkPrunedFunctions sPruned roots lpRun.program.functions = true ∧
    InlineFuseDriverBridge.checkOnlyPruned sPruned roots lpRun.program.functions = true ∧
    InlineFuseDriverBridge.checkNoDollarCalls sPruned = true ∧
    InlineFuseDriverBridge.checkProgNonGeneric sPruned = true ∧
    InlineFuseDriverBridge.checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCalls sPruned = true ∧
    InlineFuseDriverBridge.checkHelpersSelfContained lpRun.program.functions = true := by
  unfold checkInlineFuseDriver at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem unpack_checkInlineFuseDriverExcept_cc {skip : List String}
    {sPruned : Generic.Source F} {roots : List String} {lpRun : LoweredProgram}
    (h : checkInlineFuseDriverExcept skip sPruned roots lpRun = true) :
    skip.all (fun nm => !isProgQName nm) = true ∧
    checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true ∧
    checkTypedTier sPruned lpRun.tier = true ∧
    InlineFuseDriverBridge.checkPrunedFunctions sPruned roots lpRun.program.functions = true ∧
    InlineFuseDriverBridge.checkOnlyPruned sPruned roots lpRun.program.functions = true ∧
    InlineFuseDriverBridge.checkNoDollarCalls sPruned = true ∧
    checkNoCallsTo skip sPruned = true ∧
    InlineFuseDriverBridge.checkProgNonGeneric sPruned = true ∧
    InlineFuseDriverBridge.checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCallsExcept skip sPruned = true ∧
    InlineFuseDriverBridge.checkHelpersSelfContained lpRun.program.functions = true := by
  unfold checkInlineFuseDriverExcept at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Boolean check for whether a symbol name is in the `"IxVMIO::"` module (reduces cleanly
under `decide` in Lean 4.34+, matching `isProgQName`). -/
def isIxVMIOQName (nm : String) : Bool :=
  nm.toList.take 8 == "IxVMIO::".toList

private theorem contains_eq_false_of_all_not_ixvmIO {skip : List String} {nm : String}
    (hall : skip.all (fun s => !isIxVMIOQName s) = true)
    (hp : isIxVMIOQName nm = true) : skip.contains nm = false := by
  cases hc : skip.contains nm with
  | false => rfl
  | true =>
    have hm := List.contains_iff_mem.mp hc
    have h1 := List.all_eq_true.mp hall nm hm
    rw [hp] at h1
    cases h1

/-- Transfer any non-`"Prog::"`, non-`$` `WorldHasFn` from `s.world` to `unfusedWorld s.world fns`. -/
theorem worldHasFn_unfusedWorld_nonProg (s : Generic.Source F) (fns : List Fn)
    {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hnp : isProgQName nm = false) (hnd : nm.toList.head? ≠ some '$')
    (hwf : WorldHasFn s.world nm ps body) :
    WorldHasFn (unfusedWorld s.world fns) nm ps body := by
  intro args types locals expr hprep
  rw [← stripBogusProgDollar_prepare_nonProg s.world fns hnp args,
      stripBogusProgDollar_prepare_of_noDollar s.world hnd args] at hprep
  exact hwf args types locals expr hprep

/-- Transfer any non-`"Prog::"`, non-`$`, non-`skip` `WorldHasFn` from `s.world` to
`unfusedWorldExcept skip s.world fns`. -/
theorem worldHasFn_unfusedWorldExcept_nonProg {skip : List String} (s : Generic.Source F)
    (fns : List Fn) {nm : String} {ps : List String} {body : Aiur.Generic.Expr F}
    (hnp : isProgQName nm = false) (hnd : nm.toList.head? ≠ some '$')
    (hns : skip.contains nm = false)
    (hwf : WorldHasFn s.world nm ps body) :
    WorldHasFn (unfusedWorldExcept skip s.world fns) nm ps body := by
  intro args types locals expr hprep
  rw [← stripBogusProgDollarAndSkip_prepare_nonProg skip s.world fns hnp args,
      stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip s.world hnd hns args] at hprep
  exact hwf args types locals expr hprep

/-- Transfer `WitnessByteContracts` from `s.world` to `unfusedWorld s.world fns` under
`checkLibNoProgCalls s = true`. -/
theorem witnessByteContracts_unfusedWorld {s : Generic.Source F} (fns : List Fn)
    (hlib : checkLibNoProgCalls s = true) (hb : WitnessByteContracts s.world) :
    WitnessByteContracts (unfusedWorld s.world fns) where
  u8_from_field := fun v h r h' ev =>
    hb.u8_from_field v h r h' (evalFn_unfusedWorld_to_source hlib fns (by decide) ev)
  u8_from_fields := fun v1 v2 h r h' ev =>
    hb.u8_from_fields v1 v2 h r h' (evalFn_unfusedWorld_to_source hlib fns (by decide) ev)

/-- Transfer `WitnessByteContracts` from `s.world` to `unfusedWorldExcept skip s.world fns`
under `checkLibNoProgCallsExcept skip s = true`. -/
theorem witnessByteContracts_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    (fns : List Fn) (hlib : checkLibNoProgCallsExcept skip s = true)
    (hb : WitnessByteContracts s.world) :
    WitnessByteContracts (unfusedWorldExcept skip s.world fns) where
  u8_from_field := fun v h r h' ev =>
    hb.u8_from_field v h r h' (evalFn_unfusedWorldExcept_to_source hlib fns (by decide) ev)
  u8_from_fields := fun v1 v2 h r h' ev =>
    hb.u8_from_fields v1 v2 h r h' (evalFn_unfusedWorldExcept_to_source hlib fns (by decide) ev)

/-- Transfer `WitnessIO.IxVMIOWorld` from `s.world` to `unfusedWorld s.world fns` under
`checkLibNoProgCalls s = true`. -/
theorem ixvmIOWorld_unfusedWorld {s : Generic.Source F} (fns : List Fn)
    (hlib : checkLibNoProgCalls s = true) (hix : IxVMIOWorld s.world) :
    IxVMIOWorld (unfusedWorld s.world fns) where
  bytes := witnessByteContracts_unfusedWorld fns hlib hix.bytes
  u8_to_field := fun v h r h' ev =>
    hix.u8_to_field v h r h' (evalFn_unfusedWorld_to_source hlib fns (by decide) ev)
  read_tail4 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tail4
  read_chunks4 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_chunks4
  read_chunks32 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_chunks32
  read_byte_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_byte_stream
  read_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_stream
  read_claim := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_claim
  read_info := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_info
  read_info_words := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_info_words
  read_tag := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tag
  read_tag64 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tag64
  read_tag_words := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tag_words
  stream_nil := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_nil
  stream_cons := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons
  stream_cons2 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons2
  stream_cons4 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons4
  stream_step := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_step
  address_to_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.address_to_stream
  stream_to_addr32 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_to_addr32

/-- Transfer `WitnessIO.IxVMIOWorld` from `s.world` to `unfusedWorldExcept skip s.world fns`
whenever `skip` contains no `"IxVMIO::*"` symbol. -/
theorem ixvmIOWorld_unfusedWorldExcept {skip : List String} {s : Generic.Source F} (fns : List Fn)
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hix : IxVMIOWorld s.world) :
    IxVMIOWorld (unfusedWorldExcept skip s.world fns) where
  bytes := witnessByteContracts_unfusedWorldExcept fns hlib hix.bytes
  u8_to_field := fun v h r h' ev =>
    hix.u8_to_field v h r h' (evalFn_unfusedWorldExcept_to_source hlib fns (by decide) ev)
  read_tail4 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_tail4
  read_chunks4 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_chunks4
  read_chunks32 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_chunks32
  read_byte_stream := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_byte_stream
  read_stream := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_stream
  read_claim := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_claim
  read_info := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_info
  read_info_words := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_info_words
  read_tag := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_tag
  read_tag64 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_tag64
  read_tag_words := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.read_tag_words
  stream_nil := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_nil
  stream_cons := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_cons
  stream_cons2 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_cons2
  stream_cons4 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_cons4
  stream_step := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_step
  address_to_stream := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.address_to_stream
  stream_to_addr32 := worldHasFn_unfusedWorldExcept_nonProg s fns (by decide) (by decide)
    (contains_eq_false_of_all_not_ixvmIO hskipIO (by decide)) hix.stream_to_addr32

/-- Discharge `ParamsReadersWorld (unfusedWorld s.world fns) desc` directly from membership
of the 6 generated reader functions in `fns` and `(fns.map (·.name)).Nodup`. -/
theorem paramsReadersWorld_unfusedWorld (s : Generic.Source F) {fns : List Fn}
    {desc : ParamsDesc} (hnd : (fns.map (·.name)).Nodup)
    (h1 : streamToDataByteListFn desc.byteListDesc ∈ fns)
    (h2 : checkU32Fn ∈ fns)
    (h3 : readDigestFn desc ∈ fns)
    (h4 : readKeyedBytesFn desc ∈ fns)
    (h5 : readKeyedTagsFn desc ∈ fns)
    (h6 : readParamsFn desc ∈ fns) :
    ParamsReadersWorld (unfusedWorld s.world fns) desc := by
  have hAll := overlayWorld_hasFns (stripProgWorld s.world) hnd
  exact {
    streamToBytes := hAll _ h1
    checkU32 := hAll _ h2
    readDigest := hAll _ h3
    readKeyedBytes := hAll _ h4
    readKeyedTags := hAll _ h5
    readParams := hAll _ h6 }

/-- Discharge `ParamsReadersWorld (unfusedWorldExcept skip s.world fns) desc` directly from
membership of the 6 generated reader functions in `fns` and `(fns.map (·.name)).Nodup`. -/
theorem paramsReadersWorld_unfusedWorldExcept {skip : List String} (s : Generic.Source F)
    {fns : List Fn} {desc : ParamsDesc} (hnd : (fns.map (·.name)).Nodup)
    (h1 : streamToDataByteListFn desc.byteListDesc ∈ fns)
    (h2 : checkU32Fn ∈ fns)
    (h3 : readDigestFn desc ∈ fns)
    (h4 : readKeyedBytesFn desc ∈ fns)
    (h5 : readKeyedTagsFn desc ∈ fns)
    (h6 : readParamsFn desc ∈ fns) :
    ParamsReadersWorld (unfusedWorldExcept skip s.world fns) desc := by
  have hAll := overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd
  exact {
    streamToBytes := hAll _ h1
    checkU32 := hAll _ h2
    readDigest := hAll _ h3
    readKeyedBytes := hAll _ h4
    readKeyedTags := hAll _ h5
    readParams := hAll _ h6 }

/-- Discharge `ParamsStreamReadersWorld (unfusedWorldExcept skip s.world fns) desc` directly
from membership of the 5 Stage-A stream reader functions in `fns` and `(fns.map (·.name)).Nodup`. -/
theorem paramsStreamReadersWorld_unfusedWorldExcept {skip : List String} (s : Generic.Source F)
    {fns : List Fn} {desc : ParamsDesc} (hnd : (fns.map (·.name)).Nodup)
    (h2 : checkU32Fn ∈ fns)
    (h3 : readDigestFn desc ∈ fns)
    (h4 : readKeyedBytesStreamFn desc ∈ fns)
    (h5 : readKeyedTagsFn desc ∈ fns)
    (h6 : readParamsStreamFn desc ∈ fns) :
    ParamsStreamReadersWorld (unfusedWorldExcept skip s.world fns) desc := by
  have hAll := overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd
  exact {
    checkU32 := hAll _ h2
    readDigest := hAll _ h3
    readKeyedBytesStream := hAll _ h4
    readKeyedTags := hAll _ h5
    readParamsStream := hAll _ h6 }

/-- **Depth-Bounded `InlineFuse` + `ParamsEntry` + `BigNat` + `BigBoundSoundRelative` +
`FirChain` Bridge (`H4` + `H5`, ZERO universal `hclock`):**
Lifts an accepted depth-bounded execution `EvalFnN sPruned.world depth (qualified entryName)` in
the fused & pruned source `sPruned.world` through `inlineFuse_driver_entry_backward_bounded`
(`inlineFuseDepthBound u32D depth`), `bigLoweredWorld_unfusedWorld`, `ixvmIOWorld_unfusedWorld`,
and `paramsEntry_backward_big_bound_firChain_bounded` back to `P0`. -/
theorem paramsEntry_inlineFuse_big_bound_firChain (fc : FieldCompatible64 F)
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    {u32D depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld sPruned = true)
    (hix : IxVMIOWorld sPruned.world)
    (hdrv : checkInlineFuseDriver sPruned roots lpRun = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpRun.program.functions) u32D)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    {entryName : String}
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld sPruned.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : F} {h' : Heap F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN sPruned.world depth (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] = addr64ToFields (F := F) d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
  obtain ⟨hchk, htierRun, _, _, _, _, _, hlib, _⟩ := unpack_checkInlineFuseDriver_cc hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan
      (unfusedWorld sPruned.world lpRun.program.functions) (bindings.map Prod.fst) :=
    bigLoweredWorld_unfusedWorld fc hlow htierOrig hKp hlib hndRun hRunSub
  have hixOrig : IxVMIOWorld (unfusedWorld sPruned.world lpRun.program.functions) :=
    ixvmIOWorld_unfusedWorld lpRun.program.functions hlib hix
  have hreadersOrig : ParamsReadersWorld (unfusedWorld sPruned.world lpRun.program.functions) desc :=
    paramsReadersWorld_unfusedWorld sPruned hndRun hR1 hR2 hR3 hR4 hR5 hR6
  have hentryOrig : WorldHasFn (unfusedWorld sPruned.world lpRun.program.functions)
      (qualified entryName) paramsEntryParamNames
      (Lower.qualifyExprF F (paramsEntryBody desc (funName root))) := by
    simpa [unfusedWorld, paramsEntryFn, paramsEntryParamNames] using
      overlayWorld_hasFns (stripProgWorld sPruned.world) hndRun _ hEntryMem
  have hfoEntry : ∀ pr ∈ (paramsEntryFn desc entryName (funName root)).params,
      isFieldOnlyTy pr.2 = true := by
    intro pr hpr
    simp only [paramsEntryFn, List.mem_map] at hpr
    obtain ⟨_, _, rfl⟩ := hpr
    rfl
  have evUnfused : EvalFnN (unfusedWorld sPruned.world lpRun.program.functions)
      (inlineFuseDepthBound u32D depth) (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h' :=
    inlineFuse_driver_entry_backward_bounded hdrv spec0 hEntryMem hfoEntry rfl ev
  exact paramsEntry_backward_big_bound_firChain_bounded hc fc lwOrig hbc hixOrig
    hfun hsz hplan hexp0 desc hdesc hclean hentryOrig hreadersOrig hbud hBound hEmpty hcap
    evUnfused hfuel

/-- **Depth-Bounded `InlineFuse` + `ParamsEntry` Bridge with Wrapper Exemption (`A1-7` + `H4` + `H5`):**
Same as `paramsEntry_inlineFuse_big_bound_firChain`, exempting outer non-`"Prog::"`, non-`"IxVMIO::"`
wrapper symbols in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem paramsEntry_inlineFuse_except_big_bound_firChain (fc : FieldCompatible64 F)
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    {u32D depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld sPruned = true)
    (hix : IxVMIOWorld sPruned.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpRun = true)
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world lpRun.program.functions) u32D)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    {entryName : String}
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip sPruned.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : F} {h' : Heap F}
    (hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤ valCap)
    (ev : EvalFnN sPruned.world depth (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] = addr64ToFields (F := F) d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
  obtain ⟨_, hchk, htierRun, _, _, _, _, _, _, hlib, _⟩ :=
    unpack_checkInlineFuseDriverExcept_cc hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan
      (unfusedWorldExcept skip sPruned.world lpRun.program.functions) (bindings.map Prod.fst) :=
    bigLoweredWorld_unfusedWorldExcept fc hlow htierOrig hKp hlib hndRun hRunSub
  have hixOrig : IxVMIOWorld (unfusedWorldExcept skip sPruned.world lpRun.program.functions) :=
    ixvmIOWorld_unfusedWorldExcept lpRun.program.functions hlib hskipIO hix
  have hreadersOrig :
      ParamsReadersWorld (unfusedWorldExcept skip sPruned.world lpRun.program.functions) desc :=
    paramsReadersWorld_unfusedWorldExcept sPruned hndRun hR1 hR2 hR3 hR4 hR5 hR6
  have hentryOrig : WorldHasFn (unfusedWorldExcept skip sPruned.world lpRun.program.functions)
      (qualified entryName) paramsEntryParamNames
      (Lower.qualifyExprF F (paramsEntryBody desc (funName root))) := by
    simpa [unfusedWorldExcept, paramsEntryFn, paramsEntryParamNames] using
      overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hndRun _ hEntryMem
  have hfoEntry : ∀ pr ∈ (paramsEntryFn desc entryName (funName root)).params,
      isFieldOnlyTy pr.2 = true := by
    intro pr hpr
    simp only [paramsEntryFn, List.mem_map] at hpr
    obtain ⟨_, _, rfl⟩ := hpr
    rfl
  have evUnfused : EvalFnN (unfusedWorldExcept skip sPruned.world lpRun.program.functions)
      (inlineFuseDepthBound u32D depth) (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h' :=
    inlineFuse_driver_entry_backward_except_bounded hdrv spec0 hEntryMem hfoEntry rfl ev
  exact paramsEntry_backward_big_bound_firChain_bounded hc fc lwOrig hbc hixOrig
    hfun hsz hplan hexp0 desc hdesc hclean hentryOrig hreadersOrig hbud hBound hEmpty hcap
    evUnfused hfuel

/-- Helper unpacking `bigLoweredWorld_virtualOrigWorldAB` directly from
`StreamElimStageB.checkStreamElimStageABBridge = true`. -/
theorem bigLoweredWorld_virtualOrigWorld_of_check (fc : FieldCompatible64 F)
    {skip : List String} {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig : LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lpOrig, plan))
    {s : Generic.Source F} {fnsRun : List Fn}
    {d : DataByteListDesc} {closed extSet subNames : List String}
    {retCert : List (String × StreamElimBridge.RetSafety)}
    {f13Spec? : Option StreamElimBridge.F13StageASpec}
    {stageBSpecs : List StreamElimStageB.StageBSpec}
    (htier : InlineFuseDriverBridge.checkTypedTier s lpOrig.tier = true)
    (hKp : plan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld s = true)
    (hlib : InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true)
    (hBridgeChk : StreamElimStageB.checkStreamElimStageABBridge s skip lpOrig fnsRun d
      (boundFids.map funName) closed extSet subNames retCert f13Spec? stageBSpecs = true) :
    BigLoweredWorld P cert sched lpOrig plan
      (StreamElimStageB.virtualOrigWorldAB
        (unfusedWorldExcept skip s.world fnsRun)
        lpOrig d (boundFids.map funName) f13Spec? stageBSpecs)
      boundFids :=
  StreamElimStageBBridge.bigLoweredWorld_virtualOrigWorldAB_of_check
    fc hlow htier hKp hlib hBridgeChk

/-- **Stage-A × Stage-B Zero-Copy `Bytes::Stream` Depth-Bounded `InlineFuse` + `ParamsEntry` +
`BigNat` + `FirChain` Bridge (`+0` depth slack, `+0` ROM slack):**
Lifts an accepted depth-`depth` execution of `paramsEntryStreamFn` in `sPruned.world` through
`inlineFuse_driver_entry_backward_except_bounded`, `paramsEntry_stream_eval_root_N`,
`StreamElimBridge.evalFnN_root_paramsStream_backward_N` (exact depth `dRoot`), and
`BigNatChainBridge` on `virtualOrigWorldAB` back to `P0` with the **exact same**
`inlineFuseDepthBound u32D depth` budget! -/
theorem paramsEntryStream_inlineFuse_except_big_bound_firChain (fc : FieldCompatible64 F)
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    {closed extSet subNames : List String}
    {retCert : List (String × StreamElimBridge.RetSafety)}
    {f13Spec? : Option StreamElimBridge.F13StageASpec}
    {stageBSpecs : List StreamElimStageB.StageBSpec}
    {u32D depth bindSlope bindSlack ptrSlope ptrSlack valCap : Nat}
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld sPruned = true)
    (hb3 : Blake3Spec.checkBlake3World sPruned = true)
    (hix : IxVMIOWorld sPruned.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpRun = true)
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip sPruned.world lpRun.program.functions) u32D)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hRunSubStream : ∀ g ∈ lpOrig.program.functions,
      g.name ∉ (bindings.map Prod.fst).map funName →
      CompressionIntrinsics.rewriteByteListFn desc.byteListDesc g ∈ lpRun.program.functions)
    (hDescEnums : StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc = true)
    (hRootSig : StreamElimBridge.checkRootStreamSig lpOrig desc
      ((bindings.map Prod.fst).map funName) (funName root) = true)
    (hBridgeChk : StreamElimStageB.checkStreamElimStageABBridge sPruned skip lpOrig
      lpRun.program.functions desc.byteListDesc ((bindings.map Prod.fst).map funName)
      closed extSet subNames retCert f13Spec? stageBSpecs = true)
    {entryName : String}
    (hEntryMem : paramsEntryStreamFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesStreamFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsStreamFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (StreamElimStageB.virtualOrigWorldAB
          (unfusedWorldExcept skip sPruned.world lpRun.program.functions)
          lpOrig desc.byteListDesc ((bindings.map Prod.fst).map funName) f13Spec? stageBSpecs)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : F} {h' : Heap F}
    (hcap : ∀ (hOrig' : Heap F), StreamElimBridge.ShadowHeap desc.byteListDesc h' hOrig' →
      ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue F),
        (bigFast P4 cert).isPtrData dId = true →
        BTVR P4 cert bigPlan (bigFast P4 cert) hOrig' (.base (.data dId)) v w →
        firValCtorDepth v ≤ valCap)
    (ev : EvalFnN sPruned.world depth (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : Addr64) (k : Nat),
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] = addr64ToFields (F := F) d ∧
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
  obtain ⟨_, hchk, htierRun, _, _, _, _, _, _, hlib, _⟩ :=
    unpack_checkInlineFuseDriverExcept_cc hdrv
  have htierOrig : checkTypedTier sPruned lpOrig.tier = true := hRunTier ▸ htierRun
  have hndRun := (checkInlineFuseSideCond_sound hchk).nodup
  set wOpt := unfusedWorldExcept skip sPruned.world lpRun.program.functions
  set wOrig := StreamElimStageB.virtualOrigWorldAB wOpt lpOrig desc.byteListDesc
    ((bindings.map Prod.fst).map funName) f13Spec? stageBSpecs
  have lwOrig : BigLoweredWorld P4 cert sched lpOrig bigPlan wOrig (bindings.map Prod.fst) :=
    bigLoweredWorld_virtualOrigWorld_of_check fc hlow htierOrig hKp hlib hBridgeChk
  have hixOpt : IxVMIOWorld wOpt :=
    ixvmIOWorld_unfusedWorldExcept lpRun.program.functions hlib hskipIO hix
  have hreadersOpt : ParamsStreamReadersWorld wOpt desc :=
    paramsStreamReadersWorld_unfusedWorldExcept sPruned hndRun hR2 hR3 hR4 hR5 hR6
  have hentryOpt : WorldHasFn wOpt (qualified entryName) paramsEntryParamNames
      (Lower.qualifyExprF F (paramsEntryStreamBody desc (funName root))) := by
    simpa [wOpt, unfusedWorldExcept, paramsEntryStreamFn, paramsEntryParamNames] using
      overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hndRun _ hEntryMem
  have hfoEntry : ∀ pr ∈ (paramsEntryStreamFn desc entryName (funName root)).params,
      isFieldOnlyTy pr.2 = true := by
    intro pr hpr
    simp only [paramsEntryStreamFn, List.mem_map] at hpr
    obtain ⟨_, _, rfl⟩ := hpr
    rfl
  have evUnfused : EvalFnN wOpt (inlineFuseDepthBound u32D depth) (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map .field) [] (.tuple []) h' :=
    inlineFuse_driver_entry_backward_except_bounded hdrv spec0 hEntryMem hfoEntry rfl ev
  obtain ⟨p, d, vpOpt, hOpt1, dRoot, hlt, hds, hdLt, hKeys, hHints, hStreamRel, evRootOpt⟩ :=
    paramsEntry_stream_eval_root_N hixOpt hreadersOpt hentryOpt evUnfused
  have hBridge :=
    StreamElimStageBBridge.streamWorldBridgeN_of_virtualOrigWorldAB fc.toFieldCompatible
      hBridgeChk hlib hixOpt (Blake3Spec.blake3LibraryWorld_of_check hb3) hRunSubStream
  obtain ⟨hOrig1, hOrig', vpOrig, hPRel, hsh', evRootOrig⟩ :=
    StreamElimBridge.evalFnN_root_paramsStream_backward_N hBridge hDescEnums hRootSig
      hStreamRel evRootOpt
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32D depth +
        Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_relative fc lwOrig hemp hbc hbud (hcap hOrig' hsh')
          (hBound hemp) hfun hsz (Heap.Extends.refl hOrig') hbtvrs hvalsOk evRootOrig
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * inlineFuseDepthBound u32D depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hrun4⟩
    | true =>
      have hbindNil : bindings = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fc (lwOrig.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud (hcap hOrig' hsh'))
          htvrs hvalsOk evRootOrig
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
      subst hv1
      have hdLe : inlineFuseDepthBound u32D depth ≤
          (bindSlope + 1) * inlineFuseDepthBound u32D depth :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hrun4⟩
  obtain ⟨k, hk, hrun4⟩ := hStep
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  have hmin0 : evalCall P0 minFuel root (firEncParams P4 desc p :: firEncAddr64Args d) =
      .ok (.lit (.nat 1)) :=
    (IxCC.Fir.evalCall_agrees P0 hkMin root _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4,
    by rw [IxCC.Fir.run_eq]; exact h0,
    by rw [IxCC.Fir.run_eq]; exact hmin0⟩

/-- Invert a single thin passthrough alias wrapper (`fn alias(p_0..p_k) { target(p_0..p_k) }`,
such as the canonical `"IxVM::verify_claim"` wrapper forwarding to `Prog::<entryName>` emitted by
`CompressionIntrinsics.aliasEntry ... false`): reduces `EvalFnN world depth aliasName args h r h'`
to `EvalFnN world d' targetName args h r h'` with `d' < depth` (`A1b-8`). -/
theorem evalFnN_alias_step {world : World F}
    {depth : Nat} {aliasName targetName : String} {paramNames : List String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hnd : paramNames.Nodup)
    (hAlias : WorldHasFn world aliasName paramNames
      (.call targetName (some []) (paramNames.map .var)))
    (ev : EvalFnN world depth aliasName args h r h') :
    ∃ d', d' < depth ∧ EvalFnN world d' targetName args h r h' := by
  have hplainList : ∀ ps : List String,
      Lower.isPlainList (ps.map (Aiur.Generic.Expr.var (α := F))) = true := by
    intro ps
    induction ps with
    | nil => rfl
    | cons _ _ ih => simp [Lower.isPlainList, Lower.isPlainExpr, ih]
  have hplain : Lower.isPlainExpr
      (Aiur.Generic.Expr.call (α := F) targetName (some []) (paramNames.map .var)) = true :=
    hplainList paramNames
  obtain ⟨hLen, evBody⟩ := Backward.evalFnN_plain_inv hAlias hplain ev
  obtain ⟨d', vs, hm, hlt, hArgs, hCal⟩ := Backward.evalExprN_call_inv evBody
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
      intro ws locals vs' h0 h1 hlen _ hA
      cases ws with
      | nil => cases hA; exact ⟨rfl, rfl⟩
      | cons _ _ => cases hlen
    | cons p rest ih =>
      intro ws locals vs' h0 h1 hlen hlook hA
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
    | nil => intro _ _ _ i hi; cases hi
    | cons p rest ih =>
      intro ws hnd' hlen i hi
      cases ws with
      | nil => cases hlen
      | cons w wtl =>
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

end InlineFuseParams

/-! ## Section 4: Parametric Translator Agreement (`CD3RootAgreement`) & Kernel Conclusion -/

/-- **Parametric Translator Agreement Contract (`CD3RootAgreement`):**
States that for every well-formed structured parameter record `p : ParamsEntry.VerifyParams`
(`p.allKeysLt32 ∧ p.allHintsLt56`) and 64-byte digest `d : Addr64` (`addr64AllLt32 d`),
there exist source arguments `srcArgs : List IxCC.Src.Value` aligned with
`firEncParams P4 desc p :: firEncAddr64Args d` via `IxCC.Recheck.StructuredArgs`, covered
by `front.CoveredFO cfg c idx 17`, such that running the translated `IxCC.Src` program at
`srcRoot` terminates and reads back to
`IxCCAiur.IxVM.verify (toPureVerifyParams p) d.lo.w0..d.hi.w7`. -/
structure CD3RootAgreement
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 17
  agrees : ∀ (p : ParamsEntry.VerifyParams) (d : Addr64),
    p.allKeysLt32 → p.allHintsLt56 → addr64AllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncAddr64Args d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (IxCCAiur.IxVM.verify (toPureVerifyParams p)
          d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7))

/-- Bridge a terminating `Fir.run front.fir k root (firEncParams P4 desc p :: firEncAddr64Args d) = .ok (.lit (.nat 1))`
through `IxCC.Recheck.verify_of_fir_run_one` and `CD3RootAgreement` to
`IxCCAiur.IxVM.verify (toPureVerifyParams p) d.lo.w0..d.hi.w7 = 1`. -/
theorem verify_eq_one_of_fir_run_one
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : FunId} {desc : ParamsDesc} {P4 : Program}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hCD3 : CD3RootAgreement cfg Psrc c front idx srcRoot desc P4)
    {p : ParamsEntry.VerifyParams} {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : addr64AllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncAddr64Args d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hCD3.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hCD3.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- **End-to-End Non-Vacuous Semantic Conclusion (`IxVMKernelConclusion`):**
Captures the full non-vacuous semantic verdict established by an accepted compiled `IxVM` run
on public digest words `d` in an arbitrary set theory `V`:
1. `p : ParamsEntry.VerifyParams` with `< 2^32` keys, `< 2^56` hints, and valid `< 256`
   claim bytes `p' := toPureVerifyParams p`;
2. `IxCCAiur.IxVM.verify p' d.w0..d.w7 = 1`;
3. `b2m16PureAddr64 p'.claim = d` and `(Wire.parseClaimHeader p'.claim).ok = true`;
4. For every self-contained kernel-checked claim (`Eval`, `Check`, `CheckEnv`, or `Binding`
   with `claimStoreFrontier = none`), BOTH:
   - the full claim-tied non-vacuous semantic conclusion
     `IxCCAiur.IxVM.VerifySemantics.VerifySelfContainedSemantic V p' d` (decoding `Ix.Claim.de`,
     authenticating role table & assumption trees, concrete `SeedStoredInEnv` coverage,
     `DefEq`/`GroundedEval`/`Denotes` for `Eval`, and 108-role / equation checks for `Binding`),
   - AND a strictly non-empty (`env.consts ≠ []`) certified kernel environment `env` satisfying
     `EnvModelT V .verified env`, `KernelModelBundle V env`, `Nonempty (Ix.Kernel.Model V env)`,
     `Ix.Kernel.Consistent env`, and no constant of type `Empty` (ruling out `Env.empty` vacuity
     at the top-level `ixvmC_sound` headline);
5. For every `Contains` claim, the authenticated membership verdict
   `IxCCAiur.IxVM.VerifySemantics.ContainsSemantic p' d`. -/
def IxVMKernelConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (p : ParamsEntry.VerifyParams) (d : Addr64) : Prop :=
  let p' := toPureVerifyParams p
  addr64AllLt32 d ∧
  p.allKeysLt32 ∧
  p.allHintsLt56 ∧
  IxCCAiur.IxVM.WireLift.ByteListOk p'.claim ∧
  IxCCAiur.IxVM.verify p'
    d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
    d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
  IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
  (IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim).ok = true ∧
  ((let hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim
    hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding) →
   IxCCAiur.IxVM.claimStoreFrontier p'.index
     d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
     d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = none →
   IxCCAiur.IxVM.VerifySemantics.VerifySelfContainedSemantic V p' d ∧
   ∃ env : Ix.Kernel.Env .anon,
     env.consts ≠ [] ∧
     Ix.Kernel.Model.EnvModelT V .verified env ∧
     IxCCAiur.IxVM.Soundness.KernelModelBundle V env ∧
     Nonempty (Ix.Kernel.Model V env) ∧
     Ix.Kernel.Consistent env ∧
     (∀ c ∈ env.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False)) ∧
  ((IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim).kind = .contains →
   IxCCAiur.IxVM.VerifySemantics.ContainsSemantic p' d)

/-- Discharge `IxVMKernelConclusion` directly from `IxCCAiur.IxVM.verify = 1` via
`IxCCAiur.IxVM.VerifySemantics.{verify_selfContained_semantic,verify_contains_semantic}`. -/
theorem ixvmKernelConclusion_of_verify_eq_one (V : Type w) [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : Addr64}
    (hdLt : addr64AllLt32 d) (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hv : IxCCAiur.IxVM.verify (toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) :
    IxVMKernelConclusion V p d := by
  cases d with
  | mk lo hi =>
    cases lo with
    | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
      cases hi with
      | mk w8 w9 w10 w11 w12 w13 w14 w15 =>
        dsimp only [IxVMKernelConclusion]
        have hread : ∃ bs,
            (toPureVerifyParams p).index.readClaim
              (IxCCAiur.IxVM.Wire.addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7
                w8 w9 w10 w11 w12 w13 w14 w15) = some bs ∧
            (IxCCAiur.IxVM.Wire.parseClaimHeader bs).ok = true := by
          have hv' : IxCCAiur.IxVM.verify (toPureVerifyParams p)
              w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 = 1 := hv
          unfold IxCCAiur.IxVM.verify IxCCAiur.IxVM.verifyClaimStore at hv'
          cases hrc : (toPureVerifyParams p).index.readClaim
              (IxCCAiur.IxVM.Wire.addr64OfWords16 w0 w1 w2 w3 w4 w5 w6 w7
                w8 w9 w10 w11 w12 w13 w14 w15) with
          | none => rw [hrc] at hv'; exact False.elim (Nat.zero_ne_one hv')
          | some bs =>
            rw [hrc] at hv'; dsimp only at hv'
            cases hok : (IxCCAiur.IxVM.Wire.parseClaimHeader bs).ok with
            | false => rw [hok] at hv'; exact False.elim (Nat.zero_ne_one hv')
            | true => exact ⟨bs, rfl, hok⟩
        obtain ⟨bs, hrc, hok⟩ := hread
        obtain ⟨hcb, hhash⟩ := IxCCAiur.IxVM.readClaim_sound hrc
        have hclaimEq : (toPureVerifyParams p).index.claim = (toPureVerifyParams p).claim := rfl
        rw [hclaimEq] at hcb
        subst hcb
        refine ⟨hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_claim p, hv, hhash, hok, ?_, ?_⟩
        · intro hKind hNoAsm
          have hSem := IxCCAiur.IxVM.VerifySemantics.verify_selfContained_semantic V hv hKind hNoAsm
          obtain ⟨env, hNe, hEnvM, hBundle, hMod, hCons⟩ :=
            IxCCAiur.IxVM.VerifySemantics.verifySelfContainedSemantic_nonempty_env V hSem
          exact ⟨hSem, env, hNe, hEnvM, hBundle, hMod, hCons, hBundle.2.2.2⟩
        · intro hCont
          exact IxCCAiur.IxVM.VerifySemantics.verify_contains_semantic hv hCont

/-! ## Section 5: Top-Level End-to-End `ixvmC_sound` Headline Theorems -/

/-- Fir clock budget required by a grouped-depth-checked trace without `InlineFuse`:
combines the call-depth bound `groupedCircuitDepth compiled numRows`, the call-depth-relative
precompile budget `(bindSlope, bindSlack)`, and the ROM-pigeonhole `ptrEq` wrapper budget
`ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack`. -/
def ixvmGroupedClockBound {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G) (numRows bindSlope bindSlack ptrSlope ptrSlack : Nat) : Nat :=
  (bindSlope + 1) * groupedCircuitDepth compiled numRows +
    Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack)

/-- Fir clock budget required by a grouped-depth-checked trace WITH `InlineFuse`:
same as `ixvmGroupedClockBound` composed with `inlineFuseDepthBound u32D`. -/
def ixvmInlineFuseClockBound {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G) (u32D numRows bindSlope bindSlack ptrSlope ptrSlack : Nat) : Nat :=
  (bindSlope + 1) * inlineFuseDepthBound u32D (groupedCircuitDepth compiled numRows) +
    Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack)

/-- Parametric row-cap fuel discharge lemma (`H6` / `A1b-5`):
for any `(rowCap, slopeCap, slackCap)` satisfying `rowCap * slopeCap + slackCap ≤ minFuel`,
`numRows ≤ rowCap`, `(bindSlope + 1) * functions.length * (maxExpandDepth + 1) ≤ slopeCap`, and
`(bindSlope + 1) * maxExpandDepth + Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤ slackCap`,
`ixvmGroupedClockBound ... ≤ minFuel` follows directly with no hardcoded `2^15` slope cap.

Scope note (`A1b-11`): `hSlopeCap` is purely static (compile-time); `hSlackCap` depends on the
trace ROM via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0`, and is
purely static when `ptrSlope = 0` (e.g., when no recursive `ptrEq` wrappers are active). -/
theorem ixvmGroupedClockBound_le_of_rowCap {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G)
    {numRows bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap minFuel : Nat}
    (hrows : numRows ≤ rowCap)
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel := by
  unfold ixvmGroupedClockBound groupedCircuitDepth
  rw [Nat.mul_add]
  have hlinEq : (bindSlope + 1) *
      ((numRows * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1)) =
      numRows * ((bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
        (compiled.circuit.inlined.maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1), ← Nat.mul_assoc (bindSlope + 1),
      Nat.mul_comm (bindSlope + 1) numRows, Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe : (bindSlope + 1) *
      ((numRows * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1)) ≤ rowCap * slopeCap := by
    rw [hlinEq]
    exact Nat.mul_le_mul hrows hSlopeCap
  omega

/-- Specialized `minFuel ≥ 2 ^ 55` discharge lemma (`H6`): instantiates
`ixvmGroupedClockBound_le_of_rowCap` at `rowCap = 2 ^ 39`, `slopeCap = 2 ^ 15`, `slackCap = 2 ^ 54`.

Scope note (`A1b-11`): `hSlopeCap` is purely static, whereas `hSlackCap` depends on the trace ROM
via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely
static when `ptrSlope = 0`). For circuits whose slope exceeds `2^15`, use the parametric
`ixvmGroupedClockBound_le_of_rowCap`. -/
theorem ixvmGroupedClockBound_le_two_pow_55 {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G) {numRows bindSlope bindSlack ptrSlope ptrSlack minFuel : Nat}
    (hrows : numRows ≤ 2 ^ 39)
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel :=
  ixvmGroupedClockBound_le_of_rowCap compiled rom hrows hSlopeCap hSlackCap
    (Nat.le_trans (by decide : 2 ^ 39 * 2 ^ 15 + 2 ^ 54 ≤ 2 ^ 55) hminFuel)

/-- Parametric row-cap fuel discharge lemma for the `InlineFuse` clock bound (`H4` + `H6` / `A1b-5`):
for any `(rowCap, slopeCap, slackCap)` satisfying `rowCap * slopeCap + slackCap ≤ minFuel`,
discharges `ixvmInlineFuseClockBound ... ≤ minFuel` without fixing a hardcoded `2^15` slope cap.

Scope note (`A1b-11`): `hSlopeCap` is purely static (compile-time); `hSlackCap` depends on the
trace ROM via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0`, and is
purely static when `ptrSlope = 0`. -/
theorem ixvmInlineFuseClockBound_le_of_rowCap {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G)
    {u32D numRows bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap minFuel : Nat}
    (hrows : numRows ≤ rowCap)
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ixvmInlineFuseClockBound compiled rom u32D numRows bindSlope bindSlack ptrSlope ptrSlack ≤
      minFuel := by
  unfold ixvmInlineFuseClockBound inlineFuseDepthBound groupedCircuitDepth
  have hexp :
      (bindSlope + 1) *
          (8 * ((numRows * compiled.circuit.inlined.program.functions.length) *
              (compiled.circuit.inlined.maxExpandDepth + 1) +
            compiled.circuit.inlined.maxExpandDepth) + 15 * u32D + 22) =
        (bindSlope + 1) * (8 * ((numRows * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1))) +
        (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) := by
    rw [Nat.mul_add 8, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
    congr 2
  rw [hexp]
  have hlinEq : (bindSlope + 1) *
      (8 * ((numRows * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1))) =
      numRows * (8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
        (compiled.circuit.inlined.maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1) 8, Nat.mul_comm (bindSlope + 1) 8,
      ← Nat.mul_assoc (8 * (bindSlope + 1)), ← Nat.mul_assoc (8 * (bindSlope + 1)),
      Nat.mul_comm (8 * (bindSlope + 1)) numRows,
      Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe : (bindSlope + 1) *
      (8 * ((numRows * compiled.circuit.inlined.program.functions.length) *
        (compiled.circuit.inlined.maxExpandDepth + 1))) ≤ rowCap * slopeCap := by
    rw [hlinEq]
    exact Nat.mul_le_mul hrows hSlopeCap
  omega

/-- Specialized `minFuel ≥ 2 ^ 55` discharge lemma for the `InlineFuse` clock bound (`H4` + `H6`).

Scope note (`A1b-11`): `hSlopeCap` is purely static, whereas `hSlackCap` depends on the trace ROM
via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely
static when `ptrSlope = 0`). For circuits whose fused slope exceeds `2^15`, use the parametric
`ixvmInlineFuseClockBound_le_of_rowCap`. -/
theorem ixvmInlineFuseClockBound_le_two_pow_55 {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM G) {u32D numRows bindSlope bindSlack ptrSlope ptrSlack minFuel : Nat}
    (hrows : numRows ≤ 2 ^ 39)
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ixvmInlineFuseClockBound compiled rom u32D numRows bindSlope bindSlack ptrSlope ptrSlack ≤
      minFuel :=
  ixvmInlineFuseClockBound_le_of_rowCap compiled rom hrows hSlopeCap hSlackCap
    (Nat.le_trans (by decide : 2 ^ 39 * 2 ^ 15 + 2 ^ 54 ≤ 2 ^ 55) hminFuel)

/-- **Primary Goldilocks End-to-End `ixvmC_sound` Theorem (Call-Depth-Relative Bounds & ROM Pigeonhole):**
Given an accepted Goldilocks grouped depth-checked circuit trace for `Prog::<entryName>(d0..d15)`
under:
- Certified `Aiur.Optimized.ModulesArtifact prepared` + `Physical.Prepared.DepthCertified`
  (`rows.length ≤ 2^39`, `cfg.bits ≤ 24`),
- Structured-parameter entry wrapper (`ParamsEntrySound`, `IxVMIOWorld`, `ParamsReadersWorld`),
- `BigNat` lowering (`BigLoweredWorld`, `paramsBigRepClean`), call-depth-relative precompile
  contracts (`BigBoundSoundRelative`), and constructor-depth-relative `ptrEq` wrapper budgets
  (`BigPtrEqClockBudgetRelative`, discharged on the trace heap via ROM pigeonhole
  `romValDepthBound (decodedTraceROM compiled rom)`),
- Multi-pass `Fir` optimization chain (`FirPassCompose.FirChain`) with arithmetic clock budget
  `ixvmGroupedClockBound compiled rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel`
  (no universal `hclock` and no uniform `B`),
- Front-end recheck (`IxCC.Recheck.runFir`) and parametric translator agreement (`CD3RootAgreement`),

there exists a structured parameter witness `p : ParamsEntry.VerifyParams` satisfying
`IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)`. -/
theorem ixvmC_sound (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue G),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_backward_big_bound_firChain_bounded hc fieldCompatible64_goldilocks
      lw hbc hix hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hbud hBound hEmpty
      hcap (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  obtain ⟨hdEq, hdLt'⟩ := addr64_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncAddr64Args (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Parametric Row-Cap Corollary of `ixvmC_sound` (`H6` / `A1b-5`):**
Automatically discharges `hfuel` for ANY `(rowCap, slopeCap, slackCap)` with `rowCap ≤ 2 ^ 39`
and `rowCap * slopeCap + slackCap ≤ minFuel`, removing the hardcoded `2^15` slope bottleneck.

Scope note (`A1b-11`): `hSlopeCap` is purely static (compile-time); `hSlackCap` depends on the
trace ROM via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0`, and is
purely static when `ptrSlope = 0`. -/
theorem ixvmC_sound_of_rowCap (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap : Nat}
    (hrows : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside (hrows.trans hRowCapLe39) checked arguments decoded
    hbud hBound hEmpty
    (ixvmGroupedClockBound_le_of_rowCap compiled rom hrows hSlopeCap hSlackCap hBudget)

/-- **Specialized `minFuel ≥ 2 ^ 55` Corollary of `ixvmC_sound` (`H6`):**
Discharges `hfuel` from `rows.length ≤ 2 ^ 39` when `2 ^ 55 ≤ minFuel`, the static slope cap
`≤ 2^15` holds, and `hSlackCap ≤ 2^54` holds (note `A1b-11`: `hSlackCap` depends on the trace ROM
via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0`, and is purely static
when `ptrSlope = 0`). For larger circuit slopes, use `ixvmC_sound_of_rowCap`. -/
theorem ixvmC_sound_of_minFuel55 (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hSlopeCap : (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * compiled.circuit.inlined.maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud hBound hEmpty
    (ixvmGroupedClockBound_le_two_pow_55 compiled rom hrows hminFuel hSlopeCap hSlackCap)

/-- Extract the certified `ModulesArtifact prepared` directly from a successful
`Aiur.Trace.compileAndReplayParCertified` run (without accepting a free `compiled` argument,
closing `A1-12`). -/
def compiledOfCertified {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (compCfg : Aiur.Optimized.Config) (perChipDegreeBudget : Bool)
    (logBlowup extDegree : Nat) (isZk : Bool)
    (hcomp : (Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true) :
    Aiur.Optimized.ModulesArtifact prepared :=
  match h : Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk with
  | .ok res => res.1
  | .error _ => False.elim (by simp [h, Except.isOk, Except.toBool] at hcomp)

/-- Every successful `compileAndReplayParCertified` run produces `compiledOfCertified`, whose
circuit satisfies `ArtifactValid` and matches the `.ok` output triple. -/
theorem compiledOfCertified_spec {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (compCfg : Aiur.Optimized.Config) (perChipDegreeBudget : Bool)
    (logBlowup extDegree : Nat) (isZk : Bool)
    (hcomp : (Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true) :
    let compiled := compiledOfCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program prepared.entries
        compiled.circuit.artifact ∧
      ∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg) := by
  dsimp only [compiledOfCertified]
  split
  · rename_i res hEq
    exact ⟨res.1.circuit.valid, res.2.1, res.2.2, by simpa using hEq⟩
  · rename_i _ hEq
    simp [hEq, Except.isOk, Except.toBool] at hcomp

/-- **Certified Per-Chip Compilation (`Aiur.Trace.compileAndReplayParCertified`) Headline (`A1-12`):**
Genuinely constructs `compiled := compiledOfCertified ... hcomp` directly from
`hcomp : (Aiur.Trace.compileAndReplayParCertified ...).isOk = true` (no free `compiled`
argument!), certifying `ArtifactValid` on the compiled circuit and delivering the full
`ixvmC_sound` conclusion. -/
theorem ixvmC_sound_of_compileAndReplayParCertified (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
      ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
        ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums =
      some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    let compiled := compiledOfCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, hEqOk⟩ := compiledOfCertified_spec prepared compCfg perChipDegreeBudget
    logBlowup extDegree isZk hcomp
  exact ⟨hValid, hEqOk,
    ixvmC_sound V hc prepared lw hbc hix
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc
      hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows
      checked arguments decoded hbud hBound hEmpty hfuel⟩

/-- **Depth-Bounded Fused & Pruned `InlineFuse` End-to-End `ixvmC_sound_inlineFuse` Theorem (`H4` + `H5`):**
Completely eliminates the unsatisfiable universal `hclock` hypothesis by composing
`prepared_depth_grouped_activated_heap_sound_bounded_cells`,
`InlineFuseDriverBridge.inlineFuse_driver_entry_backward_bounded` (`U32WorldSpecBounded`),
`BigBoundSoundRelative`, `BigPtrEqClockBudgetRelative` + ROM pigeonhole `romValDepthBound`,
`FirChain`, `StructuredFront`, `CD3RootAgreement`, and `IxVM.Soundness` under the arithmetic
`hfuel` bound `ixvmInlineFuseClockBound ... ≤ minFuel`. -/
theorem ixvmC_sound_inlineFuse (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue G),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_inlineFuse_big_bound_firChain fieldCompatible64_goldilocks hc hlow hbc hRunTier
      hRunSub hKp hix hdrv spec0 hfun hsz hplan hexp0 desc hdesc hclean hEntryMem
      hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hcap
      (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  obtain ⟨hdEq, hdLt'⟩ := addr64_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncAddr64Args (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Parametric Row-Cap Corollary of `ixvmC_sound_inlineFuse` (`H4` + `H5` + `H6` / `A1b-5`):**
Discharges `hfuel` for any `(rowCap, slopeCap, slackCap)` with `rowCap ≤ 2 ^ 39` and
`rowCap * slopeCap + slackCap ≤ minFuel`, removing the hardcoded `2^15` slope bottleneck.

Scope note (`A1b-11`): `hSlopeCap` is purely static (compile-time); `hSlackCap` depends on the
trace ROM via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0`, and is
purely static when `ptrSlope = 0`. -/
theorem ixvmC_sound_inlineFuse_of_rowCap (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_inlineFuse V hc prepared hlow hbc hRunTier hRunSub hKp hix hdrv spec0 compiled
    physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc
    hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc hexpFront hCD3
    valid signed rooted outside (bound.trans hRowCapLe39) checked arguments decoded
    (ixvmInlineFuseClockBound_le_of_rowCap compiled rom bound hSlopeCap hSlackCap hBudget)

/-- **Specialized `minFuel ≥ 2 ^ 55` Corollary of `ixvmC_sound_inlineFuse` (`H4` + `H5` + `H6`).**
Scope note (`A1b-11`): `hSlopeCap` is purely static, whereas `hSlackCap` depends on the trace ROM
via `romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely static
when `ptrSlope = 0`). For larger fused circuit slopes, use `ixvmC_sound_inlineFuse_of_rowCap`. -/
theorem ixvmC_sound_inlineFuse_of_minFuel55 (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_inlineFuse V hc prepared hlow hbc hRunTier hRunSub hKp hix hdrv spec0 compiled
    physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc
    hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc hexpFront hCD3
    valid signed rooted outside bound checked arguments decoded
    (ixvmInlineFuseClockBound_le_two_pow_55 compiled rom bound hminFuel hSlopeCap hSlackCap)

/-- **Depth-Bounded Fused & Pruned `InlineFuse` Headline with Wrapper Exemption (`A1-7` + `H4` + `H5`):**
Same as `ixvmC_sound_inlineFuse`, exempting outer non-`"Prog::"`, non-`"IxVMIO::"` wrapper names
in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem ixvmC_sound_inlineFuse_except (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalBnd
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue G),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_inlineFuse_except_big_bound_firChain fieldCompatible64_goldilocks hc hlow hbc
      hRunTier hRunSub hKp hix hskipIO hdrv spec0 hfun hsz hplan hexp0 desc hdesc hclean
      hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hcap
      (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  obtain ⟨hdEq, hdLt'⟩ := addr64_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncAddr64Args (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Parametric Row-Cap Corollary of `ixvmC_sound_inlineFuse_except` (`A1-7` + `H4` + `H5` + `H6` / `A1b-5`).**
Scope note (`A1b-11`): `hSlopeCap` is purely static; `hSlackCap` depends on the trace ROM via
`romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely static
when `ptrSlope = 0`). -/
theorem ixvmC_sound_inlineFuse_except_of_rowCap (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_inlineFuse_except V hc prepared hlow hbc hRunTier hRunSub hKp hix hskipIO hdrv spec0
    compiled physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc
    hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc hexpFront
    hCD3 valid signed rooted outside (bound.trans hRowCapLe39) checked arguments decoded
    (ixvmInlineFuseClockBound_le_of_rowCap compiled rom bound hSlopeCap hSlackCap hBudget)

/-- **Specialized `minFuel ≥ 2 ^ 55` Corollary of `ixvmC_sound_inlineFuse_except` (`A1-7` + `H4` + `H5` + `H6`).**
Scope note (`A1b-11`): `hSlopeCap` is purely static; `hSlackCap` depends on the trace ROM via
`romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely static
when `ptrSlope = 0`). -/
theorem ixvmC_sound_inlineFuse_except_of_minFuel55 (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hminFuel : 2 ^ 55 ≤ minFuel)
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ 2 ^ 15)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      2 ^ 54) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_inlineFuse_except V hc prepared hlow hbc hRunTier hRunSub hKp hix hskipIO hdrv spec0
    compiled physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc
    hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc hexpFront
    hCD3 valid signed rooted outside bound checked arguments decoded
    (ixvmInlineFuseClockBound_le_two_pow_55 compiled rom bound hminFuel hSlopeCap hSlackCap)

/-- **Aliased Canonical Entry (`IxVM::verify_claim`) `InlineFuse` Headline (`A1b-8` + `A1-7` + `H4` + `H5`):**
Lifts an accepted grouped depth-checked circuit trace whose selected entry is an external
passthrough alias wrapper `entry.resolved.name` (such as `"IxVM::verify_claim"` emitted by
`CompressionIntrinsics.aliasEntry ... (some "IxVM::verify_claim") false`, exempted in `skip`)
forwarding `paramsEntryParamNames` directly to `Prog::<entryName>` without requiring
`entry.resolved.name = qualified entryName`. Peels the single alias call via `evalFnN_alias_step`
and preserves the exact `ixvmInlineFuseClockBound` budget. -/
theorem ixvmC_sound_inlineFuse_except_alias (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    evalFnN_alias_step (by decide : paramsEntryParamNames.Nodup) hAlias
      (EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue G),
      (bigFast P4 cert).isPtrData dId = true →
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr => btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_inlineFuse_except_big_bound_firChain fieldCompatible64_goldilocks hc hlow hbc
      hRunTier hRunSub hKp hix hskipIO hdrv spec0 hfun hsz hplan hexp0 desc hdesc hclean
      hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hcap
      (EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry) hfuel
  obtain ⟨hdEq, hdLt'⟩ := addr64_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncAddr64Args (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Stage-A Zero-Copy `Bytes::Stream` Aliased Canonical Entry (`IxVM::verify_claim`)
`InlineFuse` Headline (`+0` depth slack, `+0` ROM slack):**
Lifts an accepted grouped depth-checked circuit trace whose entry is the canonical passthrough
alias `"IxVM::verify_claim"` forwarding to `Prog::<entryName>` (`paramsEntryStreamFn`) through
`evalFnN_alias_step`, `paramsEntryStream_inlineFuse_except_big_bound_firChain`, and
`StreamElimBridge.btvr_firValCtorDepth_le_romValDepthBound_of_shadow` with the **identical**
`ixvmInlineFuseClockBound` (`8` slope & `15 * u32D + 22` slack). -/
theorem ixvmC_sound_inlineFuse_except_alias_stream (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {closed extSet subNames : List String}
    {retCert : List (String × StreamElimBridge.RetSafety)}
    {f13Spec? : Option StreamElimBridge.F13StageASpec}
    {stageBSpecs : List StreamElimStageB.StageBSpec}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hb3 : Blake3Spec.checkBlake3World prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hRunSubStream : ∀ g ∈ lpOrig.program.functions,
      g.name ∉ (bindings.map Prod.fst).map funName →
      CompressionIntrinsics.rewriteByteListFn desc.byteListDesc g ∈ lpRun.program.functions)
    (hDescEnums : StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc = true)
    (hRootSig : StreamElimBridge.checkRootStreamSig lpOrig desc
      ((bindings.map Prod.fst).map funName) (funName root) = true)
    (hBridgeChk : StreamElimStageB.checkStreamElimStageABBridge prepared.environment.source skip lpOrig
      lpRun.program.functions desc.byteListDesc ((bindings.map Prod.fst).map funName)
      closed extSet subNames retCert f13Spec? stageBSpecs = true)
    (hEntryMem : paramsEntryStreamFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesStreamFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsStreamFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (StreamElimStageB.virtualOrigWorldAB
          (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc ((bindings.map Prod.fst).map funName) f13Spec? stageBSpecs)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    prepared_depth_grouped_activated_heap_sound_bounded_cells prepared compiled physical
      certified bits groupPlan activated selected valid signed rooted outside bound
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    evalFnN_alias_step (by decide : paramsEntryParamNames.Nodup) hAlias
      (EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (hOrig' : Heap G), StreamElimBridge.ShadowHeap desc.byteListDesc heap hOrig' →
      ∀ (dId : Nat) (v : Fir.Val) (w : SourceValue G),
        (bigFast P4 cert).isPtrData dId = true →
        BTVR P4 cert bigPlan (bigFast P4 cert) hOrig' (.base (.data dId)) v w →
        firValCtorDepth v ≤ romValDepthBound (decodedTraceROM compiled rom) :=
    fun _ hsh _ _ _ hptr hbtvr =>
      StreamElimBridge.btvr_firValCtorDepth_le_romValDepthBound_of_shadow
        hromValid hcells hsh hptr hbtvr
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntryStream_inlineFuse_except_big_bound_firChain fieldCompatible64_goldilocks hc hlow hbc
      hRunTier hKp hb3 hix hskipIO hdrv spec0 hfun hsz hplan hexp0 desc hdesc hclean
      hRunSubStream hDescEnums hRootSig hBridgeChk hEntryMem hR2 hR3 hR4 hR5 hR6
      hbud hBound hEmpty hcap (EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry) hfuel
  obtain ⟨hdEq, hdLt'⟩ := addr64_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncAddr64Args (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Parametric Row-Cap Corollary of `ixvmC_sound_inlineFuse_except_alias` (`A1b-8` + `A1b-5` + `H6`).**
Scope note (`A1b-11`): `hSlopeCap` is purely static; `hSlackCap` depends on the trace ROM via
`romValDepthBound (decodedTraceROM compiled rom)` whenever `ptrSlope > 0` (and is purely static
when `ptrSlope = 0`). -/
theorem ixvmC_sound_inlineFuse_except_alias_of_rowCap (V : Type w) [Ix.Kernel.SetTheory V]
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack rowCap slopeCap slackCap : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ rowCap)
    (hRowCapLe39 : rowCap ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hSlopeCap : 8 * (bindSlope + 1) * compiled.circuit.inlined.program.functions.length *
      (compiled.circuit.inlined.maxExpandDepth + 1) ≤ slopeCap)
    (hSlackCap : (bindSlope + 1) * (8 * compiled.circuit.inlined.maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
      slackCap)
    (hBudget : rowCap * slopeCap + slackCap ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  ixvmC_sound_inlineFuse_except_alias V hc prepared hlow hbc hRunTier hRunSub hKp hix hskipIO hdrv
    spec0 compiled physical certified bits groupPlan activated selected hAlias hfun hsz hplan hexp0
    desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside (bound.trans hRowCapLe39) checked arguments decoded
    (ixvmInlineFuseClockBound_le_of_rowCap compiled rom bound hSlopeCap hSlackCap hBudget)

/-- **Run-Scoped Consumer Reference-Claim Soundness (`ixvmC_sound_consumer_ref_of_conclusion`, `S3`/`A2-F5`):**
Given consumer reference claim bytes `refClaim : ByteArray` whose BLAKE3 digest words equal
`goldilocksAddr64 d0..d15` and any `IxVMKernelConclusion V p (goldilocksAddr64 d0..d15)`,
concludes BOTH `IxVMKernelConclusion V p (goldilocksAddr64 d0..d15)` (holding on `p` in
both branches!) AND that EITHER `p` itself exhibits an explicit BLAKE3 collision against
`refClaim` (`CollidesWith (toPureVerifyParams p) refClaim`) OR `p.claim` equals `refClaim`
byte-for-byte. -/
theorem ixvmC_sound_consumer_ref_of_conclusion (V : Type w) [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {refClaim : ByteArray}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) =
      goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hConc : IxVMKernelConclusion V p
      (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) :
    IxVMKernelConclusion V p
      (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
      (CollidesWith (toPureVerifyParams p) refClaim ∨
        IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = refClaim) := by
  have hhash : IxCCAiur.IxVM.b2m16PureAddr64 (toPureVerifyParams p).claim =
      IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) :=
    hConc.2.2.2.2.2.1.trans hRef.symm
  rcases claim_eq_or_collides hhash with hEq | hCol
  · exact ⟨hConc, Or.inr hEq⟩
  · exact ⟨hConc, Or.inl hCol⟩

/-- **End-to-End Run-Scoped Consumer Reference-Claim Soundness (`ixvmC_sound_consumer_ref`, `S3`/`A2-F5`):**
Composes `ixvmC_sound` directly with consumer reference claim bytes `refClaim : ByteArray`:
from an accepted Goldilocks circuit proof on `d0..d15` matching `Address.blake3Pure refClaim`,
yields the concrete witness `p` extracted from the trace such that `IxVMKernelConclusion V p d`
(including `verify (toPureVerifyParams p) d = 1` and `b2m16PureAddr64 p'.claim = d`) holds in
BOTH branches, and EITHER `CollidesWith (toPureVerifyParams p) refClaim` (a collision specifically
between what the accepted run hashed and `refClaim`) OR `byteArrayOfByteList p'.claim = refClaim`. -/
theorem ixvmC_sound_consumer_ref (V : Type w) [Ix.Kernel.SetTheory V]
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim : ByteArray}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure refClaim) =
      goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksAddr64 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
      (CollidesWith (toPureVerifyParams p) refClaim ∨
        IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = refClaim) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel
  exact ⟨p, ixvmC_sound_consumer_ref_of_conclusion V hRef hConc⟩

/-! ## Section 6: Multi-Leaf Partition Gluing, Compiled-Leaf Aggregation & Non-Vacuity -/

/-- **Multi-Leaf Partition Gluing Corollary (`ixvmC_partition_glued_sound`):**
Every completed multi-leaf `Ix.Kernel.PartitionSchedule` over anonymous kernel environments
yields a verified set-theoretic model `EnvModelT V .verified X`, `Nonempty (Ix.Kernel.Model V X)`,
global semantic consistency (`Ix.Kernel.Consistent X`, no `False`, no `Empty`), and per-leaf
`False` and `Empty` consistency in every set theory `V`. -/
theorem ixvmC_partition_glued_sound (V : Type w) [Ix.Kernel.SetTheory V] {n : Nat}
    {leafEnvs : Fin n → Ix.Kernel.Env .anon} {X : Ix.Kernel.Env .anon}
    (hsched : Ix.Kernel.PartitionSchedule n leafEnvs X) :
    Ix.Kernel.Model.EnvModelT V .verified X ∧
    Nonempty (Ix.Kernel.Model V X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
    (∀ (k : Fin n) (name : Ix.Kernel.Key .anon) (c : Ix.Kernel.ConstantInfo .anon),
      (leafEnvs k).find? name = some c →
      c.toConstantVal.type = .const Ix.Kernel.falseName [] → False) ∧
    (∀ (k : Fin n) (name : Ix.Kernel.Key .anon) (c : Ix.Kernel.ConstantInfo .anon),
      (leafEnvs k).find? name = some c →
      c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) :=
  ⟨(Ix.Kernel.partition_fold_envModelT V hsched).1,
   Ix.Kernel.partition_glued_model_sound V hsched,
   Ix.Kernel.partition_no_proof_of_False V hsched,
   Ix.Kernel.partition_no_proof_of_Empty V hsched,
   fun k _ _ hf hty => Ix.Kernel.partition_leaf_no_proof_of_False V hsched k hf hty,
   fun k _ _ hf hty => Ix.Kernel.partition_leaf_no_proof_of_Empty V hsched k hf hty⟩

/-- **Accepted Compiled-`IxVM` Leaf Run Witness (`IxVMLeafRunOk`, `S3`/`A3-F1`):**
Pins `hashedBlobs` directly to the decoded prover-supplied byte blobs
`suppliedBlobBytes (toPureVerifyParams p)` of a witness `p` whose pure verifier
`IxCCAiur.IxVM.verify` accepts on `claimDigest`. Holds in BOTH the collision branch and the
model branch of `CompiledLeafSound`, ruling out vacuous/unscoped collisions. -/
def IxVMLeafRunOk (V : Type w) [Ix.Kernel.SetTheory V]
    (claimDigest : Address) (hashedBlobs : List ByteArray) : Prop :=
  ∃ p : ParamsEntry.VerifyParams,
    hashedBlobs = suppliedBlobBytes (toPureVerifyParams p) ∧
    IxVMKernelConclusion V p (IxCCAiur.IxVM.WireLift.addr64OfAddress claimDigest)

/-- **Compiled-Leaf Verdict (`IxVMLeafVerdict`):**
Semantic verdict delivered by an accepted compiled `IxVM` leaf proof on
`(claimDigest, claimBytes, claim, hashedBlobs)`: there exists a structured parameter witness `p`
whose supplied byte blobs equal `hashedBlobs`, whose pure claim bytes equal `claimBytes`
verbatim, decoding to `claim`, and satisfying `IxVMKernelConclusion V p (addr64OfAddress claimDigest)`
in set theory `V`. -/
def IxVMLeafVerdict (V : Type w) [Ix.Kernel.SetTheory V]
    (claimDigest : Address) (claimBytes : ByteArray) (claim : Ix.Claim)
    (hashedBlobs : List ByteArray) : Prop :=
  ∃ p : ParamsEntry.VerifyParams,
    hashedBlobs = suppliedBlobBytes (toPureVerifyParams p) ∧
    IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = claimBytes ∧
    Ix.Claim.de claimBytes = .ok claim ∧
    IxVMKernelConclusion V p (IxCCAiur.IxVM.WireLift.addr64OfAddress claimDigest)

/-- **Compiled-Leaf Circuit Extraction Witness (`CompiledLeafCircuitWitness`):**
Abstracts the STARK verifier-to-`groupPlan.checkMemo` extraction step for a compiled leaf
system `cfg`: any accepted leaf proof on a 64-byte `claimDigest` yields a circuit trace
satisfying the exact hypotheses of `ixvmC_sound` at `addressToGoldilocksWords claimDigest`
(including the call-depth-relative arithmetic fuel condition `ixvmGroupedClockBound ... ≤ minFuel`). -/
structure CompiledLeafCircuitWitness
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (minFuel : Nat)
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances)
    (bindSlope bindSlack ptrSlope ptrSlack : Nat) : Prop where
  extract : ∀ (claimDigest : Address),
    claimDigest.hash.size = 64 →
    Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg claimDigest →
    let ws := addressToGoldilocksWords claimDigest
    ∃ (rom : Aiur.WidthROM G)
      (wires : List (Aiur.WireValue G)) (output : Aiur.WireValue G)
      (rootMsg : Aiur.Circuit.Message G) (rows : List (Aiur.Circuit.WeightedRow G)),
      rom.Valid ∧
      Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
      Aiur.Optimized.Depth.erase dcfg rootMsg =
        Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
      rootMsg.channel ∉ dcfg.names ∧
      rows.length ≤ 2 ^ 39 ∧
      groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok () ∧
      Aiur.DecodesValues compiled.specialized.program.enums wires
        (Aiur.entryValues ([ws 0, ws 1, ws 2, ws 3, ws 4, ws 5, ws 6, ws 7,
          ws 8, ws 9, ws 10, ws 11, ws 12, ws 13, ws 14, ws 15].map Aiur.Value.field)) ∧
      output.decode compiled.specialized.program.enums = some (.tuple []) ∧
      ixvmGroupedClockBound compiled rom rows.length
        bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel

/-- **Run-Scoped Compiled-Leaf Soundness Instantiation (`compiledLeafSound_of_ixvmC`, `S3`/`A3-F1`):**
Instantiates `Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound cfg (IxVMLeafRunOk V) (IxVMLeafVerdict V)`
directly from `ixvmC_sound` and `CompiledLeafCircuitWitness`: every collision escape is strictly a
`RunHashedCollision` over the concrete `suppliedBlobBytes (toPureVerifyParams p)` hashed by the
accepted run (no global `Blake3Collision`). -/
theorem compiledLeafSound_of_ixvmC (V : Type w) [Ix.Kernel.SetTheory V]
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound cfg (IxVMLeafRunOk V) (IxVMLeafVerdict V) where
  sound := by
    intro claimDigest claimBytes claim hAcc hHash hDe
    have hszDig : claimDigest.hash.size = 64 := by
      rw [← hHash]
      exact Address.b2m16Pure_size claimBytes
    obtain ⟨rom, wires, output, rootMsg, rows, hValid, hSigned, hRooted, hOut,
      hRows, hChk, hArgs, hDec, hFuel⟩ := hExt.extract claimDigest hszDig hAcc
    obtain ⟨p, hConc⟩ := ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits
      groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 hValid hSigned hRooted hOut hRows hChk hArgs hDec hbud
      hBound hEmpty hFuel
    have hDigEq := goldilocksAddr64_addressToGoldilocksWords hszDig
    rw [hDigEq] at hConc
    have hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure claimBytes) =
        IxCCAiur.IxVM.WireLift.addr64OfAddress claimDigest :=
      congrArg IxCCAiur.IxVM.WireLift.addr64OfAddress hHash
    have hClaimHash : IxCCAiur.IxVM.b2m16PureAddr64 (toPureVerifyParams p).claim =
        IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure claimBytes) :=
      hConc.2.2.2.2.2.1.trans hRef.symm
    refine ⟨suppliedBlobBytes (toPureVerifyParams p), ⟨p, rfl, hConc⟩, ?_⟩
    rcases claim_eq_or_collides hClaimHash with hEq | hCol
    · exact Or.inr ⟨p, rfl, hEq, hDe, hConc⟩
    · exact Or.inl (runHashedCollision_of_collidesWith hCol)

/-- **Aggregated Sharded Compiled-Leaf Root → Concrete `SeedStoredAt` & Set-Theoretic Model (`S3`/`A3-F1/F2/F8`):**
Directly composes `compiledLeafSound_of_ixvmC` with
`Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model` over a
`CompiledClosedPartition` (with `seeds`/`asms` tied to `e.claim` and `view` via `ShardClaimSeeds`/
`ShardClaimAssumptions`) and `CompiledPartitionCoherence`: extracts accepted leaf run blob
witnesses (`IxVMLeafRunOk V` holding in BOTH branches) and discharges either a run/view-scoped
collision `RunOrViewCollision view` over those exact hashed blobs or a concrete role table `tRole`
and kernel environment `env` storing every seed in `S` via `SeedStoredAt` with
`Nonempty (Ix.Kernel.Model V env)` and `Ix.Kernel.Consistent env`. -/
theorem ixvmC_aggregated_root_sharded_model (V : Type w) [Ix.Kernel.SetTheory V]
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address
      Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode Address} (hDis : mode.isBindingDischarged = true)
    {b : Address} {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry} {S : Address → Prop}
    (hPart : Ix.Cert.Aggr.CompiledLeaf.CompiledClosedPartition cfg b assumed view entries)
    (hCoh : Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{w}
      (IxVMLeafVerdict V) b assumed view entries)
    (hS : ∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      IxVMLeafRunOk V (Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => IxVMLeafRunOk V e.claimDigest blobs) entries entryBlobs ∧
      (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
            (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model V env) ∧
          Ix.Kernel.Consistent env)) :=
  Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model V hDis
    (compiledLeafSound_of_ixvmC V hc prepared lw hbc hix compiled physical certified bits
      groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 hbud hBound hEmpty hExt)
    hPart hCoh hS t

private theorem shardLeafInputs_of_runOk (V : Type w) [Ix.Kernel.SetTheory V] {b : Address}
    {shardSpecs : List (ByteArray × Ix.Claim)}
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs) :
    ∃ shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput,
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      (∀ s ∈ shards,
        IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk s.params ∧
        Ix.Claim.de s.claimBytes = .ok s.claim ∧
        IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b s.claim ∧
        (let d := IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure s.claimBytes)
         IxCCAiur.IxVM.verify s.params
           d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
           d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) ∧
        ∃ ps : ParamsEntry.VerifyParams,
          s.params = toPureVerifyParams ps ∧
          IxVMKernelConclusion V ps
            (IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure s.claimBytes))) := by
  induction shardSpecs with
  | nil =>
    exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    rcases hd with ⟨cb, cl⟩
    obtain ⟨hDe, hScope, _, pHd, _, hConcHd⟩ := hShards (cb, cl) List.mem_cons_self
    dsimp only at hDe hScope hConcHd
    obtain ⟨shardsTl, hMapTl, hAllTl⟩ :=
      ih (fun pr hmem => hShards pr (List.mem_cons_of_mem (cb, cl) hmem))
    let sHd : IxCCAiur.IxVM.PartitionGlue.ShardLeafInput :=
      { params := toPureVerifyParams pHd, claimBytes := cb, claim := cl }
    refine ⟨sHd :: shardsTl, by simp only [List.map_cons, sHd, hMapTl], ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · dsimp only [sHd]
      exact ⟨paramsByteListOk_toPureVerifyParams pHd, hDe, hScope,
        hConcHd.2.2.2.2.1, pHd, rfl, hConcHd⟩
    · exact hAllTl s hmem

/-- **Real Closed-Ordered Partition Gluing from Accepted `IxVMLeafRunOk` Witnesses (`S2`/`A3-F3`):**
Constructs `PartitionGlue.VerifiedPartition` directly from accepted `IxVMLeafRunOk V` binding and
shard witnesses and invokes `PartitionGlue.gluePartition_discharges_coherence`: yields either a
strictly run-scoped `PartitionGlue.HashedCollision` over the finite partition pool or a unified
glued kernel environment `X_final` with `allRolesBoundB rtB = true`, universal models across EVERY
`SetTheory W` (universe `u`), `Ix.Kernel.Consistent X_final`, no `Empty`, `X_final.consts ≠ []`
(whenever `shardSpecs ≠ []`), and concrete non-vacuous `PartitionSeedCovered` coverage of every
claimed seed of every shard. -/
theorem ixvmC_partition_glued_of_runOk (V : Type w) [Ix.Kernel.SetTheory V]
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b))
    (hBindRun : ∃ bindBlobs, IxVMLeafRunOk V (Address.blake3Pure bindRef) bindBlobs)
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs)
    (hCoh : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent V pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind
        (IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps
          (IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List IxCCAiur.IxVM.Wire.Addr64),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.addr64OfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) := by
  obtain ⟨_, pBind, _, hConcBind⟩ := hBindRun
  obtain ⟨shards, hMapEq, hShardFacts⟩ := shardLeafInputs_of_runOk V hShards
  have hVerPart :
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition (toPureVerifyParams pBind) bindRef b shards :=
    { bindOk := paramsByteListOk_toPureVerifyParams pBind
      bindDe := hBindDe
      bindVer := hConcBind.2.2.2.2.1
      shardsValid := fun s hs =>
        let ⟨hok, hde, hsc, hver, _⟩ := hShardFacts s hs
        ⟨hok, hde, hsc, hver⟩ }
  have hGlue :=
    IxCCAiur.IxVM.PartitionGlue.gluePartition_discharges_coherence.{w, u} V hVerPart
      (hCoh (toPureVerifyParams pBind) shards hMapEq hVerPart)
  refine ⟨pBind, shards, hMapEq, hConcBind, fun s hs => (hShardFacts s hs).2.2.2.2, ?_⟩
  rcases hGlue with hCol | ⟨rtB, sts, X_final, hAllRoles, hUniv, hCons, hNoEmpty, hNe, hCov⟩
  · exact Or.inl hCol
  · refine Or.inr ⟨rtB, sts, X_final, hAllRoles, hUniv, hCons, hNoEmpty, ?_, hCov⟩
    intro hneSpecs
    apply hNe
    intro hNil
    rw [hNil, List.map_nil] at hMapEq
    exact hneSpecs hMapEq.symm

/-- **End-to-End Compiled-Circuit Closed-Ordered Partition Gluing (`ixvmC_compiled_partition_glued_sound`, `S2`/`A3-F3`):**
Composes `compiledLeafSound_of_ixvmC` (via `ixvmC_sound` + `CompiledLeafCircuitWitness`) directly
with `PartitionGlue.gluePartition_discharges_coherence` without any abstract
`CompiledPartitionCoherence` assumption: from accepted compiled-circuit leaf proofs on `bindRef`
and an ordered list of in-scope `Check`/`CheckEnv` shard claims `shardSpecs` satisfying
`PartitionOrderedCoherent V`, constructs `PartitionGlue.VerifiedPartition` and yields either a
run-scoped `PartitionGlue.HashedCollision` over the finite partition pool or a unified glued
kernel environment `X_final` admitting `Ix.Kernel.Model W X_final` in EVERY `SetTheory W`
(universe `u`), `Ix.Kernel.Consistent X_final`, no `Empty`, `X_final.consts ≠ []` (whenever
`shardSpecs ≠ []`), and concrete non-vacuous `PartitionSeedCovered` coverage of every claimed seed. -/
theorem ixvmC_compiled_partition_glued_sound (V : Type w) [Ix.Kernel.SetTheory V]
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b))
    (hBindAcc : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure bindRef))
    (hShardsAcc : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure pr.1))
    (hCoh : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent V pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind
        (IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps
          (IxCCAiur.IxVM.WireLift.addr64OfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List IxCCAiur.IxVM.Wire.Addr64),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.addr64OfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) := by
  have hLeafSound := compiledLeafSound_of_ixvmC V hc prepared lw hbc hix compiled physical
    certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean
    hentry hreaders hFront hP0 hsrc hexpFront hCD3 hbud hBound hEmpty hExt
  have hBindRun : ∃ bindBlobs, IxVMLeafRunOk V (Address.blake3Pure bindRef) bindBlobs := by
    obtain ⟨blobs, hRun, _⟩ := hLeafSound.sound (Address.blake3Pure bindRef) bindRef _
      hBindAcc rfl hBindDe
    exact ⟨blobs, hRun⟩
  have hShardsRun : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs := by
    intro pr hpr
    obtain ⟨hDe, hSc, hAcc⟩ := hShardsAcc pr hpr
    obtain ⟨blobs, hRun, _⟩ := hLeafSound.sound (Address.blake3Pure pr.1) pr.1 pr.2 hAcc rfl hDe
    exact ⟨hDe, hSc, blobs, hRun⟩
  exact ixvmC_partition_glued_of_runOk.{w, u} V hBindDe hBindRun hShardsRun hCoh

/-- **IxCK Native-Rule 108-Role Specification Satisfiability Witness (`ixvmC_binding_108_nonvacuous`):**
Re-exports `Ix.Kernel.Binding.binding_108_witness V`: a synthetic-address witness demonstrating
that the reference `Ix.Kernel.Binding` specification (108-role `RoleTable` + `IxCK` kernel
environment admitting `Ix.Kernel.Model V env`, `Ix.Kernel.Consistent env`, `BaseKit`,
`strLitSupported`, `Shapes`, and `PrimEqnEnv`) is inhabitable in every set theory `V`.

Scope note (`A2-F6` / `R1-5`): this theorem witnesses satisfiability of the reference IxCK
native-rule binding target over synthetic addresses only; it does NOT mention the compiled
verifier or instantiate the compiler/circuit hypotheses of `ixvmC_sound`. -/
theorem ixvmC_binding_108_nonvacuous (V : Type w) [Ix.Kernel.SetTheory V] :
    ∃ (tbl : Ix.Kernel.RoleTable) (ds : List (Ix.Kernel.Declaration .anon))
      (ev : Ix.Kernel.Evidences .anon) (env : Ix.Kernel.Env .anon) (F : Nat),
      tbl.bound.size = 108 ∧
      (∀ r : Ix.Kernel.Role, (tbl.addressOf? r).isSome = true) ∧
      tbl.wireWF = true ∧
      Ix.Kernel.RoleTable.ofBytes tbl.toBytes = some tbl ∧
      tbl.check = .ok () ∧
      Ix.Kernel.checkDeclsSilentAllPre .verified F true ev ds = .ok env ∧
      Nonempty (Ix.Kernel.Model V env) ∧
      Ix.Kernel.Consistent env ∧
      Ix.Kernel.Binding.BaseKit env ∧
      Ix.Kernel.strLitSupported env = true ∧
      Ix.Kernel.Binding.Shapes (· < 77) env ∧
      Ix.Kernel.Binding.PrimEqnEnv env :=
  Ix.Kernel.Binding.binding_108_witness V

/-! ## Section 7: Executable Sanity `#guard`s & Mechanical Axiom Fences -/

#guard (paramsDataIds default).length == 7
#guard (goldilocksAddr64 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) ==
  { lo := { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 }
    hi := { w0 := 8, w1 := 9, w2 := 10, w3 := 11, w4 := 12, w5 := 13, w6 := 14, w7 := 15 } }
#guard (allSuppliedBlobs (toPureVerifyParams default)).length == 1
#guard (suppliedBlobBytes (toPureVerifyParams default)).length == 1

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntry_backward_big_bound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_firChain_bounded

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntry_inlineFuse_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_inlineFuse_big_bound_firChain

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntry_inlineFuse_except_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_inlineFuse_except_big_bound_firChain

/-- info: 'IxCC.AiurBackend.IxVMCertChain.verify_eq_one_of_fir_run_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_fir_run_one

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmKernelConclusion_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_of_verify_eq_one

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_rowCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_rowCap

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_minFuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_minFuel55

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_compileAndReplayParCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_compileAndReplayParCertified

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_of_rowCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_of_rowCap

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_of_minFuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_of_minFuel55

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_of_rowCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_of_rowCap

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_of_minFuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_of_minFuel55

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_alias

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_alias_of_rowCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_alias_of_rowCap

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_consumer_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_consumer_ref

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_partition_glued_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_partition_glued_sound

/-- info: 'IxCC.AiurBackend.IxVMCertChain.compiledLeafSound_of_ixvmC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledLeafSound_of_ixvmC

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_aggregated_root_sharded_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_aggregated_root_sharded_model

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_partition_glued_of_runOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_partition_glued_of_runOk

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_compiled_partition_glued_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_compiled_partition_glued_sound

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_binding_108_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_binding_108_nonvacuous

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsStreamReadersWorld_unfusedWorldExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsStreamReadersWorld_unfusedWorldExcept

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntryStream_inlineFuse_except_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntryStream_inlineFuse_except_big_bound_firChain

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse_except_alias_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_alias_stream

end IxCC.AiurBackend.IxVMCertChain
