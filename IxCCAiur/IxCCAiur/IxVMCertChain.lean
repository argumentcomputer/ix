import Aiur.Trace.Export
import IxCC.Recheck.Proof.StructuredFront
import IxCCAiur.ParamsEntrySound
import IxCCAiur.BigNatChainBridge
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.IxVM.Soundness
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.EvalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Binding.Witness
import Ix.Cert.Aggr.CompiledLeaf

/-! # End-to-End Compiled `IxVM` Soundness Chain (`IxCCAiur.IxVMCertChain`)

Assembles the full end-to-end soundness theorem **`ixvmC_sound`** (and its companions for
certified per-chip compilation, fused & pruned `InlineFuseDriverBridge` circuits, consumer
byte-string collision-or-model verification, multi-leaf partition gluing, compiled-leaf
recursive aggregation, and 108-role `Binding` non-vacuity) composing every layer of the
compiled `IxVM` pipeline:

1. **Structured parameter & byte-list bridges (`toPureVerifyParams`, `CollidesWith`):**
   lossless conversion between `ParamsEntry.VerifyParams` (`List UInt8`) and
   `IxCCAiur.IxVM.VerifyParams` (`Wire.ByteList`), automatic `WireLift.ByteListOk`, exact
   equivalence between `IxCCAiur.IxVM.blake3PureWords` and `Address.blake3Pure`, and
   Goldilocks `ZMod` digest recovery (`d = ⟨d0.val, ..., d7.val⟩`).
2. **Non-empty `BigNatPlan` ↔ `ParamsDesc` bridge (`paramsBigRepClean`, `btvr_of_tvr_closed`):**
   computable check ensuring the 7 `VerifyParams` wrapper types, 8 digest arguments, and `Nat`
   return of `root` stay at their base representations even when `BigNatPlan` is non-empty on
   kernel arithmetic, lifting `ParamsEntry.paramsAndDigest_to_tvrs_valsOk` into `BTVRs` and
   composing `ParamsEntry.paramsEntry_eval_root_N` + `BigNatChainBridge` (`BigBoundSoundBounded`)
   + `FirPassCompose.FirChain` with **zero `hclock` hypothesis**.
3. **Fused & pruned `InlineFuseDriverBridge` composition (`ixvmIOWorld_unfusedWorld`,
   `paramsEntry_inlineFuse_big_bound_firChain`):**
   transfers `WitnessIO.IxVMIOWorld` and `ParamsReadersWorld` onto
   `unfusedWorld sPruned.world lpRun.program.functions` and composes
   `InlineFuseDriverBridge.inlineFuse_driver_entry_backward` + `BigNat` + `BigBoundSound`
   (including `CodecBytesBoundSound` precompiles) + `FirPassCompose.FirChain`.
4. **Parametric translator agreement (`CD3RootAgreement`) & `IxCC.Recheck.StructuredFront`:**
   connects `Fir.run front.fir k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`
   to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0 ... d.w7 = 1` via
   `IxCC.Recheck.verify_of_fir_run_one`.
5. **Top-level end-to-end headlines (`ixvmC_sound`, `ixvmC_sound_of_compileAndReplayParCertified`,
   `ixvmC_sound_inlineFuse`, `ixvmC_sound_consumer_ref`):**
   from a verified Goldilocks Aiur circuit trace (`ModulesArtifact` / `compileAndReplayParCertified`,
   `Physical.Prepared.DepthCertified`, `groupPlan.checkMemo`) all the way to
   `IxCCAiur.IxVM.Soundness.KernelModelBundle V env`, `Nonempty (Ix.Kernel.Model V env)`,
   and `Ix.Kernel.Consistent env` (no `False`, no `Empty`) in every set theory `V`.
6. **Multi-leaf gluing, compiled-leaf recursive aggregation, & non-vacuity:**
   - `ixvmC_partition_glued_sound`: connects `Ix.Kernel.PartitionSchedule` to a glued model and
     global/per-leaf consistency;
   - `compiledLeafSound_of_ixvmC` & `ixvmC_aggregated_root_sharded_model`: instantiates
     `Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound` directly from `ixvmC_sound` and discharges
     `compiledLeaf_aggregated_root_sharded_model`;
   - `ixvmC_binding_108_nonvacuous`: re-exports `Ix.Kernel.Binding.binding_108_witness` as the
     non-vacuity certificate of the 108-role `Binding` target.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

universe w

namespace IxCC.AiurBackend.IxVMCertChain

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
open IxCC.AiurBackend.BoundLink
  (BoundSound BoundLoweredWorld isUserFunSymbol typed_backward_sound_bound)
open IxCC.AiurBackend.WitnessIO
  (IxVMIOWorld WitnessByteContracts streamToDataByteListName streamToDataByteListBody
   streamToDataByteListFn)
open IxCC.AiurBackend.ParamsEntry
  (ParamsDesc ParamsReadersWorld VerifyParams digestToNats digestToFields digestAllLt32
   firEncParams firEncDigestArgs paramsEntryParamNames paramsEntryBody paramsEntryFn
   checkU32Name checkU32Body checkU32Fn
   readDigestName readDigestBody readDigestFn
   readKeyedBytesName readKeyedBytesBody readKeyedBytesFn
   readKeyedTagsName readKeyedTagsBody readKeyedTagsFn
   readParamsName readParamsBody readParamsFn
   paramsEntry_eval_root_N paramsAndDigest_to_tvrs_valsOk)
open IxCC.AiurBackend.FirPassCompose (FirChain evalCall_firChain firChain_of_run_exists)
open IxCC.AiurBackend.BigNatLower
  (BigNatPlan BigRep FastRepEnv lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (BVR BTVR BTVRDataFields BTVRs bigFast bigDataFieldRep bigDataFieldNeedsPtr
   paramBigReps retBigRep bigCoreProgram coreProgram_of_bigCoreProgram_empty
   BigLoweredWorld BigPtrEqClockBudget isUnboundFnName)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSound BigBoundSoundBounded
   bigPtrEqClockBudget_to_ptrEqClockBudget
   typed_backward_sound_big_bound_nonempty_bounded
   typed_backward_sound_big_bound_nonempty
   bigLoweredWorld_unfusedWorld)
open IxCC.AiurBackend.InlineFuseProof
  (U32WorldSpec isFieldOnlyTy WorldHasFns overlayWorld overlayWorld_hasFns isProgQName
   checkInlineFuseSideCond checkInlineFuseSideCond_sound)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (checkInlineFuseDriver checkTypedTier checkLibNoProgCalls
   unfusedWorld stripProgWorld stripBogusProgDollar
   stripBogusProgDollar_prepare_of_noDollar stripBogusProgDollar_prepare_nonProg
   evalFn_unfusedWorld_to_source inlineFuse_driver_entry_backward exprCallsSatisfy)
open IxCCAiur.IxVM.Wire (DigestWords)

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

/-- `IxCC.Ixon.Address.blake3Pure` and `Address.blake3Pure` produce identical raw hash bytes. -/
theorem ixcc_blake3Pure_hash_eq (ba : ByteArray) :
    (IxCC.Ixon.Address.blake3Pure ba).hash = (Address.blake3Pure ba).hash :=
  rfl

/-- `IxCCAiur.IxVM.blake3PureWords` coincides with `WireLift.digestWordsOfAddress` of
`Address.blake3Pure` on the decoded `ByteArray`. -/
theorem blake3PureWords_eq_digestWordsOfAddress (bs : IxCCAiur.IxVM.Wire.ByteList) :
    IxCCAiur.IxVM.blake3PureWords bs =
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress
        (Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs)) := by
  unfold IxCCAiur.IxVM.blake3PureWords IxCCAiur.IxVM.blake3PureBytes
    IxCCAiur.IxVM.WireLift.digestWordsOfAddress IxCCAiur.IxVM.Wire.byteListOfAddress
  rw [ixcc_blake3Pure_hash_eq]

/-- Matching `blake3PureWords bs` against a 32-byte `Address` yields exact
`Address.blake3Pure` equality on `byteArrayOfByteList bs`. -/
theorem addressBlake3_eq_of_blake3PureWords_eq {bs : IxCCAiur.IxVM.Wire.ByteList}
    {a : Address} (hsz : a.hash.size = 32)
    (heq : IxCCAiur.IxVM.blake3PureWords bs = IxCCAiur.IxVM.WireLift.digestWordsOfAddress a) :
    Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs) = a := by
  rw [blake3PureWords_eq_digestWordsOfAddress] at heq
  set b : Address := Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs)
  have hszB : b.hash.size = 32 :=
    (Blake3.Pure.hash (IxCCAiur.IxVM.Wire.byteArrayOfByteList bs)).property
  have h1 : IxCCAiur.IxVM.Wire.addressOfDigestWords (IxCCAiur.IxVM.WireLift.digestWordsOfAddress b) =
      IxCCAiur.IxVM.Wire.addressOfDigestWords (IxCCAiur.IxVM.WireLift.digestWordsOfAddress a) :=
    congrArg IxCCAiur.IxVM.Wire.addressOfDigestWords heq
  rw [IxCCAiur.IxVM.WireLift.addressOfDigestWords_ofAddress hszB,
      IxCCAiur.IxVM.WireLift.addressOfDigestWords_ofAddress hsz] at h1
  exact h1

/-- All byte blobs supplied by a prover in `IxCCAiur.IxVM.VerifyParams`. -/
def allSuppliedBlobs (p : IxCCAiur.IxVM.VerifyParams) : List IxCCAiur.IxVM.Wire.ByteList :=
  p.claim :: (p.consts.map Prod.snd ++ p.blobs.map Prod.snd ++ p.roles.map Prod.snd ++
    p.trees.map Prod.snd ++ p.advice.map Prod.snd)

/-- Explicit `Address.blake3Pure` collision between a prover-supplied byte string in `p`
and a consumer reference byte string `refBytes`. -/
def CollidesWith (p : IxCCAiur.IxVM.VerifyParams) (refBytes : ByteArray) : Prop :=
  ∃ raw ∈ allSuppliedBlobs p,
    IxCCAiur.IxVM.Wire.byteArrayOfByteList raw ≠ refBytes ∧
    Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) =
      Address.blake3Pure refBytes

/-- Global `Address.blake3Pure` collision predicate over `ByteArray`. -/
def Blake3Collision : Prop :=
  ∃ a b : ByteArray, a ≠ b ∧ Address.blake3Pure a = Address.blake3Pure b

/-- Any collision in `CollidesWith` witnesses a global `Blake3Collision`. -/
theorem blake3Collision_of_collidesWith {p : IxCCAiur.IxVM.VerifyParams} {refBytes : ByteArray}
    (hc : CollidesWith p refBytes) : Blake3Collision := by
  obtain ⟨raw, _, hne, heq⟩ := hc
  exact ⟨IxCCAiur.IxVM.Wire.byteArrayOfByteList raw, refBytes, hne, heq⟩

/-- If `p.claim` hashes to the digest words of `Address.blake3Pure refBytes`, then either
`byteArrayOfByteList p.claim = refBytes` or `CollidesWith p refBytes`. -/
theorem claim_eq_or_collides {p : IxCCAiur.IxVM.VerifyParams} {refBytes : ByteArray}
    (hhash : IxCCAiur.IxVM.blake3PureWords p.claim =
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refBytes)) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refBytes ∨ CollidesWith p refBytes := by
  by_cases hEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = refBytes
  · exact Or.inl hEq
  · refine Or.inr ⟨p.claim, List.mem_cons_self, hEq, ?_⟩
    exact addressBlake3_eq_of_blake3PureWords_eq (Blake3.Pure.hash refBytes).property hhash

/-- An Aiur source value representing the empty tuple `.tuple []` is itself `.tuple []`. -/
theorem represents_tuple_nil_eq {F : Type} {rom : Aiur.ROM F} {heap : Heap F}
    {v : SourceValue F} (h : Aiur.Represents rom heap v (.tuple [])) :
    v = .tuple [] := by
  cases h with
  | tuple items => cases items; rfl

/-- Canonical `DigestWords` reconstructed from 8 Goldilocks field elements. -/
def goldilocksDigestWords (d0 d1 d2 d3 d4 d5 d6 d7 : G) : DigestWords :=
  { w0 := d0.val, w1 := d1.val, w2 := d2.val, w3 := d3.val,
    w4 := d4.val, w5 := d5.val, w6 := d6.val, w7 := d7.val }

private theorem goldilocks_val_eq_of_lt32 {n : Nat} {x : G}
    (hn : n < 2 ^ 32) (hx : x = (n : G)) : x.val = n := by
  subst hx
  exact ZMod.val_natCast_of_lt (Nat.lt_trans hn (by decide))

/-- Recover exact `DigestWords` identity `d = goldilocksDigestWords d0..d7` from
`[d0..d7] = digestToFields d` and `digestAllLt32 d`. -/
theorem digestWords_eq_goldilocks {d0 d1 d2 d3 d4 d5 d6 d7 : G} {d : DigestWords}
    (hds : [d0, d1, d2, d3, d4, d5, d6, d7] = digestToFields (F := G) d)
    (hlt : digestAllLt32 d) :
    d = goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 ∧
    digestAllLt32 (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hlt
  simp only [digestToFields, digestToNats, List.map, List.cons.injEq, and_true] at hds
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hds
  have v0 := goldilocks_val_eq_of_lt32 h0 e0
  have v1 := goldilocks_val_eq_of_lt32 h1 e1
  have v2 := goldilocks_val_eq_of_lt32 h2 e2
  have v3 := goldilocks_val_eq_of_lt32 h3 e3
  have v4 := goldilocks_val_eq_of_lt32 h4 e4
  have v5 := goldilocks_val_eq_of_lt32 h5 e5
  have v6 := goldilocks_val_eq_of_lt32 h6 e6
  have v7 := goldilocks_val_eq_of_lt32 h7 e7
  have hd : d = goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 := by
    cases d
    simp only [goldilocksDigestWords, DigestWords.mk.injEq] at v0 v1 v2 v3 v4 v5 v6 v7 ⊢
    exact ⟨v0.symm, v1.symm, v2.symm, v3.symm, v4.symm, v5.symm, v6.symm, v7.symm⟩
  exact ⟨hd, hd ▸ ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Convert `Address` into 8 Goldilocks field elements matching `digestWordsOfAddress`. -/
def addressToGoldilocksWords (a : Address) :
    G × G × G × G × G × G × G × G :=
  let d := IxCCAiur.IxVM.WireLift.digestWordsOfAddress a
  ((d.w0 : G), (d.w1 : G), (d.w2 : G), (d.w3 : G),
   (d.w4 : G), (d.w5 : G), (d.w6 : G), (d.w7 : G))

/-- For any 32-byte `Address`, `goldilocksDigestWords` of `addressToGoldilocksWords a`
recovers `WireLift.digestWordsOfAddress a` exactly. -/
theorem goldilocksDigestWords_addressToGoldilocksWords {a : Address} (hsz : a.hash.size = 32) :
    let ws := addressToGoldilocksWords a
    goldilocksDigestWords ws.1 ws.2.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2.1
      ws.2.2.2.2.2.1 ws.2.2.2.2.2.2.1 ws.2.2.2.2.2.2.2 =
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress a := by
  have hok := IxCCAiur.IxVM.WireLift.digestWordsOk_ofAddress hsz
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
  dsimp only [addressToGoldilocksWords, goldilocksDigestWords]
  cases hd : IxCCAiur.IxVM.WireLift.digestWordsOfAddress a with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    rw [hd] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    have v0 := goldilocks_val_eq_of_lt32 h0 (rfl : ((w0 : G) = (w0 : G)))
    have v1 := goldilocks_val_eq_of_lt32 h1 (rfl : ((w1 : G) = (w1 : G)))
    have v2 := goldilocks_val_eq_of_lt32 h2 (rfl : ((w2 : G) = (w2 : G)))
    have v3 := goldilocks_val_eq_of_lt32 h3 (rfl : ((w3 : G) = (w3 : G)))
    have v4 := goldilocks_val_eq_of_lt32 h4 (rfl : ((w4 : G) = (w4 : G)))
    have v5 := goldilocks_val_eq_of_lt32 h5 (rfl : ((w5 : G) = (w5 : G)))
    have v6 := goldilocks_val_eq_of_lt32 h6 (rfl : ((w6 : G) = (w6 : G)))
    have v7 := goldilocks_val_eq_of_lt32 h7 (rfl : ((w7 : G) = (w7 : G)))
    simp only [v0, v1, v2, v3, v4, v5, v6, v7]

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
    {h : Heap F} {p : ParamsEntry.VerifyParams} {vp : SourceValue F} {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hParams : ParamsEntry.ParamsRel desc h p vp) (hDig : digestAllLt32 d) :
    BTVRs P cert plan (bigFast P cert) h
      (paramBigReps cert plan (bigFast P cert) root fd)
      (firEncParams P desc p :: firEncDigestArgs d)
      (vp :: (digestToFields (F := F) d).map .field) ∧
    ValsOk cert dummyEnc (cert.fn root).params
      (firEncParams P desc p :: firEncDigestArgs d) ∧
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
    | cons shP r1 =>
      cases r1 with
      | nil => rw [hps] at hMatch; cases hMatch
      | cons s0 r2 =>
        cases r2 with
        | nil => rw [hps] at hMatch; cases hMatch
        | cons s1 r3 =>
          cases r3 with
          | nil => rw [hps] at hMatch; cases hMatch
          | cons s2 r4 =>
            cases r4 with
            | nil => rw [hps] at hMatch; cases hMatch
            | cons s3 r5 =>
              cases r5 with
              | nil => rw [hps] at hMatch; cases hMatch
              | cons s4 r6 =>
                cases r6 with
                | nil => rw [hps] at hMatch; cases hMatch
                | cons s5 r7 =>
                  cases r7 with
                  | nil => rw [hps] at hMatch; cases hMatch
                  | cons s6 r8 =>
                    cases r8 with
                    | nil => rw [hps] at hMatch; cases hMatch
                    | cons s7 r9 =>
                      cases r9 with
                      | cons _ _ => rw [hps] at hMatch; cases hMatch
                      | nil =>
                        rw [hps] at hMatch
                        simp only [Bool.and_eq_true] at hMatch
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hP, hs0⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hs6⟩, hs7⟩ := hMatch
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
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                        · rw [hPRep]; simp [CleanRep, paramsDataIds]
                        · exact hU32Clean _ hs0
                        · exact hU32Clean _ hs1
                        · exact hU32Clean _ hs2
                        · exact hU32Clean _ hs3
                        · exact hU32Clean _ hs4
                        · exact hU32Clean _ hs5
                        · exact hU32Clean _ hs6
                        · exact hU32Clean _ hs7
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

/-- **Clock-Discharged `ParamsEntry` + `BigNat` + `BigBoundSoundBounded` + `FirChain` Bridge:**
Composes `ParamsEntry.paramsEntry_eval_root_N` with `BigNatChainBridge` (supporting BOTH
non-empty `BigNatPlan` with arbitrary `BigBoundSoundBounded` precompiles AND empty
`BigNatPlan`) and `FirPassCompose.FirChain`, discharging the `FuelErase` clock obligation
`depth + B ≤ minFuel` with **zero `hclock` hypothesis**! -/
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
    {depth B : Nat} {ds : List F} {h' : Heap F}
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (ev : EvalFnN world depth entryName (ds.map .field) [] (.tuple []) h')
    (hfuel : depth + B ≤ minFuel) :
    ∃ (p : ParamsEntry.VerifyParams) (d : DigestWords) (k : Nat),
      k ≤ depth + B ∧
      ds = digestToFields d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vp, h1, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hix hreaders hentry ev
  have hStep : ∃ k : Nat, k ≤ depth + B ∧
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty_bounded fc lw hemp hbc hbud (hBound hemp)
          hfun hsz hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      exact ⟨k, by omega, hrun4⟩
    | true =>
      have hbindNil : bindings = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        typed_backward_sound_bounded fc (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (bigPtrEqClockBudget_to_ptrEqClockBudget hemp hbud h') htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
      subst hv1
      exact ⟨k, by omega, hrun4⟩
  obtain ⟨k, hk, hrun4⟩ := hStep
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : evalCall P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  have hmin0 : evalCall P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) =
      .ok (.lit (.nat 1)) :=
    (IxCC.Fir.evalCall_agrees P0 hkMin root _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨p, d, k, hk, hds, hdLt, hKeys, hHints, hrun4,
    by rw [IxCC.Fir.run_eq]; exact h0,
    by rw [IxCC.Fir.run_eq]; exact hmin0⟩

end BigParamsBridge

/-! ## Section 3: `InlineFuseDriverBridge` + `IxVMIOWorld` + `ParamsEntry` Transfer -/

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

/-- Transfer `WitnessByteContracts` from `s.world` to `unfusedWorld s.world fns` under
`checkLibNoProgCalls s = true`. -/
theorem witnessByteContracts_unfusedWorld {s : Generic.Source F} (fns : List Fn)
    (hlib : checkLibNoProgCalls s = true) (hb : WitnessByteContracts s.world) :
    WitnessByteContracts (unfusedWorld s.world fns) where
  u8_from_field := fun v h r h' ev =>
    hb.u8_from_field v h r h' (evalFn_unfusedWorld_to_source hlib fns (by decide) ev)
  u8_from_fields := fun v1 v2 h r h' ev =>
    hb.u8_from_fields v1 v2 h r h' (evalFn_unfusedWorld_to_source hlib fns (by decide) ev)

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
  read_chunks16 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_chunks16
  read_byte_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_byte_stream
  read_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_stream
  read_claim := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_claim
  read_info := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_info
  read_info_words := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_info_words
  read_tag := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tag
  read_tag_words := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.read_tag_words
  stream_nil := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_nil
  stream_cons := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons
  stream_cons2 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons2
  stream_cons4 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_cons4
  stream_step := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_step
  address_to_stream := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.address_to_stream
  stream_to_addr32 := worldHasFn_unfusedWorld_nonProg s fns (by decide) (by decide) hix.stream_to_addr32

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

/-- **End-to-End `InlineFuse` + `ParamsEntry` + `BigNat` + `BigBoundSound` + `FirChain` Bridge:**
Lifts an accepted execution of `Prog::<entryName>(d0..d7)` in the fused & pruned source
`sPruned.world` through `InlineFuseDriverBridge.inlineFuse_driver_entry_backward`,
`bigLoweredWorld_unfusedWorld`, `ixvmIOWorld_unfusedWorld`, `paramsEntry_eval_root_N`,
`BigNatChainBridge` / `BoundSound`, and `FirPassCompose.firChain_of_run_exists` back to `P0`. -/
theorem paramsEntry_inlineFuse_big_bound_firChain (fc : FieldCompatible64 F)
    {P0 P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {sPruned : Generic.Source F} {roots : List String}
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld sPruned = true)
    (hix : IxVMIOWorld sPruned.world)
    (hdrv : checkInlineFuseDriver sPruned roots lpRun = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpRun.program.functions))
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
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan (unfusedWorld sPruned.world lpRun.program.functions) g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      bindings = [] ∨
      (natCoreProgram P4 cert = true ∧
       (∀ g chip, (g, chip) ∈ bindings →
         BoundSound P4 cert (unfusedWorld sPruned.world lpRun.program.functions) g chip) ∧
       (∀ nm args ts locs body, isUserFunSymbol nm = false →
         (unfusedWorld sPruned.world lpRun.program.functions).prepare nm args = .ok (ts, locs, body) →
         exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body)))
    {d0 d1 d2 d3 d4 d5 d6 d7 : F} {h' : Heap F}
    (ev : EvalFn sPruned.world (qualified entryName)
      ([d0, d1, d2, d3, d4, d5, d6, d7].map .field) [] (.tuple []) h')
    (hclock : ∀ (p : ParamsEntry.VerifyParams) (d : DigestWords),
      p.allKeysLt32 → p.allHintsLt56 → digestAllLt32 d →
      [d0, d1, d2, d3, d4, d5, d6, d7] = digestToFields (F := F) d →
      evalCall P4 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) ≠ .timeout) :
    ∃ (p : ParamsEntry.VerifyParams) (d : DigestWords),
      [d0, d1, d2, d3, d4, d5, d6, d7] = digestToFields (F := F) d ∧
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      Fir.run P4 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) ∧
      Fir.run P0 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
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
  have evUnfused : EvalFn (unfusedWorld sPruned.world lpRun.program.functions)
      (qualified entryName) ([d0, d1, d2, d3, d4, d5, d6, d7].map .field) [] (.tuple []) h' :=
    inlineFuse_driver_entry_backward hdrv spec0 hEntryMem hfoEntry rfl ev
  obtain ⟨depth, evN⟩ := EvalFnN.ofEvalFn evUnfused
  obtain ⟨p, d, vp, h1, _, _, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    paramsEntry_eval_root_N hixOrig hreadersOrig hentryOrig evN
  have hRun4 : ∃ k : Nat,
      Fir.run P4 k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        paramsAndDigest_to_btvrs_valsOk hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hrun4, hbtvr⟩ :=
        typed_backward_sound_big_bound_nonempty fc lwOrig hemp hbc (hBoundBig hemp)
          hfun hsz hbtvrs hvalsOk evRoot.toEvalFn
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) := btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      exact ⟨k, hrun4⟩
    | true =>
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        paramsAndDigest_to_tvrs_valsOk hfun hdesc hKeys hHints hPRel hdLt
      rcases hBoundEmpty hemp with hbindNil | ⟨hnc, hBoundE, hClosed⟩
      · subst hbindNil
        have hcore := coreProgram_of_bigCoreProgram_empty hbc hemp
        obtain ⟨k, v, hrun4, htvr⟩ :=
          typed_backward_sound fc (lwOrig.toTypedLoweredWorld hemp) hcore hfun hsz
            htvrs hvalsOk evRoot.toEvalFn
        have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
        subst hv1
        exact ⟨k, hrun4⟩
      · have blw := BigNatChainBridge.BigLoweredWorld.toBoundLoweredWorld lwOrig hemp hClosed
        obtain ⟨k, v, hrun4, htvr⟩ :=
          typed_backward_sound_bound fc blw hBoundE hnc hfun hsz htvrs hvalsOk evRoot.toEvalFn
        have hv1 : v = .lit (.nat 1) := tvr_fieldNat_eq_one_cc fc hRetFn htvr
        subst hv1
        exact ⟨k, hrun4⟩
  obtain ⟨k, hrun4⟩ := hRun4
  obtain ⟨v', v0, hmin4, hvEq, hmin0, hrel⟩ :=
    firChain_of_run_exists hc hplan hexp0 (hclock p d hKeys hHints hdLt hds)
      (Q := fun v => v = .lit (.nat 1)) ⟨k, .lit (.nat 1), hrun4, rfl⟩
  subst hvEq
  have hv01 : v0 = .lit (.nat 1) := DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  exact ⟨p, d, hds, hdLt, hKeys, hHints, hmin4, by rw [IxCC.Fir.run_eq]; exact hmin0⟩

end InlineFuseParams

/-! ## Section 4: Parametric Translator Agreement (`CD3RootAgreement`) & Kernel Conclusion -/

/-- **Parametric Translator Agreement Contract (`CD3RootAgreement`):**
States that for every well-formed structured parameter record `p : ParamsEntry.VerifyParams`
(`p.allKeysLt32 ∧ p.allHintsLt56`) and 32-bit digest `d : DigestWords` (`digestAllLt32 d`),
there exist source arguments `srcArgs : List IxCC.Src.Value` aligned with
`firEncParams P4 desc p :: firEncDigestArgs d` via `IxCC.Recheck.StructuredArgs`, covered
by `front.CoveredFO cfg c idx 9`, such that running the translated `IxCC.Src` program at
`srcRoot` terminates and reads back to `IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0..d.w7`. -/
structure CD3RootAgreement
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 9
  agrees : ∀ (p : ParamsEntry.VerifyParams) (d : DigestWords),
    p.allKeysLt32 → p.allHintsLt56 → digestAllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncDigestArgs d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (IxCCAiur.IxVM.verify (toPureVerifyParams p)
          d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7))

/-- Bridge a terminating `Fir.run front.fir k root (firEncParams P4 desc p :: firEncDigestArgs d) = .ok (.lit (.nat 1))`
through `IxCC.Recheck.verify_of_fir_run_one` and `CD3RootAgreement` to
`IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0..d.w7 = 1`. -/
theorem verify_eq_one_of_fir_run_one
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : FunId} {desc : ParamsDesc} {P4 : Program}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hCD3 : CD3RootAgreement cfg Psrc c front idx srcRoot desc P4)
    {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    IxCCAiur.IxVM.verify (toPureVerifyParams p) d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hCD3.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hCD3.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- **Unified End-to-End Semantic Conclusion (`IxVMKernelConclusion`):**
Captures the complete semantic meaning of an accepted compiled `IxVM` proof on public
digest words `d` in an arbitrary set theory `V`:
1. `p : ParamsEntry.VerifyParams` with `< 2^32` keys, `< 2^56` hints, and valid `< 256`
   claim bytes `p' := toPureVerifyParams p`;
2. `IxCCAiur.IxVM.verify p' d.w0..d.w7 = 1`;
3. `blake3PureWords p'.claim = d` and `(Wire.parseClaimHeader p'.claim).ok = true`;
4. For every self-contained kernel-checked claim (`Eval`, `Check`, `CheckEnv`, or `Binding`
   with `claimStoreFrontier = none`), there exists an `Ix.Kernel.Env .anon` satisfying
   `KernelModelBundle V env`, `Nonempty (Ix.Kernel.Model V env)`, `Ix.Kernel.Consistent env`
   (no proof of `False`), and no constant of type `Empty`! -/
def IxVMKernelConclusion (V : Type w) [Ix.Kernel.SetTheory V]
    (p : ParamsEntry.VerifyParams) (d : DigestWords) : Prop :=
  let p' := toPureVerifyParams p
  digestAllLt32 d ∧
  p.allKeysLt32 ∧
  p.allHintsLt56 ∧
  IxCCAiur.IxVM.WireLift.ByteListOk p'.claim ∧
  IxCCAiur.IxVM.verify p' d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
  IxCCAiur.IxVM.blake3PureWords p'.claim = d ∧
  (IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim).ok = true ∧
  ((let hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim
    hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding) →
   IxCCAiur.IxVM.claimStoreFrontier p'.index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = none →
   ∃ env : Ix.Kernel.Env .anon,
     IxCCAiur.IxVM.Soundness.KernelModelBundle V env ∧
     Nonempty (Ix.Kernel.Model V env) ∧
     Ix.Kernel.Consistent env ∧
     (∀ c ∈ env.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False))

/-- Discharge `IxVMKernelConclusion` directly from `IxCCAiur.IxVM.verify = 1`. -/
theorem ixvmKernelConclusion_of_verify_eq_one (V : Type w) [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (hdLt : digestAllLt32 d) (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56)
    (hv : IxCCAiur.IxVM.verify (toPureVerifyParams p)
      d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    IxVMKernelConclusion V p d := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    dsimp only [IxVMKernelConclusion]
    have hread : ∃ bs, (toPureVerifyParams p).index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some bs ∧
        (IxCCAiur.IxVM.Wire.parseClaimHeader bs).ok = true := by
      have hv' : IxCCAiur.IxVM.verify (toPureVerifyParams p) w0 w1 w2 w3 w4 w5 w6 w7 = 1 := hv
      unfold IxCCAiur.IxVM.verify IxCCAiur.IxVM.verifyClaimStore at hv'
      cases hrc : (toPureVerifyParams p).index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ with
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
    refine ⟨hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_claim p, hv, hhash, hok, ?_⟩
    intro hKind hNoAsm
    obtain ⟨_, _, env, hbundle⟩ :=
      IxCCAiur.IxVM.Soundness.verify_selfContained_kernel_sound V hv hKind hNoAsm
    have ⟨_, ⟨M, _⟩, _, hNoEmpty⟩ := hbundle
    exact ⟨env, hbundle, ⟨M⟩, Ix.Kernel.consistent_of_model V ⟨M⟩, hNoEmpty⟩

/-! ## Section 5: Top-Level End-to-End `ixvmC_sound` Headline Theorems -/

/-- **Primary Goldilocks Clock-Discharged End-to-End `ixvmC_sound` Theorem (ZERO `hclock`):**
Given a verified Goldilocks grouped depth-checked circuit trace for `Prog::<entryName>(d0..d7)`
backed by:
- Certified `Aiur.Optimized.ModulesArtifact prepared` + `Physical.Prepared.DepthCertified`
  (`rows.length ≤ 2^39`, `cfg.bits ≤ 24`),
- Structured-parameter entry wrapper (`ParamsEntrySound`, `IxVMIOWorld`, `ParamsReadersWorld`),
- `BigNat` + `BigBoundSoundBounded` lowering (`BigNatChainBridge`, `paramsBigRepClean`,
  supporting arbitrary precompile bindings such as BLAKE3 and `CodecBytesBoundSound`),
- Multi-pass `Fir` optimization chain (`FirPassCompose.FirChain`, clock-discharged with
  `(rows.length * functions.length) * (maxExpandDepth + 1) + maxExpandDepth + B ≤ minFuel`),
- Front-end recheck (`IxCC.Recheck.runFir` + `StructuredFront`) and parametric translator
  agreement (`CD3RootAgreement`),

there exists a structured parameter witness `p : ParamsEntry.VerifyParams` whose pure verifier
`IxCCAiur.IxVM.verify (toPureVerifyParams p) d0.val..d7.val` accepts (`= 1`), authenticates
`p'.claim` against `⟨d0.val..d7.val⟩` (`d0.val..d7.val < 2^32`), and for every self-contained
kernel claim yields an `Ix.Kernel.Env .anon` satisfying **`KernelModelBundle V env`**,
**`Nonempty (Ix.Kernel.Model V env)`**, **`Ix.Kernel.Consistent env`** (no proof of `False`),
and no constant of type `Empty` in every set theory `V`! -/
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalBnd⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits
      groupPlan activated selected valid signed rooted outside hrows
      Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalBnd
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, _, hrun0, _⟩ :=
    paramsEntry_backward_big_bound_firChain_bounded hc fieldCompatible64_goldilocks
      lw hbc hix hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hbud hBound hEmpty
      (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  obtain ⟨hdEq, hdLt'⟩ := digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (firEncParams P4 desc p :: firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Certified Per-Chip Compilation (`Aiur.Trace.compileAndReplayParCertified`) Headline:**
Directly consumes `Aiur.Trace.compileAndReplayParCertified` (which certifies `ArtifactValid`
under per-chip degree budgets) and delivers the full `ixvmC_sound` conclusion. -/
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
    {compiled : Aiur.Optimized.ModulesArtifact prepared}
    {replays : List (Except String (Aiur.Trace.Replay G))} {maxChosenDeg : Nat}
    (_hcomp : Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) :=
  ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits groupPlan activated
    selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud hBound
    hEmpty hfuel

/-- **Fused & Pruned `InlineFuseDriverBridge` End-to-End `ixvmC_sound_inlineFuse` Theorem:**
Composes `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound` over the fused & pruned
Goldilocks source (`checkInlineFuseDriver = true`), `InlineFuseDriverBridge`, `ParamsEntry`,
`BigNat` + `BigBoundSound` (including `CodecBytesBoundSound` precompiles), `FirChain`,
`StructuredFront`, `CD3RootAgreement`, `PureVerify`, and `IxVM.Soundness` into
`IxVMKernelConclusion V p (goldilocksDigestWords d0..d7)`. -/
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    (spec0 : U32WorldSpec (unfusedWorld prepared.environment.source.world lpRun.program.functions))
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
    (hBoundBig : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSound P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip)
    (hBoundEmpty : bigPlan.isEmpty = true →
      bindings = [] ∨
      (natCoreProgram P4 cert = true ∧
       (∀ g chip, (g, chip) ∈ bindings →
         BoundSound P4 cert
           (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip) ∧
       (∀ nm args ts locs body, isUserFunSymbol nm = false →
         (unfusedWorld prepared.environment.source.world lpRun.program.functions).prepare nm args =
           .ok (ts, locs, body) →
         exprCallsSatisfy (fun c => isUserFunSymbol c = false) ts body)))
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hclock : ∀ (p : ParamsEntry.VerifyParams) (d : DigestWords),
      p.allKeysLt32 → p.allHintsLt56 → digestAllLt32 d →
      [d0, d1, d2, d3, d4, d5, d6, d7] = digestToFields (F := G) d →
      evalCall P4 minFuel root (firEncParams P4 desc p :: firEncDigestArgs d) ≠ .timeout) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalFn⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits groupPlan activated
      selected valid signed rooted outside bound Aiur.Optimized.Depth.goldilocks_characteristic
      checked arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  have hvalUnit : value = .tuple [] := represents_tuple_nil_eq hrep
  subst hvalUnit
  rw [hname] at hevalFn
  obtain ⟨p, d, hds, hdLt, hKeys, hHints, _, hrun0⟩ :=
    paramsEntry_inlineFuse_big_bound_firChain fieldCompatible64_goldilocks hc hlow hbc hRunTier
      hRunSub hKp hix hdrv spec0 hfun hsz hplan hexp0 desc hdesc hclean hEntryMem
      hR1 hR2 hR3 hR4 hR5 hR6 hBoundBig hBoundEmpty hevalFn hclock
  obtain ⟨hdEq, hdLt'⟩ := digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir minFuel root
      (firEncParams P4 desc p :: firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) =
      .ok (.lit (.nat 1)) := by
    rwa [hP0]
  have hv := verify_eq_one_of_fir_run_one hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, ixvmKernelConclusion_of_verify_eq_one V hdLt' hKeys hHints hv⟩

/-- **Consumer Reference-Claim Soundness Corollary (`ixvmC_sound_consumer_ref_of_conclusion`):**
Given consumer reference claim bytes `refClaim : ByteArray` whose BLAKE3 digest words equal
`goldilocksDigestWords d0..d7` and any `IxVMKernelConclusion V p (goldilocksDigestWords d0..d7)`,
concludes EITHER an explicit BLAKE3 collision `CollidesWith (toPureVerifyParams p) refClaim`
OR exact byte-for-byte identity `byteArrayOfByteList (toPureVerifyParams p).claim = refClaim`
together with `IxVMKernelConclusion V p (goldilocksDigestWords d0..d7)`. -/
theorem ixvmC_sound_consumer_ref_of_conclusion (V : Type w) [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {refClaim : ByteArray}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hConc : IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) :
    CollidesWith (toPureVerifyParams p) refClaim ∨
      (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = refClaim ∧
       IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) := by
  have hhash : IxCCAiur.IxVM.blake3PureWords (toPureVerifyParams p).claim =
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) :=
    hConc.2.2.2.2.2.1.trans hRef.symm
  rcases claim_eq_or_collides hhash with hEq | hCol
  · exact Or.inr ⟨hEq, hConc⟩
  · exact Or.inl hCol

/-- **End-to-End Consumer Reference-Claim Soundness (`ixvmC_sound_consumer_ref`):**
Composes `ixvmC_sound` directly with consumer reference claim bytes `refClaim : ByteArray`:
from a verified Goldilocks circuit proof on `d0..d7` matching `Address.blake3Pure refClaim`,
yields a witness `p` such that EITHER `CollidesWith (toPureVerifyParams p) refClaim` OR
`byteArrayOfByteList (toPureVerifyParams p).claim = refClaim` with full `IxVMKernelConclusion`. -/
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {B : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel)
    {refClaim : ByteArray}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) :
    ∃ p : ParamsEntry.VerifyParams,
      CollidesWith (toPureVerifyParams p) refClaim ∨
        (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = refClaim ∧
         IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)) := by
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

/-- **Compiled-Leaf Verdict (`IxVMLeafVerdict`):**
Semantic verdict delivered by an accepted compiled `IxVM` leaf proof on
`(claimDigest, claimBytes, claim)`: there exists a structured parameter witness `p` whose
pure claim bytes equal `claimBytes` verbatim, decoding to `claim`, and satisfying
`IxVMKernelConclusion V p (WireLift.digestWordsOfAddress claimDigest)` in set theory `V`. -/
def IxVMLeafVerdict (V : Type w) [Ix.Kernel.SetTheory V]
    (claimDigest : Address) (claimBytes : ByteArray) (claim : Ix.Claim) : Prop :=
  ∃ p : ParamsEntry.VerifyParams,
    IxCCAiur.IxVM.Wire.byteArrayOfByteList (toPureVerifyParams p).claim = claimBytes ∧
    Ix.Claim.de claimBytes = .ok claim ∧
    IxVMKernelConclusion V p (IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest)

/-- **Compiled-Leaf Circuit Extraction Witness (`CompiledLeafCircuitWitness`):**
Abstracts the STARK verifier-to-`groupPlan.checkMemo` extraction step for a compiled leaf
system `cfg`: any accepted leaf proof on a 32-byte `claimDigest` yields a circuit trace
satisfying the exact hypotheses of `ixvmC_sound` at `addressToGoldilocksWords claimDigest`. -/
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
    (B : Nat) : Prop where
  extract : ∀ (claimDigest : Address),
    claimDigest.hash.size = 32 →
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
        (Aiur.entryValues ([ws.1, ws.2.1, ws.2.2.1, ws.2.2.2.1, ws.2.2.2.2.1,
          ws.2.2.2.2.2.1, ws.2.2.2.2.2.2.1, ws.2.2.2.2.2.2.2].map Aiur.Value.field)) ∧
      output.decode compiled.specialized.program.enums = some (.tuple []) ∧
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel

/-- **Compiled-Leaf Soundness Instantiation (`compiledLeafSound_of_ixvmC`):**
Instantiates `Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound cfg Blake3Collision (IxVMLeafVerdict V)`
directly from `ixvmC_sound` and `CompiledLeafCircuitWitness`, with zero coupling to any
hand-written trace verifier! -/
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
    {B : Nat}
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry B) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound cfg Blake3Collision (IxVMLeafVerdict V) where
  sound := by
    intro claimDigest claimBytes claim hAcc hHash hDe
    have hszDig : claimDigest.hash.size = 32 := by
      rw [← hHash]
      exact (Blake3.Pure.hash claimBytes).property
    obtain ⟨rom, wires, output, rootMsg, rows, hValid, hSigned, hRooted, hOut,
      hRows, hChk, hArgs, hDec, hFuel⟩ := hExt.extract claimDigest hszDig hAcc
    obtain ⟨p, hConc⟩ := ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits
      groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 hValid hSigned hRooted hOut hRows hChk hArgs hDec hbud
      hBound hEmpty hFuel
    have hDigEq := goldilocksDigestWords_addressToGoldilocksWords hszDig
    rw [hDigEq] at hConc
    have hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure claimBytes) =
        IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest :=
      congrArg IxCCAiur.IxVM.WireLift.digestWordsOfAddress hHash
    have hClaimHash : IxCCAiur.IxVM.blake3PureWords (toPureVerifyParams p).claim =
        IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure claimBytes) :=
      hConc.2.2.2.2.2.1.trans hRef.symm
    rcases claim_eq_or_collides hClaimHash with hEq | hCol
    · exact Or.inr ⟨p, hEq, hDe, hConc⟩
    · exact Or.inl (blake3Collision_of_collidesWith hCol)

/-- **Aggregated Sharded Compiled-Leaf Root → Set-Theoretic `Ix.Kernel.Model` & No-`False`:**
Directly composes `compiledLeafSound_of_ixvmC` with
`Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model` to deliver a single
kernel environment `env` covering every seed in `S` with `Nonempty (Ix.Kernel.Model V env)`
and `Ix.Kernel.Consistent env` across all 19 recursive aggregation shapes. -/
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
    {B : Nat}
    (hbud : BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry B)
    {CoherenceCollision : Prop}
    {CoversSeed : Ix.Kernel.Env .anon → Address → Prop}
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address
      Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode Address} (hDis : mode.isBindingDischarged = true)
    {b : Address} {assumed : Bool}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry} {S : Address → Prop}
    (hPart : Ix.Cert.Aggr.CompiledLeaf.CompiledClosedPartition cfg b assumed entries)
    (hCoh : Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{w}
      (IxVMLeafVerdict V) CoversSeed CoherenceCollision b assumed entries)
    (hS : ∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        Ix.Cert.MultiStark.verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (Blake3Collision ∨ CoherenceCollision ∨
      ∃ (env : Ix.Kernel.Env .anon),
        (∀ s, S s → CoversSeed env s) ∧
        Nonempty (Ix.Kernel.Model V env) ∧
        Ix.Kernel.Consistent env) :=
  Ix.Cert.Aggr.CompiledLeaf.compiledLeaf_aggregated_root_sharded_model V hDis
    (compiledLeafSound_of_ixvmC V hc prepared lw hbc hix compiled physical certified bits
      groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 hbud hBound hEmpty hExt)
    hPart hCoh hS t

/-- **Non-Vacuity of the 108-Role `Binding` Target (`ixvmC_binding_108_nonvacuous`):**
Demonstrates in every set theory `V` that the kernel `Binding` specification targeted by
`ixvmC_sound` is inhabited by a concrete 108-role `RoleTable` and certified `IxCK` environment
admitting `Ix.Kernel.Model V env`, `Ix.Kernel.Consistent env`, `BaseKit env`,
`strLitSupported env = true`, `Shapes (· < 77) env`, and `PrimEqnEnv env`. -/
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
#guard (goldilocksDigestWords 0 1 2 3 4 5 6 7) ==
  { w0 := 0, w1 := 1, w2 := 2, w3 := 3, w4 := 4, w5 := 5, w6 := 6, w7 := 7 }
#guard (allSuppliedBlobs (toPureVerifyParams default)).length == 1

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntry_backward_big_bound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_backward_big_bound_firChain_bounded

/-- info: 'IxCC.AiurBackend.IxVMCertChain.paramsEntry_inlineFuse_big_bound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms paramsEntry_inlineFuse_big_bound_firChain

/-- info: 'IxCC.AiurBackend.IxVMCertChain.verify_eq_one_of_fir_run_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eq_one_of_fir_run_one

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmKernelConclusion_of_verify_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_of_verify_eq_one

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_of_compileAndReplayParCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_compileAndReplayParCertified

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_sound_inlineFuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse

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

/-- info: 'IxCC.AiurBackend.IxVMCertChain.ixvmC_binding_108_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_binding_108_nonvacuous

end IxCC.AiurBackend.IxVMCertChain
