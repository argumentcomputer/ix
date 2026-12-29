import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.V7.WhirEnvelope
import IxDE.AgentM
import IxDE.Elab.PreIxonBridge
import IxDE.Elab.ProofOps
import IxDE.TraceCert.Cover

/-!
# `IxDE.TraceCert.Kernel` — Pure Deterministic `AgentM` Trace Verifier Kernel → `F8 03` & Option D2 `< 500 KiB` `CertiWHIR` (`F9 04`/`F9 05`) Bridge

Implements the **IxDE 0.7 §6.2 / Gate G5** two-speed trace certification kernel with **ZERO Mathlib**
and **ZERO JSON**:

1. **Pure Deterministic `verifyTraceKernel`:**
   Verifies a complete `AgentM` `TraceBundle` deterministically:
   - Ordered `E9 0B` `EventsLogEnvelope` chain integrity (`chainHashList "ixde.events.log"`) and
     header binding `(planAddr, grantAddr, envRoot, entries.length = events.length)`
   - `Turn.resume plan events = some (.ret expectedOutcome)` (replay adequacy → `AgentM.Runs`!)
   - `∀ e ∈ events, opAdmits grant e.1 = true` (17-axis `Grant` admission on every event)
   - `Turn.meter12 opPrice events = some totalMeter ∧ totalMeter ≤ grant.resourceBudget` AND
     disjoint accounting `totalMeter + reserved + delegated ≤ budgetAccount.grant`
   - Reserved `Stop`-lane invariant (`∀ op ∈ stopLaneOps, op.isStopLane → admitControlOp = true`)
   - Bound `GuardrailGate` (`GuardrailReceiptV2.check`) & `VerifyElabV2` (`ElabClaimV2`) receipts!
2. **Speed 1 (`F8 03` `HostAdmissionReceipt`, interactive ms):**
   Emits canonical binary `F8 03` bytes matching `crates/ixde-git/src/issues.rs::StoreWitnessVerifier`
   exact offsets (`[0..2] = [0xF8, 0x03]`, `[2..66] = hostSpecDigest`, `[66..130] = bindingHash`,
   `[130..194] = contentRoot = envRoot`, followed by bound `eventsLogAddr`, `planAddr`, `grantAddr`,
   `guardrailRoot`, `elabClaimsRoot`, `meterTotal`, `eventCount`, and `whirClaimDigest64`)!
3. **Speed 2 (Option D2 `< 500 KiB` `CertiWHIR` `F9 04`/`F9 05` Statement Bridge):**
   Binds the exact `64 B` `B2M16` `claimDigest64` directly into `Ix.Cert.V7.WhirEnvelopeHeader`
   (`141`-byte header, locked production geometry `logN=20, numCols=20, queryPowBits=28`,
   `whirMaxEnvelopeBytes = 500 KiB`, and `deriveWhirEvalPointWords`)!
4. **Machine-Checked Soundness Theorems (Standard Axioms Only):**
   - `verifyTraceKernel_sound`
   - `hostReceipt_binds_eventsLog_and_grant`
   - `verifyTraceKernel_rejects_grant_violation`
   - `verifyTraceKernel_rejects_overspend`
   - `verifyTraceKernel_rejects_tampered_log`
   - `verifyWhirTraceEnvelope_rejects_oversized`
   - `verifyWhirTraceEnvelope_rejects_claim_mismatch`

Zero Mathlib, zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.TraceCert

open Ix.Cert.V7
open Ix.Crypto.Blake2b512
open IxDE.AgentM
open IxDE.AgentM.Wire
open IxDE.AgentM.AgentM
open IxDE.AgentM.Turn
open IxDE.Elab.PreIxonBridge
open IxDE.Elab.ProofOps
open _root_.Ix.Frontend.VerifyElabV2
open _root_.Ix.Frontend.ImportManifestV2

/-! ## 1. Canonical Domain Digests & `64 B` `Address ↔ Digest64` Bridge -/

/-- Pinned specification digest of the IxDE 0.7 `AgentM` deterministic trace verifier kernel. -/
def TRACE_KERNEL_SPEC_DIGEST : Address :=
  Address.b2m16Pure "IXDE-AGENTM-TRACE-KERNEL-V0.7".toUTF8

/-- Convert a `64 B` `B2M16` `Address` into a `Digest64` matching `Ix.Cert.V7.WhirEnvelopeHeader`. -/
def addressToDigest64 (a : Address) : Digest64 :=
  let bs := ByteArray.mk (encAddr64 a).toArray
  match Digest64.ofBytesAt? bs 0 with
  | some d => d
  | none => Digest64.zero

/-- Convert a `Digest64` back into a `64 B` `Address`. -/
def digest64ToAddress (d : Digest64) : Address :=
  ⟨d.toBytes⟩

/-- Compute ordered `B2M16` commitment root over bound `GuardrailReceiptV2` receipts. -/
def computeGuardrailRoot (receipts : List (Address × GuardrailReceiptV2)) : Address :=
  chainHashList "ixde.trace.guardrails" (receipts.map fun (_, gr) => gr.digest)

/-- Authenticated `VerifyElabV2` claim entry verified end-to-end inside `verifyTraceKernel` (`P1-8`):
    carries the canonical `ElabClaimV2` wire bytes, committed UTF-8 source bytes, expected
    `outputAddr` and full `claimDigest` (`claim.commitV2`), plus policy flags (`forbidSorry`,
    `forbidNewAxioms`). -/
structure BoundElabClaim where
  expectedOutputAddr  : Address
  expectedClaimDigest : Address
  claimBytes          : ByteArray
  sourceBytes         : ByteArray
  importBundle?       : Option ImportBundleV2 := none
  proofWitnessBundle? : Option ProofWitnessBundleV2 := none
  forbidSorry         : Bool := true
  forbidNewAxioms     : Bool := true
  deriving Inhabited

/-- Construct a `BoundElabClaim` directly from a verified `ElabV2Artifact`. -/
def BoundElabClaim.ofElabV2Artifact (art : ElabV2Artifact)
    (importBundle? : Option ImportBundleV2 := none)
    (forbidSorry : Bool := true) (forbidNewAxioms : Bool := true) : BoundElabClaim :=
  { expectedOutputAddr := art.outputAddr
    expectedClaimDigest := art.claimDigest
    claimBytes := art.claimBytes
    sourceBytes := art.sourceBytes
    importBundle?
    proofWitnessBundle? := art.proofWitnessBundle?
    forbidSorry
    forbidNewAxioms }

/-- Pure fail-closed verification of a `BoundElabClaim` (`P1-8`):
    1. Decodes `claim ← ElabClaimV2.decode entry.claimBytes`.
    2. Binds full `claim.commitV2 == entry.expectedClaimDigest`, `claim.base.outputAddr == entry.expectedOutputAddr`,
       and `Address.b2m16Pure entry.sourceBytes == claim.base.sourceAddr`.
    3. Executes real `VerifyElabV2` verification (`verifyStandaloneElabV2`).
    4. When `forbidSorry` or `forbidNewAxioms` is set, decodes UTF-8 source and checks EVERY
       declared constant via `verifyDecl` (`noSorry := forbidSorry`, `noNewAxioms := forbidNewAxioms`,
       `noUnsafe := true`), rejecting any `sorryAx` or new non-standard axiom fail-closed! -/
def verifyBoundElabClaim (entry : BoundElabClaim) : Bool :=
  match ElabClaimV2.decode entry.claimBytes with
  | .error _ => false
  | .ok claim =>
    if claim.base.sourceAddr.hash.size != 64 || claim.base.outputAddr.hash.size != 64 then false
    else if claim.base.outputAddr != entry.expectedOutputAddr then false
    else if claim.commitV2 != entry.expectedClaimDigest then false
    else if Address.b2m16Pure entry.sourceBytes != claim.base.sourceAddr then false
    else
      match verifyStandaloneElabV2 entry.claimBytes entry.sourceBytes
          entry.importBundle? entry.proofWitnessBundle? with
      | .error _ => false
      | .ok _ =>
        if !entry.forbidSorry && !entry.forbidNewAxioms then true
        else
          match String.fromUTF8? entry.sourceBytes with
          | none => false
          | some src =>
            match listDeclarations src none true with
            | .error _ => false
            | .ok decls =>
              decls.all fun d =>
                let rep := verifyDecl src d.name {
                  noSorry := entry.forbidSorry
                  noNewAxioms := entry.forbidNewAxioms
                  noUnsafe := true
                  emitElabClaimV2 := false
                  seedPrelude := true
                } none none none #[]
                rep.ok &&
                  (!entry.forbidSorry || rep.sorryStatus == .none) &&
                  (!entry.forbidNewAxioms || rep.newAxioms.isEmpty)

/-- Compute ordered `B2M16` commitment root over bound `VerifyElabV2` claims, binding the
    full authenticated `expectedClaimDigest` (`claim.commitV2`, `P1-8`). -/
def computeElabClaimsRoot (claims : List BoundElabClaim) : Address :=
  chainHashList "ixde.trace.elabclaims" (claims.map fun cl => cl.expectedClaimDigest)

/-- Compute the `64 B` `bindingHash` tying `(planAddr, grantAddr, eventsLogAddr, guardrailRoot, elabClaimsRoot)`. -/
def computeHostBindingHash (planAddr grantAddr eventsLogAddr guardrailRoot elabClaimsRoot : Address) :
    Address :=
  let preimage : List UInt8 :=
    "IXDE-HOST-BINDING-V6:".toUTF8.data.toList ++
    encAddr64 planAddr ++
    encAddr64 grantAddr ++
    encAddr64 eventsLogAddr ++
    encAddr64 guardrailRoot ++
    encAddr64 elabClaimsRoot
  Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- Compute the canonical `64 B` `B2M16` public claim digest bound inside Option D2 `< 500 KiB`
    `CertiWHIR` (`F9 04` / `F9 05`) envelopes (`WhirEnvelopeHeader.claimDigest64`). -/
def computeWhirTraceClaimDigest
    (hostSpecDigest bindingHash contentRoot eventsLogAddr planAddr grantAddr
     guardrailRoot elabClaimsRoot : Address)
    (meterTotal : Meter) (eventCount : UInt64) : Address :=
  let preimage : List UInt8 :=
    "IXDE-CERTIWHIR-TRACE-CLAIM-V7:".toUTF8.data.toList ++
    encAddr64 hostSpecDigest ++
    encAddr64 bindingHash ++
    encAddr64 contentRoot ++
    encAddr64 eventsLogAddr ++
    encAddr64 planAddr ++
    encAddr64 grantAddr ++
    encAddr64 guardrailRoot ++
    encAddr64 elabClaimsRoot ++
    meterTotal.encodeBytes ++
    encU64LE eventCount
  Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-! ## 2. Canonical `F8 03` `HostAdmissionReceipt` (Speed 1, Wire-Compatible with `ixde-git`) -/

/-- Canonical `F8 03` `HostAdmissionReceipt` emitted by `verifyTraceKernel` (Speed 1, ms)
    and binding the exact `64 B` `whirClaimDigest64` for Option D2 `CertiWHIR` compression (Speed 2). -/
structure HostAdmissionReceipt where
  hostSpecDigest    : Address
  bindingHash       : Address
  contentRoot       : Address   -- envRoot (at wire offsets 130..194 matching `crates/ixde-git/src/issues.rs`!)
  eventsLogAddr     : Address
  planAddr          : Address
  grantAddr         : Address
  guardrailRoot     : Address
  elabClaimsRoot    : Address
  meterTotal        : Meter
  eventCount        : UInt64
  whirClaimDigest64 : Address
  deriving BEq, DecidableEq, Repr, Inhabited

namespace HostAdmissionReceipt

/-- Encode into canonical binary `F8 03` wire bytes (ZERO JSON):
    - `[0..2]`:     `[0xF8, 0x03]` (`Ix.TagRegistry.ObjectTag.hostAdmissionReceipt`)
    - `[2..66]`:    `hostSpecDigest` (`64 B`)
    - `[66..130]`:  `bindingHash` (`64 B`)
    - `[130..194]`: `contentRoot` (`64 B`, exact byte offset verified by `crates/ixde-git/src/issues.rs`!)
    - `[194..682]`: bound `eventsLogAddr`, `planAddr`, `grantAddr`, `guardrailRoot`,
                    `elabClaimsRoot`, 96-B `meterTotal`, 8-B `eventCount`, and `whirClaimDigest64`. -/
def encodeBytes (r : HostAdmissionReceipt) : List UInt8 :=
  [0xF8, 0x03] ++
  encAddr64 r.hostSpecDigest ++
  encAddr64 r.bindingHash ++
  encAddr64 r.contentRoot ++
  encAddr64 r.eventsLogAddr ++
  encAddr64 r.planAddr ++
  encAddr64 r.grantAddr ++
  encAddr64 r.guardrailRoot ++
  encAddr64 r.elabClaimsRoot ++
  r.meterTotal.encodeBytes ++
  encU64LE r.eventCount ++
  encAddr64 r.whirClaimDigest64

def encode (r : HostAdmissionReceipt) : ByteArray :=
  ByteArray.mk r.encodeBytes.toArray

/-- Fail-closed decoder for `F8 03` `HostAdmissionReceipt`: validates `Ix.TagRegistry.peekHeader`,
    zero trailing bytes, recomputed `bindingHash`, and recomputed `whirClaimDigest64`! -/
def decode (bytes : ByteArray) : Except String HostAdmissionReceipt := do
  let body ← stripTagRegistryHeader .hostAdmissionReceipt bytes
  let r ← requireNoTrailing "hostAdmissionReceipt" (do
    let (hostSpecDigest, r1) ← decAddr64 body
    let (bindingHash, r2) ← decAddr64 r1
    let (contentRoot, r3) ← decAddr64 r2
    let (eventsLogAddr, r4) ← decAddr64 r3
    let (planAddr, r5) ← decAddr64 r4
    let (grantAddr, r6) ← decAddr64 r5
    let (guardrailRoot, r7) ← decAddr64 r6
    let (elabClaimsRoot, r8) ← decAddr64 r7
    let (meterTotal, r9) ← Meter.decodeBytes r8
    let (eventCount, r10) ← decU64LE r9
    let (whirClaimDigest64, r11) ← decAddr64 r10
    return ({
      hostSpecDigest, bindingHash, contentRoot, eventsLogAddr,
      planAddr, grantAddr, guardrailRoot, elabClaimsRoot,
      meterTotal, eventCount, whirClaimDigest64
    }, r11))
  let expectedBind := computeHostBindingHash r.planAddr r.grantAddr r.eventsLogAddr
    r.guardrailRoot r.elabClaimsRoot
  if r.bindingHash != expectedBind then
    throw "hostAdmissionReceipt: bindingHash mismatch (tampered trace binding)"
  let expectedWhir := computeWhirTraceClaimDigest r.hostSpecDigest r.bindingHash r.contentRoot
    r.eventsLogAddr r.planAddr r.grantAddr r.guardrailRoot r.elabClaimsRoot
    r.meterTotal r.eventCount
  if r.whirClaimDigest64 != expectedWhir then
    throw "hostAdmissionReceipt: whirClaimDigest64 mismatch (tampered claim digest)"
  return r

/-- Canonical `64 B` `B2M16` content address of this `F8 03` receipt. -/
def address (r : HostAdmissionReceipt) : Address :=
  Address.b2m16Pure r.encode

/-- Exact `Digest64` claim digest passed into `Ix.Cert.V7.WhirEnvelopeHeader.claimDigest64`. -/
def toWhirClaimDigest64 (r : HostAdmissionReceipt) : Digest64 :=
  addressToDigest64 r.whirClaimDigest64

end HostAdmissionReceipt

/-! ## 3. Pure Deterministic `AgentM` Trace Verifier Kernel (`verifyTraceKernel`) -/

/-- Complete witness bundle checked deterministically by `verifyTraceKernel`. -/
structure TraceBundle (S : Sig) (α : Type) where
  plan              : AgentM S α
  planAddr          : Address
  grant             : Grant
  grantAddr         : Address
  budgetAccount     : BudgetAccount
  envRoot           : Address
  events            : List (Event S)
  eventsLog         : EventsLogEnvelope
  opAdmits          : Grant → S.Op → Bool
  opPrice           : S.Op → Meter
  expectedOutcome   : α
  guardrailReceipts : List (Address × GuardrailReceiptV2) := []
  elabClaims        : List BoundElabClaim := []
  stopLaneOps       : List ControlOp := [.stop, .recordFailure, .settlePending, .emergencyTerminateInfra]

/-- Structured fail-closed rejection reason from `verifyTraceKernel`. -/
inductive TraceVerifyError where
  | headerBindingMismatch (field : String)
  | eventCountMismatch (logCount traceCount : Nat)
  | tamperedEventsLogChain
  | replayFailed
  | outcomeMismatch
  | grantViolation
  | meterOverflow
  | meterLogMismatch
  | budgetExceeded
  | disjointAccountExceeded
  | stopLaneViolation
  | guardrailCheckFailed
  | elabClaimBindingFailed
  deriving BEq, DecidableEq, Repr

/-- Pure deterministic `AgentM` trace verifier kernel:
    checks `E9 0B` log integrity ∧ `Turn.resume` ∧ `∀ e, Grant.admits e` ∧
    `traceCost ≤ Meter` (12-D + disjoint `BudgetAccount`) ∧ `Stop`-lane invariance ∧
    bound `GuardrailGate` / `VerifyElabV2` receipts — emitting a canonical `F8 03`
    `HostAdmissionReceipt` bound to the exact Option D2 `CertiWHIR` claim digest! -/
def verifyTraceKernel {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    (b : TraceBundle S α) : Except TraceVerifyError HostAdmissionReceipt :=
  if b.eventsLog.header.planAddr ≠ b.planAddr then
    .error (.headerBindingMismatch "planAddr")
  else if b.eventsLog.header.grantAddr ≠ b.grantAddr then
    .error (.headerBindingMismatch "grantAddr")
  else if b.eventsLog.header.envRoot ≠ b.envRoot then
    .error (.headerBindingMismatch "envRoot")
  else if b.eventsLog.entries.length ≠ b.events.length then
    .error (.eventCountMismatch b.eventsLog.entries.length b.events.length)
  else if b.eventsLog.chainDigest ≠
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address) then
    .error .tamperedEventsLogChain
  else
    match resume b.plan b.events with
    | some (.ret actual) =>
      if actual ≠ b.expectedOutcome then
        .error .outcomeMismatch
      else if !(b.events.all fun e => b.opAdmits b.grant e.1) then
        .error .grantViolation
      else
        match meter12 b.opPrice b.events with
        | none => .error .meterOverflow
        | some totalMeter =>
          if totalMeter ≠ b.eventsLog.meterTotal then
            .error .meterLogMismatch
          else if !(totalMeter.leB b.grant.resourceBudget) then
            .error .budgetExceeded
          else if !(Meter.sum3LeB totalMeter b.budgetAccount.reserved
              b.budgetAccount.delegated b.budgetAccount.grant) then
            .error .disjointAccountExceeded
          else if !(b.stopLaneOps.all fun op =>
              !op.isStopLane || b.budgetAccount.admitControlOp b.budgetAccount.maxInboxDepth op) then
            .error .stopLaneViolation
          else if !(b.guardrailReceipts.all fun p => p.2.check p.1) then
            .error .guardrailCheckFailed
          else if !(b.elabClaims.all verifyBoundElabClaim) then
            .error .elabClaimBindingFailed
          else
            let eventsLogAddr := b.eventsLog.address
            let guardrailRoot := computeGuardrailRoot b.guardrailReceipts
            let elabClaimsRoot := computeElabClaimsRoot b.elabClaims
            let bindingHash := computeHostBindingHash b.planAddr b.grantAddr eventsLogAddr
              guardrailRoot elabClaimsRoot
            let eventCount := UInt64.ofNat b.events.length
            let whirClaimDigest64 := computeWhirTraceClaimDigest TRACE_KERNEL_SPEC_DIGEST
              bindingHash b.envRoot eventsLogAddr b.planAddr b.grantAddr
              guardrailRoot elabClaimsRoot totalMeter eventCount
            .ok {
              hostSpecDigest := TRACE_KERNEL_SPEC_DIGEST
              bindingHash
              contentRoot := b.envRoot
              eventsLogAddr
              planAddr := b.planAddr
              grantAddr := b.grantAddr
              guardrailRoot
              elabClaimsRoot
              meterTotal := totalMeter
              eventCount
              whirClaimDigest64
            }
    | _ => .error .replayFailed

/-! ## 4. Option D2 `< 500 KiB` `CertiWHIR` (`F9 04` / `F9 05`) Statement Bridge (Speed 2) -/

/-- Build the canonical 141-byte `Ix.Cert.V7.WhirEnvelopeHeader` (`F9 04` transparent or
    `F9 05` ZK) binding `receipt.whirClaimDigest64` and `innerVkDigest64` at locked production
    geometry (`logN = 20, numCols = 20, queryPowBits = 28`). -/
def mkWhirTraceHeader (receipt : HostAdmissionReceipt) (innerVkDigest64 : Digest64)
    (preset : WhirEnvelopePreset := .v7J) (zk : Bool := true) : WhirEnvelopeHeader :=
  { zk
    preset
    logN := 20
    queryPowBits := 28
    numCols := 20
    fixedOuterShape := true
    saltBytes := if zk then zkLeafSaltBytes.toUInt8 else 0
    innerVkDigest64
    claimDigest64 := receipt.toWhirClaimDigest64 }

/-- Assemble a complete bound `< 500 KiB` `F9 04`/`F9 05` `CertiWHIR` trace envelope
    (`141`-B header ++ `20 * 40`-B `Ext5` targets ++ inner WHIR proof body), enforcing
    `totalBytes ≤ whirMaxEnvelopeBytes` (`500 KiB`) fail-closed! -/
def encodeWhirTraceEnvelope (receipt : HostAdmissionReceipt) (innerVkDigest64 : Digest64)
    (targets : Array (Array UInt64)) (proofBody : ByteArray)
    (preset : WhirEnvelopePreset := .v7J) (zk : Bool := true) :
    Except String ByteArray := do
  let hdr := mkWhirTraceHeader receipt innerVkDigest64 preset zk
  let hdrBytes ← match hdr.encode true with
    | .ok bs => pure bs
    | .error e => throw s!"whirTraceEnvelope: header encode error: {repr e}"
  if targets.size != hdr.numCols then
    throw s!"whirTraceEnvelope: expected {hdr.numCols} Ext5 target columns, got {targets.size}"
  let targetBytes := encodeWhirTargetsWords targets
  let full := hdrBytes ++ targetBytes ++ proofBody
  if full.size > whirMaxEnvelopeBytes then
    throw s!"whirTraceEnvelope: size {full.size} exceeds 500 KiB cap ({whirMaxEnvelopeBytes})"
  return full

/-- Verify a bound `F9 04`/`F9 05` `CertiWHIR` trace envelope fail-closed against
    `(expectedReceipt, expectedInnerVk)`:
    1. Decodes & validates 141-byte `WhirEnvelopeHeader` (`< 500 KiB`, locked production geometry,
       `F9 04 00 06` or `F9 05 00 06`, mandatory `fixedOuterShape` & `64 B` salt for ZK).
    2. Checks `hdr.innerVkDigest64 == expectedInnerVk`.
    3. Checks `hdr.claimDigest64 == expectedReceipt.toWhirClaimDigest64`.
    4. Decodes & range-checks all `numCols * 5` Goldilocks `Ext5` target limbs (`< p`).
    5. Derives the cryptographically bound evaluation point `deriveWhirEvalPointWords hdr`! -/
def verifyWhirTraceEnvelope (expectedReceipt : HostAdmissionReceipt)
    (expectedInnerVk : Digest64) (envelopeBytes : ByteArray) :
    Except String (WhirEnvelopeHeader × Array (Array UInt64) × Array (Array UInt64)) :=
  match WhirEnvelopeHeader.decode envelopeBytes true true with
  | .error e => .error s!"whirTraceEnvelope: invalid header: {repr e}"
  | .ok hdr =>
    if decide (hdr.innerVkDigest64 ≠ expectedInnerVk) then
      .error "whirTraceEnvelope: innerVkDigest64 mismatch"
    else if decide (hdr.claimDigest64 ≠ expectedReceipt.toWhirClaimDigest64) then
      .error "whirTraceEnvelope: claimDigest64 mismatch (receipt/proof statement mismatch)"
    else
      match decodeWhirTargetsWords envelopeBytes whirHeaderLen hdr.numCols with
      | .error e => .error s!"whirTraceEnvelope: invalid Ext5 targets: {repr e}"
      | .ok targets =>
        .ok (hdr, targets, deriveWhirEvalPointWords hdr)

/-! ## 5. Machine-Checked Kernel Soundness & Binding Theorems (Standard Axioms Only) -/

private theorem ite_of_true {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_false {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

/-- Internal decomposition lemma extracting all verified invariants from `verifyTraceKernel b = .ok receipt`
    without ever unfolding cryptographic `Address.b2m16Pure` hashes. -/
private theorem verifyTraceKernel_elim {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {receipt : HostAdmissionReceipt}
    (h : verifyTraceKernel b = .ok receipt) :
    b.eventsLog.chainDigest =
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address) ∧
    resume b.plan b.events = some (.ret b.expectedOutcome) ∧
    (b.events.all fun e => b.opAdmits b.grant e.1) = true ∧
    (∃ totalMeter,
      meter12 b.opPrice b.events = some totalMeter ∧
      totalMeter = b.eventsLog.meterTotal ∧
      totalMeter.leB b.grant.resourceBudget = true ∧
      Meter.sum3LeB totalMeter b.budgetAccount.reserved b.budgetAccount.delegated b.budgetAccount.grant = true ∧
      (b.stopLaneOps.all fun op =>
        !op.isStopLane || b.budgetAccount.admitControlOp b.budgetAccount.maxInboxDepth op) = true ∧
      (b.guardrailReceipts.all fun p => p.2.check p.1) = true ∧
      (b.elabClaims.all verifyBoundElabClaim) = true ∧
      receipt = {
        hostSpecDigest := TRACE_KERNEL_SPEC_DIGEST
        bindingHash := computeHostBindingHash b.planAddr b.grantAddr b.eventsLog.address
          (computeGuardrailRoot b.guardrailReceipts) (computeElabClaimsRoot b.elabClaims)
        contentRoot := b.envRoot
        eventsLogAddr := b.eventsLog.address
        planAddr := b.planAddr
        grantAddr := b.grantAddr
        guardrailRoot := computeGuardrailRoot b.guardrailReceipts
        elabClaimsRoot := computeElabClaimsRoot b.elabClaims
        meterTotal := totalMeter
        eventCount := UInt64.ofNat b.events.length
        whirClaimDigest64 := computeWhirTraceClaimDigest TRACE_KERNEL_SPEC_DIGEST
          (computeHostBindingHash b.planAddr b.grantAddr b.eventsLog.address
            (computeGuardrailRoot b.guardrailReceipts) (computeElabClaimsRoot b.elabClaims))
          b.envRoot b.eventsLog.address b.planAddr b.grantAddr
          (computeGuardrailRoot b.guardrailReceipts) (computeElabClaimsRoot b.elabClaims)
          totalMeter (UInt64.ofNat b.events.length)
      }) := by
  rw [verifyTraceKernel] at h
  by_cases h1 : b.eventsLog.header.planAddr ≠ b.planAddr
  · rw [ite_of_true h1] at h; cases h
  rw [ite_of_false h1] at h
  by_cases h2 : b.eventsLog.header.grantAddr ≠ b.grantAddr
  · rw [ite_of_true h2] at h; cases h
  rw [ite_of_false h2] at h
  by_cases h3 : b.eventsLog.header.envRoot ≠ b.envRoot
  · rw [ite_of_true h3] at h; cases h
  rw [ite_of_false h3] at h
  by_cases h4 : b.eventsLog.entries.length ≠ b.events.length
  · rw [ite_of_true h4] at h; cases h
  rw [ite_of_false h4] at h
  by_cases h5 : b.eventsLog.chainDigest ≠
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address)
  · rw [ite_of_true h5] at h; cases h
  rw [ite_of_false h5] at h
  have hchain : b.eventsLog.chainDigest =
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address) :=
    Classical.byContradiction h5
  match hres : resume b.plan b.events with
  | none => rw [hres] at h; cases h
  | some (.tau _) => rw [hres] at h; cases h
  | some (.vis _ _) => rw [hres] at h; cases h
  | some (.ret actual) =>
    rw [hres] at h
    dsimp only at h
    by_cases h6 : actual ≠ b.expectedOutcome
    · rw [ite_of_true h6] at h; cases h
    rw [ite_of_false h6] at h
    have hout : actual = b.expectedOutcome := Classical.byContradiction h6
    subst hout
    match h7 : (b.events.all fun e => b.opAdmits b.grant e.1) with
    | false => rw [h7] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
    | true =>
      rw [h7] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      match hm12 : meter12 b.opPrice b.events with
      | none => rw [hm12] at h; cases h
      | some totalMeter =>
        rw [hm12] at h
        dsimp only at h
        by_cases h8 : totalMeter ≠ b.eventsLog.meterTotal
        · rw [ite_of_true h8] at h; cases h
        rw [ite_of_false h8] at h
        have hmLog : totalMeter = b.eventsLog.meterTotal := Classical.byContradiction h8
        match h9 : totalMeter.leB b.grant.resourceBudget with
        | false => rw [h9] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
        | true =>
          rw [h9] at h
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          match h10 : Meter.sum3LeB totalMeter b.budgetAccount.reserved
              b.budgetAccount.delegated b.budgetAccount.grant with
          | false => rw [h10] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
          | true =>
            rw [h10] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            match h11 : (b.stopLaneOps.all fun op =>
                !op.isStopLane || b.budgetAccount.admitControlOp b.budgetAccount.maxInboxDepth op) with
            | false => rw [h11] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
            | true =>
              rw [h11] at h
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              match h12 : (b.guardrailReceipts.all fun p => p.2.check p.1) with
              | false => rw [h12] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
              | true =>
                rw [h12] at h
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                match h13 : (b.elabClaims.all verifyBoundElabClaim) with
                | false => rw [h13] at h; simp only [Bool.not_false, ↓reduceIte] at h; cases h
                | true =>
                  rw [h13] at h
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
                  exact ⟨hchain, rfl, rfl, totalMeter, rfl, hmLog, h9, h10, rfl, rfl, rfl, rfl⟩

/-- **Headline Soundness Theorem (`verifyTraceKernel_sound`):**
    If `verifyTraceKernel b = .ok receipt`, then ALL 6 safety & semantic guarantees hold:
    1. Genuine execution: `AgentM.Runs b.plan b.events b.expectedOutcome`
    2. Grant admission: `∀ e ∈ b.events, b.opAdmits b.grant e.1 = true`
    3. 12-D budget conservation: `∃ m, meter12 b.opPrice b.events = some m ∧ m.Le b.grant.resourceBudget ∧ m = b.eventsLog.meterTotal ∧ Meter.Sum3Le m b.budgetAccount.reserved b.budgetAccount.delegated b.budgetAccount.grant`
    4. `Stop`-lane invariance: `∀ op ∈ b.stopLaneOps, op.isStopLane = true → b.budgetAccount.admitControlOp b.budgetAccount.maxInboxDepth op = true`
    5. GuardrailGate validity: `∀ p ∈ b.guardrailReceipts, p.2.check p.1 = true`
    6. Ordered `E9 0B` log integrity: `b.eventsLog.chainDigest = chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address)`! -/
theorem verifyTraceKernel_sound {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {receipt : HostAdmissionReceipt}
    (h : verifyTraceKernel b = .ok receipt) :
    Runs b.plan b.events b.expectedOutcome ∧
    (∀ e ∈ b.events, b.opAdmits b.grant e.1 = true) ∧
    (∃ totalMeter,
      meter12 b.opPrice b.events = some totalMeter ∧
      totalMeter.Le b.grant.resourceBudget ∧
      totalMeter = b.eventsLog.meterTotal ∧
      Meter.Sum3Le totalMeter b.budgetAccount.reserved b.budgetAccount.delegated b.budgetAccount.grant) ∧
    (∀ op ∈ b.stopLaneOps, op.isStopLane = true →
      b.budgetAccount.admitControlOp b.budgetAccount.maxInboxDepth op = true) ∧
    (∀ p ∈ b.guardrailReceipts, p.2.check p.1 = true) ∧
    (∀ p ∈ b.elabClaims, verifyBoundElabClaim p = true) ∧
    b.eventsLog.chainDigest =
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address) := by
  obtain ⟨hchain, hres, hgrant, totalMeter, hm12, hmLog, hleB, hsumB, hstopB, hgrB, helabB, _⟩ :=
    verifyTraceKernel_elim h
  refine ⟨runs_of_resume hres, List.all_eq_true.mp hgrant,
    ⟨totalMeter, hm12, Meter.leB_iff_le.mp hleB, hmLog, Meter.sum3LeB_iff.mp hsumB⟩,
    ?_, List.all_eq_true.mp hgrB, List.all_eq_true.mp helabB, hchain⟩
  intro op hop his
  have h1 := List.all_eq_true.mp hstopB op hop
  simp [his] at h1
  exact h1

/-- **Cryptographic Statement Binding Theorem (`hostReceipt_binds_eventsLog_and_grant`):**
    Any `F8 03` `HostAdmissionReceipt` emitted by `verifyTraceKernel` cryptographically binds
    `eventsLogAddr`, `grantAddr`, `planAddr`, `contentRoot = envRoot`, `bindingHash`, and
    the exact Option D2 `CertiWHIR` `whirClaimDigest64`! -/
theorem hostReceipt_binds_eventsLog_and_grant
    {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {receipt : HostAdmissionReceipt}
    (h : verifyTraceKernel b = .ok receipt) :
    receipt.hostSpecDigest = TRACE_KERNEL_SPEC_DIGEST ∧
    receipt.eventsLogAddr = b.eventsLog.address ∧
    receipt.grantAddr = b.grantAddr ∧
    receipt.planAddr = b.planAddr ∧
    receipt.contentRoot = b.envRoot ∧
    receipt.bindingHash = computeHostBindingHash b.planAddr b.grantAddr b.eventsLog.address
      (computeGuardrailRoot b.guardrailReceipts) (computeElabClaimsRoot b.elabClaims) ∧
    receipt.whirClaimDigest64 = computeWhirTraceClaimDigest receipt.hostSpecDigest
      receipt.bindingHash receipt.contentRoot receipt.eventsLogAddr receipt.planAddr
      receipt.grantAddr receipt.guardrailRoot receipt.elabClaimsRoot
      receipt.meterTotal receipt.eventCount := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrec⟩ := verifyTraceKernel_elim h
  rw [hrec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative control theorem: ANY grant violation in the trace causes `verifyTraceKernel` to fail closed! -/
theorem verifyTraceKernel_rejects_grant_violation
    {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {e : Event S}
    (hmem : e ∈ b.events) (hviol : b.opAdmits b.grant e.1 = false) :
    (verifyTraceKernel b).isOk = false := by
  cases hv : verifyTraceKernel b with
  | error _ => rfl
  | ok receipt =>
    exfalso
    have hadm := (verifyTraceKernel_sound hv).2.1 e hmem
    rw [hviol] at hadm
    cases hadm

/-- Negative control theorem: ANY 12-D `Meter` overspend (`¬ m ≤ grant.resourceBudget`) fails closed! -/
theorem verifyTraceKernel_rejects_overspend
    {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {m : Meter}
    (hm : meter12 b.opPrice b.events = some m)
    (hover : m.leB b.grant.resourceBudget = false) :
    (verifyTraceKernel b).isOk = false := by
  cases hv : verifyTraceKernel b with
  | error _ => rfl
  | ok receipt =>
    exfalso
    obtain ⟨m', hm', hle, _, _⟩ := (verifyTraceKernel_sound hv).2.2.1
    rw [hm] at hm'
    cases hm'
    have htrue := Meter.leB_iff_le.mpr hle
    rw [hover] at htrue
    cases htrue

/-- Negative control theorem: ANY tampered `E9 0B` `EventsLogEnvelope` `chainDigest` fails closed! -/
theorem verifyTraceKernel_rejects_tampered_log
    {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α}
    (htamper : b.eventsLog.chainDigest ≠
      chainHashList "ixde.events.log" (b.eventsLog.entries.map WireEventEntry.address)) :
    (verifyTraceKernel b).isOk = false := by
  cases hv : verifyTraceKernel b with
  | error _ => rfl
  | ok receipt =>
    exfalso
    exact htamper (verifyTraceKernel_sound hv).2.2.2.2.2.2

/-- Negative control theorem (`P1-8`): ANY unverified or tampered `BoundElabClaim` fails closed! -/
theorem verifyTraceKernel_rejects_unverified_elabClaim
    {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {b : TraceBundle S α} {cl : BoundElabClaim}
    (hmem : cl ∈ b.elabClaims) (hbad : verifyBoundElabClaim cl = false) :
    (verifyTraceKernel b).isOk = false := by
  cases hv : verifyTraceKernel b with
  | error _ => rfl
  | ok receipt =>
    exfalso
    have hok := (verifyTraceKernel_sound hv).2.2.2.2.2.1 cl hmem
    rw [hbad] at hok
    cases hok

/-- Negative control theorem: any oversized (`> 500 KiB`) `CertiWHIR` envelope fails closed! -/
theorem verifyWhirTraceEnvelope_rejects_oversized
    (expectedReceipt : HostAdmissionReceipt) (expectedInnerVk : Digest64)
    (envelopeBytes : ByteArray) (hsize : envelopeBytes.size > whirMaxEnvelopeBytes) :
    (verifyWhirTraceEnvelope expectedReceipt expectedInnerVk envelopeBytes).isOk = false := by
  unfold verifyWhirTraceEnvelope
  have hbad := whirEnvelope_oversized_rejected envelopeBytes hsize
  cases hd : WhirEnvelopeHeader.decode envelopeBytes true true with
  | error e => rfl
  | ok _ => simp [hd, Except.isOk, Except.toBool] at hbad

/-- Negative control theorem: any `CertiWHIR` envelope whose `claimDigest64` mismatches
    `expectedReceipt.toWhirClaimDigest64` fails closed! -/
theorem verifyWhirTraceEnvelope_rejects_claim_mismatch
    (expectedReceipt : HostAdmissionReceipt) (expectedInnerVk : Digest64)
    (envelopeBytes : ByteArray) (hdr : WhirEnvelopeHeader)
    (hdec : WhirEnvelopeHeader.decode envelopeBytes true true = .ok hdr)
    (hvk : hdr.innerVkDigest64 = expectedInnerVk)
    (hmis : hdr.claimDigest64 ≠ expectedReceipt.toWhirClaimDigest64) :
    (verifyWhirTraceEnvelope expectedReceipt expectedInnerVk envelopeBytes).isOk = false := by
  unfold verifyWhirTraceEnvelope
  simp [hdec, hvk, hmis, Except.isOk, Except.toBool]

end IxDE.TraceCert
