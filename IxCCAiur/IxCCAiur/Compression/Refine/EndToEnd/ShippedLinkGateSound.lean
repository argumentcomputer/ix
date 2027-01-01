import IxCCAiur.Compression.Refine.EndToEnd.StreamPack16AdapterSound
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
-- The driver-form lemmas (`strictOk` under an allowlist, the grouped call depth cap). Nothing
-- below uses them; the import is what makes the `IxCCAiurRefine` build check that file.
import IxCCAiur.CertifiedBuildGateLemmas
import CryptixProofs.CertiFRI.P3.WireRoundTrip
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.V7.Params
import Aiur.MultiStarkBridgeV7

/-! # The shipped-link gate's verdict gives the pinned headlines

`IxCC.AiurBackend.ShippedLinkGate.ok` is the Boolean the CI gate `Scripts/CheckIxvmFir.lean`
evaluates on the shipped link and exits by. This file proves that the Boolean being `true` gives
the pinned compiled-IxVM headlines of `StreamDriverFixedE2E`:

- `hyps_of_ok`: `ok = true` gives every Boolean hypothesis of the two pinned headlines, in the
  form the headlines state them (`hStrict`, `hLinked`, `hsys`, `hdec`, `hkey`, `hbase`, `hplain`,
  `hfixed`, `hroot`, `hpin`, `hT`, `hCount`, `hExpand`, `hPtrSlope`, `hPtrSlack`, `hRom`, `hbl`,
  `hqn`, `hqpow`);
- `pinned_package_and_key_of_ok`: `ok = true` gives that the package bytes are the encoding of
  this link's certificate and that the keys file pins their BLAKE3 and the key's;
- `shipped_link_gate_single_run`, `shipped_link_gate_two_run`: the conclusions of
  `compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` and
  `compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` from `ok = true`.

## What the two theorems still assume

Each hypothesis other than `hOk` is listed in the statement:

- `hΩ`: the model assumption of the headlines (`Ix.Kernel.VSet.OmegaUniverses`).
- `hFront`, `hLink`, `hb`, `hex`, `hk`: equations saying that `fr`, `l`, `pc`, `ex` and `key` are
  what the shipped front, link, per-chip build, execution export and key generation return.
  The gate obtains its arguments by running exactly these functions, so a gate run that reaches
  its verdict has exhibited each of them. `hFuel` and `hFold` of the headlines hold by the
  definition of `ShippedLinkGate.link`.
- `hBind`, `hRunTrans`: the translator binding on the front. The gate does not evaluate these;
  `Scripts/VerifyIxvmTranslateClosure.sh` does, on the same closure bytes.

No statement of `StreamDriverFixedE2E` changes; the theorems below apply the headlines as they
stand. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.ShippedLinkGateSound

variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontAutoCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.StreamBindings (checkLinked)
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire
open Refine.Lenient
open Refine.Range (Collision)
open Refine.Aggr.FixedChildBridge Refine.Aggr.FixedTraversal
open Refine.EndToEnd.CompiledIxVM128 (wireOk_of_pinnedKeyOk)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion)
open Refine.EndToEnd.StreamDriverFixedE2E
  (compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto
   compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto)

universe u

/-! ## Section 1: A list of checks as a conjunction -/

/-- The checks of a list, as a conjunction of `= true` facts. -/
def AllTrue : List (String × Bool) → Prop
  | [] => True
  | (_, b) :: cs => b = true ∧ AllTrue cs

theorem allTrue_of_allHold {cs : List (String × Bool)}
    (h : IxCC.AiurBackend.ShippedLinkGate.allHold cs = true) : AllTrue cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨n, b⟩ := c
    unfold IxCC.AiurBackend.ShippedLinkGate.allHold at h ih
    rw [List.all_cons, Bool.and_eq_true] at h
    show b = true ∧ AllTrue cs
    exact ⟨h.1, ih h.2⟩

/-! ## Section 2: `hdec` from the gate's round-trip check -/

/-- **`hdec` from the gate's check.** If a key passes the wire-width check and the encoding of
the key decodes at all, it decodes to the key: `decodeKey` runs the key decoder, which inverts
the encoder on keys within the wire widths, and then `Key.check`. The gate's check compares the
re-encoding as well; only the success of the decode is used here. -/
theorem decodeKey_encodeKey_of_roundTrip {k : Key} (hw : k.wireOk = true)
    (h : (match decodeKey (encodeKey k) with
      | some k' => (encodeKey k').data == (encodeKey k).data
      | none => false) = true) :
    decodeKey (encodeKey k) = some k := by
  have hdk : decodeKey (encodeKey k) = if k.check then some k else none := by
    simp only [decodeKey, encodeKey, run_mk (key_inverts k (Key.wireOk_spec hw) [])]
  rw [hdk] at h ⊢
  revert h
  cases k.check with
  | true => intro _; rfl
  | false => intro h; exact absurd (show false = true from h) Bool.false_ne_true

/-! ## Section 3: The verdict gives the headlines' Boolean hypotheses -/

/-- **The gate's verdict gives every Boolean hypothesis of the pinned headlines**, each in the
form the headlines state it, with `rootIdx = 0`, `entryIdx = 0`, `constFold = true`,
`fuelEraseMin = ShippedLinkGate.fuelEraseMin`, `vkBytes = encodeKey key` and the package, source
and digest bytes of the pins. In order: `hsys`, `hStrict`, `hLinked`, `hdec`, `hkey`, `hbase`,
`hplain`, `hfixed`, `hroot`, `hpin`, `hT`, `hCount`, `hExpand`, `hPtrSlope`, `hPtrSlack`, `hRom`,
`hbl`, `hqn`, `hqpow`. -/
theorem hyps_of_ok
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true) :
    ∃ sys : System Goldilocks Digest,
      key.toPinnedSystem = some sys ∧
      (evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin true 0
        (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName
        true true true true).strictOk = true ∧
      checkLinked l = true ∧
      decodeKey (encodeKey key) = some key ∧
      Pinned.keyOk key = true ∧
      Pinned.keyedBaseOk key = true ∧
      Pinned.keyedPlainOk key = true ∧
      Pinned.noFixedOk key = false ∧
      rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) 0 = true ∧
      checkCompiledIxVMKeyPinPerChip pc ex pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest = true ∧
      fixedTraceOk sys
        (FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true ∧
      pc.cert.compiled.inlined.program.functions.length = 1706 ∧
      pc.cert.compiled.inlined.maxExpandDepth = 5 ∧
      activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 ∧
      activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 ∧
      effectiveRomDepthBound pc.cert.compiled.system
        pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 ∧
      key.params.logBlowup = 2 ∧ 128 ≤ key.params.numQueries ∧
      key.params.queryPowBits = 20 := by
  obtain ⟨_hNoTmp, _hAlDigest, _hAlSched, _hAlFront, _hFuelErase, hStrict, _hStrictDrv, hLinked,
    hSlope, hSlack, _hPinPtr, _hPinFuel, _hPkgHex, _hVkHex, _hEntry, _hPinHex, hsysB, hdecB,
    hkey, hbase, hplain, hfixedB, hroot, _hPkgBytes, hpin, hTB, hCount, hExpand, hRom, hParams,
    _⟩ := allTrue_of_allHold hOk
  obtain ⟨sys, hsys⟩ := Option.isSome_iff_exists.mp hsysB
  have hdec : decodeKey (encodeKey key) = some key :=
    decodeKey_encodeKey_of_roundTrip (wireOk_of_pinnedKeyOk hkey) hdecB
  have hfixed : Pinned.noFixedOk key = false := by
    revert hfixedB
    cases Pinned.noFixedOk key with
    | false => intro _; rfl
    | true => intro h; exact absurd (show false = true from h) Bool.false_ne_true
  have hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true := by
    rw [hsys] at hTB
    exact (FixedTables.fixedTraceOkExec_eq sys _).symm.trans hTB
  rw [Bool.and_eq_true, Bool.and_eq_true] at hParams
  obtain ⟨⟨hbl, hqn⟩, hqpow⟩ := hParams
  exact ⟨sys, hsys, hStrict, hLinked, hdec, hkey, hbase, hplain, hfixed, hroot, hpin, hT,
    eq_of_beq hCount, eq_of_beq hExpand, eq_of_beq hSlope, eq_of_beq hSlack, eq_of_beq hRom,
    eq_of_beq hbl, of_decide_eq_true hqn, eq_of_beq hqpow⟩

/-- **The gate's verdict ties the package and the key to the committed pins.** The package bytes
are the encoding of this link's certificate, `tools/ixvm-c.pin.json` and the `ixvm-c` line of
`tools/formal-aiur.keys` record the package's BLAKE3, and that line records the BLAKE3 of the
encoded key. -/
theorem pinned_package_and_key_of_ok
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true) :
    checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes = true ∧
    (pins.pin.getObjValAs? String "package_blake3").toOption =
      some (IxCC.AiurBackend.Driver.blake3Hex pins.packageBytes) ∧
    IxCC.AiurBackend.ShippedLinkGate.keysField pins.keysText "ixvm-c" 1 =
      some (IxCC.AiurBackend.Driver.blake3Hex pins.packageBytes) ∧
    IxCC.AiurBackend.ShippedLinkGate.keysField pins.keysText "ixvm-c" 2 =
      some (IxCC.AiurBackend.Driver.blake3Hex (encodeKey key)) := by
  obtain ⟨_hNoTmp, _hAlDigest, _hAlSched, _hAlFront, _hFuelErase, _hStrict, _hStrictDrv, _hLinked,
    _hSlope, _hSlack, _hPinPtr, _hPinFuel, hPkgHex, hVkHex, _hEntry, _hPinHex, _hsysB, _hdecB,
    _hkey, _hbase, _hplain, _hfixedB, _hroot, hPkgBytes, _hpin, _hTB, _hCount, _hExpand, _hRom,
    _hParams, _⟩ := allTrue_of_allHold hOk
  rw [Bool.and_eq_true] at hPkgHex
  exact ⟨hPkgBytes, eq_of_beq hPkgHex.1, eq_of_beq hPkgHex.2, eq_of_beq hVkHex⟩

/-- **The gate's verdict guarantees verify-time key-only acceptance (`W7` / `R19` G3)**:
any key passing `ShippedLinkGate.ok` automatically passes both `verifyTimeKeyOnlyCheck` (runnable
on `vkBytes` alone on `--ixvm-vk` paths) and `verifyTimeKeyWithFixedCheck` (with `sourceBytes`),
at `ConsumerKeyCheck.ixvmClaimLength = 10`. -/
theorem verifyTimeKeyOnlyCheck_of_ok
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true) :
    verifyTimeKeyOnlyCheck ConsumerKeyCheck.ixvmClaimLength (encodeKey key) = true ∧
    verifyTimeKeyWithFixedCheck ConsumerKeyCheck.ixvmClaimLength (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) = true := by
  obtain ⟨_sys, _hsys, _hStrict, _hLinked, hdec, hkey, hbase, hplain, _hfixed, _hroot, hpin, _hT,
    _hCount, _hExpand, _hPtrSlope, _hPtrSlack, _hRom, hbl, hqn, hqpow⟩ := hyps_of_ok hOk
  exact verifyTimeKeyOnlyCheck_of_consumerKeyCheck hdec
    (checkCompiledIxVMKeyPinPerChip_spec hpin).consumerChecked hkey hbase hplain hbl hqn hqpow

/-! ## Section 4: The pinned headlines from the verdict -/

/-- **The single-run pinned headline from the gate's verdict.** If the shipped front returns
`fr`, the shipped link at the row profile `profileRows` returns `l`, the per-chip build of `l`
returns `pc` with execution export `ex` and key `key`, and the gate's verdict on these and the
committed pins is `true`, then the key has a pinned system `sys` and the conclusion of
`compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` holds at
`entryIdx = 0`, with the key bytes `encodeKey key` and the package, source and digest bytes of
the pins. The remaining hypotheses are the model assumption `hΩ` and the translator binding
`hBind`, `hRunTrans`. -/
theorem shipped_link_gate_single_run
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.ShippedLinkGate.front bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.ShippedLinkGate.link ci fr profileRows = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44)) := by
  obtain ⟨sys, hsys, hStrict, hLinked, hdec, hkey, hbase, hplain, hfixed, hroot, hpin, hT,
    hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hbl, hqn, hqpow⟩ := hyps_of_ok hOk
  have hFrontDrv : frontAutoCertified bytes IxCC.AiurBackend.ShippedLinkGate.roots
      ci.limits ci.noInlineAddrs ci.frontOpts = .ok fr := hFront
  have hLinkDrv : linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
      true false false IxCC.AiurBackend.ShippedLinkGate.compression true
      IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin true true false true true true
      profileRows = .ok l := hLink
  have hFuel : IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin = 4611686018427387903 := by decide
  exact ⟨sys, hsys,
    compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto hΩ
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hb hex hk hsys hdec hkey hbase hplain
      hfixed hroot hpin hT hCount hExpand hFuel rfl hPtrSlope hPtrSlack hRom hbl hqn hqpow s₀⟩

/-- **The two-run pinned headline from the gate's verdict.** As `shipped_link_gate_single_run`,
with the conclusion of
`compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked`. -/
theorem shipped_link_gate_two_run
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.ShippedLinkGate.front bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.ShippedLinkGate.link ci fr profileRows = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor 0 dB (outB out.1.2.1).1 ∧
                ClaimsFor 0 dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43)) := by
  obtain ⟨sys, hsys, hStrict, hLinked, hdec, hkey, hbase, hplain, hfixed, hroot, hpin, hT,
    hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hbl, hqn, hqpow⟩ := hyps_of_ok hOk
  have hFrontDrv : frontAutoCertified bytes IxCC.AiurBackend.ShippedLinkGate.roots
      ci.limits ci.noInlineAddrs ci.frontOpts = .ok fr := hFront
  have hLinkDrv : linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
      true false false IxCC.AiurBackend.ShippedLinkGate.compression true
      IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin true true false true true true
      profileRows = .ok l := hLink
  have hFuel : IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin = 4611686018427387903 := by decide
  exact ⟨sys, hsys,
    compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto hΩ
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hb hex hk hsys hdec hkey hbase hplain
      hfixed hroot hpin hT hCount hExpand hFuel rfl hPtrSlope hPtrSlack hRom hbl hqn hqpow s₀⟩

/-! ## Section 4b: IX-19 Content-Fidelity Upgrade & Live Ix 0.6 Pure Protocol `v7` + 29-Binding `B2M16` + 40-Chip Vectorized Gate Soundness -/

/-- **IX-19 Content-Fidelity Upgrade of `shipped_link_gate_single_run`:**
upgrades `IxVMVSetFullLeafConclusion hΩ d` to `IxVMVSetFullFidelityLeafConclusion hΩ d`
(wiring `OwnedPublicFidelity`, `verify_leaf_fidelity_selfContained_VSet`, and all-declaration
`no-False` across mutual defs and single/mutual/nested uniform inductive blocks). -/
theorem shipped_link_gate_single_run_fidelity
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.ShippedLinkGate.front bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.ShippedLinkGate.link ci fr profileRows = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.ShippedLinkGate.ok ci fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧
                ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44)) := by
  obtain ⟨sys, hsys, hMod, hPin, hCl, hImp, verifyM, hv, hBound⟩ :=
    shipped_link_gate_single_run hΩ hFront hLink hBind hRunTrans hb hex hk hOk s₀
  let T := FixedTables.fixedTrace sys
    (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
  refine ⟨sys, hsys, hMod, hPin, hCl, hImp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  obtain ⟨h124, h60, h80⟩ := hBound A adv Q W hQ hW out
  have hmono :
      prob (fun r l =>
          AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧
            ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] :=
    prob_mono (fun _ _ ⟨hacc, d, hcl, hnot⟩ =>
      ⟨hacc, d, hcl, fun hFull =>
        hnot (Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion
          hΩ hFull.1.1)⟩) _ _
  exact ⟨hmono.trans h124, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- Any `FriParams` passing `ShippedLinkGate.checkV7FriParams` satisfies `Ix.Cert.V7.meetsCdhz25Floor`
and `MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0` at `lb=3, mla=4, lfp=8, q≥187, qpow=28, cpow=0`. -/
theorem meetsCdhz25Floor_of_checkV7FriParams {fri : Cryptix.CertiFRI.FriParams}
    (h : IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams fri = true) :
    Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params fri) = true ∧
    MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 fri = true ∧
    fri.logBlowup = 3 ∧ fri.maxLogArity = 4 ∧ fri.logFinalPolyLen = 8 ∧
    187 ≤ fri.numQueries ∧ fri.queryPowBits = 28 ∧ fri.commitPowBits = 0 := by
  unfold IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams
    IxCC.AiurBackend.ShippedLinkGate.v7LogBlowup
    IxCC.AiurBackend.ShippedLinkGate.v7MaxLogArity
    IxCC.AiurBackend.ShippedLinkGate.v7LogFinalPolyLen
    IxCC.AiurBackend.ShippedLinkGate.v7NumQueries
    IxCC.AiurBackend.ShippedLinkGate.v7QueryPowBits at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩, hqpow⟩, hcpow⟩ := h
  have hcdhz : Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params fri) = true := by
    unfold Ix.Cert.V7.meetsCdhz25Floor IxCC.AiurBackend.ShippedLinkGate.friToV7Params
    simp [hlb, hmla, hlfp, hq, hqpow, hcpow]
  have hfri : MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 fri = true := by
    unfold MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri
    simp [hlb, hmla, hlfp, hq, hqpow, hcpow]
  exact ⟨hcdhz, hfri, hlb, hmla, hlfp, hq, hqpow, hcpow⟩

/-- **Unpack every live Ix 0.6 Pure Protocol `v7` + 29-binding `B2M16` + 40-chip horizontally
vectorized guard from `ShippedLinkGate.shippedV7LinkGate = true`, including BOTH exact 64-byte
`B2M16` verifying-key pin equalities (`ixvm-c` = `b2m16Pure vkV7Bytes` AND `ixvm-c-vk64` =
`k.vkDigest64.toBytes`).** -/
theorem v7Hyps_of_shippedV7LinkGate
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {vkV7Bytes : ByteArray}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vkV7Bytes pins = true) :
    fr.origRootCount = none ∧
    pins.allowlist.length = 29 ∧
    (evaluateCertifiedCutoverChecks l IxCC.AiurBackend.ShippedLinkGate.fuelEraseMin true 0
      (some fr) none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName
      true true true true).strictOk = true ∧
    IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29 fr.levels.src l = true ∧
    l.boundFunIds.length = 29 ∧
    vcert.vplan.checkValidLanesCapped = true ∧
    vcert.vplan.checkValid = true ∧
    vcert.entries.length = 41 ∧
    IxCC.AiurBackend.ShippedLinkGate.checkPinV7B2M16Metadata pins.pin pins.keysText = true ∧
    rootChecksFields16B vcert.base (callableIndexFast (certBytecodeOf vcert.base ex)) 0 = true ∧
    vcert.base.compiled.inlined.program.functions.length = 1706 ∧
    vcert.base.compiled.inlined.maxExpandDepth = 5 ∧
    activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 ∧
    activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 ∧
    effectiveRomDepthBound vcert.base.compiled.system
      vcert.base.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 ∧
    ∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params k.sys.fri) = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      k.sys.fri.logBlowup = 3 ∧
      k.sys.fri.maxLogArity = 4 ∧
      k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧
      k.sys.fri.queryPowBits = 28 ∧
      k.sys.fri.commitPowBits = 0 ∧
      k.sys.maxLogDegree = MultiStark.V7.PureVerifierV7.v7MaxLogDegree k.sys.fri.logBlowup false ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c") =
        some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c-vk64") =
        some k.vkDigest64.toBytes := by
  obtain ⟨hNoTmp, _hAlDigest, hAlCount, _hAlSched, _hAlFront, _hFuelErase, hStrict, _hStrictDrv,
    hLinked29, hVec, hPinMeta, hSlope, hSlack, _hPkgHex, _hEntry, _hPinHex, hroot,
    hCount, hExpand, hRom, hV7Key, _⟩ := allTrue_of_allHold hOk
  have hNoTmpEq : fr.origRootCount = none := Option.isNone_iff_eq_none.mp hNoTmp
  have hBound29 := (IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29_sound hLinked29).1
  rw [Bool.and_eq_true] at hVec
  have hV41 : vcert.entries.length = 41 := eq_of_beq hVec.2
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | none => rw [hdk] at hV7Key; exact nomatch hV7Key
  | some k =>
    rw [hdk] at hV7Key
    obtain ⟨hFri, hCdhzV7, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hPinV7, hAdmH, hNoMemseg, hMaxDegEq, hMaxDeg25, hFullDig, hVk64Dig⟩ :=
      IxCC.AiurBackend.ShippedLinkGate.checkV7KeyDecodedPin_sound hV7Key
    have hNumQ : IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries := by
      simp [IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries, hdk]
    exact ⟨hNoTmpEq, eq_of_beq hAlCount, hStrict, hLinked29, hBound29,
      vcert.validLanesCapped, vcert.valid, hV41, hPinMeta, hroot,
      eq_of_beq hCount, eq_of_beq hExpand, eq_of_beq hSlope, eq_of_beq hSlack, eq_of_beq hRom,
      k, rfl, hNumQ, hFri, hCdhzV7, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hMaxDegEq, hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩

/-- The live per-chip metadata gate checks the exact FIR packer used in
the linked program. This consequence needs no vectorization certificate. -/
theorem pack16_of_okV7Metadata
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (ok : IxCC.AiurBackend.ShippedLinkGate.okV7Metadata ci fr l pc ex pins = true) :
    IxCC.AiurBackend.StreamBindings.Pack16.Executes fr.levels.src l := by
  have checks := allTrue_of_allHold ok
  exact IxCC.AiurBackend.StreamBindings.Pack16.executes checks.2.2.2.2.2.2.2.2.1

/-- The full v7 vectorized gate discharges the same executable FIR call. -/
theorem pack16_of_shippedV7LinkGate
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {vk : ByteArray} {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (ok : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vk pins = true) :
    IxCC.AiurBackend.StreamBindings.Pack16.Executes fr.levels.src l :=
  IxCC.AiurBackend.StreamBindings.Pack16.executes (v7Hyps_of_shippedV7LinkGate ok).2.2.2.1

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack16_of_okV7Metadata

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack16_of_shippedV7LinkGate

open IxCC.AiurBackend.StreamBindings (checkLinkedB2M16_29 checkLinkedB2M16_29_sound)
open IxCC.AiurBackend.StreamBindings.Pack16 (Implements implements)
open IxCC.AiurBackend.ShippedLinkGate (fuelEraseMin)

private theorem pack16_stream {fr : Front} {l : TypedLinked}
    (strict : (evaluateCertifiedCutoverChecks l fuelEraseMin true 0 (some fr) none
       IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName true true true true).strictOk = true)
    (bound : checkLinkedB2M16_29 fr.levels.src l = true)
    (slope slack cap : Nat) : Implements fr.levels.src l slope (slack + 1) cap := by
  have elim := (checkLinkedB2M16_29_sound bound).2.1
  have mandatory := (IxCCAiur.IxVM.CompiledDriverBridge.strictOk_parts_fusedStream_cdb strict).1
  have cut := IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_fusedStream_implies_hyps
    l fuelEraseMin 0 (some fr) true elim mandatory
  exact implements cut bound (Nat.succ_le_succ (Nat.zero_le _))

/-- The installed per-chip checks imply bounded execution on the packer in
the virtual stream world computed from this link's pre-fusion functions. -/
theorem pack16_stream_of_okV7Metadata
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (ok : IxCC.AiurBackend.ShippedLinkGate.okV7Metadata ci fr l pc ex pins = true)
    (slope slack cap : Nat) : Implements fr.levels.src l slope (slack + 1) cap := by
  have checks := allTrue_of_allHold ok
  exact pack16_stream checks.2.2.2.2.2.2.1 checks.2.2.2.2.2.2.2.2.1 slope slack cap

/-- The same part of the execution hook follows from a successful full
v7 gate, independently of any assumptions about the other bindings. -/
theorem pack16_stream_of_shippedV7LinkGate
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {vk : ByteArray} {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (ok : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vk pins = true)
    (slope slack cap : Nat) : Implements fr.levels.src l slope (slack + 1) cap := by
  obtain ⟨_, _, strict, checked, _⟩ := v7Hyps_of_shippedV7LinkGate ok
  exact pack16_stream strict checked slope slack cap

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack16_stream_of_okV7Metadata

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack16_stream_of_shippedV7LinkGate

/-- **Live Ix 0.6 Pure Protocol `v7` + 29-Binding `B2M16` + 40-Chip Horizontally Vectorized Gate
Soundness Capstone (`shippedV7LinkGate_sound`):**
Wires `ShippedLinkGate.shippedV7LinkGate = true` directly to:
1. `V7PureVerifier.decodeV7Key` + `Ix.Cert.V7.meetsCdhz25Floor` (`CDHZ25` floor at `lb=3, mla=4,
   lfp=8, q≥187, qpow=28, maxLogDegree=25`, `pinningOkV7`, `admissibleHeightOkV7`, zero forbidden
   `MEMSEG`), with FRI queries bound directly to `v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries`
   (`187 ≤ k.sys.fri.numQueries`) and BOTH exact 64-byte `B2M16` verifying-key pin equalities
   (`ixvm-c` = `b2m16Pure vkV7Bytes` AND `ixvm-c-vk64` = `k.vkDigest64.toBytes`),
2. `StreamBindings.checkLinkedB2M16_29_sound` (29 live `B2M16` bindings including `b2m16.compress64` & `ixvm.bytes.pack16_mod`, zero `blake3.*`, `BytesPrimWorld`/`KernelPrimWorld`/`CodecPrimWorld`),
3. `Aiur.Trace.exportTraceSectionWithVectorize_safety` (certified vectorized trace export at 40 horizontally vectorized chips, `VectorizedPlan.checkValidLanesCapped`), and
4. `Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo` +
   `lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod` +
   `CompiledChain.evalFnBoundedCells_of_vectorizedCheckMemo` → `IxVMVSetFullFidelityLeafConclusion hΩ d8`
   (concrete `VSet.{u}` `Model`, `Consistent`, `no-False`, and IX-19 `OwnedPublicFidelity` across
   singletons, mutual defs, and uniform inductive blocks). -/
theorem shippedV7LinkGate_sound
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {vkV7Bytes : ByteArray}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vkV7Bytes pins = true)
    {rowCap : Nat} (hrowCap : rowCap ≤ 2 ^ 39)
    (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap
      l.prepared.environment.source l.entry vcert.base)
    {d16 : Digest16}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system ⟨l.entry, wires, output⟩)
    {root : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root =
      Aiur.Circuit.Erasure.message vcert.base.compiled.system ⟨l.entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires
      (Aiur.entryValues ((List.ofFn d16).map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta)
    (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (isZk : Bool)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan
      fixedMaps romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout
      isZk (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ rowCap)
    (hromLen : (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ rowCap)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps
        romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk
        (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware)
      traces < Aiur.Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
      (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces))
    (hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base,
      ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system)
      (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    l.boundFunIds.length = 29 ∧
    vcert.entries.length = 41 ∧
    vcert.vplan.checkValidLanesCapped = true ∧
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params k.sys.fri) = true ∧
      k.sys.fri.logBlowup = 3 ∧ k.sys.fri.maxLogArity = 4 ∧ k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧ k.sys.fri.queryPowBits = 28 ∧ k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c") =
        some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c-vk64") =
        some k.vkDigest64.toBytes) ∧
    (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).Valid ∧
    Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d16 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, _, hBound29, hLanes, hValid, hV41, _, _, _, _, _, _, _,
    k, hdk, hNumQ, _, hCdhz, _, hlb3, hmla4, hlfp8, hq187, hqpow28, _, _, hMaxDeg25,
    hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩ :=
    v7Hyps_of_shippedV7LinkGate hOk
  set rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
    (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
  have hromValid : rom.Valid :=
    Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
      Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus callableId idOk vcert.vplan hValid
      vcert.base.wellFormedActivation names fixedMaps romWidths hndRom hromWidths
      3 Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk
      (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware
      root ivlsOf hdisj traces hsat hromCnt
  have hctx : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Aiur.Circuit.Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp hctxEmpty
    exact Aiur.Circuit.System.checkContext_iff.mpr
      ⟨hformed, hpub, Aiur.Circuit.Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨vrows, hwtLe, hchecked⟩ :=
    Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo
      callableId idOk vcert.vplan hValid vcert.base.wellFormedActivation names fixedMaps romWidths
      3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk
      (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware
      root (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces hsat
      Aiur.MultiStarkBridge.goldilocks_smallCast_modulus
      Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth hshaped hctx
  obtain ⟨rows, value, heap, hrowsLen, _, hevalB, hrep, hcells, hromDecValid⟩ :=
    evalFnBoundedCells_of_vectorizedCheckMemo vcert hromValid signed rooted outside
      (hwtLe.trans hrowsBound) hrowCap hchecked arguments decoded
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOkP, hv⟩ := hProg d16 rom rows heap hromValid hromLen hrowsLen hcells hromDecValid hevalB
  have hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16 :=
    ixvmCompiledConclusion_of_verify_eq_one Ix.Kernel.VSet.{u} hOkP hv
  exact ⟨hBound29, hV41, hLanes,
    ⟨k, hdk, hNumQ, hCdhz, hlb3, hmla4, hlfp8, hq187, hqpow28, hMaxDeg25,
      hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩,
    hromValid,
    Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion hΩ hConc⟩

/-- **Vectorized Trace-Export Safety Composition for `shippedV7LinkGate`:**
Composes `v7Hyps_of_shippedV7LinkGate` with `Aiur.Trace.exportTraceSectionWithVectorize_safety`
so any exported vectorized trace section accompanying a passing `shippedV7LinkGate` verdict yields
both the live 29-binding `B2M16` / 40-vectorized-chip / Pure `v7` key facts (including BOTH exact
`ixvm-c` = `b2m16Pure vkV7Bytes` and `ixvm-c-vk64` = `k.vkDigest64.toBytes` digest equalities and
`187 ≤ k.sys.fri.numQueries`) and the certified `Grouping.checkPlanCertificate`, `exportSafetyOk`,
and `VectorizedPlan.checkValidLanesCapped` + `vectorizedPlanWireLimitsOk` safety witness. -/
theorem shippedV7LinkGate_exportTraceSectionWithVectorize_sound
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {vkV7Bytes : ByteArray}
    {pins : IxCC.AiurBackend.ShippedLinkGate.Pins}
    (hOk : IxCC.AiurBackend.ShippedLinkGate.shippedV7LinkGate ci fr l vcert ex vkV7Bytes pins = true)
    {encoding : Aiur.Ixon.FieldEncoding} {modulus : Nat} {encode : Fp → Nat}
    {program : Aiur.Program Fp} {artifact : Aiur.Optimized.Artifact Fp}
    {physical : Aiur.Optimized.Physical.Prepared artifact}
    {original : Aiur.Execution.Bytecode Fp} {cfg : Aiur.Optimized.Depth.Config}
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    {bytecode : Aiur.Execution.Bytecode Fp}
    {groups : List (String × List String)}
    {vectorize : List (String × Nat)}
    {autoVectorize : Option Aiur.Optimized.Vectorize.VectorizeConfig}
    {rowCounts : String → Option Nat}
    {replays : Option (List (Except String (Aiur.Trace.Replay Fp)))}
    {blowup? extDegree? : Option Nat}
    {trace : ByteArray} {decisions : List Aiur.Optimized.Vectorize.VectorizeDecision}
    (hExport : Aiur.Trace.exportTraceSectionWithVectorize encoding modulus encode program artifact
      physical original cfg measures bytecode groups vectorize autoVectorize rowCounts replays
      blowup? extDegree? = .ok (trace, decisions)) :
    l.boundFunIds.length = 29 ∧
    vcert.entries.length = 41 ∧
    vcert.vplan.checkValidLanesCapped = true ∧
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params k.sys.fri) = true ∧
      187 ≤ k.sys.fri.numQueries ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c") =
        some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 pins.keysText "ixvm-c-vk64") =
        some k.vkDigest64.toBytes) ∧
    (∃ plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system)
        (Aiur.Trace.buildCallableLookup bytecode).2.2,
      Aiur.Optimized.Grouping.checkPlanCertificate (Aiur.Optimized.Depth.system cfg physical.system)
        plan.singles plan.groups = true ∧
      Aiur.Trace.exportSafetyOk modulus program physical cfg measures
        (Aiur.Trace.buildCallableLookup bytecode).1
        (Aiur.Optimized.Depth.system cfg physical.system).chips plan = true ∧
      (let specs := (Aiur.Trace.selectVectorizeSpecs physical plan
          (fun nm => (Aiur.Trace.buildCallableLookup bytecode).2.1[nm]?.getD 0)
          vectorize autoVectorize rowCounts).1
       let wp := Aiur.Trace.effectiveWireParams autoVectorize blowup? extDegree?
       specs.isEmpty = true ∨
       ∃ vp : Aiur.Optimized.Vectorize.VectorizedPlan (Aiur.Optimized.Depth.system cfg physical.system)
           (Aiur.Trace.buildCallableLookup bytecode).2.2,
         Aiur.Optimized.Vectorize.VectorizedPlan.build plan specs = .ok vp ∧
         vp.checkValidLanesCapped = true ∧
         Aiur.Trace.vectorizedPlanWireLimitsOk
           (fun nm => (Aiur.Trace.buildCallableLookup bytecode).2.1[nm]?.getD 0) vp
           wp.1 wp.2 = true)) := by
  obtain ⟨_, _, _, _, hBound29, hLanes, _, hV40, _, _, _, _, _, _, _,
    k, hdk, hNumQ, _, hCdhz, _, _, _, _, hq187, _, _, _, hMaxDeg25,
    hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩ :=
    v7Hyps_of_shippedV7LinkGate hOk
  exact ⟨hBound29, hV40, hLanes,
    ⟨k, hdk, hNumQ, hCdhz, hq187, hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩,
    Aiur.Trace.exportTraceSectionWithVectorize_safety hExport⟩

/-! ## Section 5: Axiom fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run_fidelity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_link_gate_single_run_fidelity

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.v7Hyps_of_shippedV7LinkGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7Hyps_of_shippedV7LinkGate

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.shippedV7LinkGate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedV7LinkGate_sound

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.shippedV7LinkGate_exportTraceSectionWithVectorize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shippedV7LinkGate_exportTraceSectionWithVectorize_sound

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.hyps_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyps_of_ok

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.pinned_package_and_key_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_package_and_key_of_ok

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.verifyTimeKeyOnlyCheck_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyTimeKeyOnlyCheck_of_ok

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_link_gate_single_run

/-- info: 'Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_two_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_link_gate_two_run

end AxiomFences

end Refine.EndToEnd.ShippedLinkGateSound
