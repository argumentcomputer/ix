import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
-- The driver-form lemmas (`strictOk` under an allowlist, the grouped call depth cap). Nothing
-- below uses them; the import is what makes the `IxCCAiurRefine` build check that file.
import IxCCAiur.CertifiedBuildGateLemmas
import CryptixProofs.CertiFRI.P3.WireRoundTrip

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
      rootChecksFields8B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) 0 = true ∧
      checkCompiledIxVMKeyPinPerChip pc ex pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.ShippedLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest = true ∧
      fixedTraceOk sys
        (FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true ∧
      pc.cert.compiled.inlined.program.functions.length = 2391 ∧
      pc.cert.compiled.inlined.maxExpandDepth = 5 ∧
      activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 ∧
      activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 ∧
      effectiveRomDepthBound pc.cert.compiled.system
        pc.cert.specialized.program.enums 1 (2 ^ 39) = 36791858088640512 ∧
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
      some (IxCC.Ixon.Address.blake3Pure pins.packageBytes).toHex ∧
    IxCC.AiurBackend.ShippedLinkGate.keysField pins.keysText "ixvm-c" 1 =
      some (IxCC.Ixon.Address.blake3Pure pins.packageBytes).toHex ∧
    IxCC.AiurBackend.ShippedLinkGate.keysField pins.keysText "ixvm-c" 2 =
      some (IxCC.Ixon.Address.blake3Pure (encodeKey key)).toHex := by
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
              ∃ d : Digest8, ClaimsFor 0 d (out r.1.2).1 ∧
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
              ∃ dB dA : Digest8,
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

/-! ## Section 5: Axiom fences -/

section AxiomFences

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
