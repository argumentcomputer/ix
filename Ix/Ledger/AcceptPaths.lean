module

/-! # Release 0.6.0 Exhaustive 84-Accept-Path Theorem Ledger (`Ix.Ledger.AcceptPaths`)

Machine-checked inventory of all 84 accept paths (`R01`–`R84`) across shipped binaries
(`ix`, `ixck`, `ixcc`, EP1 ELFs, `verify-multistark`), corresponding 1-to-1 with the
release accept-surface audit (`R20`).

Every way a shipped command can produce a positive verdict (exit `0`, `ok:`, `VERIFIED`,
`ACCEPT`, `"ok": true`, a receipt, or an output file implying a check passed) has one
explicit row here, recording:
- its exact disposition (`.release`, `.dev`, `.relabel`, `.remove`),
- its theorem status (`.proved`, `.pendingTracks`, `.zkInProgress`, `.nonRelease`),
- its hypothesis classes (enforcing zero `proverInput` or `recursionAssumption` on
  `.proved` release paths),
- its exit-0-on-skip/fail audit status (`.notApplicable`, `.fixedInTrackB`, `.trackedPending`).

Enforced fail-closed in CI by:
- `Scripts/CheckClaimTheorems.lean`: validates `validateLedger`, resolves every cited
  theorem name in `.proved`, `.pendingTracks`, and `.zkInProgress` against compiled
  `.olean` declarations, and checks live CLI source invariants;
- `Scripts/CheckDocs.lean`: fast structural check of `Ix/Ledger/AcceptPaths.lean` and
  live CLI fail-closed guards;
- `Tests/Ix/AcceptLedger.lean`: primary unit test suite covering `validateLedger` and
  all Track B fail-closed invariants.

This module imports no Mathlib, `IxVM_A`, `IxCC`, or `Cryptix` modules so it stays
inside the minimal Nix closure and TCB-disjointness fences. -/

public section

namespace Ix.Ledger.AcceptPaths

/-- Command-surface grouping of an accept path (mirrors R20 §3.1–3.5). -/
inductive PathGroup where
  | ixVerifyDirect
  | ixVerifyPolicy
  | ixVerifyShrunk
  | ixVerifyAggregate
  | ixLegacy
  | ixOther
  | ixck
  | ixcc
  | ep1Elf
  | otherExe
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Release-surface disposition of an accept path. -/
inductive Disposition where
  /-- Remains on a shipped release verifier/checker command. -/
  | release
  /-- Moved under `ix dev` (or explicitly non-release developer diagnostic). -/
  | dev
  /-- Non-accept / structural / execution-only output relabeled away from accept wording
      (and returning non-zero exit when partial or unauthenticated). -/
  | relabel
  /-- Removed from the release surface (env var deleted or legacy-confined). -/
  | remove
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parallel E2E soundness campaign track owning a pending theorem slot. -/
inductive PendingTrack where
  /-- Track A (W2/W8): tree-level recursion soundness, all join shapes, shrink inner extraction. -/
  | trackA_recursion
  /-- Track C (W7): offline artifact/key-to-program facts discharged in kernel or verifier. -/
  | trackC_offlineCerts
  /-- Track D (W3): standalone EP1 claim/inner-key binding and ELF exit status. -/
  | trackD_ep1Binding
  /-- Track E (W4): circuit hardening (in-circuit FRI multi-arity schedule, strict codec). -/
  | trackE_circuits
  /-- Link 1 (W5 step 6): `CompileCorrect` end-to-end Lean-to-Ixon artifact & metadata closure. -/
  | link1_compileCorrect
  /-- Track W9 (W1/W9): unified checked inductive kernel port + single/aggregate fidelity capstones. -/
  | trackW9_kernelFidelity
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Named assumption or gap class carried by a theorem statement. -/
inductive HypClass where
  /-- Named cryptographic assumptions (BLAKE3/BLAKE2b collision resistance, ROM/QRO Fiat-Shamir). -/
  | cryptoAssumptions
  /-- Set-theoretic model / Lean kernel consistency (`SetTheory V` / `OmegaUniverses`). -/
  | setTheory
  /-- Offline artifact/key link not yet evaluated inside the verifier or kernel (Track C). -/
  | offlineFact
  /-- Unproved recursive child-extraction assumption (`ChildKnowledgeAfter`, Track A). -/
  | recursionAssumption
  /-- Unchecked prover-input hypothesis (forbidden on `.proved` and `.partialProof` release paths). -/
  | proverInput
  /-- Strictly CLI dispatch, file IO, and exit-code wrapper glue between a proved byte-level
      verifier theorem and process exit (NEVER used to mask missing cryptographic, trace,
      translator, key-check, or recursive-extraction soundness bridges!). -/
  | unprovedGlue
  /-- x86-64 machine model agreement with real CPU/OS hardware. -/
  | x86Model
  /-- Lean compiler, runtime, and Rust FFI substrate (non-ELF host binaries). -/
  | hostCompilerRuntime
  /-- Theorem begins at trace-level (`plan.checkMemo` / `AcceptedCircuitRun` / abstract
      `AggrSemantics`) with zero byte-level STARK / FRI soundness bridge. -/
  | traceLevelOnly
  /-- Recursive STARK leaf knowledge extraction (`VmChildStatementWithCap`, `TreeClosed` on
      abstract `StepMap`, or externally conjoined child runs) remains an unproved hypothesis. -/
  | openRecursiveLeafExtract
  /-- Operational translator-equivalence (`hRunTrans`) and/or unlinked compiled-IxVM artifact
      build premises remain uninstantiated hypotheses. -/
  | openTranslatorSim
  /-- Outer/batch pinned-key fixed-root check (`outerKeyCheck`, `fixedTraceOk`,
      `preprocessedCommit = some #[fixedRoot* sys T]`) remains an open premise rather than
      discharged on committed pinned VK bytes. -/
  | openPinnedKeyCheck
  /-- Multi-hop QROM adaptive soundness / RBR-extractor / `hRootSound` / `OuterTiling2MixedLink`
      bridge remains a conditional hypothesis rather than closed end-to-end. -/
  | openQromExtractorBridge
  /-- Custom literal-support / policy role-table semantic bridge from kernel table admission
      (`checkPinnedLiteralRoles`) to `IxVM.consistent` remains unproved (`ClaimPolicy.lean`
      `theoremApplies := false`). -/
  | openPolicyBridge
  deriving BEq, DecidableEq, Repr, Inhabited

/-- True iff `h` represents an open non-glue soundness gap forbidden on `.proved` release rows. -/
@[expose] def HypClass.isOpenSoundnessGap : HypClass → Bool
  | .proverInput
  | .recursionAssumption
  | .offlineFact
  | .traceLevelOnly
  | .openRecursiveLeafExtract
  | .openTranslatorSim
  | .openPinnedKeyCheck
  | .openQromExtractorBridge
  | .openPolicyBridge => true
  | .cryptoAssumptions
  | .setTheory
  | .unprovedGlue
  | .x86Model
  | .hostCompilerRuntime => false

instance : LawfulBEq HypClass where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

/-- Audit status of exit-0-on-failed-or-skipped-subcheck bugs identified in R20. -/
inductive ExitZeroStatus where
  | notApplicable
  | fixedInTrackB (note : String)
  | trackedPending (track : PendingTrack) (note : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Soundness theorem coverage status for an accept path. -/
inductive TheoremStatus where
  /-- Covered by compiled Lean theorem(s) over the executed verdict function with ZERO
      open non-glue soundness hypotheses (`HypClass.isOpenSoundnessGap = false` for every
      entry in `hyps`; at most `.unprovedGlue` for CLI/IO exit plumbing). -/
  | proved (theorems : List String) (hyps : List HypClass)
  /-- Release accept path backed by compiled Lean theorem(s), but carrying explicit open
      non-glue soundness hypotheses (`traceLevelOnly`, `openRecursiveLeafExtract`,
      `openTranslatorSim`, `openPinnedKeyCheck`, `openQromExtractorBridge`) that MUST NOT
      be misrepresented as `.proved` or pure CLI `.unprovedGlue`. -/
  | partialProof (theorems : List String) (hyps : List HypClass) (note : String)
  /-- Release accept path whose end-to-end verdict theorem is tracked across explicit pending
      campaign tracks; flips to `.proved` as each track lands. Any `partialTheorems` listed
      here must still resolve to real compiled `.thmInfo` declarations in CI. -/
  | pendingTracks
      (partialTheorems : List String)
      (tracks : List PendingTrack)
      (hyps : List HypClass)
      (note : String)
  /-- Owner-approved Release 0.5 exception: hiding (`stark-zk`) outer verifier soundness is
      proved (`123.7` bits), while ZK E2E and prover hiding remain in progress and are
      explicitly announced on every ZK run. -/
  | zkInProgress (theorems : List String) (note : String)
  /-- Non-release path (`.dev`, `.relabel`, `.remove`): makes no release acceptance claim. -/
  | nonRelease (note : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One row of the 84-accept-path ledger (`R01`–`R84`). -/
structure AcceptPathEntry where
  id : String
  group : PathGroup
  command : String
  verdictSite : String
  disposition : Disposition
  theoremStatus : TheoremStatus
  exitZeroBug : ExitZeroStatus := .notApplicable
  deriving BEq, Repr, Inhabited

/-- Summary counts produced by `validateLedger`. -/
structure LedgerSummary where
  total : Nat
  releaseCount : Nat
  devCount : Nat
  relabelCount : Nat
  removeCount : Nat
  provedReleaseCount : Nat
  partialProofReleaseCount : Nat := 0
  pendingReleaseCount : Nat
  zkInProgressCount : Nat
  fixedExitZeroCount : Nat
  pendingExitZeroCount : Nat
  deriving BEq, Repr, Inhabited

@[expose] def pad2 (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

/-- Canonical ordered list of all 84 path identifiers `R01`..`R84`. -/
@[expose] def expectedIds : Array String :=
  (List.range 84).toArray.map fun i => s!"R{pad2 (i + 1)}"

/-- Complete 84-accept-path ledger (`R01`–`R84`, synchronized with R20). -/
@[expose] def acceptPaths : Array AcceptPathEntry := #[
  -- =========================================================================
  -- Section 3.1: `ix verify`, direct Pure Protocol v7 (`R01`–`R14`)
  -- =========================================================================
  { id := "R01"
    group := .ixVerifyDirect
    command := "ix verify P (default ixvm-c, v7 key-only check, pinned keys)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate",
       "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Pure Protocol v7 (`F9 00`/`F9 02`) execution has a bounded single-digest replay. The recording theorem transfers the event to one database. Its probability there remains open. The component bound remains conditional. Outstanding obligations include the translator-equivalence hypothesis `hRunTrans`, 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`, and byte-to-IOP QROM bridge."
    exitZeroBug := .fixedInTrackB "Removed IX_KEY_CHECK_CACHE disk bypass (L5) and IX_IXVM_COMPILED_PIN* env overrides (L4)." },
  { id := "R02"
    group := .ixVerifyDirect
    command := "ix verify P... --ixe E --ixes M (full sharded partition)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate",
       "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans`, artifact-build/pinned-key premises, and byte-to-IOP QROM bridge." },
  { id := "R03"
    group := .ixVerifyDirect
    command := "ix verify P --ixe E --ixes M --shard K (single shard, conditional)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate",
       "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans`, artifact-build/pinned-key premises, and byte-to-IOP QROM bridge." },
  { id := "R04"
    group := .ixVerifyDirect
    command := "ix verify P --binding-proof B (non-default role table)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate",
       "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans`, artifact-build/pinned-key premises, and byte-to-IOP QROM bridge." },
  { id := "R05"
    group := .ixVerifyDirect
    command := "ix verify --ixvm-vk VK P (compiled IxVM-C, pure-Lean zero-FFI)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_of_shippedV7LinkGate",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_okV7Metadata",
       "Refine.EndToEnd.ShippedLinkGateSound.pack16_stream_of_shippedV7LinkGate",
       "IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans`, artifact-build/pinned-key premises, and byte-to-IOP QROM bridge." },
  { id := "R06"
    group := .ixVerifyDirect
    command := "ix verify --backend ixvm-a P (default binding, no --binding-proof)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "IxVM.Refinement.Endpoint.circuitComposed"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .hostCompilerRuntime]
      "`circuitComposed` starts at trace-level `plan.checkMemo` with no byte-level STARK/FRI verifier bridge from `IXAIUR2` proof bytes." },
  { id := "R07"
    group := .ixVerifyDirect
    command := "ix verify --backend ixvm-a --binding-proof B P"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "IxVM.Refinement.Endpoint.circuitComposed"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .hostCompilerRuntime]
      "`circuitComposed` starts at trace-level `plan.checkMemo` with no byte-level STARK/FRI verifier bridge from `IXAIUR2` proof bytes." },
  { id := "R08"
    group := .ixVerifyDirect
    command := "ix verify --backend ixvm-a --ixvm-vk VK P (pure-Lean)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "IxVM.Refinement.Endpoint.circuitComposed"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .hostCompilerRuntime]
      "`circuitComposed` starts at trace-level `plan.checkMemo` with no byte-level STARK/FRI verifier bridge from `IXAIUR2` proof bytes." },
  { id := "R09"
    group := .ixVerifyDirect
    command := "ix dev verify --rust-verifier P (diagnostic Rust-only)"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Moved from release `ix verify` to `ix dev verify`; bypasses Lean verifiers and prints DEV banner."
    exitZeroBug := .fixedInTrackB "Removed --rust-verifier from release `ix verify` (rejected at parse time with exit 2)." },
  { id := "R10"
    group := .ixVerifyDirect
    command := "ix dev verify --dev-keys --ixvm-compiled ... P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Moved from release `ix verify`/`ix prove`/`ix compress`/`ix aggregate` to `ix dev`."
    exitZeroBug := .fixedInTrackB "Removed --dev-keys from all release commands and fixed L3 frontend dev-keys symmetry." },
  { id := "R11"
    group := .ixVerifyDirect
    command := "ix dev verify --allow-uncertified-ixvm ... P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Moved from release commands to `ix dev`; uncertified pin metadata never accepted on release CLI." },
  { id := "R12"
    group := .ixVerifyDirect
    command := "ix verify --qrom64 P (direct non-recursive IXAIUR2)"
    verdictSite := "Ix/Cli/BatchVerifier.lean:checkBatchQrom64"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.MultiStark.BatchLogDeg23.ixVmC2p23_4096sh_logDeg23_keyedFieldPlainBase_stdQro64_uncond"]
      [.cryptoAssumptions, .setTheory, .openPinnedKeyCheck, .openTranslatorSim, .unprovedGlue, .hostCompilerRuntime]
      "STARK-level 64-bit QROM batch theorem takes open `(hkey, hshape, hT)` key/fixed-trace checks and stops at `BatchStatementHoldsFieldPlainBase` (needs `IxVM-C` translator link for kernel model)." },
  { id := "R13"
    group := .ixVerifyDirect
    command := "ix verify --partition-only --ixe E --ixes M"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .relabel
    theoremStatus := .nonRelease "Off-circuit partition coverage diagnostic only; explicitly states no proof was verified." },
  { id := "R14"
    group := .ixVerifyDirect
    command := "ix verify --record --ixe E --ixes M P..."
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyWith"
    disposition := .relabel
    theoremStatus := .nonRelease "Index recording side-effect after Lean+Rust verification; index reuse now runs Lean verifier (Mode.lean default)." },

  -- =========================================================================
  -- Section 3.2: `ix verify`, claim-policy opt-in relaxations (`R15`–`R26`)
  -- =========================================================================
  { id := "R15"
    group := .ixVerifyPolicy
    command := "ix verify --allow-eval-claim P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxVM.Refinement.Endpoint.circuitComposed_eval_sound"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .hostCompilerRuntime]
      "`circuitComposed_eval_sound` starts at trace-level `plan.checkMemo` with no byte-level STARK/FRI soundness bridge." },
  { id := "R16"
    group := .ixVerifyPolicy
    command := "ix verify --allow-reveal-claim P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R17"
    group := .ixVerifyPolicy
    command := "ix verify --allow-contains-claim P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R18"
    group := .ixVerifyPolicy
    command := "ix verify --allow-binding-claim P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R19"
    group := .ixVerifyPolicy
    command := "ix verify --allow-axioms P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R20"
    group := .ixVerifyPolicy
    command := "ix verify --allow-assumptions P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxVM.Refinement.Endpoint.circuitShardedComposed"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .hostCompilerRuntime]
      "`circuitShardedComposed` starts at trace-level `plan.checkMemo` with no byte-level STARK/FRI soundness bridge." },
  { id := "R21"
    group := .ixVerifyPolicy
    command := "ix verify --allow-assumed-binding P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R22"
    group := .ixVerifyPolicy
    command := "ix verify --allow-custom-binding P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:admit"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .unprovedGlue, .hostCompilerRuntime]
      "Open translator-equivalence hypothesis `hRunTrans` and 27 artifact-build/pinned-key premises in `StreamDriverChecked.lean`." },
  { id := "R23"
    group := .ixVerifyPolicy
    command := "ix verify --allow-custom-literal-support --binding-proof B P"
    verdictSite := "Ix/Cli/ClaimPolicy.lean:checkPinnedLiteralRoles"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards",
       "Ix.Kernel.Admission.checkBytesStrict_no_empty_type"]
      [.cryptoAssumptions, .setTheory, .openTranslatorSim, .openPinnedKeyCheck, .openPolicyBridge, .unprovedGlue, .hostCompilerRuntime]
      "Release STARK path (`ix verify --allow-custom-literal-support --binding-proof B P`): kernel role-table admission (`checkBytesStrict_no_empty_type`) holds, but the STARK proof carries the same open `hRunTrans` translator-equivalence and pinned-key/QROM-bridge gaps as `R04`/`R16`–`R22`, and `ClaimPolicy.lean` marks `theoremApplies := false` because no theorem bridges custom literal-support role tables to `IxVM.consistent`."
    exitZeroBug := .fixedInTrackB "R23b fixed: missing role-table bytes under --allow-custom-literal-support now throws instead of skipping trust-anchor pins." },
  { id := "R24"
    group := .ixVerifyPolicy
    command := "ix dev verify --allow-elab-claim P (standalone frontend ElabClaim; rejected on release ix verify)"
    verdictSite := "Ix/Cli/VerifyCmd.lean:verifyStandaloneElabInputs"
    disposition := .dev
    theoremStatus := .nonRelease "Confined to `ix dev verify` (`VerifyCmd.lean` rejects `--allow-elab-claim` and standalone `ElabClaim` proofs on release `ix verify`, matching `docs/claims.md`). Pure-Lean library entrypoint `Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1` is proved (`Ix.Cert.Frontend.verifyStandaloneElabV1_sound`), but is not wired into release `ix verify`." },
  { id := "R25"
    group := .ixVerifyPolicy
    command := "ix dev verify --allow-elab-claim --frontend-vk VK P (pure-Lean frontend)"
    verdictSite := "Ix/Cli/FormalAiur.lean:verifyElabProofWrapper"
    disposition := .dev
    theoremStatus := .nonRelease "Pure-Lean frontend ElabClaim variant; stays under `ix dev verify`, refused without --allow-elab-claim and requires explicit --frontend-vk under --dev-keys (L3)." },
  { id := "R26"
    group := .ixVerifyPolicy
    command := "ix dev verify --elab-proof E P (paired elab + typing; rejected on release ix verify)"
    verdictSite := "Ix/Cli/VerifyCmd.lean:verifyPairedElabProof"
    disposition := .dev
    theoremStatus := .nonRelease "Confined to `ix dev verify` (`VerifyCmd.lean` rejects `--elab-proof` on release `ix verify`, matching `docs/claims.md`). Pure-Lean library entrypoint `Ix.Frontend.VerifyElabV1.verifyPairedElabV1` is proved (`Ix.Cert.Frontend.verifyElabProof_e2e_sound`, `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound`), but is not wired into release `ix verify`." },

  -- =========================================================================
  -- Section 3.3: `ix verify`, Option D2 CertiWHIR v2 (`F9 04`/`F9 05`) & shrunk outer (`R27`–`R32`)
  -- =========================================================================
  { id := "R27"
    group := .ixVerifyShrunk
    command := "ix verify [--aggregate] P (Option D2 CertiWHIR v2 F9 04 transparent, pure-Lean zero-FFI < 512,000 B)"
    verdictSite := "Ix/Cli/WhirD2.lean:verifyBoundWhirV2WithKey"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.accepted_transcript",
       "Ix.Cert.Whir.SingleDigest.installed_transcript",
       "Ix.Cert.Whir.SingleDigest.aggregate_transcript",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed",
       "Ix.Cert.Whir.V7ClaimLink.full_wire_binding",
       "Ix.Cert.Whir.V7Rom.accepted_start",
       "Ix.Cert.Whir.V7Rom.accepted_first",
       "Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit",
       "Ix.Cert.Whir.V7FirstDraw.accepted_draw",
       "Ix.Cert.Whir.V7Circuit.accepted_scan",
       "Ix.Cert.Whir.V7Circuit.accepted_draw",
       "Ix.Cert.Whir.V7System.accepted_draw",
       "Ix.Cert.Whir.V7Pinned.accepted_pinned",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits",
       "Ix.Cert.Whir.SingleDigest.verify_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted",
       "Ix.Cert.Whir.SingleDigest.aggregate_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted_aggregate",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest",
       "Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone"]
      [.cryptoAssumptions, .setTheory, .openPinnedKeyCheck, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The transparent route retains the Hop 4 reduction and inner digest binding. On a checked production program, the installed key and claim and an accepting database-oracle Hop 3 envelope yield explicit WHIR or AIR error events or a decoded system with verified key authentication, the authenticated public digest and the first batch challenge outcome. The same tape observes the exact pinned evaluations and, when all three draws succeed, stores both lookup challenges and their coordinates, preserves the inverse constant, and computes the message and per-shard claim accumulators through PC 7826. The first shard restores the saved fork and observes gamma and index zero. The same tape supplies the active circuit maps, the stage-two commitment and the intermediate accumulators. Successful alpha and zeta draws retain the same challenger state. The out-of-domain and pinning tests run for every active log degree of the first shard through PC 8375. Its three opening cursors start at zero and the first three digests appear in verifier order at PC 8556. Single-digest execution binds the AIR-derived targets and any mask weights to the same WHIR call. Replaying this envelope needs at most 50,930 digest answers, plus one for narrowing when selected and the separate B2M16 host cost. The hash covers the row count, lengths and values. Collisions on distinct framed bytes and exhaustion of the pure sampler remain explicit. Open obligations include the adaptive single-digest probability bound, bounded sampling, the remaining ROM checks, adaptive outer targets, fixed-circuit execution, commitment provenance and route composition."
    exitZeroBug := .fixedInTrackB "Removed IX_KEY_CHECK_CACHE disk bypass (L5); --aggregate requires --ixe unless --root-only; legacy v1 CertiWHIR stubs and retired v6 IXSTARK6 rejected fail-closed." },
  { id := "R28"
    group := .ixVerifyShrunk
    command := "ix verify [--aggregate] P (4-hop lean-tiling2-v1 / Option D2 Hop 2.5 narrow-tiling, bundled pins)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verifyShrunkRawProofWith"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.accepted_transcript",
       "Ix.Cert.Whir.SingleDigest.installed_transcript",
       "Ix.Cert.Whir.SingleDigest.aggregate_transcript",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed",
       "Ix.Cert.Whir.V7ClaimLink.full_wire_binding",
       "Ix.Cert.Whir.V7Rom.accepted_start",
       "Ix.Cert.Whir.V7Rom.accepted_first",
       "Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit",
       "Ix.Cert.Whir.V7FirstDraw.accepted_draw",
       "Ix.Cert.Whir.V7Circuit.accepted_scan",
       "Ix.Cert.Whir.V7Circuit.accepted_draw",
       "Ix.Cert.Whir.V7System.accepted_draw",
       "Ix.Cert.Whir.V7Pinned.accepted_pinned",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits",
       "Ix.Cert.Whir.SingleDigest.verify_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted",
       "Ix.Cert.Whir.SingleDigest.aggregate_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted_aggregate",
       "Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedVk_bits_124",
       "Ix.Cert.MultiStark.OuterCompiled.terminalOuterSoundBits124_of_accepts",
       "Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2CompactVkBytes_outerKeyCheckPinnedVk",
       "Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2BalancedVkBytes_outerKeyCheckPinnedVk",
       "Ix.Cert.MultiStark.OuterCompiled.pinnedTiling2FastLb5VkBytes_outerKeyCheckPinnedVk",
       "Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedTiling2Compact_discharged",
       "Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedTiling2Balanced_discharged",
       "Ix.Cert.MultiStark.OuterCompiled.outerVerify_strict_sound_pinnedTiling2FastLb5_discharged",
       "Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2FastLb5Compiled_sound_pinnedVk_discharged",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest",
       "Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone"]
      [.cryptoAssumptions, .setTheory, .openPinnedKeyCheck, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The v7 narrow route retains the inner digest binding. The historical four-hop tiling route still requires fixed-trace and multi-hop correspondence. On a checked production program, the installed key and claim and an accepting database-oracle Hop 3 envelope yield explicit WHIR or AIR error events or a decoded system with verified key authentication, the authenticated public digest and the first batch challenge outcome. The same tape observes the exact pinned evaluations and, when all three draws succeed, stores both lookup challenges and their coordinates, preserves the inverse constant, and computes the message and per-shard claim accumulators through PC 7826. The first shard restores the saved fork and observes gamma and index zero. The same tape supplies the active circuit maps, the stage-two commitment and the intermediate accumulators. Successful alpha and zeta draws retain the same challenger state. The out-of-domain and pinning tests run for every active log degree of the first shard through PC 8375. Its three opening cursors start at zero and the first three digests appear in verifier order at PC 8556. Single-digest execution binds the AIR-derived targets and any mask weights to the same WHIR call. Replaying this envelope needs at most 50,930 digest answers, plus one for narrowing when selected and the separate B2M16 host cost. The hash covers the row count, lengths and values. Collisions on distinct framed bytes and exhaustion of the pure sampler remain explicit. Open obligations include the adaptive single-digest probability bound, bounded sampling, the remaining ROM checks, adaptive outer targets, fixed-circuit execution, commitment provenance and route composition."
    exitZeroBug := .fixedInTrackB "Removed IX_KEY_CHECK_CACHE disk bypass (L5); bundled pins strictly checked against embedded digests." },
  { id := "R29"
    group := .ixVerifyShrunk
    command := "ix dev verify --outer-vk V --outer-vk-digest H --outer-meta M --outer-meta-digest H P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Custom user-supplied outer VK/meta pins moved from release `ix verify` to `ix dev verify`."
    exitZeroBug := .fixedInTrackB "Removed --outer-vk/--outer-meta* from release `ix verify` (rejected at parse time with exit 2)." },
  { id := "R30"
    group := .ixVerifyShrunk
    command := "ix verify [--aggregate] P (Option D2 CertiWHIR v2 F9 05 ZOOK MSB ZK < 560,000 B & Pure v7-zk F9 02, HVZK)"
    verdictSite := "Ix/Cli/WhirD2.lean:verifyBoundWhirV2WithKey"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.accepted_transcript",
       "Ix.Cert.Whir.SingleDigest.installed_transcript",
       "Ix.Cert.Whir.SingleDigest.aggregate_transcript",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed",
       "Ix.Cert.Whir.V7ClaimLink.full_wire_binding",
       "Ix.Cert.Whir.V7Rom.accepted_start",
       "Ix.Cert.Whir.V7Rom.accepted_first",
       "Ix.Cert.Whir.V7FirstDraw.accepted_first_circuit",
       "Ix.Cert.Whir.V7FirstDraw.accepted_draw",
       "Ix.Cert.Whir.V7Circuit.accepted_scan",
       "Ix.Cert.Whir.V7Circuit.accepted_draw",
       "Ix.Cert.Whir.V7System.accepted_draw",
       "Ix.Cert.Whir.V7Pinned.accepted_pinned",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks",
       "Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits",
       "Ix.Cert.Whir.SingleDigest.verify_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted",
       "Ix.Cert.Whir.SingleDigest.aggregate_concrete",
       "Ix.Cert.Whir.SingleDigest.accepted_aggregate",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk",
       "Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest",
       "Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128",
       "Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone",
       "Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds"]
      [.cryptoAssumptions, .setTheory, .openPinnedKeyCheck, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The Hop 3 evidence concerns the transparent verifier reached inside the bridged ZK route. The pure v7-zk verifier has a separate model result. Prover implementation hiding remains open. On a checked production program, the installed key and claim and an accepting database-oracle Hop 3 envelope yield explicit WHIR or AIR error events or a decoded system with verified key authentication, the authenticated public digest and the first batch challenge outcome. The same tape observes the exact pinned evaluations and, when all three draws succeed, stores both lookup challenges and their coordinates, preserves the inverse constant, and computes the message and per-shard claim accumulators through PC 7826. The first shard restores the saved fork and observes gamma and index zero. The same tape supplies the active circuit maps, the stage-two commitment and the intermediate accumulators. Successful alpha and zeta draws retain the same challenger state. The out-of-domain and pinning tests run for every active log degree of the first shard through PC 8375. Its three opening cursors start at zero and the first three digests appear in verifier order at PC 8556. Single-digest execution binds the AIR-derived targets and any mask weights to the same WHIR call. Replaying this envelope needs at most 50,930 digest answers, plus one for narrowing when selected and the separate B2M16 host cost. The hash covers the row count, lengths and values. Collisions on distinct framed bytes and exhaustion of the pure sampler remain explicit. Open obligations include the adaptive single-digest probability bound, bounded sampling, the remaining ROM checks, adaptive outer targets, fixed-circuit execution, commitment provenance and route composition."
    exitZeroBug := .fixedInTrackB "Removed IX_KEY_CHECK_CACHE disk bypass (L5); paired Option D2 F9 05 / Pure v7-zk F9 02 with executed pure-Lean verification and genuine Fp5Model+Salt64 V7ZkRomHvzkGuarantee." },
  { id := "R31"
    group := .ixVerifyShrunk
    command := "ix dev verify --dev-keys P (unpinned outer / 2-hop wide)"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .remove
    theoremStatus := .nonRelease "Removed from release `ix verify`; confined strictly to `ix dev verify --dev-keys`." },
  { id := "R32"
    group := .ixVerifyShrunk
    command := "ix dev verify --rust-verifier P (shrunk Rust-only)"
    verdictSite := "Ix/Cli/VerifyCmd.lean:runDevVerifyCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Moved from release `ix verify` to `ix dev verify`; bypasses Lean checkOuter and prints DEV banner."
    exitZeroBug := .fixedInTrackB "Removed --rust-verifier from release `ix verify` (rejected at parse time with exit 2)." },

  -- =========================================================================
  -- Section 3.4: `ix verify --aggregate`, Pure v7 (`F9 00`/`F9 02`/`IXV7AG0`, 21 shapes `0..20`) (`R33`–`R42`)
  -- =========================================================================
  { id := "R33"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --root-only P (Pure v7 F9 00/F9 02/IXV7AG0 fixed mode, unanchored root)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .relabel
    theoremStatus := .nonRelease "Default `ix verify --aggregate P` without --ixe now fails closed; explicit --root-only opts into root-only check naming no constant set."
    exitZeroBug := .fixedInTrackB "Strictest default enforced: `ix verify --aggregate P` without --ixe refuses unless --root-only is explicitly passed." },
  { id := "R34"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --aggr-mode dynamic --ixe E [--ixes M] P (Pure v7 F9 00/F9 02/IXV7AG0, 21 shapes 0..20)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree",
       "Refine.EndToEnd.V7CheckedCoverage.checked_aggregate",
       "Refine.EndToEnd.V7BindingDischarge.compiled",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.cross",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog",
       "Ix.Cert.Aggr.V7Child.remainingDispatch",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_join",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_root",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation",
       "Ix.Cert.Aggr.acceptedAggrTreeV7_sound",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .openRecursiveLeafExtract, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The 21-shape model is conditional on a derivation and statement bindings. Checked v7 trees cover wrappers and joins with local execution evidence. Terminal binding and catalog steps have separate conditional results. Range, dynamic-link and evaluation results require the observed bodies, checked functions and ordered rows. Their helper semantics and statement bindings still need verification. The actual program and key link, extraction, query accounting and joint bound remain open." },
  { id := "R35"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --ixe E P (Pure v7 F9 00/F9 02/IXV7AG0 canonical environment root, 21 shapes 0..20)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree",
       "Refine.EndToEnd.V7CheckedCoverage.checked_aggregate",
       "Refine.EndToEnd.V7BindingDischarge.compiled",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.cross",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog",
       "Ix.Cert.Aggr.V7Child.remainingDispatch",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_join",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_root",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation",
       "Ix.Cert.Aggr.acceptedAggrTreeV7_sound",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .openRecursiveLeafExtract, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The 21-shape model is conditional on a derivation and statement bindings. Checked v7 trees cover wrappers and joins with local execution evidence. Terminal binding and catalog steps have separate conditional results. Range, dynamic-link and evaluation results require the observed bodies, checked functions and ordered rows. Their helper semantics and statement bindings still need verification. The actual program and key link, extraction, query accounting and joint bound remain open." },
  { id := "R36"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --ixe E --ixes M [--structural-above N] P (Pure v7 F9 00/F9 02/IXV7AG0, 21 shapes 0..20)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree",
       "Refine.EndToEnd.V7CheckedCoverage.checked_aggregate",
       "Refine.EndToEnd.V7BindingDischarge.compiled",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.cross",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog",
       "Ix.Cert.Aggr.V7Child.remainingDispatch",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_join",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_root",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation",
       "Ix.Cert.Aggr.acceptedAggrTreeV7_sound",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .openRecursiveLeafExtract, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The 21-shape model is conditional on a derivation and statement bindings. Checked v7 trees cover wrappers and joins with local execution evidence. Terminal binding and catalog steps have separate conditional results. Range, dynamic-link and evaluation results require the observed bodies, checked functions and ordered rows. Their helper semantics and statement bindings still need verification. The actual program and key link, extraction, query accounting and joint bound remain open." },
  { id := "R37"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --aggr-vk VK [--ixvm-vk VK] --ixe E P (Pure v7 F9 00/F9 02/IXV7AG0 pure-Lean, 21 shapes 0..20)"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree",
       "Refine.EndToEnd.V7CheckedCoverage.checked_aggregate",
       "Refine.EndToEnd.V7BindingDischarge.compiled",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.cross",
       "Ix.Cert.Aggr.V7Child.CatalogDerivation.catalog",
       "Ix.Cert.Aggr.V7Child.remainingDispatch",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_join",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_leaf",
       "Ix.Cert.Aggr.V7Child.RangeChecks.verified_root",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_dynamic",
       "Ix.Cert.Aggr.V7Child.LinkChecks.verified_evaluation",
       "Ix.Cert.Aggr.acceptedAggrTreeV7_sound",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .openRecursiveLeafExtract, .openQromExtractorBridge, .unprovedGlue, .hostCompilerRuntime]
      "The 21-shape model is conditional on a derivation and statement bindings. Checked v7 trees cover wrappers and joins with local execution evidence. Terminal binding and catalog steps have separate conditional results. Range, dynamic-link and evaluation results require the observed bodies, checked functions and ordered rows. Their helper semantics and statement bindings still need verification. The actual program and key link, extraction, query accounting and joint bound remain open." },
  { id := "R38"
    group := .ixVerifyAggregate
    command := "IX_AGGR_FIXED_IXVM_VK env var key-family switch"
    verdictSite := "Ix/Cli/FormalAiur.lean:fixedIxvmVkEnabled"
    disposition := .remove
    theoremStatus := .nonRelease "Trust-altering IX_AGGR_FIXED_IXVM_VK environment variable deleted (L4); use explicit --aggr-mode."
    exitZeroBug := .fixedInTrackB "Deleted IX_AGGR_FIXED_IXVM_VK env var lookup from FormalAiur.fixedIxvmVkEnabled (L4)." },
  { id := "R39"
    group := .ixVerifyAggregate
    command := "ix verify --backend ixvm-a --aggregate --ixe E P"
    verdictSite := "Ix/Cli/FormalAggregate.lean:verify"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .openRecursiveLeafExtract, .openQromExtractorBridge, .hostCompilerRuntime]
      "Takes abstract `sem : AggrSemantics` and externally conjoined trace-level `AcceptedCircuitRun`s `(runB, runA)` rather than extracting leaf runs from recursive STARK child proofs." },
  { id := "R40"
    group := .ixVerifyAggregate
    command := "ix dev verify --dynamic-claim C --dynamic-vk V --allow-dynamic-circuit ... P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:verifyDynamicInputs"
    disposition := .dev
    theoremStatus := .nonRelease "Prover-chosen / dynamic circuit keys moved from release `ix verify` to `ix dev verify` (no CertiFRI theorem for adversary-chosen keys)."
    exitZeroBug := .fixedInTrackB "Removed --dynamic-claim/--dynamic-vk/--allow-dynamic-circuit from release `ix verify` (rejected at parse time with exit 2)." },
  { id := "R41"
    group := .ixVerifyAggregate
    command := "ix dev verify --dynamic-claim C --allow-linked-circuit ... --linked-entry L P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:verifyDynamicInputs"
    disposition := .dev
    theoremStatus := .nonRelease "Mode-3a prover-chosen linked-circuit keys moved from release `ix verify` to `ix dev verify`."
    exitZeroBug := .fixedInTrackB "Removed --linked-entry/--allow-linked-circuit from release `ix verify` (rejected at parse time with exit 2)." },
  { id := "R42"
    group := .ixVerifyAggregate
    command := "ix verify --aggregate --ixc CAT P (Pure v7 F9 00/F9 02/IXV7AG0 or Option D2 CertiWHIR v2 F9 04/F9 05 catalog root)"
    verdictSite := "Ix/Cli/CatalogAggregate.lean:verifyCatalog"
    disposition := .release
    theoremStatus := .partialProof
      ["Ix.Cert.Whir.SingleDigest.Direct.installed",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_floor",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent",
       "Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding",
       "Ix.Cert.Whir.SingleDigest.Footprint.transparent_header",
       "Ix.Cert.Whir.SingleDigest.Footprint.hiding_header",
       "Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform",
       "Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay",
       "Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound",
       "Ix.Cert.Whir.SingleDigest.aggregate_transcript",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate",
       "Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed",
       "Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound",
       "Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards",
       "Ix.Cert.Aggr.aggregated_root_catalog_sound",
       "Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128"]
      [.cryptoAssumptions, .setTheory, .traceLevelOnly, .openRecursiveLeafExtract, .openQromExtractorBridge, .hostCompilerRuntime]
      "Runtime `verifyCatalog` verifies Pure `v7` (`F9 00`/`F9 02`/`IXV7AG0`) or Option D2 `CertiWHIR v2` (`F9 04`/`F9 05` via `WhirD2.verifyBoundWhirV2WithKey`) catalog roots (`verifyV7EnvelopeBytes_sound_guards`); `acceptedAggrTreeV7_catalog_sound` and `aggregated_root_catalog_sound` cover 21-shape Pure `v7` / 19-shape tree semantics assuming abstract `sem : AggrSemantics`, `hWf`, `hStep`, and an already-extracted tree without recursive STARK child extraction." },

  -- =========================================================================
  -- Section 3.5: Legacy, other `ix`, `ixck`, `ixcc`, EP1, other exes (`R43`–`R84`)
  -- =========================================================================
  { id := "R43"
    group := .ixLegacy
    command := "ix legacy verify --l3-verifier B --l3-verifier-digest H [--dev-srs] P"
    verdictSite := "Ix/Cli/VerifyCmd.lean:verifyL3Inputs"
    disposition := .remove
    theoremStatus := .nonRelease "Legacy BLS12-381 pairing demonstration confined strictly to `ix legacy` (BN254/EP3 removed in Ix 0.6.0); --dev-srs relabeled away from `ok:`."
    exitZeroBug := .fixedInTrackB "Relabeled --dev-srs L3 output away from `ok:` and removed dead --allow-legacy flag." },
  { id := "R44"
    group := .ixLegacy
    command := "ix legacy verify --aggregate --aiur-gl ...|--aiur-chain ... [--dev-srs]"
    verdictSite := "Ix/Cli/AiurCompression.lean:verifyProof"
    disposition := .remove
    theoremStatus := .nonRelease "Legacy Rust KZG demonstration confined strictly to `ix legacy`; --dev-srs exits partial (4) with non-accept wording."
    exitZeroBug := .fixedInTrackB "Legacy --dev-srs KZG verification returns exitPartial (4) and prints development-only notice." },
  { id := "R45"
    group := .ixLegacy
    command := "ix legacy aiur-check"
    verdictSite := "Ix/Cli/AiurCompression.lean:runCheck"
    disposition := .remove
    theoremStatus := .nonRelease "Legacy pairing artifact consistency check confined to `ix legacy`." },
  { id := "R46"
    group := .ixLegacy
    command := "ix legacy setup [--bls12-381|--dev-srs]"
    verdictSite := "Ix/Cli/CompressionCmd.lean:runSetup"
    disposition := .remove
    theoremStatus := .nonRelease "Legacy BLS12-381 SRS setup confined to `ix legacy` (BN254/EP3 removed in Ix 0.6.0); --dev-srs returns exitPartial (4) instead of exit 0."
    exitZeroBug := .fixedInTrackB "Fixed `ix legacy setup --dev-srs` to exit 4 (exitPartial) instead of exit 0." },
  { id := "R47"
    group := .ixOther
    command := "ix catalog verify CAT [--deep]"
    verdictSite := "Ix/Cli/CatalogCmd.lean:runVerify"
    disposition := .relabel
    theoremStatus := .nonRelease "Structural hash check only (no STARK proof verified); relabeled from `[catalog] OK` to structural-only output." },
  { id := "R48"
    group := .ixOther
    command := "ix margin verify --root H [--leaf|--const] INC (no --proof)"
    verdictSite := "Ix/Cli/MarginCmd.lean:runMarginVerify"
    disposition := .relabel
    theoremStatus := .nonRelease "Merkle inclusion check against an unauthenticated root; relabeled and exits 6 (exitUnauthenticatedRoot)."
    exitZeroBug := .fixedInTrackB "Unauthenticated `ix margin verify --root` now exits 6 (exitUnauthenticatedRoot) and omits `ok:`." },
  { id := "R49"
    group := .ixOther
    command := "ix margin verify --table T INC (no --proof)"
    verdictSite := "Ix/Cli/MarginCmd.lean:runMarginVerify"
    disposition := .relabel
    theoremStatus := .nonRelease "Merkle inclusion check against an unverified table JSON root; relabeled and exits 6 (exitUnauthenticatedRoot)."
    exitZeroBug := .fixedInTrackB "Unauthenticated `ix margin verify --table` now exits 6 (exitUnauthenticatedRoot) and omits `ok:`." },
  { id := "R50"
    group := .ixOther
    command := "ix margin verify --proof P [--table|--root] INC"
    verdictSite := "Ix/Cli/MarginCmd.lean:verifyCheckEnvBackingProof"
    disposition := .relabel
    theoremStatus := .nonRelease "Cryptographically verifies backing CheckEnv proof via Lean+Rust verifier (forwards --ixe/--backend/--aggr-mode)."
    exitZeroBug := .fixedInTrackB "Margin backing-proof verification forwards user verify flags (--ixe/--backend/--aggr-mode) and passes explicit root-only/ixe binding." },
  { id := "R51"
    group := .ixOther
    command := "ix margin export --proof P -o T"
    verdictSite := "Ix/Cli/MarginCmd.lean:runMarginExport"
    disposition := .relabel
    theoremStatus := .nonRelease "Producer command; now cryptographically verifies `--proof` via verifyCheckEnvBackingProof before stamping into table JSON."
    exitZeroBug := .fixedInTrackB "Fixed `ix margin export --proof` to cryptographically verify P instead of only reading its claim root." },
  { id := "R52"
    group := .ixOther
    command := "ix check vm [--ixe/--ixes/--claim] [names]"
    verdictSite := "Ix/Cli/FormalAiur.lean:run"
    disposition := .relabel
    theoremStatus := .nonRelease "Circuit execution only (no proof verified); exits 4 (exitPartial) unless IX_AIUR_CIRCUIT_VERDICT=1 enforces deferred assertions."
    exitZeroBug := .fixedInTrackB "Fixed `ix check vm` to return exitPartial (4) when IX_AIUR_CIRCUIT_VERDICT != 1 skips circuit-only assertions." },
  { id := "R53"
    group := .ixOther
    command := "--skip-proven (`check vm`, `prove claim/env`, `shard refine`) index reuse"
    verdictSite := "Ix/Cli/FormalAiur.lean:reusedProof"
    disposition := .relabel
    theoremStatus := .nonRelease "Index reuse now runs under default `BatchVerifier.Mode.lean` (Lean+Rust+pure-Lean + checkFixed) instead of Rust-only `.internal`."
    exitZeroBug := .fixedInTrackB "Flipped BatchVerifier default mode (now Config.mode) from .internal (Rust-only) to .lean." },
  { id := "R54"
    group := .ixOther
    command := "ix aggregate --ixe --ixes ...; ix prove env --aggregate self-check"
    verdictSite := "Ix/Cli/FormalAggregate.lean:accept"
    disposition := .relabel
    theoremStatus := .nonRelease "Producer self-check now runs under default `BatchVerifier.Mode.lean` (Lean+Rust+pure-Lean + checkFixed)."
    exitZeroBug := .fixedInTrackB "Flipped BatchVerifier default mode (now Config.mode) from .internal (Rust-only) to .lean." },
  { id := "R55"
    group := .ixOther
    command := "ix aggregate --ixc CAT ... catalog self-check"
    verdictSite := "Ix/Cli/CatalogAggregate.lean:acceptCatalog"
    disposition := .relabel
    theoremStatus := .nonRelease "Catalog producer self-check now runs under default `BatchVerifier.Mode.lean` (Lean+Rust+pure-Lean + checkFixed)."
    exitZeroBug := .fixedInTrackB "Flipped BatchVerifier default mode (now Config.mode) from .internal (Rust-only) to .lean." },
  { id := "R56"
    group := .ixOther
    command := "ix compile F.lean [-o OUT] (and ix-compile; compileWritten_sound_live covers the default `ix compile` path with allowPartial = false, defaultRoles = true, binderData = .inline, proving unified post-compile/post-strip/WrittenBytesSpecAt/EnvWireEq closure; non-default modes (`ix compile-export`, `ix validate-lean`, `BinderDataMode.post`, `--binder-data off`, `--allow-partial`), `RuntimeAudit` `unsafe` diagnostic/pointer/annotation helpers (`leanExprPtr`/`KernelAnnotate`), CLI pre-stage/writeAtomic, prepareCertified/canonInput Lean-kernel refinement, partial/unsafe outside logicalRoots, allowedAliases := none, and existential IxonAcceptsRef limits remain outside the proved path)"
    verdictSite := "Ix/Cli/CompileCmd.lean:compileWith"
    disposition := .release
    theoremStatus := .proved
      ["Ix.Cert.compileWritten_sound_live",
       "Ix.Cert.ReaderStreamsTrace.compileCorrect"]
      [.setTheory, .hostCompilerRuntime] },
  { id := "R57"
    group := .ixOther
    command := "ix compile --allow-partial F.lean -o OUT"
    verdictSite := "Ix/Cli/CompileCmd.lean:compileWith"
    disposition := .dev
    theoremStatus := .nonRelease "Partial compile dropping ungrounded constants; returns exitPartial (4) and JSON `ok: false, partial: true` when ungroundedCount > 0."
    exitZeroBug := .fixedInTrackB "Fixed `ix compile --allow-partial` to exit 4 (exitPartial), print PARTIAL to stderr, and set JSON `ok: false` when constants are dropped." },
  { id := "R58"
    group := .ixOther
    command := "ix compress P [--mode/--profile/--hops/--tiling2-bundle] (producer)"
    verdictSite := "Ix/Cli/CompressCmd.lean:runCompressCmd"
    disposition := .relabel
    theoremStatus := .nonRelease "Producer command only (not a consumer verifier); prints ZK in-progress notice whenever `--mode stark-zk`." },
  { id := "R59"
    group := .ixOther
    command := "ix elab S.ix --verify-claim C [--lite]"
    verdictSite := "Ix/Cli/ElabCmd.lean:runElab"
    disposition := .relabel
    theoremStatus := .nonRelease "Native frontend commitment replay only (no typing, no STARK); relabeled away from `[elab] VERIFIED`." },
  { id := "R60"
    group := .ixOther
    command := "ix prove elab --exec-only"
    verdictSite := "Ix/Cli/ProveElabCmd.lean:runProveElab"
    disposition := .dev
    theoremStatus := .nonRelease "Execution-only frontend circuit check (no proof produced); relabeled away from `ok:`." },
  { id := "R61"
    group := .ixck
    command := "ixck check E / ix check kernel E (whole artifact, --host-v1 legacy receipt)"
    verdictSite := "Ix/Cli/CheckLeanCmd.lean:runOptions"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.logicalModel",
       "Ix.Kernel.model_exists"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "Proved CheckLeanCmd.runExit_zero; whole-artifact admission defaults to IXHC v2." },
  { id := "R62"
    group := .ixck
    command := "ixck check E / ix check kernel E --host-out/--host-store (IXHC v2 default)"
    verdictSite := "Ix/Cli/CheckLeanCmd.lean:runOptions"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.logicalModel",
       "Ix.Kernel.model_exists"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "Made IXHC v2 the default host receipt format (--host-v1 opt-in)." },
  { id := "R63"
    group := .ixck
    command := "ixck check E --allow-custom-literal-support"
    verdictSite := "Ix/Cli/CheckLeanCmd.lean:runOptions"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.certify_pinned_trustAnchors",
       "Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.tierTyped_readTier",
       "Ix.HostAdmission.Checked.preludePinned",
       "Ix.Kernel.Admission.checkBytesStrict_no_empty_type"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .notApplicable },
  { id := "R64"
    group := .ixck
    command := "ixck check --consts/--consts-file/--max E (selected / per-name)"
    verdictSite := "Ix/Cli/CheckLeanCmd.lean:runExit"
    disposition := .dev
    theoremStatus := .nonRelease "Uncertified per-record check without whole-artifact admission; now returns exitPartial (4) and status `partial` (L2)."
    exitZeroBug := .fixedInTrackB "Fixed L2: CheckLeanCmd.runExit returns exitPartial (4) whenever !wholeRequested || allowDeclined || artifactAdmission.isNone, proved by runExit_zero." },
  { id := "R65"
    group := .ixck
    command := "ixck verify-host --v1 ADDR E [--statement-file F] (IXHC v1 opt-in)"
    verdictSite := "Ix/Cli/VerifyHostCmd.lean:replay"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.logicalModel"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "Demoted IXHC v1 replay to explicit --v1 opt-in; default `ixck verify-host` requires IXHC v2." },
  { id := "R66"
    group := .ixck
    command := "ixck verify-host ADDR E [--v2] [--statement-file F] (IXHC v2 default)"
    verdictSite := "Ix/Cli/VerifyHostCmd.lean:replay"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.logicalModel"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "Made IXHC v2 the default on `ixck verify-host` (binding executable digest, reference table, pins, and limits)." },
  { id := "R67"
    group := .ixck
    command := "ixck verify-host --allow-custom-literal-support ADDR E"
    verdictSite := "Ix/Cli/VerifyHostCmd.lean:replay"
    disposition := .release
    theoremStatus := .proved
      ["Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound",
       "Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound",
       "Ix.HostAdmission.Checked.no_empty_type",
       "Ix.HostAdmission.Checked.tierTyped_readTier",
       "Ix.HostAdmission.Checked.preludePinned",
       "Ix.Kernel.Admission.checkBytesStrict_no_empty_type"]
      [.setTheory, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .notApplicable },
  { id := "R68"
    group := .ixcc
    command := "ixcc verify-exe X (retired Mode 01/02 plain kind)"
    verdictSite := "IxCC/IxCC/Cli.lean:verifyPlan"
    disposition := .dev
    theoremStatus := .nonRelease "Retired in sb/ixcc-unify Bucket B (Modes 0x01/0x02 removed; replaced by Mode 0x03 in R72)."
    exitZeroBug := .notApplicable },
  { id := "R69"
    group := .ixcc
    command := "ixcc verify-exe X (retired Mode 01/02 --stdin .bytes / --machine)"
    verdictSite := "IxCC/IxCC/Cli.lean:verifyPlan"
    disposition := .dev
    theoremStatus := .nonRelease "Retired in sb/ixcc-unify Bucket B (--machine and Modes 0x01/0x02 removed; --stdin uses Mode 0x03)."
    exitZeroBug := .notApplicable },
  { id := "R70"
    group := .ixcc
    command := "ixcc verify-exe --shape-only / --strict-shape X (retired)"
    verdictSite := "IxCC/IxCC/Cli.lean:parseRest"
    disposition := .dev
    theoremStatus := .nonRelease "Retired in sb/ixcc-unify Bucket B (exits 2; shape-only mode removed)."
    exitZeroBug := .notApplicable },
  { id := "R71"
    group := .ixcc
    command := "ixcc verify-exe --replay-only / --uncertified X"
    verdictSite := "IxCC/IxCC/Cli.lean:runVerifyExe"
    disposition := .dev
    theoremStatus := .nonRelease "Explicit opt-in replay-only diagnostic; prints `replay-only (shape and grounding NOT enforced)`." },
  { id := "R72"
    group := .ixcc
    command := "ixcc verify-exe X --expect-target T --expect-env E (Mode 0x03/0x04 grounded counted-cells, plain argv, scalar or array shape; fail-closed pinning unless --allow-unpinned which prints self-contained-unpinned)"
    verdictSite := "IxCC/IxCC/Exe/Cert/CellsGrounded.lean:verifyCellsExeBytesGrounded"
    disposition := .release
    theoremStatus := .proved
      ["IxCC.Correct.cellsGrounded_shipped_sound_unconditional",
       "IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv",
       "IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional",
       "IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional"]
      [.setTheory, .x86Model, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "R16 + Mode 0x04 fail-closed pinning: Mode 0x03/0x04 refuses roleTable = none inside verifyCellsExeBytesGrounded*, and verify-exe requires --expect-target + --expect-env unless --allow-unpinned (which prints self-contained-unpinned)." },
  { id := "R73"
    group := .ixcc
    command := "ixcc verify-exe X --expect-target T --expect-env E (Mode 0x03/0x04 grounded counted-cells, --stdin executable; fail-closed pinning unless --allow-unpinned which prints self-contained-unpinned)"
    verdictSite := "IxCC/IxCC/Exe/Cert/CellsGrounded.lean:verifyCellsExeBytesGroundedBytes"
    disposition := .release
    theoremStatus := .proved
      ["IxCC.Correct.correctCellsGroundedShippedStdin_unconditional",
       "IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional"]
      [.setTheory, .x86Model, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .fixedInTrackB "R16 + Mode 0x04 fail-closed pinning: --stdin Mode 0x03/0x04 verifiers share roleTable = none refusal and mandatory --expect-target + --expect-env pinning unless --allow-unpinned (prints self-contained-unpinned)." },
  { id := "R74"
    group := .ixcc
    command := "ixcc verify-exe --nat-cells --replay-only --closure E [--cert F] X"
    verdictSite := "IxCC/IxCC/Cli.lean:runVerifyExe"
    disposition := .dev
    theoremStatus := .nonRelease "Explicit opt-in replay-only counted-cells mode; non-0x03/0x04 refused at default grounded level (L8)." },
  { id := "R75"
    group := .ixcc
    command := "ixcc compile ... --exe X [--embed-cert] (Mode 0x03/0x04 grounded counted-cells self-check)"
    verdictSite := "IxCC/IxCC/Cli.lean:compileCellsCertifiedCore"
    disposition := .release
    theoremStatus := .proved
      ["IxCC.Correct.cellsGrounded_shipped_sound_unconditional",
       "IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv",
       "IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional",
       "IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional",
       "IxCC.Correct.correctCellsGroundedShippedStdin_unconditional",
       "IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional"]
      [.setTheory, .x86Model, .unprovedGlue, .hostCompilerRuntime]
    exitZeroBug := .notApplicable },
  { id := "R76"
    group := .ixcc
    command := "ixcc compile -o O / --emit-cert / --no-embed-cert / --nat-cells"
    verdictSite := "IxCC/IxCC/Cli.lean:runCompile"
    disposition := .relabel
    theoremStatus := .nonRelease "Object/non-embedded compiler output; reports `certification: none` when unembedded." },
  { id := "R77"
    group := .ixcc
    command := "ixcc check-cert E --root R --cert C [--stdin]"
    verdictSite := "IxCC/IxCC/Cli.lean:runCheckCert"
    disposition := .relabel
    theoremStatus := .nonRelease "Certificate replay diagnostic only; not an executable grounding verdict." },
  { id := "R78"
    group := .ixcc
    command := "ixcc --experimental --check-ct / --split-recheck"
    verdictSite := "IxCC/IxCC/Cli.lean:runCompile"
    disposition := .dev
    theoremStatus := .nonRelease "Experimental advisory diagnostics outside certificate, claim, and trailer." },
  { id := "R79"
    group := .ep1Elf
    command := "EP1 claim-compact/claim-balanced Mode 0x03 ELF via MakeEp1Frame + Accept --expected-claim-digest"
    verdictSite := "Scripts/Ep1/Accept.lean:main"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCC.Correct.Ep1Bridge.Cells.verify_sound",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1",
       "Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone"]
      [.cryptoAssumptions, .setTheory, .x86Model, .openPinnedKeyCheck, .openQromExtractorBridge]
      "ELF grounding (`Ep1Bridge.Cells.verify_sound`) is unconditional; outer historical `v6` STARK soundness takes open `outerKeyCheck`/fixed-root premises and active 0.6.0 Pure `v7` / Option D2 QROM-128 capstones (`verifyV7Envelope_qrom128_capstone`, `verifyBoundWhirV2_transparent_qrom128_capstone`) leave Hop-3 -> inner `aggregation-v7*` extraction and fixed-trace commitment root open." },
  { id := "R80"
    group := .ep1Elf
    command := "EP1 claim-tiling2-compact/claim-tiling2-balanced Mode 0x03 ELF via MakeEp1Tiling2Frame + Accept --expected-claim-digest"
    verdictSite := "Scripts/Ep1/Accept.lean:main"
    disposition := .release
    theoremStatus := .partialProof
      ["IxCC.Correct.Ep1Bridge.Cells.verify_sound",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_pinnedVk_discharged",
       "Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_pinnedVk_discharged",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone",
       "Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone"]
      [.cryptoAssumptions, .setTheory, .x86Model, .openPinnedKeyCheck, .openQromExtractorBridge]
      "ELF grounding (`Ep1Bridge.Cells.verify_sound`) is unconditional and `outerKeyCheckPinnedVk`, `decodeKey`, `toSystem`, and `Blake3.hash` are proved in-kernel on the committed 4-hop `compact-lb5` and `balanced-lb5` `outer-*.vk` bytes, alongside active 0.6.0 Option D2 `CertiWHIR v2` capstones (`verifyBoundWhirV2_{transparent_qrom128,zk_qrom128_hvzk}_capstone`); fixed-trace commitment root `hT`/`hRoot` and multi-hop QROM extraction (`verifyEp1ClaimTiling2_v7_qrom128_conditional`) remain open." },
  { id := "R81"
    group := .ep1Elf
    command := "raw EP1 ELF executed directly (stdout #1/#0, wrapped by Scripts/Ep1/Accept.lean)"
    verdictSite := "Scripts/Ep1/Accept.lean"
    disposition := .relabel
    theoremStatus := .nonRelease "Raw ELF stdout protocol (#1 accept / #0 reject); wrapped fail-closed by Scripts/Ep1/Accept.lean."
    exitZeroBug := .fixedInTrackB "Scripts/Ep1/Accept.lean turns raw ELF stdout into fail-closed exit 0 only on exact #1\\n with mandatory --expected-vk-digest and --expected-claim-digest." },
  { id := "R82"
    group := .ep1Elf
    command := "MakeEp1Frame without --expected-claim-digest or with --allow-unpinned-inner-vk"
    verdictSite := "Scripts/Ep1/MakeEp1Frame.lean"
    disposition := .relabel
    theoremStatus := .nonRelease "Frame builder script; refuses unpinned frames fail-closed by default."
    exitZeroBug := .fixedInTrackB "Scripts/Ep1/MakeEp1Frame.lean fails closed without --claim-file or --expected-claim-digest and rejects --allow-unpinned-* unless --dev-allow-unpinned (forbidden in --release / IX_RELEASE=1)." },
  { id := "R83"
    group := .otherExe
    command := "verify-multistark VK CLAIMS PROOF [--allow-below-floor] [--allow-inactive-prep]"
    verdictSite := "Scripts/VerifyMultiStark.lean:main"
    disposition := .dev
    theoremStatus := .nonRelease "Standalone developer Multi-STARK diagnostic accepting arbitrary user-supplied VK (not shipped in flake packages)." },
  { id := "R84"
    group := .otherExe
    command := "ix dev validate-lean, ix dev codegen --check"
    verdictSite := "Ix/Cli/DevCmd.lean:devCmd"
    disposition := .dev
    theoremStatus := .nonRelease "Developer diagnostic commands under `ix dev`." }
]

/-- Look up a ledger entry by its canonical `R01`..`R84` ID. -/
@[expose] def findById? (id : String) : Option AcceptPathEntry :=
  acceptPaths.find? (·.id == id)

/-- Collect every theorem name cited across `.proved`, `.partialProof`, `.pendingTracks`,
and `.zkInProgress` entries (in ledger order, deduplicated). -/
def allCitedTheorems : Array String := Id.run do
  let mut out : Array String := #[]
  for entry in acceptPaths do
    let thms : List String := match entry.theoremStatus with
      | .proved ts _ => ts
      | .partialProof ts _ _ => ts
      | .pendingTracks ts _ _ _ => ts
      | .zkInProgress ts _ => ts
      | .nonRelease _ => []
    for t in thms do
      if !out.contains t then
        out := out.push t
  return out

/-- Entries waiting on a specific parallel soundness track. -/
def pendingForTrack (track : PendingTrack) : Array AcceptPathEntry :=
  acceptPaths.filter fun e =>
    match e.theoremStatus with
    | .pendingTracks _ tracks _ _ => tracks.contains track
    | _ => false

/-- Validate all structural and fail-closed soundness invariants of `acceptPaths`:
1. Exact 84-path bijection `R01`..`R84` in canonical order (no duplicates, no gaps).
2. Non-empty `command` and `verdictSite` on every entry.
3. Every `.release` path carries `.proved`, `.partialProof`, `.pendingTracks`, or
   `.zkInProgress` (never `.nonRelease`).
4. Every non-release path (`.dev`, `.relabel`, `.remove`) carries `.nonRelease`.
5. Every `.proved` entry cites at least one theorem and carries ZERO open non-glue soundness
   hypotheses (`HypClass.isOpenSoundnessGap = false` for all `hyps`).
6. Every `.partialProof` entry cites at least one theorem, carries ZERO `.proverInput`,
   names at least one explicit open soundness `HypClass` tag, and carries a non-empty note.
7. Every `.pendingTracks` entry names at least one owning `PendingTrack` and a non-empty note.
8. Every `.zkInProgress` entry cites at least one theorem and a non-empty disclosure note. -/
def validateLedger : Except String LedgerSummary := do
  unless acceptPaths.size == expectedIds.size do
    throw s!"accept-path ledger must contain exactly {expectedIds.size} entries (R01..R84), found {acceptPaths.size}"
  let mut releaseCount := 0
  let mut devCount := 0
  let mut relabelCount := 0
  let mut removeCount := 0
  let mut provedReleaseCount := 0
  let mut partialProofReleaseCount := 0
  let mut pendingReleaseCount := 0
  let mut zkInProgressCount := 0
  let mut fixedExitZeroCount := 0
  let mut pendingExitZeroCount := 0
  for idx in [0:expectedIds.size] do
    let expectedId := expectedIds[idx]!
    let entry := acceptPaths[idx]!
    unless entry.id == expectedId do
      throw s!"accept-path ledger slot {idx} has id '{entry.id}', expected '{expectedId}'"
    if entry.command.trimAscii.isEmpty then
      throw s!"{entry.id}: empty command description"
    if entry.verdictSite.trimAscii.isEmpty then
      throw s!"{entry.id}: empty verdictSite"
    match entry.disposition with
    | .release =>
      releaseCount := releaseCount + 1
      match entry.theoremStatus with
      | .proved thms hyps =>
        if thms.isEmpty then
          throw s!"{entry.id}: .proved release path must cite at least one theorem"
        if hyps.any HypClass.isOpenSoundnessGap then
          throw s!"{entry.id}: .proved release path cannot retain open soundness gap hypothesis"
        provedReleaseCount := provedReleaseCount + 1
      | .partialProof thms hyps note =>
        if thms.isEmpty then
          throw s!"{entry.id}: .partialProof release path must cite at least one theorem"
        if hyps.contains .proverInput then
          throw s!"{entry.id}: .partialProof release path cannot retain HypClass.proverInput"
        if !hyps.any HypClass.isOpenSoundnessGap then
          throw s!"{entry.id}: .partialProof release path must name at least one explicit open soundness HypClass tag"
        if note.trimAscii.isEmpty then
          throw s!"{entry.id}: .partialProof release path must explain what soundness gap remains open"
        partialProofReleaseCount := partialProofReleaseCount + 1
      | .pendingTracks _ tracks _ note =>
        if tracks.isEmpty then
          throw s!"{entry.id}: .pendingTracks release path must name at least one owning PendingTrack"
        if note.trimAscii.isEmpty then
          throw s!"{entry.id}: .pendingTracks release path must explain what is pending"
        pendingReleaseCount := pendingReleaseCount + 1
      | .zkInProgress thms note =>
        if thms.isEmpty then
          throw s!"{entry.id}: .zkInProgress path must cite at least one outer verifier theorem"
        if note.trimAscii.isEmpty then
          throw s!"{entry.id}: .zkInProgress path must carry an explicit disclosure note"
        zkInProgressCount := zkInProgressCount + 1
      | .nonRelease _ =>
        throw s!"{entry.id}: .release accept path cannot have TheoremStatus.nonRelease"
    | .dev =>
      devCount := devCount + 1
      unless entry.theoremStatus matches .nonRelease _ do
        throw s!"{entry.id}: .dev path must have TheoremStatus.nonRelease"
    | .relabel =>
      relabelCount := relabelCount + 1
      unless entry.theoremStatus matches .nonRelease _ do
        throw s!"{entry.id}: .relabel path must have TheoremStatus.nonRelease"
    | .remove =>
      removeCount := removeCount + 1
      unless entry.theoremStatus matches .nonRelease _ do
        throw s!"{entry.id}: .remove path must have TheoremStatus.nonRelease"
    match entry.exitZeroBug with
    | .notApplicable => pure ()
    | .fixedInTrackB note =>
      if note.trimAscii.isEmpty then
        throw s!"{entry.id}: .fixedInTrackB must explain the fix"
      fixedExitZeroCount := fixedExitZeroCount + 1
    | .trackedPending _ note =>
      if note.trimAscii.isEmpty then
        throw s!"{entry.id}: .trackedPending must explain the pending exit-0 fix"
      pendingExitZeroCount := pendingExitZeroCount + 1
  return {
    total := acceptPaths.size
    releaseCount
    devCount
    relabelCount
    removeCount
    provedReleaseCount
    partialProofReleaseCount
    pendingReleaseCount
    zkInProgressCount
    fixedExitZeroCount
    pendingExitZeroCount
  }

/-- Bool predicate ensuring no `.proved` ledger entry retains ANY open non-glue soundness
hypothesis (`proverInput`, `recursionAssumption`, `offlineFact`, `traceLevelOnly`,
`openRecursiveLeafExtract`, `openTranslatorSim`, `openPinnedKeyCheck`,
`openQromExtractorBridge`). -/
@[expose] def noProvedForbiddenHyps : Bool :=
  acceptPaths.all fun e =>
    match e.theoremStatus with
    | .proved _ hyps => hyps.all (fun h => !h.isOpenSoundnessGap)
    | _ => true

#guard noProvedForbiddenHyps

/-- Machine-checked invariant: zero `.proved` ledger rows retain ANY open non-glue soundness
hypothesis (`HypClass.isOpenSoundnessGap = false`). -/
theorem proved_rows_no_open_soundness_hyps :
    ∀ e ∈ acceptPaths, ∀ thms hyps,
      e.theoremStatus = .proved thms hyps →
      ∀ h ∈ hyps, h.isOpenSoundnessGap = false := by
  have h : noProvedForbiddenHyps = true := by
    unfold noProvedForbiddenHyps
    rw [← Array.all_toList]
    simp [acceptPaths, HypClass.isOpenSoundnessGap]
  intro e he thms hyps hst hyp hmem
  have hall := Array.all_eq_true.mp h
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
  have hrow := hall i hi
  rw [hst] at hrow
  have hnot := List.all_eq_true.mp hrow hyp hmem
  cases hb : hyp.isOpenSoundnessGap
  · rfl
  · rw [hb] at hnot; cases hnot

/-- Machine-checked invariant: zero `.proved` ledger rows retain `.offlineFact`
(nor `.proverInput`, `.recursionAssumption`, or any open non-glue soundness gap). -/
theorem proved_rows_no_offlineFact :
    ∀ e ∈ acceptPaths, ∀ thms hyps,
      e.theoremStatus = .proved thms hyps →
      .offlineFact ∉ hyps := by
  intro e he thms hyps hst hmem
  have hfalse := proved_rows_no_open_soundness_hyps e he thms hyps hst .offlineFact hmem
  cases hfalse

/-! ## Compile-time monotonic soundness ratchets

Each `max*` constant below records an explicit honest baseline ceiling and may only stay
equal or decrease as soundness tracks land (`Scripts/CheckLedgerMonotonic.lean` enforces
monotonicity across diffs). -/

/-- True iff an accept-path entry is a `.release` path whose soundness theorem is `.proved`. -/
@[expose] def isProvedRelease (e : AcceptPathEntry) : Bool :=
  match e.disposition, e.theoremStatus with
  | .release, .proved _ _ => true
  | _, _ => false

/-- Count of `.release` paths classified as honest `.partialProof`. -/
@[expose] def countPartialProofRelease : Nat :=
  (acceptPaths.filter fun e =>
    e.disposition == .release && match e.theoremStatus with
      | .partialProof _ _ _ => true
      | _ => false).size

/-- Count of `.release` paths still in `.pendingTracks`. -/
@[expose] def countPendingRelease : Nat :=
  (acceptPaths.filter fun e =>
    e.disposition == .release && match e.theoremStatus with
      | .pendingTracks _ _ _ _ => true
      | _ => false).size

/-- Count of `.release` paths in `.zkInProgress`. -/
@[expose] def countZkInProgress : Nat :=
  (acceptPaths.filter fun e =>
    e.disposition == .release && match e.theoremStatus with
      | .zkInProgress _ _ => true
      | _ => false).size

/-- Count of `.proved` / `.partialProof` / `.pendingTracks` paths carrying hypothesis class `h`. -/
@[expose] def countHyp (h : HypClass) : Nat :=
  (acceptPaths.filter fun e =>
    match e.theoremStatus with
    | .proved _ hyps => hyps.contains h
    | .partialProof _ hyps _ => hyps.contains h
    | .pendingTracks _ _ hyps _ => hyps.contains h
    | _ => false).size

/-- Count of `.proved` release paths carrying hypothesis class `h`. -/
@[expose] def countProvedHyp (h : HypClass) : Nat :=
  (acceptPaths.filter fun e =>
    match e.theoremStatus with
    | .proved _ hyps => hyps.contains h
    | _ => false).size

/-- Count of `.pendingTracks` paths waiting on track `t`. -/
@[expose] def countTrackPending (t : PendingTrack) : Nat :=
  (acceptPaths.filter fun e =>
    match e.theoremStatus with
    | .pendingTracks _ tracks _ _ => tracks.contains t
    | _ => false).size

/-- Count of paths with `.trackedPending t _` exit-0 bugs. -/
@[expose] def countTrackExitZero (t : PendingTrack) : Nat :=
  (acceptPaths.filter fun e =>
    match e.exitZeroBug with
    | .trackedPending t' _ => t' == t
    | _ => false).size

-- Monotonic ceilings (checked by `Scripts/CheckLedgerMonotonic.lean` and
-- `Scripts/CheckAcceptLedger.lean`):
-- - Legacy ceilings preserved/tightened (`maxHypUnprovedGlue`: 35 -> 29, strictly CLI/IO glue);
-- - Explicit honest ceilings for `.partialProof` and all 6 open non-glue soundness `HypClass`es
--   (Pass-4 `P1-2` honest reclassification of `R23` from `.proved` -> `.partialProof`:
--    12/12 genuinely unconditional `.proved` release paths, 29 `.partialProof`, `maxProvedHypUnprovedGlue`: 10 -> 9).
def maxPendingRelease : Nat := 0
def maxZkInProgress : Nat := 0
def maxHypRecursion : Nat := 0
def maxHypOffline : Nat := 0
def maxHypUnprovedGlue : Nat := 29
def maxTrackA : Nat := 0
def maxTrackC : Nat := 0
def maxTrackDPending : Nat := 0
def maxTrackDExitZero : Nat := 0
def maxTrackE : Nat := 0
def maxTrackLink1 : Nat := 0
def maxTrackW9 : Nat := 0
def maxPartialProofRelease : Nat := 29
def maxProvedHypUnprovedGlue : Nat := 9
def maxHypTraceLevelOnly : Nat := 7
def maxHypOpenRecursiveLeafExtract : Nat := 6
def maxHypOpenTranslatorSim : Nat := 13
def maxHypOpenPinnedKeyCheck : Nat := 18
def maxHypOpenQromExtractorBridge : Nat := 11
def maxHypOpenPolicyBridge : Nat := 1

#guard countPendingRelease ≤ maxPendingRelease
#guard countZkInProgress ≤ maxZkInProgress
#guard countHyp .recursionAssumption ≤ maxHypRecursion
#guard countHyp .offlineFact ≤ maxHypOffline
#guard countHyp .unprovedGlue ≤ maxHypUnprovedGlue
#guard countTrackPending .trackA_recursion ≤ maxTrackA
#guard countTrackPending .trackC_offlineCerts ≤ maxTrackC
#guard countTrackPending .trackD_ep1Binding ≤ maxTrackDPending
#guard countTrackExitZero .trackD_ep1Binding ≤ maxTrackDExitZero
#guard countTrackPending .trackE_circuits ≤ maxTrackE
#guard countTrackPending .link1_compileCorrect ≤ maxTrackLink1
#guard countTrackPending .trackW9_kernelFidelity ≤ maxTrackW9
#guard countPartialProofRelease ≤ maxPartialProofRelease
#guard countProvedHyp .unprovedGlue ≤ maxProvedHypUnprovedGlue
#guard countHyp .traceLevelOnly ≤ maxHypTraceLevelOnly
#guard countHyp .openRecursiveLeafExtract ≤ maxHypOpenRecursiveLeafExtract
#guard countHyp .openTranslatorSim ≤ maxHypOpenTranslatorSim
#guard countHyp .openPinnedKeyCheck ≤ maxHypOpenPinnedKeyCheck
#guard countHyp .openQromExtractorBridge ≤ maxHypOpenQromExtractorBridge
#guard countHyp .openPolicyBridge ≤ maxHypOpenPolicyBridge
#guard countProvedHyp .traceLevelOnly == 0
#guard countProvedHyp .openRecursiveLeafExtract == 0
#guard countProvedHyp .openTranslatorSim == 0
#guard countProvedHyp .openPinnedKeyCheck == 0
#guard countProvedHyp .openQromExtractorBridge == 0
#guard countProvedHyp .openPolicyBridge == 0

end Ix.Ledger.AcceptPaths

end
