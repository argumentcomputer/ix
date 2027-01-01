import Ix.Cert.CompileWritten.LawfulAndMeta
import Ix.Cert.CompileWritten.ExtendsAndWireEq
import Ix.Cert.CompileWritten.FinalizeAndLive

/-! # Certified written artifacts and §7 circuit-metadata validation

This module proves the soundness foundation for the output produced by
`Ix.CompileM.compileAndFinalize`, including optional Ixon §7 circuit metadata:

1. **§7 circuit-metadata validation (`validateCircuitMeta_ok`,
   `checkCircuitMetaAnon_ok`, `validateFinalized_ok`).** Every address in
   `byAddress` and `guesses` (`subject`, `checker`, `theoremAddr`, and optional
   `compAddr`) is 32 bytes and present in `artifact.consts`; `CircuitMeta`
   round-trips canonically through `Ixon.CircuitMeta.serSection` and
   `Ixon.runGetExact Ixon.CircuitMeta.getSection` with exact EOF; and
   `checkCircuitMetaAnon` forbids diagnostic guess names when `artifact.named`
   is empty.
2. **Serialization framing (`serEnvWithCircuitMeta_none`,
   `serEnvWithCircuitMeta_some_eq_append`, `serEnvWithCircuitMeta_some_iff`).**
   With `none`, `Ixon.serEnvWithCircuitMeta` equals `Ixon.serEnv`. With
   `some cm`, it equals `Ixon.serEnv` followed by
   `Ixon.appendCircuitMetaSection`, succeeding with `bytes` if and only if
   `Ixon.serEnv env = .ok envBytes`, `Ixon.CircuitMeta.serSection cm = .ok sec`,
   and `bytes = envBytes ++ sec`.
3. **Finalization extension (`finalizedExtendsAnon_sound`,
   `finalizedExtends_sound`).** `finalizedExtendsAnon` guarantees `artifact`
   preserves every constant of `ixe` (same address, `rawBytes`, and decoded
   `get?`), every blob, every anonymous reducibility hint, `main`, exact
   `assumptions` membership, and any pre-existing `roleBinding` (valid after
   both `finalize` and `--anon` stripping). `finalizedExtends` additionally
   guarantees every published `(name, named)` entry of `ixe.named` survives in
   `artifact.named` with the exact same structural key and address.
4. **Compiler-correctness transfer (`compileCorrect_transfer_anon`,
   `compileCorrect_transfer`, `compileCorrect_transfer_checked`).**
   Instantiating `Ix.Cert.ReaderStreamsTrace.compileCorrect`, when
   `compileReport env = .ok (ixe, failures)` satisfies `CompileCorrect`'s
   premises and `finalizedExtends` (or `finalizedExtendsAnon`) holds for
   `artifact`, every published constant of `sub`, every record in the accepted
   closure `order` (with literal equality `recordsOf artifact order = recordsOf
   ixe order`), every referenced blob, every reducibility hint, and every
   reading in `ReadingCovers` survives in `artifact` at the identical address
   with identical `rawBytes`, decoded `Ixon.Constant` (`recordAt`), and
   `Address.blake3Pure` authenticity. For unstripped artifacts
   (`finalizedExtends`), `Published artifact sub` and exact published address
   preservation hold as well.
5. **Link to `compileAndFinalize` (`compileAndFinalize_done`,
   `WrittenBytesSpecAt`, `WrittenBytesSpec`, `EnvWireEq`, `envWireEqB_sound`,
   `compileWritten_sound_anon`, `compileWritten_sound`,
   `compileWritten_sound_checked`, `compileWritten_sound_live`).** Unfolds
   `compileAndFinalize` directly on the `.done artifact bytes` outcome,
   extracting the `compileReport` witness from `Ix.Compile.ReadyCompile.reportIO`,
   all live R56 checks (`defaultTable`, `roleEvidenceCheck`, `artifactCheck`,
   `checkSourceCollapsedBundledAt`, optional `aliasFiberAuditCheck`,
   `finalizeExtendsCheck`, `finalizedExtends`), post-`strip`
   `finalizedExtendsAnon`, `validateFinalized`, `checkCircuitMetaAnon`,
   `Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes` (with the canonical §7
   suffix decomposition and post-`strip` `CircuitMetaValid artifact cm` when
   `cm? = some cm`), and live decoded round-trip equality unpacked by
   `envWireEqB_sound` into structural `EnvWireEq artifact decoded`. In
   `compileWritten_sound_live`, a single existential `(t, envQ, preStrip, cm?,
   decoded)` ties every post-compile, post-`strip` (`PreservesPublishedClosure`
   on both `preStrip` and `artifact`, closing the `--anon` gap), serialization
   (`WrittenBytesSpecAt`), and wire-decoding (`EnvWireEq`) conclusion together.

## Remaining gaps

- **CLI pre-stage and non-default modes.** CLI seed selection, equation
  closure, role-support pre-closure, atomic file publication (`writeAtomic`),
  and non-default `compileAndFinalize` configurations (`allowPartial = true`,
  `defaultRoles = false`, `binderData = .off` / `.post`) are outside
  `compileWritten_sound_live` (which covers `allowPartial = false`,
  `defaultRoles = true`, `binderData = .inline`).
- **`prepareCertified` and `canonInput` front-end translation.**
  `compileWritten_sound_live` records `prepareCertified source constants = .ok
  (out.prepared, out.annotated)` and anchors `sub := closure (canonInput
  out.prepared.toArray workers) (logicalRoots out.prepared)`, without proving
  semantic refinement of Lean's kernel `Environment` through `prepareCertified`
  or `canonInput`.
- **`partial`/`unsafe` exclusion from `logicalRoots`.**
  `Ix.CompileM.LiveChecks.logicalRoots` restricts `sub` to safe logical roots,
  so `partial` and `unsafe` declarations outside `sub` are excluded from
  `checkSourceCollapsedBundledAt` and `IxonCommutesCovering`.
- **Existential admission fuel and `out.env` anchoring.** `IxonAcceptsRef`
  carries an existential admission-limits witness `limits'`. While
  `IxonCommutesCovering` and `Published` hold directly on `preStrip`,
  `PreservesPublishedClosure` anchors `IxonAcceptsRef`, `admissionContext`, and
  `readingAt` at `out.env` while transferring exact `recordsOf`, `rawBytes`,
  `recordAt`, `Address.blake3Pure` authenticity, blobs, and hints to both
  `preStrip` and post-`strip` `artifact` (even under `--anon`), and `EnvWireEq`
  transfers them identically to wire-decoded `decoded`.
- **Post-hoc wire round-trip rather than universal §1–§6 codec inversion.**
  `Ix.Cert` does not prove universal `deEnvWithCircuitMeta
  (serEnvWithCircuitMeta artifact cm?) = .ok (artifact, cm?)` for arbitrary
  inputs (sections §1–§6 use `Address.blake3` FFI and `partial` helpers);
  instead `compileAndFinalize` validates the actual serialized `bytes` live via
  `checkDecodedRoundTrip`, and `envWireEqB_sound` unpacks acceptance into
  structural `EnvWireEq artifact decoded` and exact `cm?' = cm?`.
-/

/-- info: 'Ix.Cert.envWireEqB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.envWireEqB_sound

/-- info: 'Ix.Cert.compileWritten_sound_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ix.Cert.compileWritten_sound_live
