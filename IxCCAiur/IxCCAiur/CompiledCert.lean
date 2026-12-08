import IxCCAiur.Progress
import IxCCAiur.TypedClaim
import IxCC.Ixon.Address
import Aiur.Trace.Export

/-! # Compiled circuit certificate & artifact digest pin (`IxCCAiur.CompiledCert`)

Bundles the verified compiler facts produced alongside an emitted `.ixa`
artifact (whether a reusable `IXAIURP\0` program package or an `IXAIURX\0`
execution package):

* `World.checkWorld` holds on the prepared Aiur source for the lowered program;
* `Physical.Prepared.checkDepthPlan` holds on the deduplicated physical circuits,
  depth configuration, structural measures, and grouping plan (giving
  `DepthCertified`, `cfg.bits ≤ 24`, and `plan.WellFormedActivation` via
  `Physical.Prepared.checkDepthPlan_sound`);
* the selected entry resolves to `Prog::main<i>`;
* `artifactBytesValid` (`S8-05`) binds `artifactBytes` byte-for-byte to the canonical
  `Aiur.Artifact.package` (`.program`, via `encodeCheckedPlan`) or `Aiur.Artifact.execution`
  (`.execution`, via `encodeCheckedExecution`) serialized from the certificate's own checked
  inlined program, depth configuration, structural measures, and grouping plan;
* `artifactDigest = Ixon.Address.blake3Pure artifactBytes` pins the exact
  BLAKE3 digest of those bound `.ixa` bytes.

Any trace rows accepted by `plan.checkMemo` for the certified artifact
immediately discharge `Claim.Accepted`, and compose directly with
`Claim.accepted_nat_backward` and `Progress.accepted_nat` (escape-free SrcEval
soundness). -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim

/-- Envelope format of an emitted `.ixa` artifact. -/
inductive ArtifactKind where
  /-- Reusable compiled program + trace plan (`IXAIURP\0`, `Aiur.Artifact.package`). -/
  | program
  /-- Single-invocation execution package (`IXAIURX\0`, `Aiur.Artifact.execution`). -/
  | execution
  deriving DecidableEq, Repr, Inhabited

def ArtifactKind.label : ArtifactKind → String
  | .program => "program"
  | .execution => "execution"

/-! ## Canonical Artifact Serialization Binding (`S8-05`) -/

/-- Reconstruct the executable bytecode and full trace section from a checked optimized
module and its actual certified grouping and depth plan, then serialize via
`Aiur.Artifact.package` (`IXAIURP\0`). -/
def encodeCheckedPlan {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (cfg : Aiur.Optimized.Depth.Config) (measures : Aiur.Optimized.Depth.Structural.Plan)
    {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id) :
    Except String ByteArray := do
  let code := compiled.circuit.inlined.program
  let raw ← prepared.exportExecutionFromInlined code compiled.circuit.inlined.valid.1
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code compiled.circuit.artifact physical raw
  unless derived == cfg && structural == measures do throw "artifact depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "artifact callable IDs differ"
  let trace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code compiled.circuit.artifact
    physical raw.bytecode cfg measures bytecode plan
  Aiur.Artifact.package { raw with bytecode } modulus ZMod.val (some trace)

/-- Reconstruct a single-invocation execution package (`IXAIURX\0`, `Aiur.Artifact.execution`)
from the exact same checked optimized module, depth configuration, structural measures, and
grouping plan. -/
def encodeCheckedExecution {program : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared program}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (cfg : Aiur.Optimized.Depth.Config) (measures : Aiur.Optimized.Depth.Structural.Plan)
    {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (args invalidArgs : List Nat) (hints : Array (Aiur.Execution.FlatHintEntry G)) :
    Except String ByteArray := do
  let code := compiled.circuit.inlined.program
  let raw ← prepared.exportExecutionFromInlined code compiled.circuit.inlined.valid.1
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code compiled.circuit.artifact physical raw
  unless derived == cfg && structural == measures do throw "artifact depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "artifact callable IDs differ"
  let trace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code compiled.circuit.artifact
    physical raw.bytecode cfg measures bytecode plan
  Aiur.Artifact.execution { raw with bytecode } modulus ZMod.val (some trace) args invalidArgs hints

/-- Accept a supplied program package only when canonical reconstruction via
`encodeCheckedPlan` succeeds and agrees byte-for-byte with `bytes`. -/
def matchesCheckedPlan {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (cfg : Aiur.Optimized.Depth.Config) (measures : Aiur.Optimized.Depth.Structural.Plan)
    {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (bytes : ByteArray) : Bool :=
  match encodeCheckedPlan compiled physical cfg measures plan with
  | .ok expected => expected.data == bytes.data
  | .error _ => false

theorem matchesCheckedPlan_iff {program : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared program}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (cfg : Aiur.Optimized.Depth.Config) (measures : Aiur.Optimized.Depth.Structural.Plan)
    {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (bytes : ByteArray) :
    matchesCheckedPlan compiled physical cfg measures plan bytes = true ↔
      encodeCheckedPlan compiled physical cfg measures plan = .ok bytes := by
  unfold matchesCheckedPlan
  cases e : encodeCheckedPlan compiled physical cfg measures plan with
  | error _ => simp
  | ok expected => cases expected; cases bytes; simp

/-- `S8-05` binding proposition tying `artifactBytes` directly to `Aiur.Artifact.package`
(for `.program`, via `encodeCheckedPlan`) or `Aiur.Artifact.execution` (for `.execution`,
via `encodeCheckedExecution`) for the certificate's exact `(compiled, physical, cfg, measures, plan)`. -/
def ArtifactBytesValid {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (cfg : Aiur.Optimized.Depth.Config) (measures : Aiur.Optimized.Depth.Structural.Plan)
    {id : String → Except String Nat}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (kind : ArtifactKind) (bytes : ByteArray) : Prop :=
  match kind with
  | .program =>
    encodeCheckedPlan compiled physical cfg measures plan = .ok bytes
  | .execution =>
    ∃ args invalidArgs hints,
      encodeCheckedExecution compiled physical cfg measures plan args invalidArgs hints = .ok bytes

private theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Any byte array produced by `encodeCheckedPlan` is literally the output of
`Aiur.Artifact.package` on the reconstructed execution export and trace section (`S8-05`). -/
theorem encodeCheckedPlan_eq_package {program : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared program}
    {compiled : Aiur.Optimized.ModulesArtifact prepared}
    {physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact}
    {cfg : Aiur.Optimized.Depth.Config} {measures : Aiur.Optimized.Depth.Structural.Plan}
    {id : String → Except String Nat}
    {plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id}
    {bytes : ByteArray}
    (h : encodeCheckedPlan compiled physical cfg measures plan = .ok bytes) :
    ∃ raw derived structural bytecode trace,
      prepared.exportExecutionFromInlined compiled.circuit.inlined.program
        compiled.circuit.inlined.valid.1 = .ok raw ∧
      Aiur.Trace.exportBytecode Aiur.Library.U32.Goldilocks.modulus
        compiled.circuit.inlined.program compiled.circuit.artifact physical raw =
        .ok (derived, structural, bytecode) ∧
      (derived == cfg) = true ∧
      (structural == measures) = true ∧
      Aiur.Trace.exportSelectedTrace .narrow Aiur.Library.U32.Goldilocks.modulus ZMod.val
        compiled.circuit.inlined.program compiled.circuit.artifact physical raw.bytecode
        cfg measures bytecode plan = .ok trace ∧
      Aiur.Artifact.package { raw with bytecode } Aiur.Library.U32.Goldilocks.modulus ZMod.val
        (some trace) = .ok bytes := by
  unfold encodeCheckedPlan at h
  obtain ⟨raw, hraw, h1⟩ := except_bind_ok h
  obtain ⟨⟨derived, structural, bytecode⟩, hbc, h2⟩ := except_bind_ok h1
  dsimp only at h2
  cases hdm : (derived == cfg && structural == measures) with
  | false =>
    rw [hdm] at h2
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h2
  | true =>
    rw [hdm] at h2
    simp only [↓reduceIte, bind, Except.bind] at h2
    simp only [Bool.and_eq_true] at hdm
    cases hids : ((bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)).zipIdx.all
        (fun x => id x.1 == .ok x.2)) with
    | false =>
      rw [hids] at h2
      simp [throw, throwThe, MonadExceptOf.throw] at h2
    | true =>
      rw [hids] at h2
      simp only [↓reduceIte] at h2
      obtain ⟨trace, htr, hpkg⟩ := except_bind_ok h2
      exact ⟨raw, derived, structural, bytecode, trace, hraw, hbc, hdm.1, hdm.2, htr, hpkg⟩

/-- Any byte array produced by `encodeCheckedExecution` is literally the output of
`Aiur.Artifact.execution` on the reconstructed execution export and trace section (`S8-05`). -/
theorem encodeCheckedExecution_eq_execution {program : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared program}
    {compiled : Aiur.Optimized.ModulesArtifact prepared}
    {physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact}
    {cfg : Aiur.Optimized.Depth.Config} {measures : Aiur.Optimized.Depth.Structural.Plan}
    {id : String → Except String Nat}
    {plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id}
    {args invalidArgs : List Nat} {hints : Array (Aiur.Execution.FlatHintEntry G)}
    {bytes : ByteArray}
    (h : encodeCheckedExecution compiled physical cfg measures plan args invalidArgs hints = .ok bytes) :
    ∃ raw derived structural bytecode trace,
      prepared.exportExecutionFromInlined compiled.circuit.inlined.program
        compiled.circuit.inlined.valid.1 = .ok raw ∧
      Aiur.Trace.exportBytecode Aiur.Library.U32.Goldilocks.modulus
        compiled.circuit.inlined.program compiled.circuit.artifact physical raw =
        .ok (derived, structural, bytecode) ∧
      (derived == cfg) = true ∧
      (structural == measures) = true ∧
      Aiur.Trace.exportSelectedTrace .narrow Aiur.Library.U32.Goldilocks.modulus ZMod.val
        compiled.circuit.inlined.program compiled.circuit.artifact physical raw.bytecode
        cfg measures bytecode plan = .ok trace ∧
      Aiur.Artifact.execution { raw with bytecode } Aiur.Library.U32.Goldilocks.modulus ZMod.val
        (some trace) args invalidArgs hints = .ok bytes := by
  unfold encodeCheckedExecution at h
  obtain ⟨raw, hraw, h1⟩ := except_bind_ok h
  obtain ⟨⟨derived, structural, bytecode⟩, hbc, h2⟩ := except_bind_ok h1
  dsimp only at h2
  cases hdm : (derived == cfg && structural == measures) with
  | false =>
    rw [hdm] at h2
    simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h2
  | true =>
    rw [hdm] at h2
    simp only [↓reduceIte, bind, Except.bind] at h2
    simp only [Bool.and_eq_true] at hdm
    cases hids : ((bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)).zipIdx.all
        (fun x => id x.1 == .ok x.2)) with
    | false =>
      rw [hids] at h2
      simp [throw, throwThe, MonadExceptOf.throw] at h2
    | true =>
      rw [hids] at h2
      simp only [↓reduceIte] at h2
      obtain ⟨trace, htr, hexec⟩ := except_bind_ok h2
      exact ⟨raw, derived, structural, bytecode, trace, hraw, hbc, hdm.1, hdm.2, htr, hexec⟩

/-- **Certificate of a compiled `IxCCAiur` artifact**: pins the prepared program,
world check, optimized circuits, physical deduplication, depth-grouped plan
certificate (`checkDepthPlan`), selected entry `Prog::main<i>`, canonical
`Aiur.Artifact.package`/`execution` serialization binding (`artifactBytesValid`, `S8-05`),
and pure-Lean BLAKE3 digest of those exact serialized `.ixa` bytes. -/
structure Cert {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : lowerProgram P = .ok prog
  worldOk : World.checkWorld prepared.environment.source prog = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = qualified (entryName entryIdx)
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactBytesValid :
    ArtifactBytesValid compiled physical dcfg measures plan artifactKind artifactBytes
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `S8-05`: for any reusable `.program` `Cert`, `cert.artifactBytes` is literally the
output of `Aiur.Artifact.package` on the certificate's own checked plan, and
`cert.artifactDigest` is its exact pure-Lean BLAKE3 digest. -/
theorem Cert.artifactBytes_eq_package {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} (cert : Cert (P := P) (prog := prog) prepared i)
    (hkind : cert.artifactKind = .program) :
    encodeCheckedPlan cert.compiled cert.physical cert.dcfg cert.measures cert.plan =
      .ok cert.artifactBytes ∧
    (∃ (ex : Aiur.Execution.Export G) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok cert.artifactBytes) ∧
    cert.artifactDigest = Ixon.Address.blake3Pure cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ := encodeCheckedPlan_eq_package hv
  exact ⟨hv, ⟨{ raw with bytecode }, trace, hpkg⟩, cert.digestEq⟩

/-- `S8-05`: for any `.execution` `Cert`, `cert.artifactBytes` is literally the output of
`Aiur.Artifact.execution` on the certificate's own checked plan. -/
theorem Cert.artifactBytes_eq_execution {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} (cert : Cert (P := P) (prog := prog) prepared i)
    (hkind : cert.artifactKind = .execution) :
    ∃ (ex : Aiur.Execution.Export G) (trace : ByteArray) (args invalidArgs : List Nat)
      (hints : Array (Aiur.Execution.FlatHintEntry G)),
      Aiur.Artifact.execution ex Aiur.Library.U32.Goldilocks.modulus ZMod.val
        (some trace) args invalidArgs hints = .ok cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨args, invalidArgs, hints, hce⟩ := hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hexec⟩ := encodeCheckedExecution_eq_execution hce
  exact ⟨{ raw with bytecode }, trace, args, invalidArgs, hints, hexec⟩

/-- Rows accepted by the certified plan's `checkMemo` yield `Claim.Accepted`. -/
theorem Cert.accepted_of_checkMemo {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} (cert : Cert (P := P) (prog := prog) prepared i)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (Aiur.SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    Claim.Accepted prepared i args result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  exact ⟨cert.id, cert.compiled, cert.physical, cert.dcfg, cert.plan, cert.external, cert.entry,
    rom, wires, output, root, rows, certified, bits, activated, cert.selected, cert.entryNameEq,
    valid, signed, rooted, outside, bound, checked, arguments, decoded⟩

/-- **Certified artifact `Nat` claim, read at the source (with stuck-source disjunct).** -/
theorem Cert.accepted_nat_backward {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : Cert (P := f.fir) (prog := prog) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck :=
  Claim.accepted_nat_backward hf cert.lowered prepared cert.worldOk hexp
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded) hcov

/-- **Certified artifact `Nat` claim, read at the source (escape-free via `Progress.checkShape`).** -/
theorem Cert.accepted_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : Cert (P := f.fir) (prog := prog) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  Progress.accepted_nat hf cert.lowered prepared cert.worldOk hexp
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hcov hshape

/-! ## Typed / Unboxed Artifact Certificate (`TypedCert`) -/

/-- **Certificate of a typed/unboxed `IxCCAiur` artifact**: pins
`TypedLower.lowerProgram`, `TypedBackward.natCoreProgram`, tier-aware
`TypedWorld.checkTypedWorld`, optimized circuits, physical deduplication,
depth-grouped plan certificate (`checkDepthPlan`), selected entry
`Prog::main<i>`, and pure-Lean BLAKE3 digest of the serialized `.ixa` bytes. -/
structure TypedCert {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : TypedBackward.natCoreProgram P shapeCert = true
  worldOk : TypedWorld.checkTypedWorld prepared.environment.source lp = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = qualified (entryName entryIdx)
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactBytesValid :
    ArtifactBytesValid compiled physical dcfg measures plan artifactKind artifactBytes
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- `S8-05`: for any reusable `.program` `TypedCert`, `cert.artifactBytes` is literally the
output of `Aiur.Artifact.package` on the certificate's own checked plan, and
`cert.artifactDigest` is its exact pure-Lean BLAKE3 digest. -/
theorem TypedCert.artifactBytes_eq_package {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : TypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hkind : cert.artifactKind = .program) :
    encodeCheckedPlan cert.compiled cert.physical cert.dcfg cert.measures cert.plan =
      .ok cert.artifactBytes ∧
    (∃ (ex : Aiur.Execution.Export G) (trace : ByteArray),
      Aiur.Artifact.package ex Aiur.Library.U32.Goldilocks.modulus ZMod.val (some trace) =
        .ok cert.artifactBytes) ∧
    cert.artifactDigest = Ixon.Address.blake3Pure cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hpkg⟩ := encodeCheckedPlan_eq_package hv
  exact ⟨hv, ⟨{ raw with bytecode }, trace, hpkg⟩, cert.digestEq⟩

/-- `S8-05`: for any `.execution` `TypedCert`, `cert.artifactBytes` is literally the output of
`Aiur.Artifact.execution` on the certificate's own checked plan. -/
theorem TypedCert.artifactBytes_eq_execution {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : TypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hkind : cert.artifactKind = .execution) :
    ∃ (ex : Aiur.Execution.Export G) (trace : ByteArray) (args invalidArgs : List Nat)
      (hints : Array (Aiur.Execution.FlatHintEntry G)),
      Aiur.Artifact.execution ex Aiur.Library.U32.Goldilocks.modulus ZMod.val
        (some trace) args invalidArgs hints = .ok cert.artifactBytes := by
  have hv := cert.artifactBytesValid
  rw [hkind] at hv
  dsimp only [ArtifactBytesValid] at hv
  obtain ⟨args, invalidArgs, hints, hce⟩ := hv
  obtain ⟨raw, _, _, bytecode, trace, _, _, _, _, _, hexec⟩ := encodeCheckedExecution_eq_execution hce
  exact ⟨{ raw with bytecode }, trace, args, invalidArgs, hints, hexec⟩

/-- Rows accepted by a typed certified plan's `checkMemo` yield `Claim.Accepted`. -/
theorem TypedCert.accepted_of_checkMemo {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} (cert : TypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {args : List (Aiur.SourceValue G)} {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    Claim.Accepted prepared i args result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  exact ⟨cert.id, cert.compiled, cert.physical, cert.dcfg, cert.plan, cert.external, cert.entry,
    rom, wires, output, root, rows, certified, bits, activated, cert.selected, cert.entryNameEq,
    valid, signed, rooted, outside, bound, checked, arguments, decoded⟩

/-- **Certified typed artifact unboxed `Nat` claim (`.field y`), read at the source
(with stuck-source disjunct).** -/
theorem TypedCert.accepted_fieldNat_backward {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val)) :
    (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val)) ∨
      ∃ k, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .stuck :=
  TypedClaim.typed_accepted_nat_backward hf cert.natCoreOk cert.lowered prepared cert.worldOk
    hexp hret hfn
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hcov

/-- **Certified typed artifact unboxed field-`Nat` claim (`.field y`), read at the source
(escape-free via `Progress.checkShape`), composing directly with `TypedClaim.typed_accepted_nat`.** -/
theorem TypedCert.accepted_fieldNat {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  TypedClaim.typed_accepted_nat hf cert.natCoreOk cert.lowered prepared cert.worldOk
    hexp hret hfn
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hcov hshape

/-- **Certified typed artifact unboxed `Nat` claim (`.field y`), read at the source
(escape-free via `Progress.checkShape`).** Alias of `TypedCert.accepted_fieldNat`
matching `Cert.accepted_nat` and `TypedClaim.typed_accepted_nat`. -/
theorem TypedCert.accepted_nat {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  cert.accepted_fieldNat hf hexp hret hfn valid signed rooted outside bound checked
    arguments decoded hcov hshape

/-- **Certified typed artifact dedicated-enum claim (`Prog::E<ind>::<ctor>`), read at the source
(escape-free via `Progress.checkShape`).** -/
theorem TypedCert.accepted_enum {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[i]? = some (.enum ind))
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct (TypedRep.enumQName ind) (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid []) :=
  TypedClaim.typed_accepted_enum hf cert.natCoreOk cert.lowered prepared cert.worldOk
    hexp hret hget hkey
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hcov hshape

/-- **Certified typed artifact fallback boxed `Obj::N(y)` claim, read at the source
(escape-free via `Progress.checkShape`).** -/
theorem TypedCert.accepted_obj_nat {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (cert : TypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    (hret : lp.exportReps[i]? = some .obj)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  TypedClaim.typed_accepted_obj_nat hf cert.natCoreOk cert.lowered prepared cert.worldOk
    hexp hret
    (cert.accepted_of_checkMemo valid signed rooted outside bound checked arguments decoded)
    hcov hshape

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_fieldNat_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_fieldNat_backward

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_fieldNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_fieldNat

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_nat

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_enum

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.accepted_obj_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.accepted_obj_nat

/--
info: 'IxCC.AiurBackend.CompiledCert.encodeCheckedPlan_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms encodeCheckedPlan_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.Cert.artifactBytes_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Cert.artifactBytes_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.artifactBytes_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedCert.artifactBytes_eq_package

end IxCC.AiurBackend.CompiledCert
