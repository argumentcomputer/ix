import IxCCAiur.Progress
import IxCCAiur.TypedClaim
import IxCC.Ixon.Address
import Aiur.Artifact
import Aiur.Trace.Export
import Aiur.Execution.Interface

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
* `artifactDigest = Ixon.Address.blake3Pure artifactBytes` pins the exact
  serialized `.ixa` bytes.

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

/-- **Certificate of a compiled `IxCCAiur` artifact**: pins the prepared program,
world check, optimized circuits, physical deduplication, depth-grouped plan
certificate (`checkDepthPlan`), selected entry `Prog::main<i>`, and pure-Lean
BLAKE3 digest of the serialized `.ixa` bytes. -/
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
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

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
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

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

/-! ## Package-Serialization Binding (`S8-05` / `S7-07`) -/

section PutMonotonicity

private def PutGrows (m : Aiur.Ixon.PutM Unit) : Prop :=
  ∀ s s', m.run s = .ok () s' → s.size ≤ s'.size

private theorem putGrows_pure : PutGrows (pure ()) := by
  intro s s' h
  cases h
  exact Nat.le_refl _

private theorem putGrows_throw (e : String) : PutGrows (throw e) := by
  intro s s' h
  cases h

private theorem putGrows_bind {m : Aiur.Ixon.PutM Unit} {f : Unit → Aiur.Ixon.PutM Unit}
    (hm : PutGrows m) (hf : ∀ u, PutGrows (f u)) : PutGrows (m >>= f) := by
  intro s s' h
  simp only [bind, EStateM.bind, EStateM.run] at h
  cases h1 : m s with
  | error e s₁ => rw [h1] at h; cases h
  | ok a s₁ =>
    rw [h1] at h
    exact Nat.le_trans (hm s s₁ h1) (hf a s₁ s' h)

private theorem putGrows_u8 (x : UInt8) : PutGrows (Aiur.Ixon.u8 x) := by
  intro s s' h
  change EStateM.Result.ok () (s.push x) = .ok () s' at h
  cases h
  simp [ByteArray.size_push]

private theorem putGrows_raw (bs : ByteArray) : PutGrows (Aiur.Ixon.raw bs) := by
  intro s s' h
  change EStateM.Result.ok () (s.append bs) = .ok () s' at h
  cases h
  simp [ByteArray.size_append]

private theorem size_tagN0 (out : ByteArray) (v : UInt64) :
    out.size ≤ (Aiur.Ixon.tagN0 out v).size := by
  unfold Aiur.Ixon.tagN0
  dsimp only
  split_ifs
  · simp [ByteArray.size_push]
  · simp [ByteArray.size_push]; omega
  · change out.size ≤ (((out.push 192).push _).push _).size
    simp [ByteArray.size_push]; omega
  · change out.size ≤ ((((out.push 193).push _).push _).push _).size
    simp [ByteArray.size_push]; omega
  · change out.size ≤ (((((out.push 194).push _).push _).push _).push _).size
    simp [ByteArray.size_push]; omega
  · change out.size ≤ (((((((((out.push 195).push _).push _).push _).push _).push _).push _).push _).push _).size
    simp [ByteArray.size_push]; omega

private theorem putGrows_nat (n : Nat) : PutGrows (Aiur.Ixon.nat n) := by
  intro s s' h
  unfold Aiur.Ixon.nat at h
  by_cases hlt : n < 2 ^ 64
  · simp only [hlt, ↓reduceIte, bind, pure, EStateM.bind, EStateM.pure,
      modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.run] at h
    cases h
    exact size_tagN0 s n.toUInt64
  · simp only [hlt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw, bind, EStateM.bind, EStateM.run] at h
    cases h

private theorem putGrows_bool (b : Bool) : PutGrows (Aiur.Ixon.bool b) :=
  putGrows_u8 _

private theorem putGrows_bytes (bs : ByteArray) : PutGrows (Aiur.Ixon.bytes bs) :=
  putGrows_bind (putGrows_nat bs.size) (fun _ => putGrows_raw bs)

private theorem putGrows_str (s : String) : PutGrows (Aiur.Ixon.str s) :=
  putGrows_bytes s.toUTF8

private theorem putGrows_forIn_list {α : Type} (xs : List α) (item : α → Aiur.Ixon.PutM Unit)
    (hitem : ∀ x ∈ xs, PutGrows (item x)) :
    PutGrows (forIn xs () fun x _ => do item x; pure (ForInStep.yield ())) := by
  induction xs with
  | nil => exact putGrows_pure
  | cons a rest ih =>
    intro s s' h
    simp only [List.forIn_cons, bind, EStateM.bind, pure, EStateM.pure, EStateM.run] at h
    cases h1 : (item a) s with
    | error e s₁ => rw [h1] at h; cases h
    | ok u s₁ =>
      rw [h1] at h
      have hle1 : s.size ≤ s₁.size := hitem a (List.mem_cons_self ..) s s₁ h1
      have hle2 : s₁.size ≤ s'.size :=
        ih (fun x hx => hitem x (List.mem_cons_of_mem _ hx)) s₁ s' h
      exact Nat.le_trans hle1 hle2

private theorem putGrows_list {α : Type} (xs : List α) (item : α → Aiur.Ixon.PutM Unit)
    (hitem : ∀ x ∈ xs, PutGrows (item x)) : PutGrows (Aiur.Ixon.list xs item) := by
  unfold Aiur.Ixon.list
  exact putGrows_bind (putGrows_nat xs.length) fun _ =>
    putGrows_bind (putGrows_forIn_list xs item hitem) fun _ => putGrows_pure

private theorem putGrows_forIn_array {α : Type} (xs : Array α) (item : α → Aiur.Ixon.PutM Unit)
    (hitem : ∀ x ∈ xs.toList, PutGrows (item x)) :
    PutGrows (forIn xs () fun x _ => do item x; pure (ForInStep.yield ())) := by
  rw [← Array.forIn_toList]
  exact putGrows_forIn_list xs.toList item hitem

private theorem putGrows_array {α : Type} (xs : Array α) (item : α → Aiur.Ixon.PutM Unit)
    (hitem : ∀ x ∈ xs.toList, PutGrows (item x)) : PutGrows (Aiur.Ixon.array xs item) := by
  unfold Aiur.Ixon.array
  exact putGrows_bind (putGrows_nat xs.size) fun _ =>
    putGrows_bind (putGrows_forIn_array xs item hitem) fun _ => putGrows_pure

private theorem putGrows_nats (xs : List Nat) : PutGrows (Aiur.Ixon.nats xs) :=
  putGrows_list xs Aiur.Ixon.nat (fun x _ => putGrows_nat x)

private theorem putGrows_option {α : Type} (x : Option α) (item : α → Aiur.Ixon.PutM Unit)
    (hitem : ∀ a, x = some a → PutGrows (item a)) : PutGrows (Aiur.Ixon.option x item) := by
  cases x with
  | none => exact putGrows_u8 0
  | some a => exact putGrows_bind (putGrows_u8 1) (fun _ => hitem a rfl)

private theorem putGrows_putWideNat (v : Nat) : PutGrows (Aiur.Ixon.putWideNat v) := by
  unfold Aiur.Ixon.putWideNat
  by_cases hlt : v < 2 ^ 256
  · simp only [hlt, ↓reduceIte]
    exact putGrows_bind putGrows_pure fun _ =>
      putGrows_bind (putGrows_nat _) fun _ =>
        putGrows_bind (putGrows_forIn_list _ Aiur.Ixon.nat (fun x _ => putGrows_nat x)) fun _ =>
          putGrows_pure
  · simp only [hlt, ↓reduceIte]
    exact putGrows_bind (putGrows_throw _) fun _ =>
      putGrows_bind (putGrows_nat _) fun _ =>
        putGrows_bind (putGrows_forIn_list _ Aiur.Ixon.nat (fun x _ => putGrows_nat x)) fun _ =>
          putGrows_pure

private theorem putGrows_fieldPut (enc : Aiur.Ixon.FieldEncoding) (v : Nat) :
    PutGrows (enc.put v) := by
  cases enc with
  | narrow => exact putGrows_nat v
  | wide => exact putGrows_putWideNat v

private theorem putGrows_putModulus (enc : Aiur.Ixon.FieldEncoding) (modulus : Nat) :
    PutGrows (enc.putModulus modulus) := by
  unfold Aiur.Ixon.FieldEncoding.putModulus
  cases enc with
  | narrow =>
    by_cases h : (modulus < 2 || modulus ≥ 2 ^ 64) = true
    · simp only [h, ↓reduceIte]
      exact putGrows_bind (putGrows_throw _) (fun _ => putGrows_fieldPut .narrow modulus)
    · simp only [h]
      exact putGrows_bind putGrows_pure (fun _ => putGrows_fieldPut .narrow modulus)
  | wide =>
    by_cases h : (modulus < 2 || modulus ≥ 2 ^ 256) = true
    · simp only [h, ↓reduceIte]
      exact putGrows_bind (putGrows_throw _) (fun _ => putGrows_fieldPut .wide modulus)
    · simp only [h]
      exact putGrows_bind putGrows_pure (fun _ => putGrows_fieldPut .wide modulus)

private theorem putGrows_putScalar (enc : Aiur.Ixon.FieldEncoding) (modulus v : Nat) :
    PutGrows (enc.putScalar modulus v) := by
  unfold Aiur.Ixon.FieldEncoding.putScalar
  by_cases h : ((enc == .wide) && decide (v ≥ modulus)) = true
  · simp only [h, ↓reduceIte]
    exact putGrows_bind (putGrows_throw _) (fun _ => putGrows_fieldPut enc v)
  · simp only [h]
    exact putGrows_bind putGrows_pure (fun _ => putGrows_fieldPut enc v)

private theorem putGrows_putTy (t : Aiur.Ty) : PutGrows (Aiur.Execution.putTy t) := by
  unfold Aiur.Execution.putTy
  match t with
  | .field => exact putGrows_u8 0
  | .tuple items =>
    exact putGrows_bind (putGrows_u8 1) fun _ =>
      putGrows_list items.attach (fun ⟨item, _⟩ => Aiur.Execution.putTy item) fun ⟨item, hmem⟩ _ =>
        putGrows_putTy item
  | .ptr inner =>
    exact putGrows_bind (putGrows_u8 2) fun _ => putGrows_putTy inner
  | .enum nm =>
    exact putGrows_bind (putGrows_u8 3) fun _ => putGrows_str nm
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hmem; omega)

private theorem putGrows_putIOType (t : Aiur.Execution.IOType) :
    PutGrows (Aiur.Execution.putIOType t) := by
  unfold Aiur.Execution.putIOType
  match t with
  | .field => exact putGrows_u8 0
  | .tuple items =>
    exact putGrows_bind (putGrows_u8 1) fun _ =>
      putGrows_list items.attach (fun ⟨item, _⟩ => Aiur.Execution.putIOType item) fun ⟨item, hmem⟩ _ =>
        putGrows_putIOType item
  | .array elem len =>
    exact putGrows_bind (putGrows_u8 2) fun _ =>
      putGrows_bind (putGrows_putIOType elem) fun _ => putGrows_nat len
  | .record nm fields =>
    exact putGrows_bind (putGrows_u8 3) fun _ =>
      putGrows_bind (putGrows_str nm) fun _ =>
        putGrows_list fields.attach (fun ⟨(fld, ty), _⟩ => do Aiur.Ixon.str fld; Aiur.Execution.putIOType ty)
          fun ⟨(fld, ty), hmem⟩ _ =>
            putGrows_bind (putGrows_str fld) fun _ => putGrows_putIOType ty
  | .enum nm ctors =>
    exact putGrows_bind (putGrows_u8 4) fun _ =>
      putGrows_bind (putGrows_str nm) fun _ =>
        putGrows_list ctors.attach
          (fun ⟨(cnm, flds), _⟩ => do
            Aiur.Ixon.str cnm
            Aiur.Ixon.list flds.attach fun ⟨item, _⟩ => Aiur.Execution.putIOType item)
          fun ⟨(cnm, flds), hmem₁⟩ _ =>
            putGrows_bind (putGrows_str cnm) fun _ =>
              putGrows_list flds.attach (fun ⟨item, _⟩ => Aiur.Execution.putIOType item)
                fun ⟨item, hmem₂⟩ _ => putGrows_putIOType item
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem hmem; omega
  · omega
  · have := List.sizeOf_lt_of_mem hmem; simp at this; omega
  · have := List.sizeOf_lt_of_mem hmem₁; have := List.sizeOf_lt_of_mem hmem₂; simp at *; omega

private theorem putGrows_putInstructionWith {F : Type}
    {putScalar : Nat → Aiur.Ixon.PutM Unit} (hps : ∀ n, PutGrows (putScalar n))
    (encode : F → Nat) (instr : Aiur.Execution.Instruction F) :
    PutGrows (Aiur.Execution.putInstructionWith putScalar encode instr) := by
  cases instr with
  | literal d v =>
    exact putGrows_bind (putGrows_u8 0) fun _ => putGrows_bind (putGrows_nat d) fun _ => hps _
  | copy d s =>
    exact putGrows_bind (putGrows_u8 1) fun _ => putGrows_bind (putGrows_nats d) fun _ => putGrows_nats s
  | neg d s =>
    exact putGrows_bind (putGrows_u8 2) fun _ => putGrows_bind (putGrows_nat d) fun _ => putGrows_nat s
  | binary d op l r =>
    exact putGrows_bind (putGrows_u8 3) fun _ => putGrows_bind (putGrows_nat d) fun _ =>
      putGrows_bind (putGrows_u8 _) fun _ => putGrows_bind (putGrows_nat l) fun _ => putGrows_nat r
  | guard tests msg =>
    exact putGrows_bind (putGrows_u8 4) fun _ =>
      putGrows_bind (putGrows_list tests _ fun p _ => putGrows_bind (putGrows_nat p.1) fun _ => hps _)
        fun _ => putGrows_str msg
  | branch tests tgt =>
    exact putGrows_bind (putGrows_u8 5) fun _ =>
      putGrows_bind (putGrows_list tests _ fun p _ => putGrows_bind (putGrows_nat p.1) fun _ => hps _)
        fun _ => putGrows_nat tgt
  | jump tgt =>
    exact putGrows_bind (putGrows_u8 6) fun _ => putGrows_nat tgt
  | call func args d =>
    exact putGrows_bind (putGrows_u8 7) fun _ => putGrows_bind (putGrows_nat func) fun _ =>
      putGrows_bind (putGrows_nats args) fun _ => putGrows_nats d
  | store ty v d =>
    exact putGrows_bind (putGrows_u8 8) fun _ => putGrows_bind (putGrows_putTy ty) fun _ =>
      putGrows_bind (putGrows_nats v) fun _ => putGrows_nat d
  | load ty p d =>
    exact putGrows_bind (putGrows_u8 9) fun _ => putGrows_bind (putGrows_putTy ty) fun _ =>
      putGrows_bind (putGrows_nat p) fun _ => putGrows_nats d
  | hint ty kty k d ch =>
    exact putGrows_bind (putGrows_u8 10) fun _ => putGrows_bind (putGrows_str ch) fun _ =>
      putGrows_bind (putGrows_putTy ty) fun _ => putGrows_bind (putGrows_putTy kty) fun _ =>
        putGrows_bind (putGrows_nats k) fun _ => putGrows_nats d
  | assertEq l r a =>
    exact putGrows_bind (putGrows_u8 11) fun _ => putGrows_bind (putGrows_nats l) fun _ =>
      putGrows_bind (putGrows_nats r) fun _ =>
        putGrows_bind (putGrows_option a.message Aiur.Ixon.str fun s _ => putGrows_str s) fun _ =>
          putGrows_bool a.runtimeCheck
  | ret v =>
    exact putGrows_bind (putGrows_u8 12) fun _ => putGrows_nats v
  | fail msg =>
    exact putGrows_bind (putGrows_u8 13) fun _ => putGrows_str msg
  | ptrEq d l r =>
    exact putGrows_bind (putGrows_u8 14) fun _ => putGrows_bind (putGrows_nat d) fun _ =>
      putGrows_bind (putGrows_nat l) fun _ => putGrows_nat r

private theorem putGrows_putHint {F : Type} (encode : F → Nat) (e : Aiur.Execution.FlatHintEntry F) :
    PutGrows (Aiur.Execution.putHint encode e) :=
  putGrows_bind (putGrows_str e.channel) fun _ =>
    putGrows_bind (putGrows_putTy e.type) fun _ =>
      putGrows_bind (putGrows_putTy e.keyType) fun _ =>
        putGrows_bind (putGrows_nats _) fun _ => putGrows_nats _

private theorem putGrows_putHints {F : Type} (encode : F → Nat)
    (entries : Array (Aiur.Execution.FlatHintEntry F)) :
    PutGrows (Aiur.Execution.putHints encode entries) :=
  putGrows_array entries (Aiur.Execution.putHint encode) (fun e _ => putGrows_putHint encode e)

private theorem putGrows_putProgramWithEncoding {F : Type} (exported : Aiur.Execution.Export F)
    (enc : Aiur.Ixon.FieldEncoding) (modulus : Nat) (encode : F → Nat) :
    PutGrows (exported.putProgramWithEncoding enc modulus encode) := by
  unfold Aiur.Execution.Export.putProgramWithEncoding
  refine putGrows_bind (putGrows_nat _) fun _ =>
    putGrows_bind (putGrows_putModulus enc modulus) fun _ =>
      putGrows_bind (putGrows_list _ _ fun func _ =>
        putGrows_bind (putGrows_str func.name) fun _ =>
          putGrows_bind (putGrows_list func.params Aiur.Execution.putTy fun t _ => putGrows_putTy t) fun _ =>
            putGrows_bind (putGrows_putTy func.result) fun _ =>
              putGrows_bind (putGrows_nat func.registers) fun _ =>
                putGrows_array func.code _ fun instr _ =>
                  putGrows_putInstructionWith (putGrows_putScalar enc modulus) encode instr) fun _ =>
        putGrows_bind (putGrows_list _ _ fun d _ =>
          putGrows_bind (putGrows_str d.name) fun _ =>
            putGrows_list d.constructors _ fun c _ =>
              putGrows_bind (putGrows_str c.name) fun _ =>
                putGrows_list c.fields Aiur.Execution.putTy fun t _ => putGrows_putTy t) fun _ =>
          putGrows_bind (putGrows_array _ _ fun row _ =>
            putGrows_list row _ fun v _ => putGrows_putScalar enc modulus v) fun _ =>
            putGrows_bind (putGrows_list _ _ fun p _ =>
              putGrows_bind (putGrows_str p.1.name) fun _ =>
                putGrows_bind (putGrows_putTy p.1.type) fun _ => putGrows_nats p.2) fun _ =>
              putGrows_bind (putGrows_list _ _ fun m _ =>
                putGrows_bind (putGrows_str m.name) fun _ =>
                  putGrows_bind (putGrows_list m.params Aiur.Execution.putTy fun t _ => putGrows_putTy t) fun _ =>
                    putGrows_bind (putGrows_putTy m.result) fun _ =>
                      putGrows_bind (putGrows_nat m.input) fun _ => putGrows_nat m.output) fun _ =>
                putGrows_list _ _ fun ⟨nm, fnIdx⟩ _ => by
                  dsimp only
                  cases exported.interfaces.find? (·.name == nm) with
                  | none => exact putGrows_throw _
                  | some iface =>
                    exact putGrows_bind (putGrows_str nm) fun _ =>
                      putGrows_bind (putGrows_nat fnIdx) fun _ =>
                        putGrows_bind (putGrows_list iface.inputs Aiur.Execution.putIOType fun t _ =>
                          putGrows_putIOType t) fun _ =>
                            putGrows_option iface.output Aiur.Execution.putIOType fun t _ =>
                              putGrows_putIOType t

private theorem putGrows_putPackageWithEncoding {F : Type} (enc : Aiur.Ixon.FieldEncoding)
    (exported : Aiur.Execution.Export F) (modulus : Nat) (encode : F → Nat)
    (trace : Option ByteArray) :
    PutGrows (Aiur.Artifact.putPackageWithEncoding enc exported modulus encode trace) := by
  unfold Aiur.Artifact.putPackageWithEncoding
  exact putGrows_bind (putGrows_raw Aiur.Artifact.packageMagic) fun _ =>
    putGrows_bind (putGrows_nat _) fun _ =>
      putGrows_bind (putGrows_putProgramWithEncoding exported enc modulus encode) fun _ =>
        putGrows_option trace Aiur.Ixon.raw fun bs _ => putGrows_raw bs

private theorem package_size_ge_magic {F : Type} {exported : Aiur.Execution.Export F}
    {modulus : Nat} {encode : F → Nat} {trace : Option ByteArray} {bytes : ByteArray}
    (h : Aiur.Artifact.package exported modulus encode trace = .ok bytes) :
    8 ≤ bytes.size := by
  unfold Aiur.Artifact.package Aiur.Artifact.putPackage Aiur.Ixon.run at h
  cases hrun : (Aiur.Artifact.putPackageWithEncoding .narrow exported modulus encode trace).run
      (ByteArray.emptyWithCapacity (1 <<< 16)) with
  | error e s => rw [hrun] at h; cases h
  | ok u s =>
    rw [hrun] at h
    cases h
    unfold Aiur.Artifact.putPackageWithEncoding at hrun
    have hstep :
        (do
          Aiur.Ixon.nat Aiur.Artifact.formatVersion
          exported.putProgramWithEncoding .narrow modulus encode
          Aiur.Ixon.option trace Aiur.Ixon.raw).run
          ((ByteArray.emptyWithCapacity (1 <<< 16)).append Aiur.Artifact.packageMagic) =
        .ok u bytes := hrun
    have htail : PutGrows (do
        Aiur.Ixon.nat Aiur.Artifact.formatVersion
        exported.putProgramWithEncoding .narrow modulus encode
        Aiur.Ixon.option trace Aiur.Ixon.raw) :=
      putGrows_bind (putGrows_nat _) fun _ =>
        putGrows_bind (putGrows_putProgramWithEncoding exported .narrow modulus encode) fun _ =>
          putGrows_option trace Aiur.Ixon.raw fun bs _ => putGrows_raw bs
    have hle := htail _ _ hstep
    have hmag : Aiur.Artifact.packageMagic.size = 8 := by decide
    have hbase : 8 ≤ ((ByteArray.emptyWithCapacity (1 <<< 16)).append Aiur.Artifact.packageMagic).size := by
      simp [ByteArray.size_append, hmag]
    exact Nat.le_trans hbase hle

private theorem execution_size_ge_magic {F : Type} {exported : Aiur.Execution.Export F}
    {modulus : Nat} {encode : F → Nat} {trace : Option ByteArray}
    {args invalidArgs : List Nat} {hints : Array (Aiur.Execution.FlatHintEntry F)}
    {bytes : ByteArray}
    (h : Aiur.Artifact.execution exported modulus encode trace args invalidArgs hints = .ok bytes) :
    8 ≤ bytes.size := by
  unfold Aiur.Artifact.execution Aiur.Ixon.run at h
  cases hrun : (do
      Aiur.Ixon.raw Aiur.Artifact.executionMagic
      Aiur.Ixon.nat Aiur.Artifact.formatVersion
      Aiur.Artifact.putPackage exported modulus encode trace
      Aiur.Ixon.nats args
      Aiur.Ixon.nats invalidArgs
      Aiur.Execution.putHints encode hints).run (ByteArray.emptyWithCapacity (1 <<< 16)) with
  | error e s => rw [hrun] at h; cases h
  | ok u s =>
    rw [hrun] at h
    cases h
    have hstep :
        (do
          Aiur.Ixon.nat Aiur.Artifact.formatVersion
          Aiur.Artifact.putPackage exported modulus encode trace
          Aiur.Ixon.nats args
          Aiur.Ixon.nats invalidArgs
          Aiur.Execution.putHints encode hints).run
          ((ByteArray.emptyWithCapacity (1 <<< 16)).append Aiur.Artifact.executionMagic) =
        .ok u bytes := hrun
    have htail : PutGrows (do
        Aiur.Ixon.nat Aiur.Artifact.formatVersion
        Aiur.Artifact.putPackage exported modulus encode trace
        Aiur.Ixon.nats args
        Aiur.Ixon.nats invalidArgs
        Aiur.Execution.putHints encode hints) :=
      putGrows_bind (putGrows_nat _) fun _ =>
        putGrows_bind (putGrows_putPackageWithEncoding .narrow exported modulus encode trace) fun _ =>
          putGrows_bind (putGrows_nats args) fun _ =>
            putGrows_bind (putGrows_nats invalidArgs) fun _ =>
              putGrows_putHints encode hints
    have hle := htail _ _ hstep
    have hmag : Aiur.Artifact.executionMagic.size = 8 := by decide
    have hbase : 8 ≤ ((ByteArray.emptyWithCapacity (1 <<< 16)).append Aiur.Artifact.executionMagic).size := by
      simp [ByteArray.size_append, hmag]
    exact Nat.le_trans hbase hle

end PutMonotonicity

/-- **Package-serialization specification (`S8-05` / `S7-07`)**: pins
`artifactBytes` and `artifactDigest` directly to pure-Lean execution export
(`Aiur.Modules.Prepared.exportExecutionFromInlined`), certified trace-plan export
(`Aiur.Trace.exportPreparedPlanWithEncoding`), and `.ixa` envelope serialization
(`Aiur.Artifact.package` / `Aiur.Artifact.execution`), plus the pure-Lean BLAKE3
digest `Ixon.Address.blake3Pure artifactBytes`. -/
structure ArtifactBytesSpec {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (kind : ArtifactKind) (artifactBytes : ByteArray) (artifactDigest : Ixon.Address) where
  groups : List (String × List String)
  args : List Nat
  execution : Aiur.Execution.Export G
  execution' : Aiur.Execution.Export G
  traceBytes : ByteArray
  exportExecOk : prepared.exportExecutionFromInlined
    compiled.circuit.inlined.program compiled.circuit.inlined.valid.1 = .ok execution
  exportPlanOk : Aiur.Trace.exportPreparedPlanWithEncoding .narrow
    Aiur.Library.U32.Goldilocks.modulus ZMod.val
    compiled.circuit.inlined.program compiled.circuit.artifact physical execution groups =
    .ok (execution', traceBytes)
  artifactBytesEq : match kind with
    | .program =>
        Aiur.Artifact.package execution' Aiur.Library.U32.Goldilocks.modulus ZMod.val
          (some traceBytes) = .ok artifactBytes
    | .execution =>
        Aiur.Artifact.execution execution' Aiur.Library.U32.Goldilocks.modulus ZMod.val
          (some traceBytes) args [] #[] = .ok artifactBytes
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- Any `artifactBytes` pinned by `ArtifactBytesSpec` carries at least the 8-byte
`IXAIURP\0` / `IXAIURX\0` magic header. -/
theorem ArtifactBytesSpec.artifactBytes_size_ge_magic {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {compiled : Aiur.Optimized.ModulesArtifact prepared}
    {physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact}
    {kind : ArtifactKind} {artifactBytes : ByteArray} {artifactDigest : Ixon.Address}
    (spec : ArtifactBytesSpec prepared compiled physical kind artifactBytes artifactDigest) :
    8 ≤ artifactBytes.size := by
  cases kind with
  | program => exact package_size_ge_magic spec.artifactBytesEq
  | execution => exact execution_size_ge_magic spec.artifactBytesEq

/-- Any `artifactBytes` pinned by `ArtifactBytesSpec` is strictly non-empty
(`ByteArray.empty` can never satisfy `ArtifactBytesSpec`, `VerifiedCert`, or
`VerifiedTypedCert`). -/
theorem ArtifactBytesSpec.artifactBytes_nonempty {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {compiled : Aiur.Optimized.ModulesArtifact prepared}
    {physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact}
    {kind : ArtifactKind} {artifactBytes : ByteArray} {artifactDigest : Ixon.Address}
    (spec : ArtifactBytesSpec prepared compiled physical kind artifactBytes artifactDigest) :
    artifactBytes ≠ ByteArray.empty := by
  intro hemp
  have hge := spec.artifactBytes_size_ge_magic
  rw [hemp] at hge
  simp at hge

/-- **Verified compiled artifact certificate (`S8-05`)**: bundles a `Cert` with a
complete `ArtifactBytesSpec` binding `cert.artifactBytes` to pure-Lean
`exportExecutionFromInlined` → `exportPreparedPlanWithEncoding` →
`Aiur.Artifact.package` / `Aiur.Artifact.execution`. -/
structure VerifiedCert {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  cert : Cert (P := P) (prog := prog) prepared entryIdx
  bytesSpec : ArtifactBytesSpec prepared cert.compiled cert.physical
    cert.artifactKind cert.artifactBytes cert.artifactDigest

/-- **Verified typed compiled artifact certificate (`S8-05`)**: bundles a
`TypedCert` with a complete `ArtifactBytesSpec` binding `cert.artifactBytes` to
pure-Lean `exportExecutionFromInlined` → `exportPreparedPlanWithEncoding` →
`Aiur.Artifact.package` / `Aiur.Artifact.execution`. -/
structure VerifiedTypedCert {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  cert : TypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    prepared entryIdx
  bytesSpec : ArtifactBytesSpec prepared cert.compiled cert.physical
    cert.artifactKind cert.artifactBytes cert.artifactDigest

theorem VerifiedCert.artifactBytes_nonempty {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} (vcert : VerifiedCert (P := P) (prog := prog) prepared i) :
    vcert.cert.artifactBytes ≠ ByteArray.empty :=
  vcert.bytesSpec.artifactBytes_nonempty

theorem VerifiedTypedCert.artifactBytes_nonempty {P : Fir.Program}
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat}
    (vcert : VerifiedTypedCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      prepared i) :
    vcert.cert.artifactBytes ≠ ByteArray.empty :=
  vcert.bytesSpec.artifactBytes_nonempty

/-- **Verified compiled artifact `Nat` claim, read at the source (escape-free via
`Progress.checkShape`).** -/
theorem VerifiedCert.accepted_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (vcert : VerifiedCert (P := f.fir) (prog := prog) prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed vcert.cert.compiled.circuit.system
      ⟨vcert.cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase vcert.cert.dcfg root =
      Aiur.Circuit.Erasure.message vcert.cert.compiled.circuit.system
        ⟨vcert.cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ vcert.cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : vcert.cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues vcert.cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode vcert.cert.compiled.specialized.program.enums =
      some (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  vcert.cert.accepted_nat hf hexp valid signed rooted outside bound checked arguments decoded
    hcov hshape

/-- **Verified typed compiled artifact unboxed `Nat` claim (`.field y`), read at
the source (escape-free via `Progress.checkShape`).** -/
theorem VerifiedTypedCert.accepted_nat {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {i : Nat} {g : Fir.FunId}
    (vcert : VerifiedTypedCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      prepared i)
    (hexp : f.fir.exports[i]? = some g)
    {retR : TypedRep.Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List G} {y : G}
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed vcert.cert.compiled.circuit.system
      ⟨vcert.cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase vcert.cert.dcfg root =
      Aiur.Circuit.Erasure.message vcert.cert.compiled.circuit.system
        ⟨vcert.cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ vcert.cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} (bound : rows.length ≤ 2 ^ 39)
    (checked : vcert.cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues vcert.cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode vcert.cert.compiled.specialized.program.enums = some (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : Progress.checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  vcert.cert.accepted_nat hf hexp hret hfn valid signed rooted outside bound checked arguments
    decoded hcov hshape

/--
info: 'IxCC.AiurBackend.CompiledCert.ArtifactBytesSpec.artifactBytes_size_ge_magic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ArtifactBytesSpec.artifactBytes_size_ge_magic

/--
info: 'IxCC.AiurBackend.CompiledCert.ArtifactBytesSpec.artifactBytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ArtifactBytesSpec.artifactBytes_nonempty

/--
info: 'IxCC.AiurBackend.CompiledCert.VerifiedCert.artifactBytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms VerifiedCert.artifactBytes_nonempty

/--
info: 'IxCC.AiurBackend.CompiledCert.VerifiedTypedCert.artifactBytes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms VerifiedTypedCert.artifactBytes_nonempty

/--
info: 'IxCC.AiurBackend.CompiledCert.VerifiedCert.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms VerifiedCert.accepted_nat

/--
info: 'IxCC.AiurBackend.CompiledCert.VerifiedTypedCert.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms VerifiedTypedCert.accepted_nat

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

end IxCC.AiurBackend.CompiledCert
