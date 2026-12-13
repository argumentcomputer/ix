import Ix.Cert.ProgramBridge.OuterTiling2HopLink
import Ix.Cert.ProgramBridge.OuterTiling2Base

set_option autoImplicit false

/-! # The mixed link of a tiling2 hop from one runnable check

`hopTiling2LinkCheck prepared … params vkBytes fixedBytes` compiles the prepared module program
`prepared` the way the certified IxCC driver does (`buildTiling2CoreWith`, with an untrusted
grouping planner), rebuilds the tiling2 layout of the untrusted exporter parameters `params` over
the plan's single chips (`Tiling2Layout.build`), and accepts when the layout checks
(`Tiling2Layout.layoutChecksB`) and the key-side checks against the serialized verifying key and
fixed traces (`keyBytesB`) pass.

`hopTiling2Link_of_checks` turns acceptance into an `OuterTiling2MixedLink sys T` for the system
and fixed traces the key and fixed-trace bytes decode to, whose base is the source and entries of
`prepared` compiled as the driver compiles them. -/

namespace Ix.Cert.ProgramBridge.Tiling2HopLink

open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.Exec.Stark
open Ix.Cert.MultiStark (Fp)
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Tiling2Layout

/-- **The mixed link of a tiling2 hop from runnable checks.** If `hopTiling2LinkCheck` accepts,
the verifying key decodes to `key` whose system under `toSys` (`Key.toPinnedSystem` or
`Key.toSystem`) is `sys`, the fixed traces decode to `T`,
and there is an `OuterTiling2MixedLink sys T` whose base has the source and entries of `prepared`
and the given callables, and whose compilation, physical deduplication and depth configuration are
the ones `Trace.compileAndReplayParCertified`, `Physical.prepare` and `Trace.depthConfig` compute
from `prepared`. -/
theorem hopTiling2Link_of_checks
    {toSys : CertiFri.P3.Wire.Key → Option (System Goldilocks Digest)} {program : Modules.Program Fp}
    {prepared : Modules.Prepared program} {config : Optimized.Config}
    {perChipDegreeBudget : Bool} {logBlowup : Nat} {planner : Tiling2Planner prepared}
    {callables : List String} {params : Params} {vkBytes fixedBytes : ByteArray}
    (h : hopTiling2LinkCheck toSys prepared config perChipDegreeBudget logBlowup planner callables params
      vkBytes fixedBytes = true) :
    ∃ key sys T, CertiFri.P3.Wire.decodeKey vkBytes = some key ∧
      Ix.Cert.MultiStark.OuterCompact.fixedTraceOfBytes fixedBytes = some T ∧
      toSys key = some sys ∧
      ∃ L : OuterTiling2MixedLink sys T,
        L.base.source = prepared.environment.source ∧ L.base.entries = prepared.entries ∧
        L.base.callables = callables ∧
        (∃ art replays degree,
          Trace.compileAndReplayParCertified prepared config perChipDegreeBudget logBlowup
              DegreeBudget.v6ExtDegree false = .ok (art, replays, degree) ∧
            HEq L.base.compiled art.circuit) ∧
        Physical.prepare L.base.compiled.artifact = .ok L.base.prepared ∧
        ∃ measures, Trace.depthConfig modulus L.base.compiled.inlined.program L.base.prepared =
          .ok (L.base.cfg, measures) := by
  unfold hopTiling2LinkCheck at h
  split at h
  · cases h
  rename_i core hcore
  dsimp only at h
  split at h
  · cases h
  rename_i B _
  rw [Bool.and_eq_true] at h
  obtain ⟨hl, hk⟩ := h
  obtain ⟨key, sys, T, hkey, hT, hs, hside⟩ := keyBytesB_spec toSys core.plan callables.idxOf B hk
  obtain ⟨⟨art, replays, degree, hres, -, hcomp⟩, hphys, ⟨measures, hdc⟩⟩ :=
    buildTiling2CoreWith_spec hcore
  exact ⟨key, sys, T, hkey, hT, hs,
    linkOfChecks (Or.inr core.depthCertified) core.plan core.activated core.hbits callables callables.idxOf rfl
      B hl hside,
    rfl, rfl, rfl, ⟨art, replays, degree, hres, hcomp⟩, hphys, ⟨measures, hdc⟩⟩

end Ix.Cert.ProgramBridge.Tiling2HopLink
