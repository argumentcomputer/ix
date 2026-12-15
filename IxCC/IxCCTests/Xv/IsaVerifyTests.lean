import IxCC.VerifySound
import IxCC.Cli

/-!
# Verifier-side ISA admission (`IxCCTests.Xv.IsaVerifyTests`)

The verifier recomputes ISA admission from the replayed program instead of trusting the producer:

- `replayOne` (and so every `verifySound*Core`) returns only replays whose program the verifier's
  target `cfg.requireIsa` admits (`replayOne_isa`); verifying as `.base` therefore refuses any artifact
  carrying a BMI2/ADX row, such as the `.v3` program of `IxCCTests.Xv.IsaTargetLiveTests`, which
  `IsaTarget.base.programAllows` refuses there;
- `Cli.checkCert` ends in `Cli.checkIsa`, the same predicate;
- `--isa` parses to the target; `--isa v3 --exe` is refused unless `--no-embed-cert` asks for an
  executable with no certificate.
-/

namespace IxCCTests.Xv.IsaVerifyTests

open IxCC IxCC.Xv.Select

/-- A replay accepted while verifying as `.base` runs only baseline instructions. -/
theorem replay_as_base_admits_base {cfg : Recheck.Config} {P : Src.Program}
    {cert : ZeroOrRcRawCert} {rep : Replayed} (hisa : cfg.requireIsa = some .base)
    (h : replayOne cfg P cert = some rep) :
    IsaTarget.base.programAllows rep.artifact.backend.program = true := by
  have hg := replayOne_isa h
  rw [hisa] at hg
  exact hg

/-- A replay accepted while verifying as `.base` contains no program refused by `.base`: a
`.v3` artifact (any BMI2/ADX row) is rejected when verified as `.base`. -/
theorem v3_rejected_as_base {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {x : X86.Program} (hisa : cfg.requireIsa = some .base) (hx : IsaTarget.base.programAllows x = false) :
    ∀ rep, replayOne cfg P cert = some rep → rep.artifact.backend.program ≠ x := by
  intro rep h e
  have hb := replay_as_base_admits_base hisa h
  rw [e, hx] at hb
  cases hb

/-- info: 'IxCC.replayOne_isa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.replayOne_isa

/-- info: 'IxCCTests.Xv.IsaVerifyTests.v3_rejected_as_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms v3_rejected_as_base

/-! ## `--isa` on the command line -/

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern"] with
  | .ok o => o.isa == some .modern
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512"] with
  | .ok o => o.isa == some .avx512
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "base"] with
  | .ok o => o.isa == some .base
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o"] with
  | .ok o => o.isa == none
  | .error _ => false

#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v3"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v4"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern", "--no-opt"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512", "--no-opt"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--uncertified", "--isa", "base"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "base"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "modern"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "avx512"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "v4"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "base"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "avx512"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "avx512"]).toBool == false
#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--no-opt", "--isa", "modern"] with
  | .ok o => !o.defaultPath
  | .error _ => false
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--no-embed-cert", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--no-embed-cert", "--isa", "avx512"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--stdin", "--isa", "base"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "base"]).toBool
#guard (Cli.parse ["check-cert", "c.ixe", "--cert", "c.cert", "--isa", "base"]).toBool

/-- `check-cert --stdin` runs the same `--isa` gate as every other `check-cert` route. -/
example (cfg : Recheck.Config) (inp : Recheck.Input) (certBytes : ByteArray) :
    Cli.checkCertBytes cfg inp certBytes =
      (do let r ← Cli.checkCertBytesReplay cfg inp certBytes; Cli.checkIsa cfg r.2; pure r) := rfl

end IxCCTests.Xv.IsaVerifyTests
