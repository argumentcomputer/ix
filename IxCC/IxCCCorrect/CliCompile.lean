import IxCCCorrect.VerifySoundShipped
import IxCC.Cli
import IxCC.Exe.CertGrounded

/-! # What `ixcc compile` writes

`Cli.compileCore` is everything `compile` computes between reading its inputs and writing
its outputs; `Cli.compilePlan` reads the inputs, calls it once and writes what it returned.
An `--exe --embed-cert` executable it returns is an `Cli.Embedded`, which carries the
executable verifier's acceptance of its exact bytes at the level enforced; `compileCore`'s
result is indexed by `Options.effectiveCertLevel`, which is `.grounded` unless a level flag
asks for less (`compileCore_default_grounded`). At the grounded
level that acceptance is one of the three grounded verifiers'
(`Exe.Cert.verifyExeBytesCertified_grounded`), so the written file meets the shipped-file
conclusion of `correctGroundedShipped_of_verifyExeBytesGrounded` (scalar shape),
`correctGroundedShippedA_of_verifyExeBytesGroundedT` (trap-allowing array shape) or
`correctGroundedShipped_of_verifyExeBytesGroundedBytes` (standard input). -/

namespace IxCC.Correct

open IxCC.X86.Exe
open IxCC.X86.Exe.Process

/-- The public claim the shipped-file theorems state their conclusion over: the verified
claim's environment, target and policy, the verified layout, the grounded ABI, the role table
and the kernel limits. -/
def shippedClaim (v : IxCC.Exe.Cert.VerifiedExe) (abi : Abi) (roleTable : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits) : Claim := {
  env := v.claim.env
  roleTable
  target := v.claim.target
  exeCore := Ixon.Address.replicate 0
  platform := .x86_64Linux
  abi
  policy := v.claim.policy
  resources := {
    stack := v.layout.stack
    region := v.layout.region
    stackBound := none
    heapBound := none
  }
  kernelLimits := limits
  checker := Ixon.Address.replicate 0
  tiers := { functional := true, safety := true, total := false }
}

/-- **The shipped-file conclusion for a grounded executable's bytes**: the executable verifier
at `.grounded` accepts `bytes`, and whenever the verified claim names a role table there are
committed environment bytes for which `LayoutIs`, `Tier1` (or, for a standard-input
executable, `Tier1Stdin`) and `Tier2` hold on `bytes`, over `shippedClaim`. -/
def GroundedShipped.{u} (limits : Ix.Kernel.Admission.Limits) (trust : IxCC.Exe.Cert.BigNatTrust)
    (bytes : ByteArray) : Prop :=
  ∃ vc : IxCC.Exe.Cert.VerifiedExeCertified,
    IxCC.Exe.Cert.verifyExeBytesCertified .grounded bytes none none limits trust = .ok vc ∧
    ∀ roleTable, vc.verified.claim.roleTable = some roleTable →
      ∃ (vg : IxCC.Exe.Cert.VerifiedExeGrounded) (envBytes : ByteArray),
        vg.verified = vc.verified ∧
        ((LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) bytes ∧
            Tier1.{u} (shippedClaim vg.verified vg.abi roleTable limits) envBytes bytes ∧
            Tier2 (shippedClaim vg.verified vg.abi roleTable limits) bytes) ∨
          ∃ addrs : BytesAddrs, vg.abi.convention = .stdinBytes addrs ∧
            LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) bytes ∧
            Tier1Stdin.{u} (shippedClaim vg.verified vg.abi roleTable limits) addrs envBytes
              bytes ∧
            Tier2 (shippedClaim vg.verified vg.abi roleTable limits) bytes)

/-- **A grounded `--embed-cert` executable meets the shipped-file theorem.** For an
`Cli.Embedded` at the grounded level (what `compile --exe --embed-cert` writes by default),
the executable verifier accepted its bytes, and `GroundedShipped` holds of them. -/
theorem Embedded.shipped_of_grounded.{u} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {level : X86.Exe.Cert.CertLevel}
    (e : IxCC.Cli.Embedded limits trust level) (hl : level = .grounded) :
    GroundedShipped.{u} limits trust e.bytes := by
  subst hl
  obtain ⟨vc, hv⟩ := e.verified
  refine ⟨vc, hv, fun roleTable hrole => ?_⟩
  obtain ⟨vg, hvg, hcase⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_grounded hv
  have hrole' : vg.verified.claim.roleTable = some roleTable := hvg ▸ hrole
  rcases hcase with h | h | h
  · obtain ⟨envBytes, hc⟩ := correctGroundedShipped_of_verifyExeBytesGrounded.{u} h hrole'
    exact ⟨vg, envBytes, hvg, .inl hc⟩
  · obtain ⟨envBytes, hc⟩ := correctGroundedShippedA_of_verifyExeBytesGroundedT.{u} h hrole'
    exact ⟨vg, envBytes, hvg, .inl hc⟩
  · obtain ⟨envBytes, addrs, hconv, hc⟩ :=
      correctGroundedShipped_of_verifyExeBytesGroundedBytes.{u} h hrole'
    exact ⟨vg, envBytes, hvg, .inr ⟨addrs, hconv, hc⟩⟩

/-- **`ixcc compile --exe` at the grounded level.** The executable in a `Cli.Compiled` (what
`Cli.compileCore` returns, and `Cli.compilePlan` writes to the `--exe` path byte for byte) is,
when embedded at the grounded level, accepted by the executable verifier and meets the
shipped-file theorem (`Embedded.shipped_of_grounded`). No fact about how `compileCore` computed
`r` is needed: the acceptance is a field of `Cli.Embedded`, which `Cli.embedCertified` fills
with the verifier run it performed, at the level `Compiled` is indexed by. -/
theorem compileCore_embedded_grounded.{u} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {level : X86.Exe.Cert.CertLevel}
    (r : IxCC.Cli.Compiled limits trust level) {e : IxCC.Cli.Embedded limits trust level}
    (_hexe : r.exe = some (.embedded e)) (hl : level = .grounded) :
    GroundedShipped.{u} limits trust e.bytes :=
  Embedded.shipped_of_grounded.{u} e hl

/-- **`ixcc compile --exe` without a level flag is grounded.** Whatever `Cli.compileCore`
returns for options with no certification-level flag is indexed by `.grounded`, so an
`--embed-cert` executable it returns meets `GroundedShipped`: the default never records or
verifies a weaker level. -/
theorem compileCore_default_grounded.{u} {o : IxCC.Cli.Options}
    {limits : Ix.Kernel.Admission.Limits} {hooks : IxCC.Cli.PipelineHooks}
    {cfg : Recheck.Config} {inp : Recheck.Input} {bytes eqBytes : ByteArray}
    {certRoots : List String} {bigNatLib? : Option IxCC.Rt.BigNat.CompiledBigNatLib}
    {certText? : Option String} {r}
    (_h : IxCC.Cli.compileCore o limits hooks cfg inp bytes eqBytes certRoots bigNatLib?
      certText? = .ok r)
    (hd : o.certLevelExplicit = false) {e} (hexe : r.exe = some (.embedded e)) :
    GroundedShipped.{u} limits
      { expectedDigest? := o.expectBigNatDigest, trustedLib? := bigNatLib? } e.bytes :=
  compileCore_embedded_grounded.{u} r hexe (by simp [IxCC.Cli.Options.effectiveCertLevel, hd])


/-- **`ixcc compile --exe` without `--embed-cert`** (neither `--machine` nor `--stdin`): the
bytes written are those `Exe.build` gives for the artifact the certificate checker accepted,
under the layout of the options; `Exe.Cert.buildCertifiedExe` wraps the same `Exe.build` result
in the `.ix.cert` trailer for `--embed-cert`. No theorem states `Tier1`/`Tier2` of these
trailer-less bytes for the optimised routes. -/
theorem buildExecutable_plain {o : IxCC.Cli.Options} {cfg : Recheck.Config} {inp : Recheck.Input}
    {certRoots : List String} {cc : IxCC.Cli.CliCert} {text : String} {a : Recheck.Artifact}
    {bytes eqBytes : ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {trapAllowed : Bool} {shapeBytes : ByteArray}
    {x : IxCC.Cli.ExeOut limits trust o.effectiveCertLevel}
    (hemb : o.embedCert = false) (hm : o.machine = false) (hs : o.stdin = false)
    (h : IxCC.Cli.buildExecutable o cfg inp certRoots cc text a bytes eqBytes limits trust
      trapAllowed shapeBytes = .ok x) :
    ∃ (inp' : X86.Exe.Input) (ce : X86.Exe.Certified inp'),
      IxCC.Exe.build a o.layout = .ok ⟨inp', ce⟩ ∧ x = .core ce.bytes ce.plan.placement := by
  unfold IxCC.Cli.buildExecutable at h
  simp only [hemb, hm, hs, Bool.false_eq_true, ↓reduceIte] at h
  cases hb : IxCC.Exe.build a o.layout with
  | error e =>
    rw [hb] at h
    cases h
  | ok r =>
    obtain ⟨inp', ce⟩ := r
    rw [hb] at h
    cases h
    exact ⟨inp', ce, rfl, rfl⟩

end IxCC.Correct
