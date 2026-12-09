import IxCCCorrect.VerifySoundShipped
import IxCC.Cli
import IxCC.Exe.CertGrounded

/-! # What `ixcc compile` writes

`Cli.compileCore` is everything `compile` computes between reading its inputs and writing
its outputs; `Cli.compilePlan` reads the inputs, calls it once and writes what it returned.
An `--exe --embed-cert` executable it returns is an `Cli.Embedded`, which carries the
executable verifier's acceptance of its exact bytes at the level enforced. At the grounded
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

/-- **A grounded `--embed-cert` executable meets the shipped-file theorem.** For an
`Cli.Embedded` at the grounded level (what `compile --exe --embed-cert` writes by default),
the executable verifier accepted its bytes, and whenever the verified claim names a role table
there are committed environment bytes for which `LayoutIs`, `Tier1` (or, for a standard-input
executable, `Tier1Stdin`) and `Tier2` hold on those bytes, over `shippedClaim`. -/
theorem Embedded.shipped_of_grounded.{u} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} (e : IxCC.Cli.Embedded limits trust)
    (hl : e.level = .grounded) :
    ∃ vc : IxCC.Exe.Cert.VerifiedExeCertified,
      IxCC.Exe.Cert.verifyExeBytesCertified .grounded e.bytes none none limits trust = .ok vc ∧
      ∀ roleTable, vc.verified.claim.roleTable = some roleTable →
        ∃ (vg : IxCC.Exe.Cert.VerifiedExeGrounded) (envBytes : ByteArray),
          vg.verified = vc.verified ∧
          ((LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) e.bytes ∧
              Tier1.{u} (shippedClaim vg.verified vg.abi roleTable limits) envBytes e.bytes ∧
              Tier2 (shippedClaim vg.verified vg.abi roleTable limits) e.bytes) ∨
            ∃ addrs : BytesAddrs, vg.abi.convention = .stdinBytes addrs ∧
              LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) e.bytes ∧
              Tier1Stdin.{u} (shippedClaim vg.verified vg.abi roleTable limits) addrs envBytes
                e.bytes ∧
              Tier2 (shippedClaim vg.verified vg.abi roleTable limits) e.bytes) := by
  obtain ⟨vc, hv⟩ := e.verified
  rw [hl] at hv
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

/-- **`ixcc compile --exe --embed-cert` at the grounded level.** Whatever `Cli.compileCore`
returns as an embedded executable at the grounded level is accepted by the executable verifier
and meets the shipped-file theorem (`Embedded.shipped_of_grounded`); `Cli.compilePlan` writes
exactly `e.bytes` to the `--exe` path. -/
theorem compileCore_embedded_grounded.{u} {o : IxCC.Cli.Options}
    {limits : Ix.Kernel.Admission.Limits} {hooks : IxCC.Cli.PipelineHooks}
    {cfg : Recheck.Config} {inp : Recheck.Input} {bytes eqBytes : ByteArray}
    {certRoots : List String} {lib? : Option Rt.BigNat.CompiledBigNatLib}
    {certText? : Option String} {r : IxCC.Cli.Compiled limits _}
    (_h : IxCC.Cli.compileCore o limits hooks cfg inp bytes eqBytes certRoots lib? certText? = .ok r)
    {e : IxCC.Cli.Embedded limits { expectedDigest? := o.expectBigNatDigest, trustedLib? := lib? }}
    (_hexe : r.exe = some (.embedded e)) (hl : e.level = .grounded) :
    ∃ vc : IxCC.Exe.Cert.VerifiedExeCertified,
      IxCC.Exe.Cert.verifyExeBytesCertified .grounded e.bytes none none limits
        { expectedDigest? := o.expectBigNatDigest, trustedLib? := lib? } = .ok vc ∧
      ∀ roleTable, vc.verified.claim.roleTable = some roleTable →
        ∃ (vg : IxCC.Exe.Cert.VerifiedExeGrounded) (envBytes : ByteArray),
          vg.verified = vc.verified ∧
          ((LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) e.bytes ∧
              Tier1.{u} (shippedClaim vg.verified vg.abi roleTable limits) envBytes e.bytes ∧
              Tier2 (shippedClaim vg.verified vg.abi roleTable limits) e.bytes) ∨
            ∃ addrs : BytesAddrs, vg.abi.convention = .stdinBytes addrs ∧
              LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) e.bytes ∧
              Tier1Stdin.{u} (shippedClaim vg.verified vg.abi roleTable limits) addrs envBytes
                e.bytes ∧
              Tier2 (shippedClaim vg.verified vg.abi roleTable limits) e.bytes) :=
  Embedded.shipped_of_grounded.{u} e hl

/-- **`ixcc compile --exe` without `--embed-cert`** (neither `--machine` nor `--stdin`): the
bytes written are those `Exe.build` gives for the artifact the certificate checker accepted,
under the layout of the options; `Exe.Cert.buildCertifiedExe` wraps the same `Exe.build` result
in the `.ix.cert` trailer for `--embed-cert`. No theorem states `Tier1`/`Tier2` of these
trailer-less bytes for the optimised routes. -/
theorem buildExecutable_plain {o : IxCC.Cli.Options} {cfg : Recheck.Config} {inp : Recheck.Input}
    {certRoots : List String} {cc : IxCC.Cli.CliCert} {text : String} {a : Recheck.Artifact}
    {bytes eqBytes : ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {x : IxCC.Cli.ExeOut limits trust}
    (hemb : o.embedCert = false) (hm : o.machine = false) (hs : o.stdin = false)
    (h : IxCC.Cli.buildExecutable o cfg inp certRoots cc text a bytes eqBytes limits trust = .ok x) :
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
