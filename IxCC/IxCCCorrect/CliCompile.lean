import IxCCCorrect.VerifySoundShipped
import IxCC.Cli
import IxCC.Exe.CertGrounded
import IxCCCorrect.ShapedT
import IxCCCorrect.TrapFreeB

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
`correctGroundedShippedA_of_verifyExeBytesGroundedT` (array shape, through
`Exe.Cert.verifyExeBytesGroundedAT_T`) or `correctGroundedShipped_of_verifyExeBytesGroundedBytes`
(standard input), and its source never traps (`NeverTraps`). -/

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
at `.grounded` accepts `bytes`; in every set theory, the source the file was built from never
traps (`NeverTraps`); and whenever the verified claim names a role table there are committed
environment bytes for which `LayoutIs`, `Tier1` (or, for a standard-input executable,
`Tier1Stdin`) and `Tier2` hold on `bytes`, over `shippedClaim`. -/
def GroundedShipped.{u} (limits : Ix.Kernel.Admission.Limits)
    (bytes : ByteArray) : Prop :=
  ∃ vc : IxCC.Exe.Cert.VerifiedExeCertified,
    IxCC.Exe.Cert.verifyExeBytesCertified .grounded bytes none none limits = .ok vc ∧
    (∀ (V : Type u) [Ix.Kernel.SetTheory V], NeverTraps limits bytes vc.verified) ∧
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
    {level : X86.Exe.Cert.CertLevel}
    (e : IxCC.Cli.Embedded limits level) (hl : level = .grounded) :
    GroundedShipped.{u} limits e.bytes := by
  subst hl
  obtain ⟨vc, hv⟩ := e.verified
  obtain ⟨vg, hvg, hcase⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_grounded hv
  refine ⟨vc, hv, fun V _ => ?_, fun roleTable hrole => ?_⟩
  · rw [← hvg]
    rcases hcase with h | h | h
    · exact neverTraps_of_verifyExeBytesGrounded h
    · exact neverTraps_of_verifyExeBytesGroundedAT h V
    · exact neverTraps_of_verifyExeBytesGroundedBytes h V
  have hrole' : vg.verified.claim.roleTable = some roleTable := hvg ▸ hrole
  rcases hcase with h | h | h
  · obtain ⟨envBytes, hc⟩ := correctGroundedShipped_of_verifyExeBytesGrounded.{u} h hrole'
    exact ⟨vg, envBytes, hvg, .inl hc⟩
  · obtain ⟨envBytes, hc⟩ := correctGroundedShippedA_of_verifyExeBytesGroundedT.{u}
      (IxCC.Exe.Cert.verifyExeBytesGroundedAT_T h) hrole'
    exact ⟨vg, envBytes, hvg, .inl hc⟩
  · obtain ⟨envBytes, addrs, hconv, hc⟩ :=
      correctGroundedShipped_of_verifyExeBytesGroundedBytes.{u} h hrole'
    exact ⟨vg, envBytes, hvg, .inr ⟨addrs, hconv, hc⟩⟩

/-- **No run of the file reaches a state the processor's specification leaves open**
(`Process.Unspecified`): the second clause of `Tier2` without the system-call envelope. -/
def NeverUnspecified (exe : ByteArray) : Prop :=
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
    ∀ σ s, FileRun exe s₀ σ s → ¬ Unspecified (execImage exe) s

/-- A file that never goes wrong never reaches an unspecified state: such a state continues
with an undocumented system call (`Run.other_of_unspecified`), which `PlainExeOutcome` with an
empty escape excludes. -/
theorem CorrectTodayShippedNoWrongAt.neverUnspecified {limits : Ix.Kernel.Admission.Limits}
    {claim : CompileClaim} {exe : ByteArray} (h : CorrectTodayShippedNoWrongAt limits claim exe) :
    NeverUnspecified exe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfile⟩ := h
  intro args hargs s₀ hload σ s hr hu
  obtain ⟨_, _, _, hfalse, _⟩ := IxCC.Exe.Plain.PlainExeOutcome.goesWrong_of_other
    ((hfile args hargs s₀ hload).1 _ (Run.other_of_unspecified hr hu 0))
  exact hfalse

/-- A file that is never stuck never reaches an unspecified state: `PlainExeOutcomeT` with an
empty escape excludes the undocumented system call such a state continues with. -/
theorem CorrectTodayShippedNoStuckAt.neverUnspecified {limits : Ix.Kernel.Admission.Limits}
    {claim : CompileClaim} {exe : ByteArray} (h : CorrectTodayShippedNoStuckAt limits claim exe) :
    NeverUnspecified exe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfile⟩ := h
  intro args hargs s₀ hload σ s hr hu
  obtain ⟨_, _, _, hfalse, _⟩ := IxCC.Exe.Plain.PlainExeOutcomeT.goesWrong_of_other
    ((hfile args hargs s₀ hload).1 _ (Run.other_of_unspecified hr hu 0))
  exact hfalse

/-- **What `verify-exe` establishes on a plain executable, by the level its trailer records.**
Whenever `Exe.Cert.verifyExeBytesCertified` (`Check.run` at the recorded parameters) accepts a
plain file: at the shaped level the file never goes wrong (`CorrectTodayShippedNoWrongAt`) on
the trap-free route and is never stuck (`CorrectTodayShippedNoStuckAt`) on the trap-allowing
one, and on both no run reaches an unspecified state (`NeverUnspecified`); at the grounded
level the source never traps in any set theory (`NeverTraps`), and whenever the verified claim
names a role table, `LayoutIs`, `Tier1` and `Tier2` hold on the file over `shippedClaim`. Every
case rests on the shape certificate the trailer ships, checked, never on one the verifier
produced. -/
theorem shipped_of_verifyExeBytesCertified.{u} {minLevel : X86.Exe.Cert.CertLevel}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vc : IxCC.Exe.Cert.VerifiedExeCertified}
    (h : IxCC.Exe.Cert.verifyExeBytesCertified minLevel exe extEnv? extEq? limits = .ok vc)
    (hkind : vc.verified.exeKind = .plain) :
    (vc.enforcedLevel = .shaped → vc.trapAllowed = false →
      CorrectTodayShippedNoWrongAt limits vc.verified.claim exe ∧ NeverUnspecified exe) ∧
    (vc.enforcedLevel = .shaped → vc.trapAllowed = true →
      CorrectTodayShippedNoStuckAt limits vc.verified.claim exe ∧ NeverUnspecified exe) ∧
    (vc.enforcedLevel = .grounded → ∀ (V : Type u) [Ix.Kernel.SetTheory V],
      NeverTraps limits exe vc.verified) ∧
    (vc.enforcedLevel = .grounded → ∀ roleTable, vc.verified.claim.roleTable = some roleTable →
      ∃ (vg : IxCC.Exe.Cert.VerifiedExeGrounded) (envBytes : ByteArray),
        vg.verified = vc.verified ∧
        LayoutIs (shippedClaim vg.verified vg.abi roleTable limits) exe ∧
        Tier1.{u} (shippedClaim vg.verified vg.abi roleTable limits) envBytes exe ∧
        Tier2 (shippedClaim vg.verified vg.abi roleTable limits) exe) := by
  obtain ⟨p, hp, -, hrun⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_run h
  obtain ⟨hl, ht, hb⟩ := IxCC.Exe.Cert.trailerParams_spec hp
  obtain ⟨he, htr⟩ := IxCC.Check.run_enforced hrun
  obtain ⟨level, trap, kind, isa⟩ := p
  simp only at he htr hl ht hb
  refine ⟨fun hs hf => ?_, fun hs htt => ?_, fun hg V _ => ?_, fun hg roleTable hrole => ?_⟩
  · rw [hs] at he
    subst he
    rw [← htr, hf] at ht
    have hc := shipped_of_verifyExeBytesCertified_shaped_trapFree h hl ht hkind
    exact ⟨hc, hc.neverUnspecified⟩
  · rw [hs] at he
    subst he
    rw [← htr, htt] at ht
    obtain ⟨-, -, -, -, hk, -⟩ := IxCC.Check.run_shaped hrun
    have hb' : IxCC.Exe.Cert.isBytesExePayload exe = false := by
      rw [hb]; cases kind <;> simp_all [IxCC.Exe.Cert.exeKind_beq_eq_decide]
    have hc := shipped_of_verifyExeBytesCertified_shaped_trap h hl ht hb' hkind
    exact ⟨hc, hc.neverUnspecified⟩
  · rw [hg] at he
    subst he
    obtain ⟨vg, hvg, -, -, hB, hT, hS⟩ := IxCC.Check.run_grounded hrun
    rw [← hvg]
    by_cases hk : kind = .bytes
    · exact neverTraps_of_verifyExeBytesGroundedBytes (hB hk) V
    · cases trap
      · exact neverTraps_of_verifyExeBytesGrounded (hS rfl)
      · exact neverTraps_of_verifyExeBytesGroundedAT (hT hk rfl) V
  · rw [hg] at he
    subst he
    obtain ⟨vg, hvg, -, -, hB, hT, hS⟩ := IxCC.Check.run_grounded hrun
    have hrole' : vg.verified.claim.roleTable = some roleTable := hvg ▸ hrole
    have hkind' : vg.verified.exeKind = .plain := hvg ▸ hkind
    cases hk : kind
    · cases trap
      · obtain ⟨envBytes, hc⟩ := correctGroundedShipped_of_verifyExeBytesGrounded.{u} (hS rfl) hrole'
        exact ⟨vg, envBytes, hvg, hc⟩
      · obtain ⟨envBytes, hc⟩ :=
          correctGroundedShippedA_of_verifyExeBytesGroundedT.{u}
            (IxCC.Exe.Cert.verifyExeBytesGroundedAT_T (hT (by simp [hk]) rfl)) hrole'
        exact ⟨vg, envBytes, hvg, hc⟩
    · cases trap
      · obtain ⟨envBytes, hc⟩ := correctGroundedShipped_of_verifyExeBytesGrounded.{u} (hS rfl) hrole'
        exact ⟨vg, envBytes, hvg, hc⟩
      · obtain ⟨envBytes, hc⟩ :=
          correctGroundedShippedA_of_verifyExeBytesGroundedT.{u}
            (IxCC.Exe.Cert.verifyExeBytesGroundedAT_T (hT (by simp [hk]) rfl)) hrole'
        exact ⟨vg, envBytes, hvg, hc⟩
    · have := (IxCC.Exe.Cert.verifyExeBytesGroundedBytes_sound (hB hk)).2.1
      rw [hkind'] at this
      cases this

/-- **`ixcc compile --exe` at the grounded level.** The executable in a `Cli.Compiled` (what
`Cli.compileCore` returns, and `Cli.compilePlan` writes to the `--exe` path byte for byte) is,
when embedded at the grounded level, accepted by the executable verifier and meets the
shipped-file theorem (`Embedded.shipped_of_grounded`). No fact about how `compileCore` computed
`r` is needed: the acceptance is a field of `Cli.Embedded`, which `Cli.embedCertified` fills
with the verifier run it performed, at the level `Compiled` is indexed by. -/
theorem compileCore_embedded_grounded.{u} {limits : Ix.Kernel.Admission.Limits}
    {level : X86.Exe.Cert.CertLevel}
    (r : IxCC.Cli.Compiled limits level) {e : IxCC.Cli.Embedded limits level}
    (_hexe : r.exe = some (.embedded e)) (hl : level = .grounded) :
    GroundedShipped.{u} limits e.bytes :=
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
    GroundedShipped.{u} limits e.bytes :=
  compileCore_embedded_grounded.{u} r hexe (by simp [IxCC.Cli.Options.effectiveCertLevel, hd])


/-- **`ixcc compile --exe` without `--embed-cert`** (neither `--machine` nor `--stdin`): the
bytes written are those `Exe.build` gives for the artifact the certificate checker accepted,
under the layout of the options; `Exe.Cert.buildCertifiedExe` wraps the same `Exe.build` result
in the `.ix.cert` trailer for `--embed-cert`. No theorem states `Tier1`/`Tier2` of these
trailer-less bytes for the optimised routes. -/
theorem buildExecutable_plain {o : IxCC.Cli.Options} {cfg : Recheck.Config} {inp : Recheck.Input}
    {certRoots : List String} {cc : IxCC.Cli.CliCert} {text : String} {a : Recheck.Artifact}
    {bytes eqBytes : ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trapAllowed : Bool} {shapeBytes : ByteArray}
    {x : IxCC.Cli.ExeOut limits o.effectiveCertLevel}
    (hemb : o.embedCert = false) (hm : o.machine = false) (hs : o.stdin = false)
    (h : IxCC.Cli.buildExecutable o cfg inp certRoots cc text a bytes eqBytes limits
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
