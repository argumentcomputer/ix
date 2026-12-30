import Ix.Cli.VerifyHostCmd
import Ix.HostAdmission.Theorems
import IxCK.Kernel.Audit.Axioms

/-! # End-to-End Soundness of `ixck verify-host` (`Ix.Cli.VerifyHostCmd.replayPure`)

Proof-only bridge connecting the CLI replay helper `Ix.Cli.VerifyHostCmd.replayPure`
returning exit code `0` directly to `Ix.HostAdmission.V2.verifyAddressed_ok_sound` (v2,
`checker? = some checker`) and `Ix.HostAdmission.verifyAddressed_ok_sound` (v1,
`checker? = none`) under `pins := Ix.Cli.CheckLeanCmd.rolePins allowCustom`:

* `allowCustom = false` (`RolePins.committed`): `table.PinnedTo d` against
  `Ix.Kernel.Reader.defaultTable = .ok d`;
* `allowCustom = true` (`RolePins.trustAnchors`):
  `table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d` against
  `Ix.Kernel.Reader.defaultTable = .ok d`;
* prelude-role pinning (`PinnedRoles Ix.Kernel.preludeShape.flatten committedTable`);
* semantic `no_empty_type` model existence for `checked.run.logicalEnv`;
* `readTier`-faithful tier typing (`Checked.tierTyped_readTier`).

Kept separate from `Ix/HostAdmission/Audit.lean` so the certified-kernel CI audit root
does not pull in CLI modules. -/

namespace Ix.HostAdmission.VerifyHostSound

open Ix.Cli

private theorem rolePins_explicit_pinning {allowCustom : Bool} {t : Ix.Kernel.RoleTable}
    (h : Ix.Kernel.Admission.admitPinnedRoles (CheckLeanCmd.rolePins allowCustom) t = .ok ()) :
    ∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
      (if allowCustom then
        t.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d
      else
        t.PinnedTo d) := by
  cases allowCustom with
  | false =>
    change Ix.Kernel.Admission.admitPinnedRoles .committed t = .ok () at h
    obtain ⟨d, hDef, hPin⟩ := Ix.Kernel.Admission.admitPinnedRoles_committed h
    exact ⟨d, hDef, by simpa using hPin⟩
  | true =>
    change Ix.Kernel.Admission.admitPinnedRoles .trustAnchors t = .ok () at h
    obtain ⟨d, hDef, hPin⟩ := Ix.Kernel.Admission.admitPinnedRoles_trustAnchors h
    exact ⟨d, hDef, by simpa using hPin⟩

/-- **End-to-end executed-function soundness of `ixck verify-host` (`replayPure`)**:
whenever `(Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0`,
`replayPure` returned `.ok`, `Ixon.deEnvVerifiedForVerify` decoded and authenticated `raw` to `env`,
and the replayed host-admission verifier (`V2.verifyAddressed` when `checker? = some checker`,
`verifyAddressed` when `checker? = none`) accepted `⟨statement, checked⟩` under `settings.limits`
and `CheckLeanCmd.rolePins allowCustom`, yielding explicit role pinning (`PinnedTo d` when
`allowCustom = false`, `PinnedRoles Role.trustAnchorsPinned d` when `allowCustom = true`),
prelude-role pinning, `Checked.no_empty_type`, `Checked.tierTyped_readTier`, and inactive tier
notice on tiered statements. -/
theorem replayPure_zero_sound (V : Type u) [Ix.Kernel.SetTheory V]
    (address : Address) (bytes raw : ByteArray)
    (settings : Ix.Kernel.Host.Resolved) (allowCustom : Bool)
    (checker? : Option Address)
    (h : (VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0) :
    (∃ stdout tier?,
      VerifyHostCmd.replayPure address bytes raw settings allowCustom checker? =
        .ok stdout tier?) ∧
    ∃ (env : Ixon.Env) (statement : Ix.HostAdmission.Statement)
      (checked : Ix.HostAdmission.Checked statement env settings.limits),
      Ixon.deEnvVerifiedForVerify raw settings.limits.maxDepth
        (settings.limits.workers.getD 32) = .ok env ∧
      Address.admissionHash bytes = address ∧
      (match (generalizing := false) checker? with
        | some checker =>
          (∃ localHeader,
            Ix.HostAdmission.V2.header checker settings.limits
              (CheckLeanCmd.rolePins allowCustom) = .ok localHeader ∧
            bytes.extract 0 localHeader.size = localHeader) ∧
          Ix.HostAdmission.V2.issue checker env settings.limits
            (CheckLeanCmd.rolePins allowCustom) = .ok (bytes, ⟨statement, checked⟩)
        | none =>
          Ix.HostAdmission.Statement.decode bytes = .ok statement ∧
          statement.bytes = .ok bytes) ∧
      Ix.Kernel.Admission.Authentic Address.admissionHash
        checked.run.prepared.records checked.run.prepared.blobs ∧
      Address.admissionHash checked.run.prepared.binding.bytes = statement.bindingHash ∧
      statement.bindingHash = checked.run.prepared.binding.address ∧
      Ix.HostAdmission.Merkle.root (checked.run.prepared.records.map (·.1)).toArray =
        .ok (some statement.contentRoot) ∧
      statement.main = env.main ∧
      env.assumptions.isEmpty = true ∧
      Ix.SpecDigest.specDigest = .ok statement.hostSpecDigest ∧
      Ix.Kernel.Admission.admitPinnedRoles (CheckLeanCmd.rolePins allowCustom)
        checked.run.prepared.table = .ok () ∧
      (∃ d, Ix.Kernel.Reader.defaultTable = .ok d ∧
        (if allowCustom then
          checked.run.prepared.table.PinnedRoles Ix.Kernel.Role.trustAnchorsPinned d
        else
          checked.run.prepared.table.PinnedTo d)) ∧
      (∃ committedTable, Ix.Kernel.Reader.defaultTable = .ok committedTable ∧
        checked.run.prepared.table.PinnedRoles Ix.Kernel.preludeShape.flatten committedTable) ∧
      (∃ M : Ix.Kernel.Model V checked.run.logicalEnv,
        ∀ ci ∈ checked.run.logicalEnv.consts, ∀ (φ : Ix.Kernel.LevelParam → Nat)
          (ρ : Ix.Kernel.BVarIdx → V) (T : V),
          Ix.Kernel.Denotes M.cval checked.run.logicalEnv φ ρ ci.toConstantVal.type T →
            T ≠ Ix.Kernel.SetTheory.empty) ∧
      (match checked.run with
        | .logical _ => checked.run.typed = []
        | .tiered receipt =>
          ∃ t pre constants tds,
            Ix.Kernel.Admission.admitBinding Address.admissionHash receipt.prepared.binding = .ok t ∧
            receipt.prepared.preludeFor t = .ok pre ∧
            Ix.Kernel.Admission.decodeRecords settings.limits receipt.prepared.records = .ok constants ∧
            Ix.Kernel.Admission.readTier
              (Ix.Kernel.Admission.streamContext Address.admissionHash t pre constants
                receipt.prepared.blobs receipt.prepared.hints.lookup)
              (Ix.Kernel.Admission.partitionTier constants).2 = .ok tds ∧
            ∀ c ∈ receipt.tier,
              Ix.Kernel.Tier.TypedIn receipt.logical (tds.toList.map (·.2)) receipt.tier c) ∧
      (match statement.kind with
        | .logical => True
        | .tiered .. =>
          ∃ tier, CheckLeanCmd.tierNotice env = .ok tier ∧ tier.active = false) := by
  obtain ⟨hOk, env, statement, checked, hEnv, hVer, hTierNotice⟩ :=
    VerifyHostCmd.replayPure_zero address bytes raw settings allowCustom checker? h
  refine ⟨hOk, env, statement, checked, hEnv, ?_⟩
  cases checker? with
  | some checker =>
    obtain ⟨hHash, hHdr, hIss, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
      hPins, hPrePin, hModel, hTier⟩ :=
      Ix.HostAdmission.V2.verifyAddressed_ok_sound V checker address bytes env
        settings.limits (CheckLeanCmd.rolePins allowCustom) statement checked hVer
    exact ⟨hHash, ⟨hHdr, hIss⟩, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
      hPins, rolePins_explicit_pinning hPins, hPrePin, hModel,
      by cases hRun : checked.run <;> simpa [hRun] using hTier, hTierNotice⟩
  | none =>
    obtain ⟨hHash, hDec, hBytes, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
      hPins, hPrePin, hModel, hTier⟩ :=
      Ix.HostAdmission.verifyAddressed_ok_sound V address bytes env
        settings.limits (CheckLeanCmd.rolePins allowCustom) statement checked hVer
    exact ⟨hHash, ⟨hDec, hBytes⟩, hAuth, hBindHash, hBindAddr, hRoot, hMain, hClosed, hSpec,
      hPins, rolePins_explicit_pinning hPins, hPrePin, hModel,
      by cases hRun : checked.run <;> simpa [hRun] using hTier, hTierNotice⟩

#guard_kernel_axioms Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound [propext, Classical.choice, Quot.sound]

end Ix.HostAdmission.VerifyHostSound
