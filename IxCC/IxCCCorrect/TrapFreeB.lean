import IxCCCorrect.GroundArrayLT
import IxCC.Exe.CertTrapFree

/-!
# Trap-free on a second kernel (`IxCCCorrect.TrapFreeB`)

`groundShapeCheckSrcATB k k'` grounds the source on the claim's kernel `k` and runs the trap-free
check on a second kernel `k'` (in production: the acceptance of the closure with the in-range
record added, `trapFreeKernel`). Both checks read the same `src`, `checked`, `ann`, `view`, shape
certificate and target, so the root is the same: the first root of `src`, at the target.
`groundShapeCheckSrcATB_sound` gives the claim's array grounding on `k` unchanged, and that root
never traps; every hypothesis of `groundShapeCheckSrcAT_noTrap` is discharged from `k'` alone,
and the statement holds for every `k'`, so nothing about how `k'` was built is assumed.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Program)

universe u

/-- **Soundness of the two-kernel trap-free check.** -/
theorem groundShapeCheckSrcATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckSrcATB k k' src checked ann view sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf src root →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundShapeCheckSrcATB at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckSrcAT_noTrap hT V⟩

/-- The zero-RC / immortal trap-free hook's acceptance: the artifact's root never traps. -/
theorem trapFreeZ_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.Cert} {a : Recheck.Artifact} {sc : SrcShape.Cert} {target : Ixon.Address}
    {abi : Abi} (h : trapFreeZ record thm inp c a sc target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, a.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf a.src root →
        ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold trapFreeZ at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' a.src a.checked c.relevance (a.front.view 0) sc
        thm target = .ok abi := h
    exact (groundShapeCheckSrcATB_sound h' V).2

/-- The plain-RC front trap-free hook's acceptance: the front's root never traps. -/
theorem trapFreeRcF_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert}
    {target : Ixon.Address} {abi : Abi} (h : trapFreeRcF record thm inp c f sc target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, f.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf f.src root →
        ∀ fuel, IxCC.Src.run f.src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold trapFreeRcF at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' f.src f.checked c.base.relevance (f.view 0) sc
        thm target = .ok abi := h
    exact (groundShapeCheckSrcATB_sound h' V).2

/-- **The verifier path of a trap-free claim** (`verify-exe`, array route): when
`verifyExeBytesGroundedAT` accepts an executable, its trailer, claim, ingress, trailer re-assembly,
trap-allowing shape check and core are those of `verifyExeBytesGroundedWith_sound`, the artifact
`a` is replayed from the input by the embedded certificate on one of the four certificate routes,
and the source program of `a` never traps at its root (the claim's target), on `Nat` literals of
the root's arity, at any clock: `groundShapeCheckSrcATB_sound` applied to the verifier's own
replayed artifact and kernels. -/
theorem verifyExeBytesGroundedAT_noTrap {record : ByteArray} {thm : Ixon.Address}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGroundedAT record thm exeBytes extEnv? extEq? limits = .ok vg)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    vg.verified.isBigNat = false ∧
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : X86.Exe.Cert.Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      X86.Exe.Cert.extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      X86.Exe.Cert.checkTrailer expectedCore payloadBytes exeBytes = true ∧
      Exe.Cert.checkArtifactShapeT v.claim.policy .plain v.claim.abiArity a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      ((∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
          Recheck.run cfg inp.program cert = .ok a) ∨
       (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
       (∃ cert optArt, Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          Recheck.OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a) ∨
       (∃ cert optArt, Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          Recheck.OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      ∃ root, a.src.roots.head? = some (v.claim.target, root) ∧
        ∀ ns : List Nat, ns.length = arityOf a.src root →
          ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨hbn, hkind, payloadBytes, payload, envBytes, equations, certText, inp, _tc, _cl, a,
    expectedCore, hext, hclm, hing, _henv, _hrole, hchk, hshape, hbuild, hcase⟩ :=
    Exe.Cert.verifyExeBytesGroundedWith_sound h
  refine ⟨hbn, hkind, payloadBytes, payload, envBytes, equations, certText, inp, a, expectedCore,
    hext, hclm, hing, hchk, hshape, hbuild, ?_⟩
  rcases hcase with ⟨_, cert, hcert, hrun, hg⟩ | ⟨_, cert, rcArt, hcert, hrun, hto, hg⟩ |
      ⟨_, cert, optArt, hcert, hrun, hto, hg⟩ | ⟨_, cert, optArt, hcert, hrun, hto, hg⟩
  · exact ⟨.inl ⟨cert, hcert, hrun⟩, trapFreeZ_noTrap hg V⟩
  · have hs := (Exe.Cert.rcToRecheck_fields hto).1
    refine ⟨.inr (.inl ⟨cert, rcArt, hcert, hrun, hto⟩), ?_⟩
    rw [← hs]
    exact trapFreeRcF_noTrap hg V
  · exact ⟨.inr (.inr (.inl ⟨cert, optArt, hcert, hrun, hto⟩)), trapFreeZ_noTrap hg V⟩
  · refine ⟨.inr (.inr (.inr ⟨cert, optArt, hcert, hrun, hto⟩)), ?_⟩
    subst hto
    exact trapFreeRcF_noTrap hg V

end IxCC.Correct
