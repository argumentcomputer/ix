import IxCCCorrect.TrapTiers
import IxCC.Exe.Plain.OptTrap
import IxCC.Exe.CertGrounded

/-! # What `verify-exe --shape-only` establishes on the trap-allowing route

`Exe.Cert.verifyExeBytesCertified .shaped` accepts an array program through
`verifyExeBytesShapedT` when the scalar shape check refuses it. Its acceptance gives
`SrcShape.certOkT` (`checkArtifactShapeT`), hence `NeverStuck` at the root: the source may trap
(an `Array` index out of bounds, `panic!`) but is never stuck. On the shipped file every finite
trace then satisfies `PlainExeOutcomeT` against the replayed source, a trap is reported where
the source traps, and `Kept` holds unconditionally. -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain
open IxCC.Sem (Obs)

/-- The source semantics of a certified replay, with the inputs on which it traps and those on
which it is stuck: `SourceToday` with the trap set bound to the same replay. -/
inductive SourceTodayT (cfg : Recheck.Config) (P : Src.Program) :
    (List Nat → Option Obs → Prop) → (List Nat → Prop) → (List Nat → Prop) → Prop
  | replay {c : Recheck.Cert} {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) :
      SourceTodayT cfg P (srcPlainEval a.src a.checked a.front.view)
        (SourceTraps a.front.source) (SourceStuck a.front.source)
  | rcReplay {c : Recheck.RcReplay.Cert} {a : Recheck.RcReplay.Artifact}
      (h : Recheck.RcReplay.runUnified cfg P c = .ok a) :
      SourceTodayT cfg P (srcPlainEval a.front.src a.front.checked a.front.view)
        (SourceTraps a.front.source) (SourceStuck a.front.source)
  | optReplay {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
      (h : Recheck.OptReplay.runOpt cfg P c = .ok a) :
      SourceTodayT cfg P (srcPlainEval a.front.src a.front.checked a.front.view)
        (SourceTraps a.front.source) (SourceStuck a.front.source)
  | rcOptReplay {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
      (h : Recheck.OptReplay.runOptRc cfg P c = .ok a) :
      SourceTodayT cfg P (srcPlainEval a.front.src a.front.checked a.front.view)
        (SourceTraps a.front.source) (SourceStuck a.front.source)

/-- **Shipped-file soundness at the shaped trap-allowing level**: `CorrectTodayShippedNoWrongAt`
with `PlainExeOutcomeT` in place of `PlainExeOutcome`. The source semantics, its traps and its
stuck inputs are the replay's (`SourceTodayT`); no input of the arity is stuck; every finite
trace of the shipped file satisfies `PlainExeOutcomeT` with an empty escape; every run keeps
the memory outside the writable segments. -/
def CorrectTodayShippedNoStuckAt (limits : Ix.Kernel.Admission.Limits)
    (claim : CompileClaim) (exe : ByteArray) : Prop :=
  ∃ (envBytes : ByteArray) (equations : Lean.Json) (rootNames : List String)
    (inp : Recheck.Input)
    (srcEval : List Nat → Option Obs → Prop) (traps stuck : List Nat → Prop)
    (core : ByteArray) (arity : Nat) (result : ResultKind) (data : Nat),
    Recheck.ingress envBytes equations
      (CompileClaim.selectTargetRoots { names := rootNames } equations claim.target)
      limits = .ok inp ∧
    inp.env.root = claim.env ∧
    inp.env.bindingAddress = claim.roleTable ∧
    (∃ rootId, inp.program.roots.head? = some (claim.target, rootId)) ∧
    SourceTodayT (Recheck.Config.forInput { names := rootNames } inp) inp.program srcEval traps
      stuck ∧
    (∀ ns : List Nat, ns.length = arity → ¬ stuck ns) ∧
    coreOf exe = some core ∧
    (∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
      (∀ σ, FileTrace exe s₀ σ →
        PlainExeOutcomeT srcEval traps (fun _ => False) arity result data args σ) ∧
      (∀ σ s, FileRun exe s₀ σ s → Kept exe s₀ s))

/-- **What `verify-exe --shape-only` establishes on the trap-allowing route, at any kernel
`limits`**: whenever `verifyExeBytesShapedT` accepts a plain executable,
`CorrectTodayShippedNoStuckAt limits` holds of its claim and the file (immortal, zero-RC and
plain-RC, with or without `--opt`). -/
theorem correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : IxCC.Exe.Cert.VerifiedExeShaped}
    (h : IxCC.Exe.Cert.verifyExeBytesShapedT exe extEnv? extEq? limits = .ok vs)
    (hkind : vs.verified.exeKind = .plain) :
    CorrectTodayShippedNoStuckAt limits vs.verified.claim exe := by
  obtain ⟨-, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, hing, henv, hrole, -, -, -, -, -, -, hvp, hchk, hshape, ⟨r0, hr0, har0⟩,
    hImmRun, hRcRun, hPlain, -⟩ := IxCC.Exe.Cert.verifyExeBytesShapedT_sound_at h
  obtain ⟨inpExe, ce, hb, hceEq⟩ := hPlain hkind
  subst hceEq
  obtain ⟨r1, hfrag, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hr1, -, -, -⟩ := IxCC.Exe.Plain.fragment_spec hfrag
  have hrEq : r1 = r0 := Option.some.inj (hr1.symm.trans hr0)
  have harityEq : inpExe.arity = vs.verified.claim.abiArity := by
    have : inpExe.arity = r1.params := by rw [hinp]
    rw [this, hrEq, har0]
  have htarget := IxCC.Exe.Cert.verifyProgramAny_target hvp
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hco := coreOf_of_checkTrailer (Certified.checked ce) hchk
  rw [hkind] at hshape
  have hpolCases : (vs.verified.claim.policy = .immortal ∨ vs.verified.claim.policy = .zeroRc) ∨
      vs.verified.claim.policy = .plainRc := by
    cases vs.verified.claim.policy <;> simp
  rcases hpolCases with hpol | hpol
  · have hns : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ SourceStuck a.front.source ns :=
      fun ns hlen ⟨k, hk⟩ => IxCC.Exe.Cert.checkArtifactShapeT_immortal_notStuck hpol hshape ns
        (hlen.trans harityEq) k hk
    rcases hImmRun hpol with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval a.src a.checked a.front.view, SourceTraps a.front.source, SourceStuck a.front.source,
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .replay hrun, hns, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact PlainExeOutcomeT.mono (fun ns hlen hst => (hns ns hlen hst).elim)
          (plain_exe_trailer_soundT hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases plain_exe_keptT hrun hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hst, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hst).elim
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view, SourceTraps optArt.front.source, SourceStuck optArt.front.source,
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .optReplay hrun, hns, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact PlainExeOutcomeT.mono (fun ns hlen hst => (hns ns hlen hst).elim)
          (Opt.plain_exe_trailer_soundT hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases Opt.plain_exe_keptT hrun hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hst, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hst).elim
  · rw [hpol] at hshape
    rcases hRcRun hpol with ⟨cert, rcArt, -, hrun, hto⟩ | ⟨cert, rcOptArt, -, hrun, rfl⟩
    · obtain ⟨hs, hc, ha, hcfg⟩ := IxCC.Exe.Cert.rcToRecheck_fields hto
      have hns : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ SourceStuck rcArt.front.source ns :=
        fun ns hlen ⟨k, hk⟩ => IxCC.Exe.Cert.checkArtifactShapeT_plainRc_notStuck hshape hs hc ha
          hcfg ns (hlen.trans harityEq) k hk
      refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view, SourceTraps rcArt.front.source, SourceStuck rcArt.front.source,
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcReplay hrun, hns, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact PlainExeOutcomeT.mono (fun ns hlen hst => (hns ns hlen hst).elim)
          (Rc.plain_exe_trailer_soundT hrun hto hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases Rc.plain_exe_keptT hrun hto hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hst, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hst).elim
    · have hns : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ SourceStuck rcOptArt.front.source ns :=
        fun ns hlen ⟨k, hk⟩ => IxCC.Exe.Cert.checkArtifactShapeT_plainRc_notStuck hshape rfl rfl rfl
          rfl ns (hlen.trans harityEq) k hk
      refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view, SourceTraps rcOptArt.front.source, SourceStuck rcOptArt.front.source,
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcOptReplay hrun, hns, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact PlainExeOutcomeT.mono (fun ns hlen hst => (hns ns hlen hst).elim)
          (RcOpt.plain_exe_trailer_soundT hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases RcOpt.plain_exe_keptT hrun hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hst, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hns ns ((parseArgsList_ok_length hparse).trans hlen) hst).elim

/-- **What `verify-exe --shape-only` and `compile --shape-only --exe` establish on a plain
executable whose trailer records the shaped level**: the acceptance of the verifier they run
(`Exe.Cert.verifyExeBytesCertified`) is the scalar route's, giving
`CorrectTodayShippedNoWrongAt`, or the trap-allowing route's, giving
`CorrectTodayShippedNoStuckAt`, or the standard-input route's (`verifyExeBytesShapedBytes`). -/
theorem shipped_of_verifyExeBytesCertified_shaped {minLevel : X86.Exe.Cert.CertLevel}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {vc : IxCC.Exe.Cert.VerifiedExeCertified}
    (h : IxCC.Exe.Cert.verifyExeBytesCertified minLevel exe extEnv? extEq? limits trust = .ok vc)
    (hl : IxCC.Exe.Cert.trailerCertLevel exe = .ok .shaped)
    (hkind : vc.verified.exeKind = .plain) :
    CorrectTodayShippedNoWrongAt limits vc.verified.claim exe ∨
    CorrectTodayShippedNoStuckAt limits vc.verified.claim exe ∨
    ∃ vs, IxCC.Exe.Cert.verifyExeBytesShapedBytes exe extEnv? extEq? limits = .ok vs ∧
      vs.verified = vc.verified := by
  obtain ⟨vs, hvs, hcase⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_shaped h hl
  rw [← hvs] at hkind ⊢
  rcases hcase with hs | hT | hB
  · exact .inl (correctTodayShippedNoWrongAt_of_verifyExeBytesShaped hs hkind)
  · exact .inr (.inl (correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT hT hkind))
  · exact .inr (.inr ⟨vs, hB, rfl⟩)


/-- **A shaped plain file whose trailer records no trap-allowing route**: the scalar route's
acceptance ran, so the file never goes wrong (`CorrectTodayShippedNoWrongAt`). -/
theorem shipped_of_verifyExeBytesCertified_shaped_trapFree {minLevel : X86.Exe.Cert.CertLevel}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {noTrap : Bool} {vc : IxCC.Exe.Cert.VerifiedExeCertified}
    (h : IxCC.Exe.Cert.verifyExeBytesCertified minLevel exe extEnv? extEq? limits trust noTrap =
      .ok vc)
    (hl : IxCC.Exe.Cert.trailerCertLevel exe = .ok .shaped)
    (ht : IxCC.Exe.Cert.trailerTrapAllowed exe = .ok false)
    (hkind : vc.verified.exeKind = .plain) :
    CorrectTodayShippedNoWrongAt limits vc.verified.claim exe := by
  obtain ⟨vs, hvs, htr, -, -, -, hS⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_shaped_route h hl
  have hf : vc.trapAllowed = false := by rw [ht] at htr; exact (Except.ok.inj htr).symm
  rw [← hvs] at hkind ⊢
  exact correctTodayShippedNoWrongAt_of_verifyExeBytesShaped (hS hf) hkind

/-- **A shaped plain file whose trailer records the trap-allowing route** (not a standard-input
file): the trap-allowing route's acceptance ran, so the file is never stuck and reports a trap
of the source (`CorrectTodayShippedNoStuckAt`). -/
theorem shipped_of_verifyExeBytesCertified_shaped_trap {minLevel : X86.Exe.Cert.CertLevel}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {trust : IxCC.Exe.Cert.BigNatTrust} {noTrap : Bool} {vc : IxCC.Exe.Cert.VerifiedExeCertified}
    (h : IxCC.Exe.Cert.verifyExeBytesCertified minLevel exe extEnv? extEq? limits trust noTrap =
      .ok vc)
    (hl : IxCC.Exe.Cert.trailerCertLevel exe = .ok .shaped)
    (ht : IxCC.Exe.Cert.trailerTrapAllowed exe = .ok true)
    (hb : IxCC.Exe.Cert.isBytesExePayload exe = false)
    (hkind : vc.verified.exeKind = .plain) :
    CorrectTodayShippedNoStuckAt limits vc.verified.claim exe := by
  obtain ⟨vs, hvs, htr, -, -, hT, -⟩ := IxCC.Exe.Cert.verifyExeBytesCertified_shaped_route h hl
  have hf : vc.trapAllowed = true := by rw [ht] at htr; exact (Except.ok.inj htr).symm
  rw [← hvs] at hkind ⊢
  exact correctTodayShippedNoStuckAt_of_verifyExeBytesShapedT (hT hb hf) hkind

end IxCC.Correct
