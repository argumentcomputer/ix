import IxCCCorrect.VerifySoundShipped

/-!
# Grounded scalar objects (`IxCCCorrect.GroundObject`)

The object `compile` writes for a root whose result is a `Nat` or an enumeration, on each route
that prints the grounded level: what the linked object returns, read at the claim's ABI, is an
answer that agrees with the kernel's meaning of the target applied to the inputs (`Agrees`), and
the object goes wrong at no clock. No source evaluator appears in the conclusions.

* artifact path (`Exe.Cert.checkArtifactGrounded`, every `--opt` or `--equations` compile):
  `checkArtifactGrounded_rcOpt_object_sound` (plain RC, `--opt`: the no-flag default for a
  program `--rc auto` gives reference counts), `checkArtifactGrounded_opt_object_sound`
  (immortal / zero-RC, `--opt`), `checkArtifactGrounded_rc_object_sound` (plain RC without
  `--opt`), `checkArtifactGrounded_zero_object_sound` (immortal / zero-RC without `--opt`);
* the replay (`Compile.checkGroundReplay`, `--no-opt` without a sidecar):
  `checkGroundReplay_zero_object_sound`, `checkGroundReplay_rc_object_sound`.

The artifact-path check replays the certificate text again for the plain-RC routes; the one fact
tying that replay to the object's is `checkArtifactGrounded_rcOpt_route` /
`checkArtifactGrounded_rc_route`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Src (CId Program)
open IxCC.Sem (Obs)
open IxCC.Progress

universe u

/-! ## What the artifact-path check decided, per route -/

/-- On the immortal and zero-RC policies, `checkArtifactGrounded` is `groundShapeCheck` on the
artifact itself, under some certificate. -/
theorem checkArtifactGrounded_zero_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {target : Ixon.Address} {certText : String} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    {abi : Abi}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp policy target .plain certText a sc = .ok abi) :
    ∃ cert, groundShapeCheck inp cert a sc target = .ok abi := by
  obtain ⟨-, -, hZ, -⟩ := Exe.Cert.checkArtifactGroundedWith_spec hg
  rcases (hZ hpol).2 with ⟨-, cert, -, hgs⟩ | ⟨-, cert, -, hgs⟩
  · exact ⟨cert, hgs⟩
  · exact ⟨cert.base, hgs⟩

/-- On the plain-RC policy with an `--opt` certificate text, `checkArtifactGrounded` is
`groundShapeCheckRcFront` on the RC front the text's certificate replays to, which is the
optimized artifact's front. -/
theorem checkArtifactGrounded_rcOpt_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (hrun : Recheck.OptReplay.runOptRc cfg inp.program c = .ok a)
    {certText : String} (hrc : Recheck.OptReplay.isRcOptCertText certText = true)
    (htext : Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok c)
    {target : Ixon.Address} {sc : SrcShape.Cert} {abi : Abi}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp .plainRc target .plain certText
      a.toRecheckArtifact sc = .ok abi) :
    groundShapeCheckRcFront inp c.rc a.front sc target = .ok abi := by
  obtain ⟨-, -, -, hRc⟩ := Exe.Cert.checkArtifactGroundedWith_spec hg
  rcases hRc rfl with ⟨hno, -⟩ | ⟨-, cert, front, hcert, hfront, hgs⟩
  · rw [hrc] at hno; cases hno
  · rw [htext] at hcert
    cases hcert
    rw [(Recheck.OptReplay.runOptRc_parts hrun).1] at hfront
    cases hfront
    exact hgs

/-- On the plain-RC policy without `--opt`, `checkArtifactGrounded` is `groundShapeCheckRc` on
the RC artifact the text's certificate replays to. -/
theorem checkArtifactGrounded_rc_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg inp.program c = .ok rc)
    {certText : String} (htext : Recheck.RcReplay.Cert.ofText certText = .ok c)
    {target : Ixon.Address} {a : Recheck.Artifact} {sc : SrcShape.Cert} {abi : Abi}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp .plainRc target .plain certText a sc = .ok abi)
    (hrc : Recheck.OptReplay.isRcOptCertText certText = false) :
    groundShapeCheckRc inp c rc sc target = .ok abi := by
  obtain ⟨-, -, -, hRc⟩ := Exe.Cert.checkArtifactGroundedWith_spec hg
  rcases hRc rfl with ⟨-, -, cert, rcArt, hcert, hrun', hgs⟩ | ⟨hyes, -⟩
  · rw [htext] at hcert
    cases hcert
    rw [hrun] at hrun'
    cases hrun'
    exact hgs
  · rw [hrc] at hyes; cases hyes

/-! ## From the grounding decision to the plain-RC front's facts -/

/-- `groundShapeCheckRcFront`'s acceptance, at the claim's arity: the root's grounding, no input
goes wrong, and every value it returns is canonical. -/
theorem rcFront_object_facts {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hgs : groundShapeCheckRcFront inp c rc.front sc claim.target = .ok claim.abi) :
    GroundOk inp.kernel.acc rc.front.src
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) (rc.front.view 0)
      claim.target claim.abi ∧
    ∀ ns : List Nat, ns.length = claim.abi.arity →
      NeverWrong rc.front.source (0, ns) ∧ ReturnsCanon rc.front.src ns := by
  obtain ⟨hok, hc, root, res, hroot, hres, hsr0⟩ := groundShapeCheckRcFront_sound hgs
  refine ⟨hok, fun ns hns => ?_⟩
  have hlen : ns.length = arityOf rc.front.src root := by
    obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
    have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hns]
    simp [Abi.arity, hparams, hrr]
  have hsr : shapeRootB rc.front.src sc root ns.length res = true := by rw [hlen]; exact hsr0
  exact ⟨rc_neverWrong_of_groundShapeR (r := inp.kernel.acc) (GroundOkR.of_groundOk hok) hc hroot
      hres hsr,
    returnsCanon_of_shape hc hroot hres hsr⟩

/-- `groundShapeCheckRc` decides what `groundShapeCheckRcFront` decides on the artifact's front. -/
theorem rc_object_facts {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hgs : groundShapeCheckRc inp c rc sc claim.target = .ok claim.abi) :
    GroundOk inp.kernel.acc rc.front.src
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) (rc.front.view 0)
      claim.target claim.abi ∧
    ∀ ns : List Nat, ns.length = claim.abi.arity →
      NeverWrong rc.front.source (0, ns) ∧ ReturnsCanon rc.front.src ns := by
  obtain ⟨hok, hc, root, res, hroot, hres, hsr0⟩ := groundShapeCheckRc_sound hgs
  refine ⟨hok, fun ns hns => ?_⟩
  have hlen : ns.length = arityOf rc.front.src root := by
    obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
    have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hns]
    simp [Abi.arity, hparams, hrr]
  have hsr : shapeRootB rc.front.src sc root ns.length res = true := by rw [hlen]; exact hsr0
  exact ⟨rc_neverWrong_of_groundShapeR (r := inp.kernel.acc) (GroundOkR.of_groundOk hok) hc hroot
      hres hsr,
    returnsCanon_of_shape hc hroot hres hsr⟩

/-! ## The objects -/

/-- **A grounded scalar object, plain RC, `--opt`** (the default route for a reference-counted
program): `checkArtifactGrounded` accepted the optimized replay's artifact under the claim's
target at the claim's ABI. On every covered input of the claim's arity, what the linked object
returns is an answer that agrees with the kernel's meaning of the target applied to the inputs,
and the object goes wrong at no clock. -/
theorem checkArtifactGrounded_rcOpt_object_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (hrun : Recheck.OptReplay.runOptRc cfg inp.program c = .ok a)
    {certText : String} (hrc : Recheck.OptReplay.isRcOptCertText certText = true)
    (htext : Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok c)
    {sc : SrcShape.Cert} {claim : Claim}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp .plainRc claim.target .plain certText
      a.toRecheckArtifact sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c.rc (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  have hgs := checkArtifactGrounded_rcOpt_route hrun hrc htext hg
  obtain ⟨hok, hfacts⟩ := rcFront_object_facts (rc := ⟨a.front, a.backend, a.roots⟩) hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have hnw : ¬ a.front.GoesWrong (0, ns) := rc_not_goesWrong_iff.2 hp
  have hS := Recheck.OptReplay.runOpt_rc_sound hrun D hD (0, ns) hi
  refine ⟨fun k o hw => ?_, hS.2.1 hnw⟩
  rcases hS.1 k _ hw with ⟨k', v, hv, hview⟩ | hgw
  · exact agrees_of_srcPlainEval (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) hns hcanon
      ⟨k', v, hv, hview⟩
  · exact absurd hgw hnw

/-- **A grounded scalar object, plain RC without `--opt`** (`--no-opt --equations`): as
`checkArtifactGrounded_rcOpt_object_sound`, for the RC replay's object. -/
theorem checkArtifactGrounded_rc_object_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg inp.program c = .ok rc)
    {certText : String} (hrc : Recheck.OptReplay.isRcOptCertText certText = false)
    (htext : Recheck.RcReplay.Cert.ofText certText = .ok c)
    {art : Recheck.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp .plainRc claim.target .plain certText art sc =
      .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → rc.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (rc.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (rc.linked D) (0, ns) k).GoesWrong) := by
  have hgs := checkArtifactGrounded_rc_route hrun htext hg hrc
  obtain ⟨hok, hfacts⟩ := rc_object_facts hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  refine ⟨fun k o hw => rc_agrees hrun hok hns hp hcanon D hD hi hw,
    (rc_sound_of_neverWrong hrun D hD (0, ns) hi hp).2⟩

/-- **A grounded scalar object, immortal / zero-RC, `--opt`**: `checkArtifactGrounded` accepted
the optimized replay's artifact. As `checkArtifactGrounded_rcOpt_object_sound`. -/
theorem checkArtifactGrounded_opt_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (hrun : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {inp : Recheck.Input} {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {certText : String} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp policy claim.target .plain certText
      a.toRecheckArtifact sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c.base (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨cert, hgs⟩ := checkArtifactGrounded_zero_route hpol hg
  have hs := groundShapeCheck_sound hgs
  intro ns hns hi
  have hnw : ¬ a.front.GoesWrong (0, ns) := not_goesWrong_iff.2 (hs.neverWrong ns hns)
  have hS := Recheck.OptReplay.runOpt_sound hrun D hD (0, ns) hi
  refine ⟨fun k o hw => ?_, hS.2.1 hnw⟩
  rcases hS.1 k _ hw with ⟨k', v, hv, hview⟩ | hgw
  · exact agrees_of_srcPlainEval (view := a.front.view) hs.ground (viewNat_viewOf _ _ 0) hns
      (hs.canon ns hns) ⟨k', v, hv, hview⟩
  · exact absurd hgw hnw

/-- **A grounded scalar object, immortal / zero-RC without `--opt`** (`--no-opt --equations`):
`checkArtifactGrounded` accepted the replay's artifact. -/
theorem checkArtifactGrounded_zero_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {a : Recheck.Artifact} (hrun : Recheck.run cfg P c = .ok a)
    {inp : Recheck.Input} {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {certText : String} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Exe.Cert.checkArtifactGrounded cfg inp policy claim.target .plain certText a sc =
      .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨cert, hgs⟩ := checkArtifactGrounded_zero_route hpol hg
  have hs := groundShapeCheck_sound hgs
  intro ns hns hi
  refine ⟨fun k o hw => recheck_agrees hrun hs.ground hns (hs.neverWrong ns hns) (hs.canon ns hns)
    D hD hi hw, (recheck_sound_of_neverWrong hrun D hD (0, ns) hi (hs.neverWrong ns hns)).2⟩

/-- **A grounded scalar object on the replay, immortal / zero-RC** (`--no-opt`, no sidecar):
`Compile.checkGroundReplay` accepted the zero-RC replay. -/
theorem checkGroundReplay_zero_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {a : Recheck.Artifact} (hrun : Recheck.run cfg P c = .ok a)
    {inp : Recheck.Input} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Compile.checkGroundReplay inp (.zero c a) .plain claim.target sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  have hgs : groundShapeCheck inp c a sc claim.target = .ok claim.abi := by
    cases h : groundShapeCheck inp c a sc claim.target with
    | ok abi => simp only [Compile.checkGroundReplay, h, Except.ok.injEq] at hg; rw [hg]
    | error e => simp [Compile.checkGroundReplay, h] at hg
  have hs := groundShapeCheck_sound hgs
  intro ns hns hi
  refine ⟨fun k o hw => recheck_agrees hrun hs.ground hns (hs.neverWrong ns hns) (hs.canon ns hns)
    D hD hi hw, (recheck_sound_of_neverWrong hrun D hD (0, ns) hi (hs.neverWrong ns hns)).2⟩

/-- **A grounded scalar object on the replay, plain RC** (`--no-opt`, no sidecar):
`Compile.checkGroundReplay` accepted the RC replay. -/
theorem checkGroundReplay_rc_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Compile.checkGroundReplay inp (.plain c rc art) .plain claim.target sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → rc.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (rc.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, ¬ (Sem.Lang.run (rc.linked D) (0, ns) k).GoesWrong) := by
  have hgs : groundShapeCheckRc inp c rc sc claim.target = .ok claim.abi := by
    cases h : groundShapeCheckRc inp c rc sc claim.target with
    | ok abi => simp only [Compile.checkGroundReplay, h, Except.ok.injEq] at hg; rw [hg]
    | error e => simp [Compile.checkGroundReplay, h] at hg
  obtain ⟨hok, hfacts⟩ := rc_object_facts hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  refine ⟨fun k o hw => rc_agrees hrun hok hns hp hcanon D hD hi hw,
    (rc_sound_of_neverWrong hrun D hD (0, ns) hi hp).2⟩

/-! ## Axiom pins -/

/-- info: 'IxCC.Correct.checkArtifactGrounded_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_rc_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_opt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_opt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGrounded_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGrounded_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplay_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplay_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplay_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplay_rc_object_sound

end IxCC.Correct
