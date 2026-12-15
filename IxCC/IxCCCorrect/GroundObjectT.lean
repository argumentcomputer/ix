import IxCCCorrect.VerifySoundShipped
import IxCC.Check

/-!
# Grounded trap-allowing scalar objects (`IxCCCorrect.GroundObjectT`)

The object `compile` writes for a root whose result is a `Nat` or an enumeration on the
trap-allowing (array) shape route: the grounding is `trapFreeZ` / `trapFreeRcF`, which accept only
what `groundShapeCheckA` / `groundShapeCheckRcFrontA` accept (`GroundOkRAL`; `trapFreeZ_A`,
`trapFreeRcF_A`), and the shape check is `certOkT`, which allows the source to trap (an `Array`
index out of bounds, `panic!`) but never to be stuck. The trap-free decisions the grounding also
runs exclude the trap (`trapFreeZ_noTrap`, `trapFreeRcF_noTrap`); the theorems here do not use
that. On every covered input of the claim's
arity, every value the linked object returns, read at the claim's ABI, is an answer that agrees
with the kernel's meaning of the target applied to the inputs (`Agrees`), and the object is stuck
at no clock. A trap needs no disjunct in the value clause: refinement maps a trapping source to
a trapping (or resource-failing) object, never to a returned value, so a returned value always
comes from a source value. The other outcomes (a trap, a resource failure, no answer within the
clock) are reported outcomes; nothing about the kernel is concluded for them.

* artifact path (`Check.groundedFor true`, every `--opt` or `--equations` compile):
  `checkArtifactGroundedT_rcOpt_object_sound`, `checkArtifactGroundedT_opt_object_sound`,
  `checkArtifactGroundedT_rc_object_sound`, `checkArtifactGroundedT_zero_object_sound`;
* the replay (`Compile.checkGroundReplayT`, `--no-opt` without a sidecar):
  `checkGroundReplayT_zero_object_sound`, `checkGroundReplayT_rc_object_sound`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Src (CId Program)
open IxCC.Sem (Obs)
open IxCC.Progress

universe u

/-! ## A never-stuck source and a refinement: returned values come from source values -/

/-- Under a refinement of a viewed source that is stuck at no clock, every value the target
returns is the view of a value the source program returns. -/
theorem value_of_refinesOn_neverStuck {O : Type} [Sem.Lang (Nat × List Nat) O]
    {D : Nat × List Nat → Prop} {s : Source} {obj : O} (href : Sem.RefinesOn D s obj)
    {i : Nat × List Nat} (hi : D i) (hp : NeverStuck s i) {k : Nat} {w : Sem.Lang.Val O}
    (hw : Sem.Lang.run obj i k = .ok w) :
    ∃ k' v, Sem.Lang.run s.prog i k' = .ok v ∧ s.view i.1 (Sem.Lang.obs v) = some (Sem.Lang.obs w) := by
  rcases href.backward hi hw with ⟨k', o, ho, hobs⟩ | ⟨k', hst⟩
  · obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok ho
    exact ⟨k', v, hv, hview.trans (congrArg some hobs)⟩
  · exact absurd hst (hp k')

/-! ## What the artifact-path check decided, per route

These three lemmas are the only place the typed certificate is used; the object theorems below take
only their conclusions (`groundShapeCheckA … = .ok abi`, `groundShapeCheckRcFrontA … = .ok abi`). -/

/-- On the immortal and zero-RC policies, `Check.groundedFor true` is `groundShapeCheckA` on the
artifact itself, under some certificate. -/
theorem checkArtifactGroundedT_zero_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {target : Ixon.Address} {rcert : Recheck.RouteCert} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    {abi : Abi}
    (hg : Check.groundedFor true cfg inp policy target .plain rcert a sc = .ok abi) :
    ∃ cert, groundShapeCheckA inp cert a sc target = .ok abi := by
  simp only [Check.groundedFor] at hg
  obtain ⟨-, hZ, -⟩ := Exe.Cert.checkArtifactGroundedRc_spec hg
  rcases hZ hpol with ⟨cert, -, hgs⟩ | ⟨cert, -, hgs⟩
  · exact ⟨cert, trapFreeZ_A hgs⟩
  · exact ⟨cert.base, trapFreeZ_A hgs⟩

/-- On the plain-RC policy with an `--opt` certificate (`rcert = .rcOpt c`), `Check.groundedFor true` is
`groundShapeCheckRcFrontA` on the optimized artifact's front. -/
theorem checkArtifactGroundedT_rcOpt_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (hrun : Recheck.OptReplay.runOptRc cfg inp.program c = .ok a)
    {rcert : Recheck.RouteCert} (hrc : rcert = .rcOpt c)
    {target : Ixon.Address} {sc : SrcShape.Cert} {abi : Abi}
    (hg : Check.groundedFor true cfg inp .plainRc target .plain rcert
      a.toRecheckArtifact sc = .ok abi) :
    groundShapeCheckRcFrontA inp c.rc a.front sc target = .ok abi := by
  simp only [Check.groundedFor] at hg
  obtain ⟨-, -, hRc⟩ := Exe.Cert.checkArtifactGroundedRc_spec hg
  subst hrc
  rcases hRc rfl with ⟨_, _, hcert, -, -⟩ | ⟨cert, front, hcert, hfront, hgs⟩
  · cases hcert
  · cases hcert
    rw [(Recheck.OptReplay.runOptRc_parts hrun).1] at hfront
    cases hfront
    exact trapFreeRcF_A hgs

/-- On the plain-RC policy without `--opt`, `Check.groundedFor true` is
`groundShapeCheckRcFrontA` on the front of the RC artifact `c` replays to (`rcert = .rc c`). -/
theorem checkArtifactGroundedT_rc_route {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg inp.program c = .ok rc)
    {rcert : Recheck.RouteCert} (hrc : rcert = .rc c)
    {target : Ixon.Address} {a : Recheck.Artifact} {sc : SrcShape.Cert} {abi : Abi}
    (hg : Check.groundedFor true cfg inp .plainRc target .plain rcert a sc = .ok abi) :
    groundShapeCheckRcFrontA inp c rc.front sc target = .ok abi := by
  simp only [Check.groundedFor] at hg
  obtain ⟨-, -, hRc⟩ := Exe.Cert.checkArtifactGroundedRc_spec hg
  subst hrc
  rcases hRc rfl with ⟨cert, rcArt, hcert, hrun', hgs⟩ | ⟨_, _, hcert, -, -⟩
  · cases hcert
    rw [hrun] at hrun'
    cases hrun'
    exact trapFreeRcF_A hgs
  · cases hcert

/-! ## From the grounding decision to the front's facts -/

/-- `groundShapeCheckRcFrontA`'s acceptance, at the claim's arity: the root's grounding, the
source is stuck on no input, and every value it returns is canonical. -/
theorem rcFrontA_object_facts {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hgs : groundShapeCheckRcFrontA inp c rc.front sc claim.target = .ok claim.abi) :
    GroundOkS.{u} inp.kernel.acc rc.front.src
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) (rc.front.view 0)
      claim.target claim.abi ∧
    ∀ ns : List Nat, ns.length = claim.abi.arity →
      NeverStuck rc.front.source (0, ns) ∧ ReturnsCanon rc.front.src ns := by
  obtain ⟨hokL, hc, root, res, hroot, hres, hsr0⟩ :=
    groundShapeCheckSrcA_sound (k := inp.kernel) hgs
  have hok : GroundOkS.{u} inp.kernel.acc rc.front.src
      (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) (rc.front.view 0)
      claim.target claim.abi := hokL.toS
  refine ⟨hok, fun ns hns => ?_⟩
  have hlen : ns.length = arityOf rc.front.src root := by
    obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
    have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hns]
    unfold Abi.arity
    rw [hparams, hrr]
    simp
  have hsr : shapeRootB rc.front.src sc root ns.length res = true := by rw [hlen]; exact hsr0
  exact ⟨shipped_rc_neverStuck_of_groundShapeS hok hc hroot hres hsr,
    returnsCanon_of_shapeT hc hroot hres hsr⟩

/-- `groundShapeCheckA`'s acceptance on the immortal / zero-RC artifact, as
`rcFrontA_object_facts`. -/
theorem zeroA_object_facts {inp : Recheck.Input} {c : Recheck.Cert} {a : Recheck.Artifact}
    {sc : SrcShape.Cert} {claim : Claim}
    (hgs : groundShapeCheckA inp c a sc claim.target = .ok claim.abi) :
    GroundOkS.{u} inp.kernel.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
      (a.front.view 0) claim.target claim.abi ∧
    ∀ ns : List Nat, ns.length = claim.abi.arity →
      NeverStuck a.front.source (0, ns) ∧ ReturnsCanon a.src ns := by
  obtain ⟨hokL, hc, root, res, hroot, hres, hsr0⟩ :=
    groundShapeCheckSrcA_sound (k := inp.kernel) hgs
  have hok : GroundOkS.{u} inp.kernel.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
      (a.front.view 0) claim.target claim.abi := hokL.toS
  refine ⟨hok, fun ns hns => ?_⟩
  have hlen : ns.length = arityOf a.src root := by
    obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
    have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hns]
    unfold Abi.arity
    rw [hparams, hrr]
    simp
  have hsr : shapeRootB a.src sc root ns.length res = true := by rw [hlen]; exact hsr0
  exact ⟨shipped_neverStuck_of_groundShapeS hok hc hroot hres hsr,
    returnsCanon_of_shapeT hc hroot hres hsr⟩

/-! ## The objects -/

/-- **A grounded trap-allowing scalar object, plain RC, `--opt`**: `checkArtifactGroundedT`
accepted the optimized replay's artifact under the claim's target at the claim's ABI. On every
covered input of the claim's arity, every value the linked object returns is an answer that
agrees with the kernel's meaning of the target applied to the inputs, and the object is stuck at
no clock (it may trap, fail for a resource, or run out of clock). -/
theorem checkArtifactGroundedT_rcOpt_object_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (hrun : Recheck.OptReplay.runOptRc cfg inp.program c = .ok a)
    {rcert : Recheck.RouteCert} (hrc : rcert = .rcOpt c)
    {sc : SrcShape.Cert} {claim : Claim}
    (hg : Check.groundedFor true cfg inp .plainRc claim.target .plain rcert
      a.toRecheckArtifact sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c.rc (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  have hgs := checkArtifactGroundedT_rcOpt_route hrun hrc hg
  obtain ⟨hok, hfacts⟩ := rcFrontA_object_facts.{u} (rc := ⟨a.front, a.backend, a.roots, cfg.isa⟩) hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.OptReplay.runOpt_rc_refines hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := a.front.view) hok (viewNat_treeViewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-- **A grounded trap-allowing scalar object, plain RC without `--opt`** (`--no-opt
--equations`): as `checkArtifactGroundedT_rcOpt_object_sound`, for the RC replay's object. -/
theorem checkArtifactGroundedT_rc_object_sound {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg inp.program c = .ok rc)
    {rcert : Recheck.RouteCert} (hrc : rcert = .rc c)
    {art : Recheck.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Check.groundedFor true cfg inp .plainRc claim.target .plain rcert art sc =
      .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → rc.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (rc.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (rc.linked D) (0, ns) k ≠ .stuck) := by
  have hgs := checkArtifactGroundedT_rc_route hrun hrc hg
  obtain ⟨hok, hfacts⟩ := rcFrontA_object_facts.{u} hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.RcReplay.object_refinesUnified hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := rc.front.view) hok (viewNat_treeViewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-- **A grounded trap-allowing scalar object, immortal / zero-RC, `--opt`**:
`Check.groundedFor true` accepted the optimized replay's artifact. As
`checkArtifactGroundedT_rcOpt_object_sound`. -/
theorem checkArtifactGroundedT_opt_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (hrun : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {inp : Recheck.Input} {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {rcert : Recheck.RouteCert} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Check.groundedFor true cfg inp policy claim.target .plain rcert
      a.toRecheckArtifact sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c.base (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  obtain ⟨cert, hgs⟩ := checkArtifactGroundedT_zero_route hpol hg
  obtain ⟨hok, hfacts⟩ := zeroA_object_facts.{u} hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.OptReplay.runOpt_refines hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := a.front.view) hok (viewNat_viewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-- **A grounded trap-allowing scalar object, immortal / zero-RC without `--opt`**
(`--no-opt --equations`): `Check.groundedFor true` accepted the replay's artifact. -/
theorem checkArtifactGroundedT_zero_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {a : Recheck.Artifact} (hrun : Recheck.run cfg P c = .ok a)
    {inp : Recheck.Input} {policy : CompilePolicy} (hpol : policy = .immortal ∨ policy = .zeroRc)
    {rcert : Recheck.RouteCert} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Check.groundedFor true cfg inp policy claim.target .plain rcert a sc =
      .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  obtain ⟨cert, hgs⟩ := checkArtifactGroundedT_zero_route hpol hg
  obtain ⟨hok, hfacts⟩ := zeroA_object_facts.{u} hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.object_refines hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := a.front.view) hok (viewNat_viewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-- `checkGroundReplayTWith` on a zero-RC / immortal replay is `trapFreeZ`. -/
theorem checkGroundReplayTWith_zero {record : ByteArray} {thm : Ixon.Address}
    {inp : Recheck.Input} {c : Recheck.Cert} {a : Recheck.Artifact} {target : Ixon.Address}
    {sc : SrcShape.Cert} {abi : Abi}
    (h : Compile.checkGroundReplayTWith record thm inp (.zero c a) .plain target sc = .ok abi) :
    trapFreeZ record thm inp c a sc target = .ok abi := by
  unfold Compile.checkGroundReplayTWith at h
  cases h' : trapFreeZ record thm inp c a sc target with
  | ok abi' => simp only [h', Except.ok.injEq] at h; rw [h]
  | error e => simp [h'] at h

/-- `checkGroundReplayTWith` on a plain-RC replay is `trapFreeRcF` on its front. -/
theorem checkGroundReplayTWith_rc {record : ByteArray} {thm : Ixon.Address}
    {inp : Recheck.Input} {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    {art : Recheck.Artifact} {target : Ixon.Address} {sc : SrcShape.Cert} {abi : Abi}
    (h : Compile.checkGroundReplayTWith record thm inp (.plain c rc art) .plain target sc =
      .ok abi) :
    trapFreeRcF record thm inp c rc.front sc target = .ok abi := by
  unfold Compile.checkGroundReplayTWith at h
  cases h' : trapFreeRcF record thm inp c rc.front sc target with
  | ok abi' => simp only [h', Except.ok.injEq] at h; rw [h]
  | error e => simp [h'] at h

/-- **A grounded trap-allowing scalar object on the replay, immortal / zero-RC** (`--no-opt`, no
sidecar): `Compile.checkGroundReplayT` accepted the zero-RC replay. -/
theorem checkGroundReplayT_zero_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.Cert} {a : Recheck.Artifact} (hrun : Recheck.run cfg P c = .ok a)
    {inp : Recheck.Input} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Compile.checkGroundReplayT inp (.zero c a) .plain claim.target sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → a.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (a.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  have hgs : groundShapeCheckA inp c a sc claim.target = .ok claim.abi := by
    have hg' : Compile.checkGroundReplayTWith arrayLtRecord arrayLtThm inp (.zero c a) .plain
        claim.target sc = .ok claim.abi := hg
    exact trapFreeZ_A (checkGroundReplayTWith_zero hg')
  obtain ⟨hok, hfacts⟩ := zeroA_object_facts.{u} hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.object_refines hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := a.front.view) hok (viewNat_viewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-- **A grounded trap-allowing scalar object on the replay, plain RC** (`--no-opt`, no
sidecar): `Compile.checkGroundReplayT` accepted the RC replay. -/
theorem checkGroundReplayT_rc_object_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {sc : SrcShape.Cert} {claim : Claim}
    (hg : Compile.checkGroundReplayT inp (.plain c rc art) .plain claim.target sc = .ok claim.abi)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∀ ns : List Nat, ns.length = claim.abi.arity → rc.front.Covered c (0, ns) →
      (∀ k o, Sem.Lang.run (rc.linked D) (0, ns) k = .ok (some o) →
        ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim inp.kernel.acc ns answer) ∧
      (∀ k, Sem.Lang.run (rc.linked D) (0, ns) k ≠ .stuck) := by
  have hgs : groundShapeCheckRcFrontA inp c rc.front sc claim.target = .ok claim.abi := by
    have hg' : Compile.checkGroundReplayTWith arrayLtRecord arrayLtThm inp (.plain c rc art)
        .plain claim.target sc = .ok claim.abi := hg
    exact trapFreeRcF_A (checkGroundReplayTWith_rc hg')
  obtain ⟨hok, hfacts⟩ := rcFrontA_object_facts.{u} hgs
  intro ns hns hi
  obtain ⟨hp, hcanon⟩ := hfacts ns hns
  have href := Recheck.RcReplay.object_refinesUnified hrun D hD
  refine ⟨fun k o hw => ?_, not_stuck_of_refinesOn href hi hp⟩
  obtain ⟨k', v, hv, hview⟩ := value_of_refinesOn_neverStuck href hi hp hw
  exact agrees_of_srcPlainEvalS (view := rc.front.view) hok (viewNat_treeViewOf _ _ 0) hns hcanon
    ⟨k', v, hv, hview⟩

/-! ## Axiom pins -/

/-- info: 'IxCC.Correct.checkArtifactGroundedT_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_rc_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_opt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_opt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedT_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedT_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplayT_zero_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayT_zero_object_sound

/-- info: 'IxCC.Correct.checkGroundReplayT_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayT_rc_object_sound

end IxCC.Correct
