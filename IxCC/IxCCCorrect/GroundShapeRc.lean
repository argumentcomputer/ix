import IxCCCorrect.VerifySound

/-! # The tier-1 check on the plain-RC route

`tier1CheckRc` is `tier1Check` with the combined check run on a plain-RC artifact
(`groundShapeCheckRc`) and the executable built by `Exe.buildRc`. `tier1CheckRc_sound` has the
conclusion of `tier1Check_sound`: the kernel admits the committed environment and what the checked
core prints agrees with the kernel meaning of the claimed address (`Tier1Stdout`). At a `Nat` or
enumeration root the shape side is the same decision on both routes (`shapeRootB` on the source
program); the view is the plain-RC tree view, which agrees with the immortal view there
(`rc_neverWrong_of_groundShapeR`). -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (CId Program)
open IxCC.Grounding (FoTy)

universe u

/-- What `Exe.buildRc` built: `Exe.build` on the artifact's projection. -/
theorem buildRc_spec {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.buildRc c rc layout = .ok ⟨inp, ce⟩) :
    ∃ a', rc.toRecheckArtifact c = .ok a' ∧ IxCC.Exe.build a' layout = .ok ⟨inp, ce⟩ := by
  unfold IxCC.Exe.buildRc at hb
  simp only [bind, Except.bind] at hb
  cases hto : rc.toRecheckArtifact c with
  | error e => rw [hto] at hb; cases hb
  | ok a' => rw [hto] at hb; exact ⟨a', rfl, hb⟩

/-- The projection of a plain-RC artifact keeps its source and roots. -/
theorem rcToRecheck_src_roots {rc : Recheck.RcReplay.Artifact} {c : Recheck.RcReplay.Cert}
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a') :
    a'.src = rc.front.src ∧ a'.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.selectFor rc.isa rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      exact ⟨rfl, rfl⟩

/-- **The claim's parameter count is the executable's** (plain-RC objects). -/
theorem rc_recheck_arity {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.buildRc c rc layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {acc : Src.KernelFront.Accepted} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOk acc rc.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨a', hto, hb'⟩ := buildRc_spec hb
  obtain ⟨hsrc', hroots'⟩ := rcToRecheck_src_roots hto
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb'
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  rw [hroots'] at hahead
  rw [hsrc'] at hnat
  rw [Recheck.RcReplay.runUnified_roots h, List.head?_eq_getElem?] at hahead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hahead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : rc.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-- **What the plain executable prints agrees with the kernel meaning, with no hypothesis about
the source** (plain-RC objects): the first clause of `Tier1` for the checked core `ce.bytes`,
from the plain-RC combined check. -/
theorem rc_plain_exe_tier1Stdout_shaped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.buildRc c rc layout = .ok ⟨inp', ce⟩) {inp : Recheck.Input}
    {sc : SrcShape.Cert} {claim : Claim}
    (hg : groundShapeCheckRc inp c rc sc claim.target = .ok claim.abi) :
    Tier1Stdout.{u} claim inp.kernel.acc ce.bytes := by
  obtain ⟨hok, hc, root, res, hroot, hres, hs⟩ := groundShapeCheckRc_sound hg
  have harity := rc_recheck_arity h hb hok
  have hlen : ∀ ns : List Nat, ns.length = inp'.arity → ns.length = arityOf rc.front.src root := by
    intro ns hns
    obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
    have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hns, ← harity]
    simp [Abi.arity, hparams, hrr]
  have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
      shapeRootB rc.front.src sc root ns.length res = true := fun ns hns => by
    rw [hlen ns hns]; exact hs
  obtain ⟨a', hto, hb'⟩ := buildRc_spec hb
  exact rc_plain_exe_tier1Stdout h hto hb' hok harity
    (fun ns hns => rc_neverWrong_of_groundShapeR (GroundOkR.of_groundOk hok) hc hroot hres
      (hsr ns hns))
    (fun ns hns => returnsCanon_of_shape hc hroot hres (hsr ns hns))

/-- **The tier-1 check is sound on the plain-RC route**: if ingress accepted the committed
environment at the claim's limits, the plain-RC certificate checker and the executable writer
accepted, and `tier1CheckRc` returned `true`, then the kernel admits the committed environment and
what the checked core prints agrees with the kernel meaning of the claimed address. -/
theorem tier1CheckRc_sound {claim : Claim} {envBytes : ByteArray} {hints : Src.Hints}
    {roots : List String} {inp : Recheck.Input}
    (hin : Recheck.ingressHints envBytes hints roots claim.kernelLimits = .ok inp)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.buildRc c rc layout = .ok ⟨inp', ce⟩) {sc : SrcShape.Cert}
    (hcheck : tier1CheckRc claim inp c rc sc = true) :
    ∃ acc : Src.KernelFront.Accepted,
      Admits claim envBytes acc ∧ Tier1Stdout.{u} claim acc ce.bytes := by
  unfold tier1CheckRc at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨henv, hrole⟩, hg⟩ := hcheck
  cases hgs : groundShapeCheckRc inp c rc sc claim.target with
  | error e => rw [hgs] at hg; cases hg
  | ok abi =>
    rw [hgs] at hg
    have habi : abi = claim.abi := of_decide_eq_true hg
    subst habi
    exact ⟨inp.kernel.acc,
      admits_of_ingressHints hin henv hrole (groundShapeCheckRc_sound hgs).1.target_key,
      rc_plain_exe_tier1Stdout_shaped h hb hgs⟩

end IxCC.Correct

/-- info: 'IxCC.Correct.buildRc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.buildRc_spec

/-- info: 'IxCC.Correct.rcToRecheck_src_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rcToRecheck_src_roots

/-- info: 'IxCC.Correct.rc_recheck_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rc_recheck_arity

/-- info: 'IxCC.Correct.rc_plain_exe_tier1Stdout_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rc_plain_exe_tier1Stdout_shaped

/-- info: 'IxCC.Correct.tier1CheckRc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1CheckRc_sound
