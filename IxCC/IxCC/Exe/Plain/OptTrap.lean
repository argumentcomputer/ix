import IxCC.Exe.Plain.Trap
import IxCC.VerifySound

/-!
# Optimised plain executables whose source may trap (`IxCC.Exe.Plain.OptTrap`)

`IxCC.Exe.Plain.Trap` states what a plain executable does when its source traps (it reports the
trap; the only escape left is a stuck source), for the executables `Recheck.run` and
`Recheck.RcReplay.runUnified` replay. This module states the same for the executables built with
`--opt`, which `Recheck.OptReplay.runOpt` (immortal and zero-RC) and `Recheck.OptReplay.runOptRc`
(plain RC) replay: the certified `Lir.Opt.run` pipeline, then the certificate's optimised program
checked against it by the proved validator (`checkOptCert`: `Lir.Opt.checkProgramWithPlan` with the
certificate's plan, or `Lir.Opt.validateCert`, which infers the plan, when the certificate carries
none, as the pointer-tag unswitching producer `Lir.Opt.TagUnswitch` leaves it).

* `Opt.plain_exe_trailer_soundT`, `RcOpt.plain_exe_trailer_soundT`: every finite trace of any
  `ExecAgree` image (a shipped file passing `checkTrailer`) satisfies `PlainExeOutcomeT` with
  `SourceTraps` reported and `SourceStuck` the only escape.
* `Opt.stuck_of_objStuck`, `RcOpt.stuck_of_objStuck`, `Opt.plain_exe_keptT`,
  `RcOpt.plain_exe_keptT`: the `Kept` escape is the stuck source only.

They are read from the replays' refinements of the viewed source by the object
(`Recheck.OptReplay.runOpt_refines_at`, `runOpt_rc_refines_at`), exactly as `Trap`'s theorems are
read from `Recheck.object_refines_at`. New theorems only; nothing existing changes (IxMP lane R,
E6). -/

set_option autoImplicit false

namespace IxCC.Exe.Plain

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Sem (Result Obs Lang)

/-! ## The outcome on a shipped image -/

/-- **Optimised plain executable trailer theorem, traps reported** (immortal and zero-RC
`--opt`): every finite trace of an `ExecAgree` image satisfies `PlainExeOutcomeT`. -/
theorem Opt.plain_exe_trailer_soundT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcomeT (srcPlainEval a.front.src a.front.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params =
      inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.base (0, ns) :=
        opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.OptReplay.runOpt_refines_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c.base (0, ns) :=
        opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_refines_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c.base (0, ns) :=
        opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_refines_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-- **Optimised plain executable trailer theorem, traps reported** (plain-RC `--opt`). -/
theorem RcOpt.plain_exe_trailer_soundT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcomeT (srcPlainEval a.front.src a.front.checked a.front.view)
      (SourceTraps a.front.source) (SourceStuck a.front.source)
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec
      (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params =
      inp.arity := by
    rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exeT hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.rc (0, ns) :=
        rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact srcPlainEval_or_stuck (Recheck.OptReplay.runOpt_rc_refines_at h D hD site hR) hcov hrun)
    (fun ns D site k hlen hD hR hst => by
      have hcov : a.front.Covered c.rc (0, ns) :=
        rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_refines_at h D hD site hR).stuck_of_stuck hcov hst)
    (fun ns D site k hlen hD hR htr => by
      have hcov : a.front.Covered c.rc (0, ns) :=
        rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_refines_at h D hD site hR).trap_or_stuck_of_trap hcov htr)
    hs

/-! ## `Kept`: the stuck source is the only escape -/

/-- A stuck object call at the root has a stuck source (immortal and zero-RC `--opt`). -/
theorem Opt.stuck_of_objStuck {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result
      ns .stuck) :
    SourceStuck a.front.source ns := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params =
      inp.arity := by
    rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } :=
    Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k =
      .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.base (0, ns) :=
    opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact (Recheck.OptReplay.runOpt_refines_at h Drv (hts ▸ hD) site (hts ▸ hR)).stuck_of_stuck
    hcov hcall

/-- A stuck object call at the root has a stuck source (plain-RC `--opt`). -/
theorem RcOpt.stuck_of_objStuck {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result
      ns .stuck) :
    SourceStuck a.front.source ns := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec
      (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params =
      inp.arity := by
    rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } :=
    Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k =
      .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.rc (0, ns) :=
    rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact (Recheck.OptReplay.runOpt_rc_refines_at h Drv (hts ▸ hD) site (hts ▸ hR)).stuck_of_stuck
    hcov hcall

/-- **`Kept`, traps reported** (immortal and zero-RC `--opt`): no byte outside the file's
zero-filled segments changes, unless the arguments parsed and the source is stuck on them. -/
theorem Opt.plain_exe_keptT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr →
      t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ SourceStuck a.front.source ns ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with
    hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp,
      Opt.stuck_of_objStuck h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **`Kept`, traps reported** (plain-RC `--opt`). -/
theorem RcOpt.plain_exe_keptT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr →
      t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ SourceStuck a.front.source ns ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec
      (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with
    hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp,
      RcOpt.stuck_of_objStuck h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-! ## Zero-escape shipped-file soundness for the shape-level verifier (`IxCC.verifyExeBytesShapeChecked`)

Connects `IxCC.verifyExeBytesShapeChecked` directly to the shipped trailered x86-64
executable semantics (`PlainExeOutcome`, `PlainExeOutcomeT`, `¬ Unspecified`, and
unconditional `Kept`) across ALL FOUR certified compilation routes (zero-RC/immortal,
zero-RC/immortal `--opt`, plain-RC, plain-RC `--opt`) and BOTH `SrcShape` disciplines
(`.scalar` and `.array`), while keeping `IxCC.Cli` free of `Kept.lean`/`TrailerProof.lean`. -/

private theorem plainExeOutcomeT_mono {srcEval : List Nat → Option Obs → Prop}
    {traps g g' : List Nat → Prop} {arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (hg : ∀ ns, ns.length = arity → g ns → g' ns)
    (h : PlainExeOutcomeT srcEval traps g arity result D args σ) :
    PlainExeOutcomeT srcEval traps g' arity result D args σ := by
  rcases h with h | h
  · exact .inl (Progress.plainExeOutcome_mono hg h)
  · exact .inr h

private theorem arity_eq_of_build_head {a : Recheck.Artifact} {layout : Layout}
    {inpExe : X86.Exe.Input} {ce : X86.Exe.Certified inpExe} {arity : Nat}
    (hb : Exe.build a layout = .ok ⟨inpExe, ce⟩)
    (hroot : ∃ r, a.roots.head? = some r ∧ r.params = arity) :
    inpExe.arity = arity := by
  obtain ⟨r', hf, hinp⟩ := build_spec hb
  obtain ⟨hhead', -, -, -⟩ := fragment_spec hf
  obtain ⟨r, hhead, hpar⟩ := hroot
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead)
  subst hrEq
  rw [hinp, hpar]

/-- Exact source evaluation relation of a `VerifiedReplay` (`srcPlainEval` against
its route-specific front and view: immortal `viewOf` on `.zero`/`.opt`, RC `treeViewOf`
on `.plainRc`/`.rcOpt`). -/
def _root_.IxCC.Exe.Cert.VerifiedReplay.srcPlainEval :
    Exe.Cert.VerifiedReplay → List Nat → Option Obs → Prop
  | .zero _ a => IxCC.Exe.Plain.srcPlainEval a.src a.checked a.front.view
  | .opt _ a => IxCC.Exe.Plain.srcPlainEval a.front.src a.front.checked a.front.view
  | .plainRc _ rcArt _ => IxCC.Exe.Plain.srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view
  | .rcOpt _ rcOptArt => IxCC.Exe.Plain.srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view
  | .bigNat _ _ _ => fun _ _ => False

/-- Exact source trap relation of a `VerifiedReplay` (`SourceTraps` against its
route-specific viewed source). -/
def _root_.IxCC.Exe.Cert.VerifiedReplay.srcTraps :
    Exe.Cert.VerifiedReplay → List Nat → Prop
  | .zero _ a => SourceTraps a.front.source
  | .opt _ a => SourceTraps a.front.source
  | .plainRc _ rcArt _ => SourceTraps rcArt.front.source
  | .rcOpt _ rcOptArt => SourceTraps rcOptArt.front.source
  | .bigNat _ _ _ => fun _ => False

/-- **End-to-end zero-escape shipped-file soundness for the shape-level verifier (`IxCC.verifyExeBytesShapeChecked`)**:
when `IxCC.verifyExeBytesShapeChecked` accepts a trailered `.ix.cert` plain executable
(`exeBytes`, Mode `0x01` or `0x02`), establishes directly on the shipped file's mapped
executable image `exeBytes.extract 0 (alignUp ce.bytes.size 0x1000)` across ALL FOUR
certified routes (zero-RC/immortal, zero-RC/immortal `--opt`, plain-RC, plain-RC `--opt`):
1. `KF-4` + `SP-0` + `N5` kernel admission, `DefAsserts`, `TypedReplayValid`,
   `ReplayShapeOk`, and hardened `.ix.cert` trailer binding;
2. On `.scalar` (`SrcShape.certOk`): `PlainExeOutcome rep.srcPlainEval (fun _ => False)`
   (bound directly to `rep.srcPlainEval` with zero `goesWrong` escape), `¬ Unspecified`,
   and unconditional `Kept` (no escape disjunct);
3. On `.array` (`SrcShape.certOkT`): `PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False)`
   (bound directly to `rep.srcPlainEval`/`rep.srcTraps`, traps honestly reported, zero stuck
   escape), `¬ Unspecified`, and unconditional `Kept`.
Stated at any kernel `limits`. -/
theorem verifyExeBytesShapeChecked_plain_trailer_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {g : ShapeCheckedVerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : IxCC.verifyExeBytesShapeChecked exeBytes extEnv? extEq? limits = .ok g)
    (hkind : g.verified.exeKind = .plain) :
    ∃ (payloadBytes : ByteArray) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp g.verified.claim.target tc limits)
      (rep : Exe.Cert.VerifiedReplay) (inpExe : X86.Exe.Input) (ce : X86.Exe.Certified inpExe),
      let cfg : Recheck.Config := Recheck.Config.forInput { names := g.verified.rootNames } inp
      Exe.Cert.TypedReplayValid cfg inp.program g.verified.claim.policy certText {} rep ∧
      ReplayShapeOk g.verified.claim.abiArity g.shapeMode g.shapeCert rep ∧
      Exe.Cert.checkCertDefAsserts cfg inp g.verified.claim.policy certText {} = true ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.build rep.toRecheckArtifact g.verified.layout = .ok ⟨inpExe, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded (Certified.checked ce) args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (g.shapeMode = .scalar →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcome rep.srcPlainEval (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr)) ∧
          (g.shapeMode = .array →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr))) := by
  obtain ⟨-, -, inp0, certText0, rep, htyped, hshOk, -, -⟩ := verifyExeBytesShapeChecked_sound_at h
  obtain ⟨payloadBytes, _, _, _, certText, inp, tc, cl, expectedCore,
    htvalid, hrootParams, -, -, -, -, -, -, -, hacc, hrest, hmod, -, hass, -, hchk, -, -, -, -,
    -, -, -, hPlain, -⟩ := Exe.Cert.verifyExeBytesTyped_sound_at htyped
  obtain ⟨inpExe, ce, hb, hceEq⟩ := hPlain hkind
  subst hceEq
  have harity : inpExe.arity = g.verified.claim.abiArity := arity_eq_of_build_head hb hrootParams
  have hag := execAgree_trailer hchk
  cases rep with
  | zero cert a =>
    have htvalid0 := htvalid
    obtain ⟨-, -, hrun⟩ := htvalid
    have hshOk0 := hshOk
    obtain ⟨hroots, hsc, hscT⟩ := hshOk
    refine ⟨payloadBytes, certText, inp, tc, cl, .zero cert a, inpExe, ce,
      htvalid0, hshOk0, hass, hacc, hrest, hmod, hb, hchk,
      fun {args} hargs {s_core s_img} hload habNH heq => ?_⟩
    constructor
    · intro hmode
      have hnw : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ a.front.GoesWrong (0, ns) :=
        fun ns hlen => Progress.not_goesWrong_iff.2
          (front_neverWrong_of_rootsOk (f := a.front) (hsc hmode) ((hlen.trans harity) ▸ hroots))
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcome (srcPlainEval a.src a.checked a.front.view) (fun _ => False)
            inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => Progress.plainExeOutcome_mono hnw
          (plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcome.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases plain_exe_kept hrun hb hag hargs hload habNH heq hr with hk | ⟨hlen, ns, hp, hgw, -⟩
        · exact hk
        · exact absurd hgw (hnw ns ((parseArgsList_ok_length hp).trans hlen))
    · intro hmode
      have hns : ∀ ns : List Nat, ns.length = inpExe.arity → SourceStuck a.front.source ns → False :=
        fun ns hlen ⟨k, hk⟩ =>
          front_neverStuck_of_rootsOk (f := a.front) (hscT hmode) ((hlen.trans harity) ▸ hroots) k hk
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcomeT (srcPlainEval a.src a.checked a.front.view) (SourceTraps a.front.source)
            (fun _ => False) inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => plainExeOutcomeT_mono hns
          (plain_exe_trailer_soundT hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcomeT.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases plain_exe_keptT hrun hb hag hargs hload habNH heq hr with hk | ⟨hlen, ns, hp, hst, -⟩
        · exact hk
        · exact absurd hst (hns ns ((parseArgsList_ok_length hp).trans hlen))
  | opt cert optArt =>
    have htvalid0 := htvalid
    obtain ⟨-, -, hrun⟩ := htvalid
    have hshOk0 := hshOk
    obtain ⟨hroots, hsc, hscT⟩ := hshOk
    refine ⟨payloadBytes, certText, inp, tc, cl, .opt cert optArt, inpExe, ce,
      htvalid0, hshOk0, hass, hacc, hrest, hmod, hb, hchk,
      fun {args} hargs {s_core s_img} hload habNH heq => ?_⟩
    constructor
    · intro hmode
      have hnw : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ optArt.front.GoesWrong (0, ns) :=
        fun ns hlen => Progress.not_goesWrong_iff.2
          (front_neverWrong_of_rootsOk (f := optArt.front) (hsc hmode) ((hlen.trans harity) ▸ hroots))
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcome (srcPlainEval optArt.front.src optArt.front.checked optArt.front.view)
            (fun _ => False) inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => Progress.plainExeOutcome_mono hnw
          (Opt.plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcome.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases Opt.plain_exe_kept hrun hb hag hargs hload habNH heq hr with hk | ⟨hlen, ns, hp, hgw, -⟩
        · exact hk
        · exact absurd hgw (hnw ns ((parseArgsList_ok_length hp).trans hlen))
    · intro hmode
      have hns : ∀ ns : List Nat, ns.length = inpExe.arity → SourceStuck optArt.front.source ns → False :=
        fun ns hlen ⟨k, hk⟩ =>
          front_neverStuck_of_rootsOk (f := optArt.front) (hscT hmode) ((hlen.trans harity) ▸ hroots) k hk
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcomeT (srcPlainEval optArt.front.src optArt.front.checked optArt.front.view)
            (SourceTraps optArt.front.source) (fun _ => False)
            inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => plainExeOutcomeT_mono hns
          (Opt.plain_exe_trailer_soundT hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcomeT.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases Opt.plain_exe_keptT hrun hb hag hargs hload habNH heq hr with hk | ⟨hlen, ns, hp, hst, -⟩
        · exact hk
        · exact absurd hst (hns ns ((parseArgsList_ok_length hp).trans hlen))
  | plainRc cert rcArt a =>
    have htvalid0 := htvalid
    obtain ⟨-, -, hrun, hto⟩ := htvalid
    have hshOk0 := hshOk
    obtain ⟨hroots, hsc, hscT⟩ := hshOk
    refine ⟨payloadBytes, certText, inp, tc, cl, .plainRc cert rcArt a, inpExe, ce,
      htvalid0, hshOk0, hass, hacc, hrest, hmod, hb, hchk,
      fun {args} hargs {s_core s_img} hload habNH heq => ?_⟩
    constructor
    · intro hmode
      have hnw : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ rcArt.front.GoesWrong (0, ns) :=
        fun ns hlen => Progress.rc_not_goesWrong_iff.2
          (rcFront_neverWrong_of_plainRootOk (f := rcArt.front) (hsc hmode)
            ((hlen.trans harity) ▸ hroots))
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcome (srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view)
            (fun _ => False) inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => Progress.plainExeOutcome_mono hnw
          (Rc.plain_exe_trailer_sound hrun hto hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcome.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases Rc.plain_exe_kept hrun hto hb hag hargs hload habNH heq hr with
            hk | ⟨hlen, ns, hp, hgw, -⟩
        · exact hk
        · exact absurd hgw (hnw ns ((parseArgsList_ok_length hp).trans hlen))
    · intro hmode
      have hns : ∀ ns : List Nat, ns.length = inpExe.arity → SourceStuck rcArt.front.source ns → False :=
        fun ns hlen ⟨k, hk⟩ =>
          rcFront_neverStuck_of_plainRootOk (f := rcArt.front) (hscT hmode)
            ((hlen.trans harity) ▸ hroots) k hk
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcomeT (srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view)
            (SourceTraps rcArt.front.source) (fun _ => False)
            inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => plainExeOutcomeT_mono hns
          (Rc.plain_exe_trailer_soundT hrun hto hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcomeT.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases Rc.plain_exe_keptT hrun hto hb hag hargs hload habNH heq hr with
            hk | ⟨hlen, ns, hp, hst, -⟩
        · exact hk
        · exact absurd hst (hns ns ((parseArgsList_ok_length hp).trans hlen))
  | rcOpt cert rcOptArt =>
    have htvalid0 := htvalid
    obtain ⟨-, -, hrun⟩ := htvalid
    have hshOk0 := hshOk
    obtain ⟨hroots, hsc, hscT⟩ := hshOk
    refine ⟨payloadBytes, certText, inp, tc, cl, .rcOpt cert rcOptArt, inpExe, ce,
      htvalid0, hshOk0, hass, hacc, hrest, hmod, hb, hchk,
      fun {args} hargs {s_core s_img} hload habNH heq => ?_⟩
    constructor
    · intro hmode
      have hnw : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ rcOptArt.front.GoesWrong (0, ns) :=
        fun ns hlen => Progress.rc_not_goesWrong_iff.2
          (rcFront_neverWrong_of_plainRootOk (f := rcOptArt.front) (hsc hmode)
            ((hlen.trans harity) ▸ hroots))
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcome (srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view)
            (fun _ => False) inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => Progress.plainExeOutcome_mono hnw
          (RcOpt.plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcome.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases RcOpt.plain_exe_kept hrun hb hag hargs hload habNH heq hr with
            hk | ⟨hlen, ns, hp, hgw, -⟩
        · exact hk
        · exact absurd hgw (hnw ns ((parseArgsList_ok_length hp).trans hlen))
    · intro hmode
      have hns : ∀ ns : List Nat, ns.length = inpExe.arity →
          SourceStuck rcOptArt.front.source ns → False :=
        fun ns hlen ⟨k, hk⟩ =>
          rcFront_neverStuck_of_plainRootOk (f := rcOptArt.front) (hscT hmode)
            ((hlen.trans harity) ▸ hroots) k hk
      have htr : ∀ {σ : List Sys},
          Trace (exeBytes.extract 0 (alignUp ce.bytes.size certPageSize)) s_img σ →
          PlainExeOutcomeT (srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view)
            (SourceTraps rcOptArt.front.source) (fun _ => False)
            inpExe.arity inpExe.result (fileBase + ce.plan.placement.dataOffset) args σ :=
        fun hσ => plainExeOutcomeT_mono hns
          (RcOpt.plain_exe_trailer_soundT hrun hb hag hargs hload habNH heq hσ)
      refine ⟨htr, fun hr => ⟨fun hu => ?_, ?_⟩⟩
      · obtain ⟨-, -, -, hfalse, -⟩ :=
          PlainExeOutcomeT.goesWrong_of_other (htr (Run.other_of_unspecified hr hu 0))
        exact hfalse
      · rcases RcOpt.plain_exe_keptT hrun hb hag hargs hload habNH heq hr with
            hk | ⟨hlen, ns, hp, hst, -⟩
        · exact hk
        · exact absurd hst (hns ns ((parseArgsList_ok_length hp).trans hlen))
  | bigNat _ _ _ =>
    exact hshOk.elim

/-- **End-to-end zero-escape shipped-file soundness for the shape-level verifier (`IxCC.verifyExeBytesShapeChecked`)**:
when `IxCC.verifyExeBytesShapeChecked` accepts a trailered `.ix.cert` plain executable
(`exeBytes`, Mode `0x01` or `0x02`), establishes directly on the shipped file's mapped
executable image `exeBytes.extract 0 (alignUp ce.bytes.size 0x1000)` across ALL FOUR
certified routes (zero-RC/immortal, zero-RC/immortal `--opt`, plain-RC, plain-RC `--opt`):
1. `KF-4` + `SP-0` + `N5` kernel admission, `DefAsserts`, `TypedReplayValid`,
   `ReplayShapeOk`, and hardened `.ix.cert` trailer binding;
2. On `.scalar` (`SrcShape.certOk`): `PlainExeOutcome rep.srcPlainEval (fun _ => False)`
   (bound directly to `rep.srcPlainEval` with zero `goesWrong` escape), `¬ Unspecified`,
   and unconditional `Kept` (no escape disjunct);
3. On `.array` (`SrcShape.certOkT`): `PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False)`
   (bound directly to `rep.srcPlainEval`/`rep.srcTraps`, traps honestly reported, zero stuck
   escape), `¬ Unspecified`, and unconditional `Kept`.
The `defaultLimits` instance of `verifyExeBytesShapeChecked_plain_trailer_sound_at`. -/
theorem verifyExeBytesShapeChecked_plain_trailer_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {g : ShapeCheckedVerifiedExe}
    (h : IxCC.verifyExeBytesShapeChecked exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok g)
    (hkind : g.verified.exeKind = .plain) :
    ∃ (payloadBytes : ByteArray) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp g.verified.claim.target tc Src.KernelFront.defaultLimits)
      (rep : Exe.Cert.VerifiedReplay) (inpExe : X86.Exe.Input) (ce : X86.Exe.Certified inpExe),
      let cfg : Recheck.Config := Recheck.Config.forInput { names := g.verified.rootNames } inp
      Exe.Cert.TypedReplayValid cfg inp.program g.verified.claim.policy certText {} rep ∧
      ReplayShapeOk g.verified.claim.abiArity g.shapeMode g.shapeCert rep ∧
      Exe.Cert.checkCertDefAsserts cfg inp g.verified.claim.policy certText {} = true ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.build rep.toRecheckArtifact g.verified.layout = .ok ⟨inpExe, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded (Certified.checked ce) args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (g.shapeMode = .scalar →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcome rep.srcPlainEval (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr)) ∧
          (g.shapeMode = .array →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr))) :=
  verifyExeBytesShapeChecked_plain_trailer_sound_at h hkind

/-- **Anti-downgrade zero-escape shipped-file soundness (`verifyExeBytesCertified`)**:
whenever `IxCC.verifyExeBytesCertified` accepts a plain `.ix.cert` executable and EITHER
`minLevel ≠ .replayOnly` OR the embedded `CertLevel` is non-`replayOnly` (anti-downgrade:
even when called with `minLevel = .replayOnly` and an arbitrary `bigNatTrust`), establishes
the full zero-escape shipped-file theorem (`verifyExeBytesShapeChecked_plain_trailer_sound`)
across all 4 certified routes (`.zero`, `.opt`, `.plainRc`, `.rcOpt`) and both shape modes
(`.scalar` `PlainExeOutcome`, `.array` `PlainExeOutcomeT`).
Stated at any kernel `limits`. -/
theorem verifyExeBytesCertified_plain_trailer_sound_at
    {minLevel : X86.Exe.Cert.CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {bigNatTrust : Exe.Cert.BigNatTrust}
    {c : CertifiedVerifiedExe}
    {limits : Ix.Kernel.Admission.Limits}
    (h : IxCC.verifyExeBytesCertified minLevel exeBytes extEnv? extEq?
      limits bigNatTrust = .ok c)
    (hlevel : minLevel ≠ .replayOnly ∨ c.verified.certLevel ≠ .replayOnly)
    (hkind : c.verified.exeKind = .plain) :
    ∃ (g : ShapeCheckedVerifiedExe) (payloadBytes : ByteArray) (certText : String)
      (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp c.verified.claim.target tc limits)
      (rep : Exe.Cert.VerifiedReplay) (inpExe : X86.Exe.Input) (ce : X86.Exe.Certified inpExe),
      g.verified = c.verified ∧
      c.shape? = some (g.shapeMode, g.shapeCert) ∧
      let cfg : Recheck.Config := Recheck.Config.forInput { names := c.verified.rootNames } inp
      Exe.Cert.TypedReplayValid cfg inp.program c.verified.claim.policy certText {} rep ∧
      ReplayShapeOk c.verified.claim.abiArity g.shapeMode g.shapeCert rep ∧
      Exe.Cert.checkCertDefAsserts cfg inp c.verified.claim.policy certText {} = true ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.build rep.toRecheckArtifact c.verified.layout = .ok ⟨inpExe, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded (Certified.checked ce) args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (g.shapeMode = .scalar →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcome rep.srcPlainEval (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr)) ∧
          (g.shapeMode = .array →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr))) := by
  obtain ⟨henf, -, -, -, -, hnonReplay, -⟩ := verifyExeBytesCertified_sound_at h
  have hne : c.enforcedLevel ≠ .replayOnly := by
    rw [henf]
    exact (X86.Exe.Cert.CertLevel.max_ne_replayOnly_iff minLevel c.verified.certLevel).2 hlevel
  obtain ⟨g, hg, hgEq, hshEq⟩ := hnonReplay hne
  have hplain := verifyExeBytesShapeChecked_plain_trailer_sound_at hg (hgEq.symm ▸ hkind)
  rw [hgEq] at hplain
  obtain ⟨payloadBytes, certText, inp, tc, cl, rep, inpExe, ce, hrest⟩ := hplain
  exact ⟨g, payloadBytes, certText, inp, tc, cl, rep, inpExe, ce, hgEq, hshEq, hrest⟩

/-- **Anti-downgrade zero-escape shipped-file soundness (`verifyExeBytesCertified`)**:
whenever `IxCC.verifyExeBytesCertified` accepts a plain `.ix.cert` executable and EITHER
`minLevel ≠ .replayOnly` OR the embedded `CertLevel` is non-`replayOnly` (anti-downgrade:
even when called with `minLevel = .replayOnly` and an arbitrary `bigNatTrust`), establishes
the full zero-escape shipped-file theorem (`verifyExeBytesShapeChecked_plain_trailer_sound`)
across all 4 certified routes (`.zero`, `.opt`, `.plainRc`, `.rcOpt`) and both shape modes
(`.scalar` `PlainExeOutcome`, `.array` `PlainExeOutcomeT`).
The `defaultLimits` instance of `verifyExeBytesCertified_plain_trailer_sound_at`. -/
theorem verifyExeBytesCertified_plain_trailer_sound
    {minLevel : X86.Exe.Cert.CertLevel} {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {bigNatTrust : Exe.Cert.BigNatTrust}
    {c : CertifiedVerifiedExe}
    (h : IxCC.verifyExeBytesCertified minLevel exeBytes extEnv? extEq?
      Src.KernelFront.defaultLimits bigNatTrust = .ok c)
    (hlevel : minLevel ≠ .replayOnly ∨ c.verified.certLevel ≠ .replayOnly)
    (hkind : c.verified.exeKind = .plain) :
    ∃ (g : ShapeCheckedVerifiedExe) (payloadBytes : ByteArray) (certText : String)
      (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp c.verified.claim.target tc Src.KernelFront.defaultLimits)
      (rep : Exe.Cert.VerifiedReplay) (inpExe : X86.Exe.Input) (ce : X86.Exe.Certified inpExe),
      g.verified = c.verified ∧
      c.shape? = some (g.shapeMode, g.shapeCert) ∧
      let cfg : Recheck.Config := Recheck.Config.forInput { names := c.verified.rootNames } inp
      Exe.Cert.TypedReplayValid cfg inp.program c.verified.claim.policy certText {} rep ∧
      ReplayShapeOk c.verified.claim.abiArity g.shapeMode g.shapeCert rep ∧
      Exe.Cert.checkCertDefAsserts cfg inp c.verified.claim.policy certText {} = true ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.build rep.toRecheckArtifact c.verified.layout = .ok ⟨inpExe, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded (Certified.checked ce) args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (g.shapeMode = .scalar →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcome rep.srcPlainEval (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr)) ∧
          (g.shapeMode = .array →
            (∀ {σ : List Sys}, Trace shippedImg s_img σ →
              PlainExeOutcomeT rep.srcPlainEval rep.srcTraps (fun _ => False) inpExe.arity inpExe.result
                (fileBase + ce.plan.placement.dataOffset) args σ) ∧
            (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
              ¬ Unspecified shippedImg t_img ∧
              ∀ addr, OutsideSegments inpExe.layout.segments addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr))) :=
  verifyExeBytesCertified_plain_trailer_sound_at h hlevel hkind

end IxCC.Exe.Plain
