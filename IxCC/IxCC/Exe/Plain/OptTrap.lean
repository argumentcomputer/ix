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

end IxCC.Exe.Plain
