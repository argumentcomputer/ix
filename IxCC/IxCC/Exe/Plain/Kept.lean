import IxCC.Exe.Plain.KeptShell
import IxCC.Exe.Plain.Exe

/-! # Plain Standalone Executable `Kept` (Tier 2) and Shipped-File Trailer Transfer

Re-exports `Exe.Plain.KeptShell` and proves the end-to-end Plain and Machine
executable `Kept` and trailer-transfer theorems. -/

set_option autoImplicit false

namespace IxCC.Exe.Plain

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Sem (Result Obs)
open PB

/-! ## Section 6: End-to-End Plain `Kept` and Trailer-Transfer Theorems -/

private theorem stuck_implies_goesWrong_imm {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

private theorem stuck_implies_goesWrong_rc {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.RcReplay.soundUnified_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

/-- **Plain executable `Kept` theorem** (immortal & zero-RC; works on both the core
`ce.bytes` and any shipped trailered image satisfying `ExecAgree ce.bytes img`). -/
theorem plain_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨_, _, _, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_imm h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **Plain executable `Kept` theorem** (plain-RC via `toRecheckArtifact`). -/
theorem Rc.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_rc h h' hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **Plain executable trailer soundness theorem** (immortal & zero-RC): transfers
`PlainExeOutcome` from `ce.bytes` to any `ExecAgree`-equivalent image (such as a
shipped `.ix.cert` file passing `checkTrailer`). -/
theorem plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.src a.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

/-- **Plain executable trailer `Unspecified` exclusion** (immortal & zero-RC). -/
theorem plain_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {s : ByteEval.State} (hr : Run img s_img σ s) (hu : Unspecified img s) :
    args.length = inp.arity ∧
    ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
      started (fileBase + ce.plan.placement.dataOffset) <+: σ :=
  PlainExeOutcome.goesWrong_of_other
    (plain_exe_trailer_sound h hb hag hargs hload habNH heq (Run.other_of_unspecified hr hu 0))

/-- **Plain executable trailer soundness theorem** (plain-RC via `toRecheckArtifact`). -/
theorem Rc.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.soundUnified_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.soundUnified_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

/-- **Plain executable trailer `Unspecified` exclusion** (plain-RC). -/
theorem Rc.plain_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {s : ByteEval.State} (hr : Run img s_img σ s) (hu : Unspecified img s) :
    args.length = inp.arity ∧
    ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
      started (fileBase + ce.plan.placement.dataOffset) <+: σ :=
  PlainExeOutcome.goesWrong_of_other
    (Rc.plain_exe_trailer_sound h h' hb hag hargs hload habNH heq (Run.other_of_unspecified hr hu 0))

private theorem stuck_implies_goesWrong_opt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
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
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.OptReplay.runOpt_sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

private theorem stuck_implies_goesWrong_rcOpt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.OptReplay.runOpt_rc_sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

theorem Opt.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program}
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
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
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
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_opt h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

theorem Opt.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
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
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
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
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

theorem RcOpt.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program}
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
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_rcOpt h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

theorem RcOpt.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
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
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

end IxCC.Exe.Plain
