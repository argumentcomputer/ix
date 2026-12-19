import IxCC.Rt.Rc.Proof.LayListCells
import IxCC.Recheck.Rc.Proof.ByteSound
import IxCC.Recheck.Rc.Proof.CellsObjectSound
import IxCC.Recheck.Rc.Proof.CellsExeSound
import IxCC.Recheck.Rc.Proof.CellsReplaySound

/-! # End-to-End Standard-Input (`--stdin`) Soundness for Certified Counted Cells

Proves end-to-end `Src` (`CheckedProgram`) → `X86.Exe.Bytes.callBytes` behavioural refinement for
both unoptimized (`runCellsBytes`) and `--opt` + GC (`runOptCellsBytes`) counted-cells standard-input
replay paths, across BOTH native-array (`cellsUsesNativeBytes = true`, `firByteArr bs`) and
cons-list (`cellsUsesNativeBytes = false`, `firByteList nilInfo consInfo bs`) `ByteArray` layouts,
for field-less enumeration results (covering `Bool`, including all EP1 verifiers):

1. **General-argument `Box.run` & `FirOpt.runRaw` export call simulation** (`boxRun_export_call_sim`,
   `firOptRunRaw_export_call_refines`, `src_fir_bytes_cells`): lifts `Src` → `Lam` → `Anf` →
   `Fir.lowerArr` → `FirOpt.runRaw` → `Box.run` → `plainLowerFir` on `[firByteArr bs]` and
   `[firByteList nilInfo consInfo bs]`.
2. **Enum readback agreement** (`readback_eq_readbackBig_enum`, `cellsObservedOutput_linkedObserve_enum`):
   proves `Rt.readback = Rt.readbackBig` on any field-less enumeration (`.ind idx` with all nullary
   constructors, including `Bool`), connecting `CellsObservedOutput` directly to
   `X86.Exe.Bytes.callBytes` (`L.linked.observe`) with zero shell re-proof.
3. **Replay decomposition** (`runCellsBytes_parts`, `runOptCellsBytes_parts`,
   `runCellsBytes_head_root`, `runOptCellsBytes_head_root`, `CellsReplayBytesEntriesCover`).
4. **Master object-level `--stdin` refinement** (`soundCellsBytes_at`, `soundOptCellsBytes_at`). -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Result Behaviour ClockMono Sim Obs behaviour)
open IxCC.X86 (Driver Word Memory Linked LinkedAt)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv EntryBase mainReps wrapperArgs ArgsFit)
open IxCC.X86.Exe.Bytes (callBytes rootCallWords layList)
open IxCC.Rt.Proof (CtorOk firByteList layList_congr_inLir ownTables)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Rt.Rc.Proof (firByteArr wrapCellsBytesProgram_spec wrapCellsBytesProgram_eval_transfer
  bytesArrEntry_sim_fir_cells bytesListEntry_sim_fir_cells layList_cells_init)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells

/-! ## Section 1: General-Argument `Box.run` & `FirOpt.runRaw` Export Simulation -/

private theorem boxRun_exports_size_b (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).exports = P.exports ∧
    (Cfg.Rc.NatCells.Box.run P).size = P.size := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel Q,
      (Cfg.Rc.NatCells.Box.run.go fuel Q).exports = Q.exports ∧
      (Cfg.Rc.NatCells.Box.run.go fuel Q).size = Q.size from h 4 P
  intro fuel
  induction fuel with
  | zero => intro Q; exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro Q
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · exact ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round Q).1)
    · exact ⟨rfl, rfl⟩

private theorem boxRun_ctors_b (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).ctors = P.ctors := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel Q, (Cfg.Rc.NatCells.Box.run.go fuel Q).ctors = Q.ctors from h 4 P
  intro fuel
  induction fuel with
  | zero => intro Q; rfl
  | succ fuel ih =>
    intro Q
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · exact ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round Q).1)
    · rfl

private theorem boxProg_export_call_soe (Q : Fir.Program) (L : Cfg.Rc.Raw.ArrLayout)
    (hL : Cfg.Rc.Raw.arrLayoutOk (Own.Plain.plainLowerFir Q) L = true)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f ∈ Q.exports) (hfd : Q.fun? f = some fd)
    {vs : List Fir.Val} (hlen : vs.length = fd.params.length) (k : Nat) :
    Cfg.Rc.NatCells.Box.SoE (Fir.run Q k f vs) (Fir.run (Cfg.Rc.NatCells.Box.boxProg Q L) k f vs) := by
  rw [← Own.Plain.FirOpt.run_plainLowerFir Q k f vs]
  have hE := Cfg.Rc.NatCells.Box.roundEnv Q L hL
  obtain ⟨fd', hfd', hps'⟩ := Own.Plain.FirOpt.plainLowerFir_fun_params Q hfd
  have hf' : f ∈ (Own.Plain.plainLowerFir Q).exports := by
    rw [Own.Plain.plainLowerFir_exports]; exact hf
  have hvals : Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc
      (L.cert.fn f).params vs := by
    refine Cfg.Rc.NatCells.Box.valsOk_any vs (hE.chk.funs f fd' hfd').1 ?_ (by simp [hps', hlen])
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (((Cfg.Rc.Proof.Array.arrLayoutOk_parts hL).exportsOk hf' hfd').2 p hp).2
  exact Cfg.Rc.NatCells.Box.call_sim hE k f vs hvals

private theorem boxRound_fun_params (Q : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hfd : Q.fun? f = some fd) :
    ∃ fd', (Cfg.Rc.NatCells.Box.round Q).1.fun? f = some fd' ∧
      fd'.params.length = fd.params.length := by
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)
  let W := Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir Q) L
  let L' := Cfg.Rc.NatCells.cellsLayout W L
  have hbox : ∃ fd1, (Cfg.Rc.NatCells.Box.boxProg Q L).fun? f = some fd1 ∧
      fd1.params.length = fd.params.length := by
    refine ⟨_, by rw [Cfg.Rc.NatCells.Box.boxProg_fun?, hfd]; rfl, ?_⟩
    exact congrArg List.length (Cfg.Rc.NatCells.Box.boxFun_fst _ _ _ f fd).1
  obtain ⟨fd1, hfd1, hp1⟩ := hbox
  have hlit := Cfg.Rc.NatCells.Box.litProg_fun? (Own.Plain.plainLowerFir Q) L' W
    (Cfg.Rc.NatCells.Box.boxProg Q L) f
  have hround : (Cfg.Rc.NatCells.Box.round Q).1 =
      Cfg.Rc.NatCells.Box.litProg (Own.Plain.plainLowerFir Q) L' W
        (Cfg.Rc.NatCells.Box.boxProg Q L) := rfl
  rw [hround, hlit, hfd1]
  exact ⟨_, rfl, hp1⟩

private theorem boxRound_export_call_sim (Q : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hf : f ∈ Q.exports) (hfd : Q.fun? f = some fd)
    {vs : List Fir.Val} (hlen : vs.length = fd.params.length) :
    Sim Eq id (fun k => Fir.run Q k f vs) (fun k => Fir.run (Cfg.Rc.NatCells.Box.round Q).1 k f vs) := by
  have s1 : Sim Eq id (fun k => Fir.run Q k f vs)
      (fun k => Fir.run (Cfg.Rc.NatCells.Box.boxProg Q
        (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))) k f vs) := by
    unfold Cfg.Rc.ArrayNative.verifiedArrLayoutCells
    dsimp only
    split
    · exact Cfg.Rc.NatCells.Box.sim_of_soe (boxProg_export_call_soe Q _ ‹_› hf hfd hlen)
    · rw [Cfg.Rc.NatCells.Box.boxProg_trivial]
      exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _
  have s2 := Cfg.Rc.NatCells.Box.sim_of_soe fun k =>
    Cfg.Rc.NatCells.Box.litCall_sim
      (Cfg.Rc.NatCells.Box.litEnv (Own.Plain.plainLowerFir Q)
        (Cfg.Rc.NatCells.cellsLayout
          (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir Q)
            (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)))
          (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)))
        (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir Q)
          (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)))
        (Cfg.Rc.NatCells.Box.boxProg Q
          (Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))))
      k f vs
  exact (Sim.comp (Fir.run_mono (Cfg.Rc.NatCells.Box.round Q).1 f vs) s1 s2).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- General-argument call-level simulation for `Cfg.Rc.NatCells.Box.run` at any exported function
`f ∈ Q.exports` called with the right parameter count. -/
theorem boxRun_export_call_sim (Q : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hf : f ∈ Q.exports) (hfd : Q.fun? f = some fd)
    {vs : List Fir.Val} (hlen : vs.length = fd.params.length) :
    Sim Eq id (fun k => Fir.run Q k f vs) (fun k => Fir.run (Cfg.Rc.NatCells.Box.run Q) k f vs) := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel (P : Fir.Program) {fdP : Fir.Fun},
      f ∈ P.exports → P.fun? f = some fdP → vs.length = fdP.params.length →
      Sim Eq id (fun k => Fir.run P k f vs)
        (fun k => Fir.run (Cfg.Rc.NatCells.Box.run.go fuel P) k f vs) from h 4 Q hf hfd hlen
  intro fuel
  induction fuel with
  | zero => intro P _ _ _ _; exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _
  | succ fuel ih =>
    intro P fdP hfP hfdP hlenP
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · have s1 := boxRound_export_call_sim P hfP hfdP hlenP
      have s2 : Sim Eq id (fun k => Fir.run P k f vs)
          (fun k => Fir.run (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1) k f vs) :=
        (Sim.comp (Fir.run_mono _ f vs) s1
          (Own.Plain.AlphaRename.run_call_sim (Cfg.Rc.NatCells.Box.round P).1 f vs)).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      obtain ⟨fd1, hfd1, hp1⟩ := boxRound_fun_params P hfdP
      obtain ⟨fd2, hfd2, hp2⟩ := Own.Plain.AlphaRename.run_fun_params (Cfg.Rc.NatCells.Box.round P).1 hfd1
      have hf2 : f ∈ (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1).exports := hfP
      have s3 := ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1) hf2 hfd2 (by omega)
      exact (Sim.comp (Fir.run_mono _ f vs) s2 s3).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
    · exact Cfg.Rc.NatCells.Box.sim_of_soe fun _ => Cfg.Rc.NatCells.Box.SoE.refl _

/-- `Box.run` preserves parameter counts of every function. -/
theorem boxRun_fun_params (Q : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hfd : Q.fun? f = some fd) :
    ∃ fd', (Cfg.Rc.NatCells.Box.run Q).fun? f = some fd' ∧
      fd'.params.length = fd.params.length := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel (P : Fir.Program) {fdP : Fir.Fun},
      P.fun? f = some fdP →
      ∃ fd', (Cfg.Rc.NatCells.Box.run.go fuel P).fun? f = some fd' ∧
        fd'.params.length = fdP.params.length from h 4 Q hfd
  intro fuel
  induction fuel with
  | zero => intro P fdP hfdP; exact ⟨fdP, hfdP, rfl⟩
  | succ fuel ih =>
    intro P fdP hfdP
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · obtain ⟨fd1, hfd1, hp1⟩ := boxRound_fun_params P hfdP
      obtain ⟨fd2, hfd2, hp2⟩ := Own.Plain.AlphaRename.run_fun_params (Cfg.Rc.NatCells.Box.round P).1 hfd1
      obtain ⟨fd3, hfd3, hp3⟩ := ih _ hfd2
      exact ⟨fd3, hfd3, by omega⟩
    · exact ⟨fdP, hfdP, rfl⟩

/-- `FirOpt.runRaw` preserves parameter counts of exported functions. -/
theorem firOptRunRaw_export_fun_params {A : Own.Plain.CopyGate.Gate} (P : Fir.Program)
    {f : Fir.FunId} {fd : Fir.Fun} (hf : f ∈ P.exports) (hfd : P.fun? f = some fd) :
    ∃ fd', (Own.Plain.FirOpt.runRaw A P).fun? f = some fd' ∧
      fd'.params.length = fd.params.length := by
  obtain ⟨fd', hfd', hlen⟩ := Own.Plain.FirOpt.run_export_fun_params (A := A) P hf hfd
  have hrun : Own.Plain.FirOpt.run A P = Own.Plain.plainLowerFir (Own.Plain.FirOpt.runRaw A P) := rfl
  rw [hrun] at hfd'
  obtain ⟨hfn, hpb, hF⟩ := Cfg.Rc.NatCells.Box.plainLowerFir_fun? (Own.Plain.FirOpt.runRaw A P) f
  rw [hF] at hfd'
  cases hraw : (Own.Plain.FirOpt.runRaw A P).fun? f with
  | none => rw [hraw] at hfd'; cases hfd'
  | some fd0 =>
    rw [hraw] at hfd'
    simp only [Option.map_some, Option.some.injEq] at hfd'
    subst fd'
    exact ⟨fd0, rfl, by rw [← (hpb fd0).1]; exact hlen⟩

/-- Call-level behavioural refinement of `FirOpt.runRaw` on canonical arguments. -/
theorem firOptRunRaw_export_call_refines {A : Own.Plain.CopyGate.Gate} (P : Fir.Program)
    (f : Fir.FunId) (hf : f ∈ P.exports) (vs : List Fir.Val)
    (hvs : ∀ v ∈ vs, Own.Plain.ProjHoist.ValCanonical P v) :
    Behaviour.Refines Eq (behaviour fun k => Fir.run P k f vs)
      (behaviour fun k => Fir.run (Own.Plain.FirOpt.runRaw A P) k f vs) := by
  have href := Own.Plain.FirOpt.run_export_call_refines (A := A) P f hf vs hvs
  have heq : (fun k => Fir.run (Own.Plain.FirOpt.run A P) k f vs) =
      fun k => Fir.run (Own.Plain.FirOpt.runRaw A P) k f vs :=
    funext fun k => Own.Plain.FirOpt.run_plainLowerFir (Own.Plain.FirOpt.runRaw A P) k f vs
  simpa only [Own.Plain.FirOpt.CallRefines, heq] using href

/-- Source observation through erasure for a `(src, checked)` pair. -/
def srcObsCells (src : Src.Program) (checked : Src.Relevance.Checked) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) v).bind Lam.Erase.Proof.obsV

private theorem forall2_getElem?_zero_cells {α β : Type} {R : α → β → Prop} {xs : List α}
    {ys : List β} (h : Lam.Erase.Proof.Forall2 R xs ys) {a : α} (ha : xs[0]? = some a) :
    ∃ b, ys[0]? = some b ∧ R a b := by
  cases h with
  | nil => simp at ha
  | cons hab _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    exact ⟨_, rfl, hab⟩

mutual
private theorem arrVR_valCanonical_cells {A : Anf.Program} {F : Fir.Program}
    (hc : F.ctors = A.ctors) :
    ∀ {av : Anf.Val} {fv : Fir.Val},
      Fir.Proof.ArrVR A av fv → Own.Plain.ProjHoist.ValCanonical F fv
  | _, _, .lit l => .lit l
  | _, _, .box => .erased
  | _, _, .arr hvs =>
    .ctor (by simp [Fir.arrInfo, Fir.CtorInfo.arity]) (Or.inl rfl)
      (arrVRs_valCanonical_cells hc hvs)
  | _, _, .con _ hof hvs hlen =>
    .ctor hlen
      (Or.inr (by show Fir.CtorInfo.ofKey F.ctors _ = _; rw [hc, Fir.Proof.ofKey_key hof]; exact hof))
      (arrVRs_valCanonical_cells hc hvs)

private theorem arrVRs_valCanonical_cells {A : Anf.Program} {F : Fir.Program}
    (hc : F.ctors = A.ctors) :
    ∀ {avs : List Anf.Val} {fvs : List Fir.Val},
      Fir.Proof.ArrVRs A avs fvs → ∀ v ∈ fvs, Own.Plain.ProjHoist.ValCanonical F v
  | _, _, .nil, _, hm => by cases hm
  | _, _, .cons h hs, v, hm => by
    cases hm with
    | head => exact arrVR_valCanonical_cells hc h
    | tail _ hm => exact arrVRs_valCanonical_cells hc hs v hm
end

private theorem cfg_rc_generate_fun_params_cells {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Cfg.Rc.Program} (hgen : Cfg.Rc.generate F bodies = some P)
    {fn : Fir.FunId} (hlt : fn < F.size) {fd : Fir.Fun} (hfd : F.fun? fn = some fd) :
    cfgParams P.base fn = fd.params.length := by
  obtain ⟨cfd, _, hcfd, _, fd', _, hfd', -, hlowFun, -, -⟩ := Cfg.Rc.generate_entry hgen hlt
  have heq : fd' = fd := Option.some.inj (hfd'.symm.trans hfd)
  subst heq
  simp [cfgParams, hcfd, hlowFun, Cfg.Rc.lowerFunction_params]

/-- **Counted-cells `Src` → `f.fir` refinement on `srcByteArray?`** for any accepted `CellsFront`,
covering BOTH `cellsUsesNativeBytes = true` (`firByteArr bs`) and `cellsUsesNativeBytes = false`
(`firByteList nilInfo consInfo bs`). -/
theorem src_fir_bytes_cells {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok f)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hsrc0 : f.src.roots[0]? = some (r.addr, r.const))
    {rootFn : Lir.FunId} (hanf0 : f.anf.roots[0]? = some rootFn)
    (hids : Exe.rootByteArrayIds? f.src r = some ids)
    (hcfgP1 : cfgParams f.cfg.base rootFn = 1)
    {vBa : Src.Value} {anfArg : Anf.Val} {firArg : Fir.Val}
    (hfo : Anf.isFirstOrderVal anfArg = true)
    (hvr : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G vBa (Anf.lamOfFO anfArg))
    (harrVR : Fir.Proof.ArrVR f.anf anfArg firArg) :
    ∃ sf, f.fir.fun? rootFn = some sf ∧ sf.params.length = 1 ∧
      Behaviour.Refines (SourceArrFirWitness f.anf)
        (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
        (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
  have fp := runCellsFront_parts hf
  obtain ⟨st, herase⟩ := fp.erase
  obtain ⟨_, hdecl1⟩ := rootByteArrayIds?_spec hids
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmap0 : (f.src.roots.map (·.2))[0]? = some r.const := by simp [hsrc0]
  obtain ⟨gLam, hlam0, hsimLam⟩ := forall2_getElem?_zero_cells hF2 hmap0
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k r.const [vBa])
      (fun k => Lam.run f.lam k gLam [Anf.lamOfFO anfArg]) :=
    hsimLam [vBa] [Anf.lamOfFO anfArg] (.cons (hvr G) .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO anfArg]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := srcObsCells f.src f.checked) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ h => Lam.Erase.Proof.vr_obs h).refines
      (ClockMono.bind (Src.run_mono f.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam [Anf.lamOfFO anfArg]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlam0]
    exact hbeh
  -- 2. Lam → Anf
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok fp.anf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  have hfoList : ∀ v ∈ [anfArg], Anf.isFirstOrderVal v = true := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact hfo
  have hLamPre : Behaviour.Refines Eq
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO anfArg])
      (Anf.behavAt pre 0 [anfArg]) :=
    Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfArg] hfoList
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfArg] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨addr', c', hr', hd'⟩ := declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf : Anf.RefinesFOAt pre f.anf 0 [anfArg] :=
    Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
      [anfArg] hfoList hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.behavAt f.anf 0 [anfArg]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  -- 3. Anf → rawFir → optFir → boxedFir → fir
  have hfirOk := Fir.Proof.lowerArr_ok fp.fir
  have hfnLt : rootFn < f.anf.size := hfirOk.2.2.2.1 rootFn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lowerArr_global fp.fir hfnLt
  obtain ⟨fdRaw, hfdRaw, hfunRaw⟩ := (Fir.Proof.arrSetting_of fp.fir).funs hgd hfnLt
  obtain ⟨_, _, hfpRaw⟩ := Fir.Proof.functionArr_ok hfunRaw
  have hfdLen : fdRaw.params.length = gd.ps.length := by simp [hfpRaw]
  have hrawExp : rootFn ∈ f.rawFir.exports := by
    rw [(Fir.Proof.lowerArr_fields fp.fir).2.1]
    exact List.mem_of_getElem? hanf0
  obtain ⟨fdOpt, hfdOpt, hlenOpt⟩ :=
    firOptRunRaw_export_fun_params (A := cfg.copyGate) f.rawFir hrawExp hfdRaw
  rw [← fp.optFirEq] at hfdOpt
  obtain ⟨fdBox, hfdBox, hlenBox⟩ := boxRun_fun_params f.optFir hfdOpt
  rw [← fp.boxedFirEq] at hfdBox
  obtain ⟨sf, hsf, hlenSf⟩ := Own.Plain.FirOpt.plainLowerFir_fun_params f.boxedFir hfdBox
  rw [← fp.firEq] at hsf
  have hltRaw : rootFn < f.rawFir.size := by rw [(Fir.Proof.lowerArr_fields fp.fir).1]; exact hfnLt
  have hltOpt : rootFn < f.optFir.size := by
    rw [fp.optFirEq]; exact Nat.lt_of_lt_of_le hltRaw (Own.Plain.FirOpt.runRaw_size_le f.rawFir)
  have hltFir : rootFn < f.fir.size := by
    rw [fp.firEq]; change rootFn < f.boxedFir.size
    rw [fp.boxedFirEq, (boxRun_exports_size_b f.optFir).2]
    exact hltOpt
  have hcfgP : cfgParams f.cfg.base rootFn = sf.params.length :=
    cfg_rc_generate_fun_params_cells fp.generate hltFir hsf
  have hsf1 : sf.params.length = 1 := hcfgP.symm.trans hcfgP1
  have hgd1 : gd.ps.length = 1 := by omega
  have hopt1 : fdOpt.params.length = 1 := by omega
  have hAnfRaw : Sim (Fir.Proof.ArrVR f.anf) (fun k => Fir.tickBound f.anf * (k + 1))
      (fun k => Anf.run f.anf k rootFn [anfArg])
      (fun k => Fir.run f.rawFir k rootFn [firArg]) :=
    Fir.Proof.arrRun_sim fp.fir hfnLt hgd (.cons harrVR .nil) (by simp [hgd1])
  have hAnfRawRef := hAnfRaw.refines (Anf.run_mono f.anf rootFn [anfArg])
    (Fir.run_mono f.rawFir rootFn [firArg])
  have hcanArg : ∀ v ∈ [firArg], Own.Plain.ProjHoist.ValCanonical f.rawFir v := by
    intro v hv; rw [List.mem_singleton] at hv; subst hv
    exact arrVR_valCanonical_cells (Fir.Proof.lowerArr_fields fp.fir).2.2.1 harrVR
  have hRawOptRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.rawFir k rootFn [firArg])
      (behaviour fun k => Fir.run f.optFir k rootFn [firArg]) := by
    rw [fp.optFirEq]
    exact firOptRunRaw_export_call_refines (A := cfg.copyGate) f.rawFir rootFn hrawExp [firArg] hcanArg
  have hoptExp : rootFn ∈ f.optFir.exports := by
    rw [fp.optFirEq, Own.Plain.FirOpt.runRaw_exports]; exact hrawExp
  have hOptBoxRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.optFir k rootFn [firArg])
      (behaviour fun k => Fir.run f.boxedFir k rootFn [firArg]) := by
    rw [fp.boxedFirEq]
    exact (boxRun_export_call_sim f.optFir hoptExp hfdOpt (by simp [hopt1])).refines
      (Fir.run_mono f.optFir rootFn [firArg])
      (Fir.run_mono (Cfg.Rc.NatCells.Box.run f.optFir) rootFn [firArg])
  have hBoxFirEq : (fun k => Fir.run f.fir k rootFn [firArg]) =
      fun k => Fir.run f.boxedFir k rootFn [firArg] := by
    rw [fp.firEq]
    exact funext fun k => Own.Plain.FirOpt.run_plainLowerFir f.boxedFir k rootFn [firArg]
  have hRawFirRef : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.rawFir k rootFn [firArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
    rw [hBoxFirEq]
    exact (hRawOptRef.trans hOptBoxRef).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have hAnfFirRef0 : Behaviour.Refines (Fir.Proof.ArrVR f.anf)
      (behaviour fun k => Anf.run f.anf k rootFn [anfArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) :=
    (hAnfRawRef.trans hRawFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h2 ▸ h1
  have hAnfFirRef : Behaviour.Refines (SourceArrFirWitness f.anf)
      (Anf.behavAt f.anf 0 [anfArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
    have hmap : behaviour (fun k => (Anf.run f.anf k rootFn [anfArg]).map Anf.obsV) =
        (behaviour fun k => Anf.run f.anf k rootFn [anfArg]).then (fun v => .ok (Anf.obsV v)) :=
      Sem.behaviour_bind (Anf.run_mono f.anf rootFn [anfArg]) _ (fun _ => by simp)
    unfold Anf.behavAt Anf.runAt
    simp only [hanf0]
    rw [hmap]
    generalize behaviour (fun k => Anf.run f.anf k rootFn [anfArg]) = b1 at hAnfFirRef0 ⊢
    generalize behaviour (fun k => Fir.run f.fir k rootFn [firArg]) = b2 at hAnfFirRef0 ⊢
    cases hAnfFirRef0 with
    | terminates hvr' => exact .terminates ⟨_, rfl, .inl hvr'⟩
    | diverges => exact .diverges
    | trap => exact .trap
    | stuck => exact .stuck
    | resource fl => exact .resource fl
  exact ⟨sf, hsf, hsf1,
    (hSrcAnf.trans hAnfFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2⟩

/-! ## Section 2: Enum Readback Agreement & Observation Bridge -/

/-- On any field-less enumeration (`.ind idx` whose constructors all have zero fields, including
`Bool`), `Rt.readback` and `Rt.readbackBig` are identical at every fuel, memory, and word. -/
theorem readback_eq_readbackBig_enum {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    (fuel : Nat) (m : X86.Memory) (w : X86.Word) :
    Rt.readback sig fuel m (.ind idx) w = Rt.readbackBig sig fuel m (.ind idx) w := by
  cases fuel with
  | zero =>
    unfold Rt.readback Rt.readbackBig
    split <;> rfl
  | succ fuel' =>
    unfold Rt.readback Rt.readbackBig
    split
    · rfl
    · cases hm : m.read64? w with
      | error _ => rfl
      | ok h =>
        dsimp only
        cases hc : sig.ctor? idx ((h >>> 16) &&& 0xFFFF).toNat with
        | none => rfl
        | some tys =>
          have hmem : tys ∈ ctors := by
            unfold Rt.Sig.ctor? at hc
            rw [hind] at hc
            exact List.mem_of_getElem? hc
          have hemp : tys.isEmpty = true := List.all_eq_true.mp hfl tys hmem
          have hlen0 : tys.length = 0 := List.isEmpty_iff_length_eq_zero.mp hemp
          simp only [hlen0, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
          split
          · omega
          · rfl

/-- Transfer `CellsObservedOutput` into `X86.Linked.observe` for a field-less enumeration root
(connecting counted-cells outputs directly to `X86.Exe.Bytes.callBytes`). -/
theorem cellsObservedOutput_linkedObserve_enum {P : Cfg.Rc.Program} {pairs : List (Nat × Cfg.Fun)}
    {L : X86.Linked} {r : X86.Linked.Root} {D : Driver} (hLD : L.driver = D)
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    {base limit : Lir.Word} {logical : Fir.Val} {lirOut : List Lir.Word × X86.Memory}
    {w : X86.Word} {m : X86.Memory}
    (hObs : CellsObservedOutput P pairs D.ctx base limit D.size.toNat logical lirOut)
    (hlift : Lifted Backend.StackFinal lirOut (w, m))
    (hperm : Lir.SamePerms D.lirMem lirOut.2) :
    CellsBigObsRel r.ty logical (L.observe r w m) := by
  have hbig := cellsObservedOutput_linkedObserveBig (r := r) hLD hObs hlift hperm
  have heq : L.observe r w m = L.observeBig r w m := by
    unfold X86.Linked.observe X86.Linked.observeBig
    rw [hrty]
    exact readback_eq_readbackBig_enum hind hfl (L.driver.size.toNat / 8) (L.driver.lirView m) w
  rwa [heq]

/-- Compose `SourceArrFirWitness` (`Src` → `Fir`) with `CellsBigObsRel ty` (`Fir` → target) into
exact viewed-source `Eq` refinement under `treeViewOf anf.ctors (fun _ => ty)`. -/
theorem compose_source_viewed_cells {src : Src.Program} {checked : Src.Relevance.Checked}
    {anf : Anf.Program} {F : Fir.Program} {ty : Option (Rt.Sig × Rt.FoTy)}
    {c : Src.CId} {vBa : Src.Value} {rootFn : Lir.FunId} {firArg : Fir.Val}
    {target : Nat → Result (Option Obs)}
    (hSrcFir : Behaviour.Refines (SourceArrFirWitness anf)
      (behaviour fun k => (Src.run src k c [vBa]).map (srcObsCells src checked))
      (behaviour fun k => Fir.run F k rootFn [firArg]))
    (hFirTgt : Behaviour.Refines (CellsBigObsRel ty)
      (behaviour fun k => Fir.run F k rootFn [firArg])
      (behaviour target)) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run src k c [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v))
      (behaviour target) := by
  have hmono : ClockMono (fun k => (Src.run src k c [vBa]).map (srcObsCells src checked)) :=
    ClockMono.bind (Src.run_mono src c [vBa]) fun _ => ClockMono.const _
  have hbind : (fun k => (Src.run src k c [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v)) =
      (fun k => ((Src.run src k c [vBa]).map (srcObsCells src checked)).bind
        (Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0)) := by
    funext k
    cases Src.run src k c [vBa] <;> rfl
  rw [hbind, Sem.behaviour_bind hmono _
    (fun _ => Sem.viewResult_ne_timeout (treeViewOf anf.ctors (fun _ => ty)) 0 _)]
  have hcomp := hSrcFir.trans hFirTgt
  generalize behaviour (fun k => (Src.run src k c [vBa]).map (srcObsCells src checked)) = b1 at hcomp ⊢
  generalize behaviour target = b2 at hcomp ⊢
  cases hcomp with
  | terminates rel =>
    rename_i source targetObs
    obtain ⟨logical, witness, hobs⟩ := rel
    unfold CellsBigObsRel at hobs
    simp only [Behaviour.then, treeViewOf, Sem.viewResult]
    cases ty with
    | none => exact .terminates hobs.symm
    | some pair =>
      obtain ⟨sig, t⟩ := pair
      cases source with
      | none => exact .stuck
      | some srcObs =>
        cases hview : Rt.Rc.Procs.Readback.treeView anf.ctors sig t srcObs with
        | none =>
          simp only [Option.bind_some, hview, Option.map_none]
          exact .stuck
        | some tgtObs =>
          simp only [Option.bind_some, hview, Option.map_some]
          obtain ⟨_, related, obsEq⟩ := witness.value
          exact .terminates (hobs (treeView_of_arrVR related obsEq hview)).symm
  | diverges => exact .diverges
  | trap => exact .trap
  | stuck => exact .stuck
  | resource fl => exact .resource fl

/-! ## Section 3: Replay Decomposition & Parametric `EntriesCover` -/

/-- Parametric `EntriesCover` hypothesis for a counted-cells `--stdin` replay artifact `a` at
root `0`, quantified over the internal `CellsAdmission` witness. -/
def CellsReplayBytesEntriesCover (cfg : Config) (ll : ListLayout) (a : CellsArtifact) : Prop :=
  ∀ {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func} {rootFn : Fir.FunId},
    CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
      ll a.slow main pairs functions →
    a.cfg.base.exports[0]? = some rootFn →
    EntriesCover (cellsTablesOf a.fir a.cfg pairs a.slow).slow
      (cellsPtrEqStage a.fir a.cfg pairs a.admittedOwn.borrows a.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf a.fir a.cfg pairs a.slow).base)
      (ArrBodyCtorOk (arrTablesOf a.cfg pairs))

/-- Trivial `CellsReplayBytesEntriesCover` when no `Nat` primitive has a slow library entry. -/
theorem cellsReplayBytesEntriesCover_of_none {cfg : Config} {ll : ListLayout} {a : CellsArtifact}
    (hnone : ∀ op, a.slow.entry op = none) :
    CellsReplayBytesEntriesCover cfg ll a :=
  fun _ _ => cellsEntriesCover_of_none hnone

private theorem backendCheckSymbols_of_recheck_b {es : List Xv.Stacking.Export}
    (hsym : Recheck.checkSymbols es = .ok ()) :
    Backend.checkSymbols es = .ok () := by
  unfold Recheck.checkSymbols at hsym
  unfold Backend.checkSymbols
  split at hsym
  · rename_i hs0; simp only [Recheck.sharedSymbol?] at hs0; rw [hs0]; rfl
  · cases hsym

/-- Full witness of an accepted unoptimized `runCellsBytes` replay. -/
structure CellsBytesParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (entryFn : Lir.FunId) (entrySym : String) : Prop where
  frontOk : runCellsFront cfg P c E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c E nUser diags ll a.front
  wrap : wrapCellsBytesProgram a.front = some (a.optLir, entryFn, entrySym)
  compactEq : a.compactLir = a.optLir
  select : Xv.Select.selectFor cfg.isa a.optLir = .ok a.xv
  validate : Xv.Validate.run (cellsBackendConfigBytes cfg a.front entryFn c.base).env a.xv
    c.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsBackendConfigBytes cfg a.front entryFn c.base) = .ok a.backend
  apart : Backend.SymbolsApart a.backend
  rootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
    ((List.range a.src.roots.length).zip
      (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots)))

/-- Unpack an accepted unoptimized `runCellsBytes` replay. -/
theorem runCellsBytes_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a) :
    ∃ entryFn entrySym, CellsBytesParts cfg P c E nUser diags ll a entryFn entrySym := by
  unfold runCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some triple =>
      obtain ⟨prog', entryFn, entrySym⟩ := triple
      simp only [hw] at h
      cases hs : Xv.Select.selectFor cfg.isa prog' with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (cellsBackendConfigBytes cfg f entryFn c.base).env xv
            c.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          cases u
          simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (cellsBackendConfigBytes cfg f entryFn c.base) with
            | error e => simp [hl] at h
            | ok tup =>
              obtain ⟨stacked, program, exports⟩ := tup
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                cases u'
                simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports
                    (cellsProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst a
                  exact ⟨entryFn, entrySym,
                    { frontOk := hf
                      frontParts := runCellsFront_parts hf
                      wrap := hw
                      compactEq := rfl
                      select := hs
                      validate := by dsimp only [CellsArtifact.front]; unfold Xv.Validate.run; rw [hv]; exact ha
                      emit := Backend.emit_of_lay_finish rfl hl
                        (backendCheckSymbols_of_recheck_b hsym) hfin
                      apart := by
                        show (backend.stacked.exports.map (·.symbol)).Nodup
                        rw [Recheck.finish_stacked hfin]
                        exact Recheck.checkSymbols_ok hsym
                      rootsEq := rfl }⟩

/-- Full witness of an accepted optimized `runOptCellsBytes` replay. -/
structure CellsOptBytesParts (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (prog' : Lir.Program) (entryFn : Lir.FunId)
    (entrySym : String) : Prop where
  frontOk : runCellsFront cfg P c.cells E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c.cells E nUser diags ll a.front
  wrap : wrapCellsBytesProgram a.front = some (prog', entryFn, entrySym)
  optStage : OptReplay.optStage (OptReplay.optDeny cfg a.cfg.base (stubCellsProgram prog'))
    (stubCellsProgram prog') c.trace = .ok a.optLir
  compactEq : Lir.Gc.compactExports a.optLir = (a.compactLir, a.gcMap)
  select : Xv.Select.selectFor cfg.isa a.compactLir = .ok a.xv
  validate : Xv.Validate.run (cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap).env
    a.xv c.cells.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap) =
    .ok a.backend
  apart : Backend.SymbolsApart a.backend
  rootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
    ((List.range a.src.roots.length).zip
      (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots)))

/-- Unpack an accepted optimized `runOptCellsBytes` replay. -/
theorem runOptCellsBytes_parts {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a) :
    ∃ prog' entryFn entrySym, CellsOptBytesParts cfg P c E nUser diags ll a prog' entryFn entrySym := by
  unfold runOptCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c.cells E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some triple =>
      obtain ⟨prog', entryFn, entrySym⟩ := triple
      simp only [hw] at h
      cases ho : OptReplay.optStage
          (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram prog'))
          (stubCellsProgram prog') c.trace with
      | error e => simp [ho] at h
      | ok optLir =>
        simp only [ho] at h
        cases hgc : Lir.Gc.compactExports optLir with
        | mk compactLir gcMap =>
          simp only [hgc] at h
          cases hs : Xv.Select.selectFor cfg.isa compactLir with
          | error e => simp [hs] at h
          | ok xv =>
            simp only [hs] at h
            cases hv : Xv.Validate.program
                (cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap).env xv
                c.cells.base.alloc with
            | error e => simp [hv] at h
            | ok u =>
              cases u
              simp only [hv] at h
              cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
              | error e => simp [ha] at h
              | ok xl =>
                simp only [ha] at h
                cases hl : Backend.lay xl
                    (cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap) with
                | error e => simp [hl] at h
                | ok tup =>
                  obtain ⟨stacked, program, exports⟩ := tup
                  simp only [hl] at h
                  cases hsym : Recheck.checkSymbols stacked.exports with
                  | error e => simp [hsym] at h
                  | ok u' =>
                    cases u'
                    simp only [hsym] at h
                    cases hfin : Backend.finish xl.main stacked program exports
                        (cellsOptProvenance cfg f) with
                    | error e => simp [hfin] at h
                    | ok backend =>
                      simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                      subst a
                      exact ⟨prog', entryFn, entrySym,
                        { frontOk := hf
                          frontParts := runCellsFront_parts hf
                          wrap := hw
                          optStage := ho
                          compactEq := hgc
                          select := hs
                          validate := by dsimp only [CellsArtifact.front]; unfold Xv.Validate.run; rw [hv]; exact ha
                          emit := Backend.emit_of_lay_finish rfl hl
                            (backendCheckSymbols_of_recheck_b hsym) hfin
                          apart := by
                            show (backend.stacked.exports.map (·.symbol)).Nodup
                            rw [Recheck.finish_stacked hfin]
                            exact Recheck.checkSymbols_ok hsym
                          rootsEq := rfl }⟩

/-- Lightweight `Recheck.Artifact` view of a `CellsArtifact` for reusing `Exe.byteListLayoutOk`
and `Recheck.srcByteArray?_vr` without duplicating layout proofs. -/
def CellsArtifact.asByteFrontArtifact (a : CellsArtifact) : Recheck.Artifact where
  src := a.src
  checked := a.checked
  lam := a.lam
  anf := a.anf
  fir := a.fir
  own := { funs := .leaf, size := 0, exports := [], ctors := a.fir.ctors, known := a.lam.known }
  cfg := a.cfg.base
  lowered := a.lowered.runtime
  xv := a.xv
  xl := a.xl
  backend := a.backend
  roots := a.roots

/-- Unpack `byteArrLayoutOkCells` into its 7 boolean checks. -/
theorem byteArrLayoutOkCells_unpack {a : CellsArtifact} {ids : Exe.ByteArrayIds}
    (h : byteArrLayoutOkCells a ids = true) :
    let I := Lam.Erase.Input.ofProgram a.src a.checked
    I.hasArray = true ∧ I.arrayPinsOkB = true ∧ I.wordUnboxAtB .w8 = true ∧
    I.unboxesAt0B ids.baMk 1 = true ∧ I.known.arrayMk = some ids.arrMk ∧
    I.known.listNil = some ids.listNil ∧ I.known.listCons = some ids.listCons := by
  unfold byteArrLayoutOkCells at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Unpack `byteListLayoutOkCells` into `!I.hasArray` and `Exe.byteListLayoutOk`. -/
theorem byteListLayoutOkCells_to_exe {a : CellsArtifact} {ids : Exe.ByteArrayIds}
    (h : byteListLayoutOkCells a ids = true) :
    (Lam.Erase.Input.ofProgram a.src a.checked).hasArray = false ∧
    Exe.byteListLayoutOk a.asByteFrontArtifact ids = true := by
  unfold byteListLayoutOkCells at h
  dsimp only at h
  have hha : (Lam.Erase.Input.ofProgram a.src a.checked).hasArray = false := by
    cases hx : (Lam.Erase.Input.ofProgram a.src a.checked).hasArray
    · rfl
    · simp [hx] at h
  refine ⟨hha, ?_⟩
  unfold Exe.byteListLayoutOk
  dsimp only [CellsArtifact.asByteFrontArtifact]
  simp only [hha, Bool.not_false, Bool.true_and, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have hm := h.2
  cases h1 : a.src.decl? ids.listNil with
  | none => rw [h1] at hm; simp at hm
  | some d1 =>
    cases h2 : a.src.decl? ids.listCons with
    | none => rw [h1, h2] at hm; simp at hm
    | some d2 =>
      rw [h1, h2] at hm
      cases d1 with
      | ctor _ _ indN _ _ f1 _ =>
        cases f1 with
        | succ _ => simp at hm
        | zero =>
          cases d2 with
          | ctor _ _ indC _ _ f2 _ =>
            cases f2 with
            | zero => simp at hm
            | succ f2' =>
              cases f2' with
              | zero => simp at hm
              | succ f2'' =>
                cases f2'' with
                | succ _ => simp at hm
                | zero =>
                  simp only [Nat.reduceAdd] at hm ⊢
                  cases h3 : Fir.CtorInfo.ofKey a.cfg.base.ctors (.src ids.listNil) with
                  | none => simp [h3] at hm
                  | some nilInfo =>
                    cases h4 : Fir.CtorInfo.ofKey a.cfg.base.ctors (.src ids.listCons) with
                    | none => simp [h3, h4] at hm
                    | some consInfo =>
                      simp only [h3, h4] at hm ⊢
                      exact hm
          | _ => simp at hm
      | _ => simp at hm

/-- Extract root-0 alignment equations from an accepted `runCellsFront` + `rootsEq` + `a.roots.head?`. -/
private theorem cells_head_root_of_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hroots : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    {r : Root} (hhead : a.roots.head? = some r) :
    ∃ rootFn r0Fn sym,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      a.cfg.base.exports[0]? = some rootFn ∧
      a.lowered.runtime.roots[0]? = some (r0Fn, sym) ∧
      a.fir.exports[0]? = some rootFn ∧
      a.anf.roots[0]? = some rootFn ∧
      r.params = cfgParams a.cfg.base rootFn ∧
      r.symbol = sym ∧
      a.cfg.base.ctors = a.anf.ctors := by
  have fp := runCellsFront_parts hf
  have hfirEq : a.fir = Own.Plain.plainLowerFir a.boxedFir := fp.firEq
  have hboxEq : a.boxedFir = Cfg.Rc.NatCells.Box.run a.optFir := fp.boxedFirEq
  have hoptEq : a.optFir = Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir := fp.optFirEq
  rw [hroots, List.head?_eq_getElem?] at hhead
  unfold Recheck.rootsOf at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr] at hhead
  | cons p0 srRest =>
    cases hce : a.cfg.base.exports with
    | nil => simp [hsr, hce] at hhead
    | cons rootFn ceRest =>
      cases hlr : a.lowered.runtime.roots with
      | nil => simp [hsr, hce, hlr] at hhead
      | cons q0 lrRest =>
        obtain ⟨addr0, const0⟩ := p0
        obtain ⟨r0Fn, sym⟩ := q0
        simp only [hsr, hce, hlr, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        have hcfgExp : a.cfg.base.exports[0]? = some rootFn := by simp [hce]
        have hfirExp : a.fir.exports[0]? = some rootFn := by
          have hg : a.cfg.base.exports = a.fir.exports := Cfg.Rc.generate_exports fp.generate
          rw [← hg]; exact hcfgExp
        have hanfR : a.anf.roots[0]? = some rootFn := by
          have h1 : a.fir.exports = a.boxedFir.exports := by
            rw [hfirEq]; exact Own.Plain.plainLowerFir_exports a.boxedFir
          have h2 : a.boxedFir.exports = a.optFir.exports := by
            rw [hboxEq]; exact (boxRun_exports_size_b a.optFir).1
          have h3 : a.optFir.exports = a.rawFir.exports := by
            rw [hoptEq]; exact Own.Plain.FirOpt.runRaw_exports a.rawFir
          have h4 : a.rawFir.exports = a.anf.roots := (Fir.Proof.lowerArr_fields fp.fir).2.1
          rw [← h4, ← h3, ← h2, ← h1]; exact hfirExp
        have hctors : a.cfg.base.ctors = a.anf.ctors := by
          have h1 : a.cfg.base.ctors = a.fir.ctors := Cfg.Rc.generate_ctors fp.generate
          have h2 : a.fir.ctors = a.boxedFir.ctors := by
            rw [hfirEq]; exact Own.Plain.plainLowerFir_ctors a.boxedFir
          have h3 : a.boxedFir.ctors = a.optFir.ctors := by
            rw [hboxEq]; exact boxRun_ctors_b a.optFir
          have h4 : a.optFir.ctors = a.rawFir.ctors := by
            rw [hoptEq]; exact Own.Plain.FirOpt.runRaw_ctors a.rawFir
          have h5 : a.rawFir.ctors = a.anf.ctors := (Fir.Proof.lowerArr_fields fp.fir).2.2.1
          exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
        exact ⟨rootFn, r0Fn, sym, by simp, by simp, by simp,
          hfirExp, hanfR, rfl, rfl, hctors⟩

/-! ## Section 4: Master `X86.Exe.Bytes.callBytes` Simulation & Refinement -/

private theorem sim_of_target_resource_b {α β : Type} {R : α → β → Prop} {f : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} (hm : ClockMono c₂) {k₀ : Nat} {fl : Sem.Resource}
    (hres : c₂ k₀ = .resource fl) : Sim R f c₁ c₂ where
  forward _ _ := ⟨k₀, by rw [hres]; exact .resource fl⟩
  timeout k _ := by
    by_cases ht : c₂ k = .timeout
    · exact .inl ht
    · refine .inr ⟨fl, ?_⟩
      rw [hm.eq_of_ne_timeout ht (by rw [hres]; simp), hres]

private theorem callBytes_mono_b (L : X86.LinkedAt) (r : X86.Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes L r bs) := by
  refine ClockMono.bind (call_mono _ _ _ _ _) fun v₀ => ?_
  cases layList L.linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _

/-- Master `X86.Exe.Bytes.callBytes` simulation for a wrapped counted-cells `--stdin` program,
parameterized by the backend simulations of `cx_init` and `entryFn` (instantiated below for both
direct `Backend.emit` and `OptReplay.optStage` + `Lir.Gc.compactExports`). -/
private theorem cells_callBytes_sim_of_eval {cfg : Config} {ll : ListLayout}
    {f : CellsFront} {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (_adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    {prog' : Lir.Program} {entryFn : Lir.FunId} {entrySym : String}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym))
    {L : X86.LinkedAt} {r : X86.Linked.Root} {textSize : Nat}
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    (hD : L.linked.driver.Ok textSize)
    (hsite : L.rootDriver.Ok textSize)
    {bs : List UInt8}
    {cFir : Nat → Result Fir.Val}
    {backClock : Nat → Nat}
    (hsimInit : Sim (Lifted Backend.StackFinal) backClock
      (fun k => Lir.eval { prog' with main := f.lowered.runtime.init } k
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx)
      L.linked.initCall)
    (hsimEntry : ∀ (w : Word) (mem'' : Memory) (bytes' : Word → UInt8),
      EntryBase (L.rootDriver.core [w] bytes') L.rootDriver.ret mem'' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal) backClock
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem'' L.linked.driver.ctx)
        (rootCallWords L r [w] bytes'))
    (hEntry : ∀ {mem0 : Memory} {base limit : Word} {bytes' : Word → UInt8} {w : Word},
      Rt.Rc.Gen.AllocatorReady Rt.Rc.maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
        L.linked.driver.ctx base base limit [] (fun _ => []) →
      limit.toNat - base.toNat ≤ L.linked.driver.size.toNat →
      layList L.linked.driver mem0.bytes bs = some (bytes', w) →
      ∃ (baseOut : Word) (clockMap : Nat → Nat),
        Sim (CellsObservedOutput f.cfg pairs L.linked.driver.ctx baseOut limit L.linked.driver.size.toNat)
          clockMap
          cFir
          (fun k => Lir.eval { prog' with main := entryFn } k [w]
            ⟨bytes', mem0.readable, mem0.writable⟩ L.linked.driver.ctx)) :
    ∃ clockMap,
      Sim (CellsBigObsRel r.ty) clockMap cFir (callBytes L r bs) := by
  let D := L.linked.driver
  obtain ⟨left, mem', base, limit, hinit0, hpost, hready0, hextent⟩ :=
    cxInit_ready_extent_cells (q := { f.lowered.runtime.program with main := f.lowered.runtime.init })
      (cells_accepted_init hlow) rfl (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  have hinit' : ∀ k, Lir.eval { prog' with main := f.lowered.runtime.init } k
      [D.size, D.budget] D.lirMem D.ctx = .ok ([left], mem') := fun k =>
    (wrapCellsBytesProgram_eval_transfer hw f.lowered.runtime.init k
      [D.size, D.budget] D.lirMem D.ctx (by rw [hinit0 k]; simp)).trans (hinit0 k)
  cases hlay : layList D mem'.bytes bs with
  | none =>
    obtain ⟨k₀, hr₀⟩ := hsimInit.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    generalize hb₀ : L.linked.initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      refine ⟨id, sim_of_target_resource_b (callBytes_mono_b L r bs) (k₀ := k₀) (fl := fl) ?_⟩
      show (L.linked.initCall k₀).bind _ = .resource fl
      rw [hb₀]; rfl
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      refine ⟨id, sim_of_target_resource_b (callBytes_mono_b L r bs) (k₀ := k₀) (fl := .heap) ?_⟩
      show (L.linked.initCall k₀).bind _ = .resource .heap
      rw [hb₀, Result.bind_ok]
      dsimp only [D] at hlay₀
      rw [hlay₀]
  | some p =>
    obtain ⟨bytes', w⟩ := p
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    obtain ⟨baseOut, entryClock, hEntrySim⟩ := hEntry hready0 hextent hlay
    obtain ⟨-, -, -, -, -, -, -, -, -, hlowBytes⟩ :=
      layList_cells_init (D := D) rfl (driver_ctx_ge_64 hD) hready0 hlay
    have hbud : ∀ j < 8, bytes' (D.ctx - 48 + UInt64.ofNat j) =
        (D.budget >>> UInt64.ofNat (8 * j)).toUInt8 := by
      intro j hj
      have haddr := hD.ctx48_addr hj
      have h1 : mem''.bytes (D.ctx - 48 + UInt64.ofNat j) = mem'.bytes (D.ctx - 48 + UInt64.ofNat j) :=
        hlowBytes _ (by dsimp only [D] at haddr ⊢; rw [haddr]; omega)
      exact h1.trans (hpost.budget.bytes j hj)
    have hmonoRest : ∀ v₀ : X86.Word × X86.Memory,
        ClockMono (fun k => match layList D v₀.2.bytes bs with
          | none => .resource .heap
          | some (bytes₁, w₁) => (rootCallWords L r [w₁] bytes₁ k).map fun v' =>
              L.linked.observe r v'.1 v'.2) := by
      intro v₀
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
    refine ⟨fun k => entryClock (backClock k), ?_⟩
    -- Heterogeneous bind over `initCall`
    refine
      { forward := fun k hk => by
          obtain ⟨k₀, hr₀⟩ := hsimInit.forward 0 (by rw [hinit']; simp)
          rw [hinit'] at hr₀
          generalize hb₀ : L.linked.initCall k₀ = t at hr₀
          cases hr₀ with
          | resource fl =>
            exact ⟨k₀, by show Result.Refines _ _ ((L.linked.initCall k₀).bind _); rw [hb₀]; exact .resource fl⟩
          | ok hlift =>
            rename_i v₀
            obtain ⟨-, hbytes⟩ := lifted_final hlift
            have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
              hbytes x (.inl (by rw [hpost.readable]; exact hx))
            cases hlay₁ : layList D v₀.2.bytes bs with
            | none =>
              exfalso
              have hn := (layList_congr_inLir hD hag bs).1.mp hlay₁
              rw [hlay] at hn; cases hn
            | some p₁ =>
              obtain ⟨bytes₁, w₁⟩ := p₁
              obtain ⟨hw1, hagree₁⟩ := (layList_congr_inLir hD hag bs).2 _ _ _ _ hlay₁ hlay
              subst w₁
              have hbud₁ : ∀ j < 8, bytes₁ (L.rootDriver.ctx - 48 + UInt64.ofNat j) =
                  (L.rootDriver.budget >>> UInt64.ofNat (8 * j)).toUInt8 := by
                intro j hj
                have haddr := hD.ctx48_addr hj
                have hmin := hD.minSize
                have hin : D.inLir (D.ctx - 48 + UInt64.ofNat j) = true := by
                  dsimp only [D] at haddr ⊢
                  simp only [Driver.inLir, haddr, decide_eq_true_eq, Bool.and_eq_true]; omega
                exact (hagree₁ _ hin).trans (hbud j hj)
              have hbase₁ : EntryBase (L.rootDriver.core [w] bytes₁) L.rootDriver.ret mem'' L.rootDriver.ctx :=
                X86.Driver.entryBase hsite [w] hbud₁ hpost.readable hpost.writable
                  (fun x hx => (hagree₁ x hx).symm)
              have hback := (hsimEntry w mem'' bytes₁ hbase₁).and_source
                (P := fun v => Lir.SamePerms mem'' v.2) fun _ _ hok => Lir.eval_perms hok
              have hcomp := (Sem.Sim.comp (call_mono _ _ _ _ _) hEntrySim hback).map_right
                fun v' => L.linked.observe r v'.1 v'.2
              have hsub : Sim (CellsBigObsRel r.ty) (fun k => entryClock (backClock k)) cFir
                  (fun k => (rootCallWords L r [w] bytes₁ k).map fun v' => L.linked.observe r v'.1 v'.2) :=
                hcomp.mono fun logical obs ⟨⟨wOut, mOut⟩, ⟨lirOut, hObs, hlift', hperm⟩, hEq⟩ => by
                  subst hEq
                  have hperm' : Lir.SamePerms D.lirMem lirOut.2 :=
                    ⟨hperm.1.trans hpost.readable, hperm.2.trans hpost.writable⟩
                  exact cellsObservedOutput_linkedObserve_enum (D := D) rfl hrty hind hfl hObs hlift' hperm'
              obtain ⟨k₁, hr₁⟩ := hsub.forward k hk
              by_cases hd₁ : ((rootCallWords L r [w] bytes₁ k₁).map fun v' => L.linked.observe r v'.1 v'.2) = .timeout
              · rw [hd₁] at hr₁
                rcases hr₁.of_timeout with h | h
                · exact absurd h hk
                · exact ⟨0, by rw [h]; exact .stuck⟩
              · refine ⟨max k₀ k₁, ?_⟩
                have hbK : L.linked.initCall (max k₀ k₁) = .ok v₀ := by
                  unfold X86.Linked.initCall at hb₀ ⊢
                  rw [call_mono _ _ _ _ _ (Nat.le_max_left _ _) (by rw [hb₀]; simp), hb₀]
                show Result.Refines _ _ ((L.linked.initCall (max k₀ k₁)).bind _)
                rw [hbK, Result.bind_ok]
                dsimp only [D] at hlay₁
                rw [hlay₁]
                dsimp only
                have hmono1 : ClockMono (fun k => (rootCallWords L r [w] bytes₁ k).map fun v' =>
                    L.linked.observe r v'.1 v'.2) :=
                  ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
                have hstep := hmono1 (Nat.le_max_right k₀ k₁) hd₁
                dsimp only at hstep
                rw [hstep]
                exact hr₁
        timeout := fun k hk => by
          obtain ⟨k₀, hr₀⟩ := hsimInit.forward 0 (by rw [hinit']; simp)
          rw [hinit'] at hr₀
          by_cases hbk : L.linked.initCall k = .timeout
          · exact .inl (by show (L.linked.initCall k).bind _ = .timeout; rw [hbk]; rfl)
          · generalize hb₀ : L.linked.initCall k₀ = t at hr₀
            have hne : t ≠ .timeout := by cases hr₀ <;> simp
            have heq : L.linked.initCall k = t := by
              rw [← hb₀]
              exact (call_mono _ _ _ _ _).eq_of_ne_timeout hbk
                (show L.linked.initCall k₀ ≠ .timeout by rw [hb₀]; exact hne)
            cases hr₀ with
            | resource fl =>
              exact .inr ⟨fl, by show (L.linked.initCall k).bind _ = .resource fl; rw [heq]; rfl⟩
            | ok hlift =>
              rename_i v₀
              obtain ⟨-, hbytes⟩ := lifted_final hlift
              have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
                hbytes x (.inl (by rw [hpost.readable]; exact hx))
              cases hlay₁ : layList D v₀.2.bytes bs with
              | none =>
                exfalso
                have hn := (layList_congr_inLir hD hag bs).1.mp hlay₁
                rw [hlay] at hn; cases hn
              | some p₁ =>
                obtain ⟨bytes₁, w₁⟩ := p₁
                obtain ⟨hw1, hagree₁⟩ := (layList_congr_inLir hD hag bs).2 _ _ _ _ hlay₁ hlay
                subst w₁
                have hbud₁ : ∀ j < 8, bytes₁ (L.rootDriver.ctx - 48 + UInt64.ofNat j) =
                    (L.rootDriver.budget >>> UInt64.ofNat (8 * j)).toUInt8 := by
                  intro j hj
                  have haddr := hD.ctx48_addr hj
                  have hmin := hD.minSize
                  have hin : D.inLir (D.ctx - 48 + UInt64.ofNat j) = true := by
                    dsimp only [D] at haddr ⊢
                    simp only [Driver.inLir, haddr, decide_eq_true_eq, Bool.and_eq_true]; omega
                  exact (hagree₁ _ hin).trans (hbud j hj)
                have hbase₁ : EntryBase (L.rootDriver.core [w] bytes₁) L.rootDriver.ret mem'' L.rootDriver.ctx :=
                  X86.Driver.entryBase hsite [w] hbud₁ hpost.readable hpost.writable
                    (fun x hx => (hagree₁ x hx).symm)
                have hback := (hsimEntry w mem'' bytes₁ hbase₁).and_source
                  (P := fun v => Lir.SamePerms mem'' v.2) fun _ _ hok => Lir.eval_perms hok
                have hcomp := (Sem.Sim.comp (call_mono _ _ _ _ _) hEntrySim hback).map_right
                  fun v' => L.linked.observe r v'.1 v'.2
                have hsub : Sim (CellsBigObsRel r.ty) (fun k => entryClock (backClock k)) cFir
                    (fun k => (rootCallWords L r [w] bytes₁ k).map fun v' => L.linked.observe r v'.1 v'.2) :=
                  hcomp.mono fun logical obs ⟨⟨wOut, mOut⟩, ⟨lirOut, hObs, hlift', hperm⟩, hEq⟩ => by
                    subst hEq
                    have hperm' : Lir.SamePerms D.lirMem lirOut.2 :=
                      ⟨hperm.1.trans hpost.readable, hperm.2.trans hpost.writable⟩
                    exact cellsObservedOutput_linkedObserve_enum (D := D) rfl hrty hind hfl hObs hlift' hperm'
                have hto := hsub.timeout k hk
                show ((L.linked.initCall k).bind _ = .timeout) ∨ ∃ fl, (L.linked.initCall k).bind _ = .resource fl
                rw [heq, Result.bind_ok]
                dsimp only [D] at hlay₁
                rw [hlay₁]
                exact hto }

private theorem cellsFront_repsBytes_init {cfg : Config} {ll : ListLayout}
    {f : CellsFront} {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    {prog' : Lir.Program} {entryFn : Lir.FunId} {entrySym : String}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym)) :
    f.repsBytes entryFn f.lowered.runtime.init = some [.word, .word] := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, hEntryIdx, -, -, -, -, -, -⟩ :=
    wrapCellsBytesProgram_spec hw
  have hinitLt := (cells_lowerPublic_init hlow).2
  have hne : (f.lowered.runtime.init == entryFn) = false := by
    rw [beq_eq_false_iff_ne, hEntryIdx]; exact Nat.ne_of_lt hinitLt
  unfold CellsFront.repsBytes
  rw [hne]
  exact cellsObj_cellsReps_init adm hlow

private theorem cellsFront_repsBytes_entry (f : CellsFront) (entryFn : Lir.FunId) :
    f.repsBytes entryFn entryFn = some [.word] := by
  simp [CellsFront.repsBytes]

private theorem wrapCellsBytes_init_entry_funcs {cfg : Config} {ll : ListLayout}
    {f : CellsFront}
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    {prog' : Lir.Program} {entryFn : Lir.FunId} {entrySym : String}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym)) :
    prog'.funcs[f.lowered.runtime.init]? = some Rt.Procs.cxInit ∧
    f.lowered.runtime.init < prog'.funcs.size ∧
    (∃ entryF, prog'.funcs[entryFn]? = some entryF ∧ entryF.conv = .sysvExport entrySym) ∧
    entryFn < prog'.funcs.size := by
  obtain ⟨hinitF, hinitLt⟩ := cells_lowerPublic_init hlow
  obtain ⟨rootFn, _, sym, _, -, -, -, -, -, -, -, -, -, hEntryIdx, hEntrySym, hSz',
    hEntryF, hOther, -, -⟩ := wrapCellsBytesProgram_spec hw
  have hInitP' : prog'.funcs[f.lowered.runtime.init]? = some Rt.Procs.cxInit :=
    (hOther f.lowered.runtime.init hinitLt).trans hinitF
  have hEntryConv :
      (if cellsUsesNativeBytes f.src f.checked then
        bytesArrEntry entrySym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
       else
        bytesListEntry entrySym rootFn).conv = .sysvExport entrySym := by
    split <;> rfl
  exact ⟨hInitP', (Array.getElem?_eq_some_iff.mp hInitP').1,
    ⟨_, hEntryF, hEntryConv⟩, (Array.getElem?_eq_some_iff.mp hEntryF).1⟩

private theorem entry_sim_of_layout {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hcov : CellsReplayBytesEntriesCover cfg ll a)
    {prog' : Lir.Program} {entryFn : Lir.FunId} {entrySym : String}
    (hw : wrapCellsBytesProgram a.front = some (prog', entryFn, entrySym))
    {r : Root} {ids : Exe.ByteArrayIds}
    (hroots : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteLayoutOkCells a ids = true)
    (pArr pList : Src.Slot) (bs : List UInt8)
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
      ll a.slow main pairs functions)
    {D : Driver} (hD : D.Ok a.backend.encoded.text.size) :
    ∃ rootFn vBa firArg,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines (SourceArrFirWitness a.anf)
        (behaviour fun k => (Src.run a.src k r.const [vBa]).map (srcObsCells a.src a.checked))
        (behaviour fun k => Fir.run a.fir k rootFn [firArg]) ∧
      ∀ {mem0 : Memory} {base limit : Word} {bytes' : Word → UInt8} {w : Word},
        Rt.Rc.Gen.AllocatorReady Rt.Rc.maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
          D.ctx base base limit [] (fun _ => []) →
        limit.toNat - base.toNat ≤ D.size.toNat →
        layList D mem0.bytes bs = some (bytes', w) →
        ∃ (baseOut : Word) (clockMap : Nat → Nat),
          Sim (CellsObservedOutput a.cfg pairs D.ctx baseOut limit D.size.toNat)
            clockMap
            (fun k => Fir.run a.fir k rootFn [firArg])
            (fun k => Lir.eval { prog' with main := entryFn } k [w]
              ⟨bytes', mem0.readable, mem0.writable⟩ D.ctx) := by
  have fp := runCellsFront_parts hf
  obtain ⟨rootFn, r0Fn, sym, hsrc0, hcfg0, hlr0, hfir0, hanf0, hparams, hsym, hctors⟩ :=
    cells_head_root_of_parts hf hroots hhead
  obtain ⟨hrp1, -⟩ := rootByteArrayIds?_spec hids
  have hcfgP1 : cfgParams a.cfg.base rootFn = 1 := hparams.symm.trans hrp1
  have hentries := hcov adm hcfg0
  cases hnat : cellsUsesNativeBytes a.src a.checked with
  | true =>
    have hlayArr : byteArrLayoutOkCells a ids = true := by
      unfold byteLayoutOkCells at hlay; simpa [hnat] using hlay
    obtain ⟨hHA, hPins, hW8, hBa, hArrP, hNilP, hConsP⟩ := byteArrLayoutOkCells_unpack hlayArr
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr_arr (G := fun _ _ => False)
      hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G vBa
        (Anf.lamOfFO (anfByteArr bs)) := by
      intro G
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G)
        hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'
      rw [lamOfFO_anfByteArr]; exact hvr'
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := src_fir_bytes_cells hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteArr bs) hvrAll (arrVR_anfByteArr a.anf bs)
    refine ⟨rootFn, vBa, firByteArr bs, hsrc0, hvBa, hSrcFir, ?_⟩
    intro mem0 base limit bytes' w hready0 hextent hlay'
    obtain ⟨cm, hsim⟩ := bytesArrEntry_sim_fir_cells adm fp.lowerPublic fp.generate hnat hw
      hcfg0 hsf hsf1 hentries (D := D) rfl (driver_ctx_ge_64 hD) hready0 hextent hlay'
    exact ⟨base + UInt64.ofNat (24 * bs.length), cm, hsim⟩
  | false =>
    have hlayList : byteListLayoutOkCells a ids = true := by
      unfold byteLayoutOkCells at hlay; simpa [hnat] using hlay
    obtain ⟨-, hlayExe⟩ := byteListLayoutOkCells_to_exe hlayList
    obtain ⟨nilInfo, consInfo, hNilOf, hConsOf, hNilKey, hNilNN, hNilTag, hNilAr, hNilFl,
      hConsKey, hConsNN, hConsTag, hConsAr, hConsFl, hConsNobj, hConsNsc, hConsSh⟩ :=
      byteListLayoutOk_ctors hlayExe
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr (G := fun _ _ => False) hlayExe pArr pList bs
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G vBa
        (Anf.lamOfFO (anfByteList ids bs)) := by
      intro G
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr (G := G) hlayExe pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'
      rw [lamOfFO_anfByteList]; exact hvr'
    have hNilAnf : Fir.CtorInfo.ofKey a.anf.ctors (.src ids.listNil) = some nilInfo := by
      rw [← hctors]; exact hNilOf
    have hConsAnf : Fir.CtorInfo.ofKey a.anf.ctors (.src ids.listCons) = some consInfo := by
      rw [← hctors]; exact hConsOf
    obtain ⟨sf, hsf, hsf1, hSrcFir⟩ := src_fir_bytes_cells hf hsrc0 hanf0 hids hcfgP1
      (isFirstOrderVal_anfByteList ids bs) hvrAll
      (arrVR_anfByteList hNilAnf hNilAr hConsAnf hConsAr bs)
    refine ⟨rootFn, vBa, firByteList nilInfo consInfo bs, hsrc0, hvBa, hSrcFir, ?_⟩
    intro mem0 base limit bytes' w hready0 hextent hlay'
    obtain ⟨cm, hsim⟩ := bytesListEntry_sim_fir_cells adm fp.lowerPublic fp.generate hnat hw
      hcfg0 hsf hsf1 hentries
      (by rw [hNilKey]; exact hNilOf) hNilNN hNilTag hNilAr hNilFl
      (by rw [hConsKey]; exact hConsOf) hConsNN hConsTag hConsAr hConsFl hConsNobj hConsNsc hConsSh
      (by rw [hNilKey]; intro h; cases h) (by rw [hConsKey]; intro h; cases h)
      (D := D) rfl (driver_ctx_ge_64 hD) hready0 hextent hlay'
    exact ⟨base, cm, hsim⟩

/-- **End-to-end `Src` → `X86.Exe.Bytes.callBytes` behavioural refinement for unoptimized
`runCellsBytes`** on any field-less enumeration result (including `Bool`). -/
theorem soundCellsBytes_at {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    (hcov : CellsReplayBytesEntriesCover cfg ll a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteLayoutOkCells a ids = true)
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    {L : LinkedAt} {rL : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : rL.symbol = bytesSymbol r.symbol)
    (hrTy : rL.ty = r.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => callBytes L rL bs k) := by
  obtain ⟨entryFn, entrySym, hp⟩ := runCellsBytes_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hp.frontOk
  obtain ⟨hinitF, _, ⟨entryF, hEntryF, hEntryC⟩, _⟩ :=
    wrapCellsBytes_init_entry_funcs hp.frontParts.lowerPublic hp.wrap
  obtain ⟨_, _, sym, -, -, hlr0, -, -, -, hsym, -⟩ :=
    cells_head_root_of_parts hp.frontOk hp.rootsEq hhead
  obtain ⟨_, _, symW, _, -, hlr0W, -, -, -, -, -, -, -, -, hEntrySymEq, -, -, -, -, -⟩ :=
    wrapCellsBytesProgram_spec hp.wrap
  have hlr0W' : a.lowered.runtime.roots[0]? = some (_, symW) := hlr0W
  rw [hlr0] at hlr0W'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0W'
  obtain ⟨-, rfl⟩ := hlr0W'
  have hrSymEq : rL.symbol = entrySym := by rw [hrSym, hsym, hEntrySymEq]
  let bcfg := cellsBackendConfigBytes cfg a.front entryFn c.base
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hp.select hp.validate hinitF
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hp.select hp.validate hEntryF
  have hrepsInit : mainReps { a.xl with main := a.front.lowered.runtime.init } bcfg.reps = [.word, .word] := by
    simp only [mainReps, hxi, Xv.Stacking.exportReps, bcfg, cellsBackendConfigBytes,
      cellsFront_repsBytes_init adm hp.frontParts.lowerPublic hp.wrap, Option.getD_some]
  have hrepsEntry : mainReps { a.xl with main := entryFn } bcfg.reps = [.word] := by
    simp only [mainReps, hxf, Xv.Stacking.exportReps, bcfg, cellsBackendConfigBytes,
      cellsFront_repsBytes_entry a.front entryFn, Option.getD_some]
  have hsimInit : Sim (Lifted Backend.StackFinal)
      (fun k => (a.backend.stacked.program.blocks.size + 1) * (2 * k + 1))
      (fun k => Lir.eval { a.optLir with main := a.front.lowered.runtime.init } k
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx)
      L.linked.initCall := by
    have hinv₀ : EntryInv { a.xl with main := a.front.lowered.runtime.init } bcfg.reps
        (L.linked.driver.core [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes)
        L.linked.driver.ret [L.linked.driver.size, L.linked.driver.budget]
        L.linked.driver.lirMem L.linked.driver.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by rw [hrepsInit]; rfl
        fit := by rw [hrepsInit]; exact X86.Driver.argsFit_words _ }
    have h0 := Backend.call_sim_exportFor hp.select hp.validate hp.emit hp.apart hxi
      (hxic.trans rfl) [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem
      L.linked.driver.ctx _ L.linked.driver.base L.linked.driver.ret L.linked.driver.flags
      hinv₀ hD.retOut
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym] using h0
  have hsimEntry : ∀ (w : Word) (mem'' : Memory) (bytes' : Word → UInt8),
      EntryBase (L.rootDriver.core [w] bytes') L.rootDriver.ret mem'' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal)
        (fun k => (a.backend.stacked.program.blocks.size + 1) * (2 * k + 1))
        (fun k => Lir.eval { a.optLir with main := entryFn } k [w] mem'' L.linked.driver.ctx)
        (rootCallWords L rL [w] bytes') := by
    intro w mem'' bytes' hbase
    have hinv : EntryInv { a.xl with main := entryFn } bcfg.reps
        (L.rootDriver.core [w] bytes') L.rootDriver.ret [w] mem'' L.rootDriver.ctx :=
      { toEntryBase := hbase
        args := by rw [hrepsEntry]; rfl
        fit := by rw [hrepsEntry]; exact argsFit_words_replicate 1 _ }
    have h1 := Backend.call_sim_exportFor hp.select hp.validate hp.emit hp.apart hxf
      (hxfc.trans hEntryC) [w] mem'' L.rootDriver.ctx _ L.rootDriver.base L.rootDriver.ret
      L.rootDriver.flags hinv hsite.retOut
    show Sim _ _ (fun k => Lir.eval _ k [w] mem'' L.rootDriver.ctx)
      (fun k => rootCallWords L rL [w] bytes' k)
    simpa only [rootCallWords, X86.LinkedAt.rootCallWords, hobj, hrSymEq] using h1
  obtain ⟨rootFn, vBa, firArg, hsrc0, hvBa, hSrcFir, hEntry⟩ :=
    entry_sim_of_layout hp.frontOk hcov hp.wrap hp.rootsEq hhead hids hlay pArr pList bs adm hD
  obtain ⟨cm, hFirTgt⟩ := cells_callBytes_sim_of_eval adm hp.frontParts.lowerPublic hp.wrap
    (L := L) (r := rL) (hrTy.trans hrty) hind hfl hD hsite hsimInit hsimEntry hEntry
  have hFirRef := hFirTgt.refines (Fir.run_mono a.fir rootFn [firArg]) (callBytes_mono_b L rL bs)
  rw [hrTy] at hFirRef
  exact ⟨vBa, hsrc0, hvBa, compose_source_viewed_cells hSrcFir hFirRef⟩

/-- **End-to-end `Src` → `X86.Exe.Bytes.callBytes` behavioural refinement for optimized + GC
`runOptCellsBytes`** on any field-less enumeration result (including `Bool`). -/
theorem soundOptCellsBytes_at {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    (hcov : CellsReplayBytesEntriesCover cfg ll a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : byteLayoutOkCells a ids = true)
    {sig : Rt.Sig} {idx : Nat} {ctors : List (List Rt.FoTy)}
    (hrty : r.ty = some (sig, .ind idx))
    (hind : sig.inds[idx]? = some ctors) (hfl : ctors.all List.isEmpty = true)
    {L : LinkedAt} {rL : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : rL.symbol = bytesSymbol r.symbol)
    (hrTy : rL.ty = r.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ vBa,
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => callBytes L rL bs k) := by
  obtain ⟨prog', entryFn, entrySym, hp⟩ := runOptCellsBytes_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hp.frontOk
  obtain ⟨hinitF, hinitLt, ⟨entryF, hEntryF, hEntryC⟩, hEntryLt⟩ :=
    wrapCellsBytes_init_entry_funcs hp.frontParts.lowerPublic hp.wrap
  obtain ⟨_, _, sym, -, -, hlr0, -, -, -, hsym, -⟩ :=
    cells_head_root_of_parts hp.frontOk hp.rootsEq hhead
  obtain ⟨_, _, symW, _, -, hlr0W, -, -, -, -, -, -, -, -, hEntrySymEq, -, -, -, -, -⟩ :=
    wrapCellsBytesProgram_spec hp.wrap
  have hlr0W' : a.lowered.runtime.roots[0]? = some (_, symW) := hlr0W
  rw [hlr0] at hlr0W'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0W'
  obtain ⟨-, rfl⟩ := hlr0W'
  have hrSymEq : rL.symbol = entrySym := by rw [hrSym, hsym, hEntrySymEq]
  have hinitF' := stubCellsProgram_get_sysvExport hinitF rfl
  have hEntryF' := stubCellsProgram_get_sysvExport hEntryF hEntryC
  have hinitLt' : a.front.lowered.runtime.init < (stubCellsProgram prog').funcs.size := by
    rw [stubCellsProgram, NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]
    exact hinitLt
  have hEntryLt' : entryFn < (stubCellsProgram prog').funcs.size := by
    rw [stubCellsProgram, NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]
    exact hEntryLt
  obtain ⟨Gi, hGi, hGiconv, -⟩ := OptReplay.optStage_func hp.optStage hinitF'
  obtain ⟨Ge, hGe, hGeconv, -⟩ := OptReplay.optStage_func hp.optStage hEntryF'
  obtain ⟨init', Gi', hmapInit, hGi', hGi'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGi (hGiconv.trans rfl)
  obtain ⟨entry', Ge', hmapEntry, hGe', hGe'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGe (hGeconv.trans hEntryC)
  have hcomp1 : (Lir.Gc.compactExports a.optLir).1 = a.compactLir := by rw [hp.compactEq]
  have hcomp2 : (Lir.Gc.compactExports a.optLir).2 = a.gcMap := by rw [hp.compactEq]
  have hsel' : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv := by
    rw [hcomp1]; exact hp.select
  let bcfg := cellsOptBackendConfigBytes cfg a.front entryFn c.cells.base a.gcMap
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hsel' hp.validate hGi'
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hsel' hp.validate hGe'
  have hrepsInit : bcfg.reps init' = some [.word, .word] := by
    show Lir.Gc.remapReps a.gcMap (a.front.repsBytes entryFn) init' = some [.word, .word]
    rw [← hcomp2]
    unfold Lir.Gc.compactExports at hmapInit ⊢
    rw [Lir.Gc.remapReps_at hmapInit]
    exact cellsFront_repsBytes_init adm hp.frontParts.lowerPublic hp.wrap
  have hrepsEntry : bcfg.reps entry' = some [.word] := by
    show Lir.Gc.remapReps a.gcMap (a.front.repsBytes entryFn) entry' = some [.word]
    rw [← hcomp2]
    unfold Lir.Gc.compactExports at hmapEntry ⊢
    rw [Lir.Gc.remapReps_at hmapEntry]
    exact cellsFront_repsBytes_entry a.front entryFn
  have hsimInit : Sim (Lifted Backend.StackFinal)
      (fun k => Lir.Opt.traceClock c.trace ((a.backend.stacked.program.blocks.size + 1) * (2 * k + 1)))
      (fun k => Lir.eval { prog' with main := a.front.lowered.runtime.init } k
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx)
      L.linked.initCall := by
    have hinv₀ : EntryInv { a.xl with main := init' } bcfg.reps
        (L.linked.driver.core [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.initBytes)
        L.linked.driver.ret [L.linked.driver.size, L.linked.driver.budget]
        L.linked.driver.lirMem L.linked.driver.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by
          show _ = wrapperArgs (mainReps { a.xl with main := init' } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hrepsInit, Option.getD_some]; rfl
        fit := by
          show ArgsFit (mainReps { a.xl with main := init' } bcfg.reps) _
          simp only [mainReps, hxi, Xv.Stacking.exportReps, hrepsInit, Option.getD_some]
          exact X86.Driver.argsFit_words _ }
    have h0 := OptReplay.call_sim_export_optStage_gc hp.optStage hinitLt' hGi (hGiconv.trans rfl)
      hmapInit hsel' hp.validate hp.emit hp.apart hxi (hxic.trans hGi'conv)
      [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx
      _ L.linked.driver.base L.linked.driver.ret L.linked.driver.flags hinv₀ hD.retOut
    have hev : ∀ clock,
        Lir.eval { stubCellsProgram prog' with main := a.front.lowered.runtime.init } clock
          [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx =
        Lir.eval { prog' with main := a.front.lowered.runtime.init } clock
          [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx :=
      fun clock => stubCellsProgram_eval_sysvExport hinitF rfl clock _ _ _
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym, hev] using h0
  have hsimEntry : ∀ (w : Word) (mem'' : Memory) (bytes' : Word → UInt8),
      EntryBase (L.rootDriver.core [w] bytes') L.rootDriver.ret mem'' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal)
        (fun k => Lir.Opt.traceClock c.trace ((a.backend.stacked.program.blocks.size + 1) * (2 * k + 1)))
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem'' L.linked.driver.ctx)
        (rootCallWords L rL [w] bytes') := by
    intro w mem'' bytes' hbase
    have hinv : EntryInv { a.xl with main := entry' } bcfg.reps
        (L.rootDriver.core [w] bytes') L.rootDriver.ret [w] mem'' L.rootDriver.ctx :=
      { toEntryBase := hbase
        args := by
          show _ = wrapperArgs (mainReps { a.xl with main := entry' } bcfg.reps) _
          simp only [mainReps, hxf, Xv.Stacking.exportReps, hrepsEntry, Option.getD_some]; rfl
        fit := by
          show ArgsFit (mainReps { a.xl with main := entry' } bcfg.reps) _
          simp only [mainReps, hxf, Xv.Stacking.exportReps, hrepsEntry, Option.getD_some]
          exact argsFit_words_replicate 1 _ }
    have h1 := OptReplay.call_sim_export_optStage_gc hp.optStage hEntryLt' hGe (hGeconv.trans hEntryC)
      hmapEntry hsel' hp.validate hp.emit hp.apart hxf (hxfc.trans hGe'conv)
      [w] mem'' L.rootDriver.ctx _ L.rootDriver.base L.rootDriver.ret L.rootDriver.flags
      hinv hsite.retOut
    have hev : ∀ clock,
        Lir.eval { stubCellsProgram prog' with main := entryFn } clock [w] mem'' L.rootDriver.ctx =
        Lir.eval { prog' with main := entryFn } clock [w] mem'' L.rootDriver.ctx :=
      fun clock => stubCellsProgram_eval_sysvExport hEntryF hEntryC clock _ _ _
    show Sim _ _ (fun k => Lir.eval _ k [w] mem'' L.rootDriver.ctx)
      (fun k => rootCallWords L rL [w] bytes' k)
    simpa only [rootCallWords, X86.LinkedAt.rootCallWords, hobj, hrSymEq, hev] using h1
  obtain ⟨rootFn, vBa, firArg, hsrc0, hvBa, hSrcFir, hEntry⟩ :=
    entry_sim_of_layout hp.frontOk hcov hp.wrap hp.rootsEq hhead hids hlay pArr pList bs adm hD
  obtain ⟨cm, hFirTgt⟩ := cells_callBytes_sim_of_eval adm hp.frontParts.lowerPublic hp.wrap
    (L := L) (r := rL) (hrTy.trans hrty) hind hfl hD hsite hsimInit hsimEntry hEntry
  have hFirRef := hFirTgt.refines (Fir.run_mono a.fir rootFn [firArg]) (callBytes_mono_b L rL bs)
  rw [hrTy] at hFirRef
  exact ⟨vBa, hsrc0, hvBa, compose_source_viewed_cells hSrcFir hFirRef⟩

end IxCC.Recheck.RcReplay
