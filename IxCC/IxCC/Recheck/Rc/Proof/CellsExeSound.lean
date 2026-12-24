import IxCC.Recheck.Rc.Proof.CellsObjectSound
import IxCC.X86.Exe.Cells.Proof.Sound
import IxCC.Cfg.Rc.Proof.NatCells.BoxRun
import IxCC.Recheck.Proof.Middle

/-! # End-to-End ELF Executable Soundness for Counted Cells (`PlainShowsBig`, `PlainExeOutcomeBig`)

Composes `X86.Exe.Cells.cells_shell_sound` with `cells_linkedAt_callBig_refines` (both direct
`Backend.emit` and `OptReplay.optStage` + `Lir.Gc.compactExports`) and the full front-end chain
(`CheckedProgram → Lam → Anf → Fir.lowerArr → FirOpt.runRaw → Box.run → plainLowerFir`):

* `cells_textSize_of_emit`: the text size recorded in a certified cells executable equals the
  backend artifact's encoded text size.
* `PlainExeOutcomeBig`, `PlainShowsBig.refines_exeBig`: lifts `PlainShowsBig` (over
  `LinkedAt.callBig`) to a pure source-level specification of every finite Linux syscall trace of
  the standalone cells ELF executable, for arbitrary-size decimal `Nat` arguments.
* `cells_exe_showsBig`, `cells_opt_exe_showsBig` (+ `_of_none`): FIR-level soundness of a
  certified cells executable.
* `cells_source_fir_retained`, `cells_src_callBig_refines`, `cells_src_exe_showsBig`,
  `cells_src_opt_exe_showsBig` (+ `_of_none`): full `Src` (`CheckedProgram`) to ELF-bytes
  soundness on arbitrary-size `Nat` inputs. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Lang Obs Result Sim)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Proof (ownTables)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86 (Driver Linked LinkedAt)
open IxCC.X86.Exe (ResultKind fileBase)
open IxCC.X86.Exe.Process (Sys ArgsOk Loaded Trace linkedOf started)
open IxCC.X86.Exe.Plain (PlainRefused ReportsMsg PrintsResult PlainCallMatchesBig
  PlainShowsBig PlainRootMatches parseArgsListBig parseArgsListBig_ok_length)
open IxCC.X86.Exe.Cells (Certified cells_shell_sound cellsFileFacts)

/-! ## Section 1: Certified Cells Text Size & Big-`Nat` ELF Outcome Specification -/

/-- The text size embedded in a cells `Certified` executable equals the encoded text size of the
backend artifact that produced `input.object`. -/
theorem cells_textSize_of_emit {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hemit : Backend.emit xl bcfg = .ok art) {input : X86.Exe.Input}
    (hobj : input.object = art.object) (ce : Certified input) :
    ce.checked.plan.placement.textSize = art.encoded.text.size := by
  obtain ⟨emInput, he⟩ := Backend.emit_parts hemit
  have ht := he.object.text
  rw [he.encoded] at ht
  obtain ⟨parsed, hp, hsize, -⟩ := (cellsFileFacts ce).text
  have hpt : X86.ELFRead.text? art.object = some parsed.text := by
    simp [X86.ELFRead.text?, ← hobj, hp]
  have hEq : parsed.text = art.encoded.text := Option.some.inj (hpt.symm.trans ht)
  exact hsize.symm.trans (congrArg ByteArray.size hEq)

/-- The `Obs` corresponding to `(result, v)` on the big-`Nat` cells shell. -/
def resultObsBig : ResultKind → Nat → Obs
  | .nat, v => .nat v
  | .enum _, v => .ctor v []

/-- Source-level observable syscall-trace specification for a standalone cells ELF executable on
arbitrary-size decimal `Nat` arguments (`parseArgsListBig`). -/
def PlainExeOutcomeBig (srcEval : List Nat → Option Obs → Prop) (goesWrong : List Nat → Prop)
    (arity : Nat) (result : ResultKind) (D : Nat) (args : List (List Nat))
    (σ : List Sys) : Prop :=
  PlainRefused arity D σ ∨
  σ <+: started D ∨
  ∃ ρ, σ = started D ++ ρ ∧
    ((args.length ≠ arity ∨ args = []) ∧ ReportsMsg arity .count ρ ∨
     args.length = arity ∧
      match parseArgsListBig args with
      | .bad => ReportsMsg arity .numeral ρ
      | .ok ns =>
        (∃ v, PlainCallMatchesBig result (.ok (some (resultObsBig result v))) (.value v) ∧
              srcEval ns (some (resultObsBig result v)) ∧
              (PrintsResult result v ρ ∨ 2 ^ 63 ≤ v ∧ ReportsMsg arity .heap ρ)) ∨
        (∃ o, PlainCallMatchesBig result (.ok o) .notValue ∧
              srcEval ns o ∧ ReportsMsg arity .notValue ρ) ∨
        (∃ m, (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∧ ReportsMsg arity m ρ) ∨
        ρ = [] ∨
        goesWrong ns)

/-- Lift `PlainShowsBig` (over `objPlainCallBig`) to `PlainExeOutcomeBig` via any per-call
two-site `LinkedAt.callBig` soundness & safety theorem at root `0`. -/
theorem PlainShowsBig.refines_exeBig
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {σ : List Sys}
    {srcEval : List Nat → Option Obs → Prop} {goesWrong : List Nat → Prop}
    (hroot0 : roots[0]? = some r0)
    (hRefOk : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site) (k : Nat) (o : Option Obs),
      ns.length = arity → Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      (linkedOf obj roots Drv site).callBig r0 ns k = .ok o →
      srcEval ns o ∨ goesWrong ns)
    (hRefWrong : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site) (k : Nat),
      ns.length = arity → Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      ¬ goesWrong ns →
      ¬ ((linkedOf obj roots Drv site).callBig r0 ns k).GoesWrong)
    (hs : PlainShowsBig (linkedOf obj roots) textSize arity result D args σ) :
    PlainExeOutcomeBig srcEval goesWrong arity result D args σ := by
  rcases hs with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  · refine .inr (.inr ⟨ρ, heq, ?_⟩)
    rcases hbody with hwrong | ⟨hlen, hparse⟩
    · exact .inl hwrong
    · refine .inr ⟨hlen, ?_⟩
      cases hp : parseArgsListBig args with
      | bad => rw [hp] at hparse; exact hparse
      | ok ns =>
        rw [hp] at hparse
        have hnsLen : ns.length = arity := (parseArgsListBig_ok_length hp).trans hlen
        rcases hparse with ⟨v, hobj, hpr⟩ | ⟨hobj, hrep⟩ | ⟨m, hobj, hrep⟩ | ⟨_, rfl⟩ | hstuck
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
          subst hrEq
          cases result with
          | nat =>
            rcases hRefOk ns Drv site k (some (.nat v)) hnsLen hD hR hcm with hse | hgw
            · exact .inl ⟨v, rfl, hse, hpr⟩
            · exact .inr (.inr (.inr (.inr hgw)))
          | enum n =>
            rcases hcm with ⟨hres, hvlt⟩
            rcases hRefOk ns Drv site k (some (.ctor v [])) hnsLen hD hR hres with hse | hgw
            · exact .inl ⟨v, ⟨rfl, hvlt⟩, hse, hpr⟩
            · exact .inr (.inr (.inr (.inr hgw)))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
          subst hrEq
          cases result with
          | nat =>
            rcases hcm with hres | ⟨o, hres, hne⟩
            · rcases hRefOk ns Drv site k none hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
            · rcases hRefOk ns Drv site k (some o) hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
          | enum n =>
            rcases hcm with hres | ⟨o, hres, hne⟩
            · rcases hRefOk ns Drv site k none hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
            · rcases hRefOk ns Drv site k (some o) hnsLen hD hR hres with hse | hgw
              · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
              · exact .inr (.inr (.inr (.inr hgw)))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
          have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
          subst hrEq
          cases m with
          | heap => exact .inr (.inr (.inl ⟨.heap, .inl rfl, hrep⟩))
          | stack => exact .inr (.inr (.inl ⟨.stack, .inr (.inl rfl), hrep⟩))
          | natOverflow => exact .inr (.inr (.inl ⟨.natOverflow, .inr (.inr rfl), hrep⟩))
          | trap =>
            by_cases hgw : goesWrong ns
            · exact .inr (.inr (.inr (.inr hgw)))
            · exfalso
              have hnot := hRefWrong ns Drv site k hnsLen hD hR hgw
              rw [hcm] at hnot
              exact hnot trivial
          | count | numeral | notValue | confine | abi => cases hcm
        · exact .inr (.inr (.inr (.inl rfl)))
        · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hstuck
          have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
          subst hrEq
          by_cases hgw : goesWrong ns
          · exact .inr (.inr (.inr (.inr hgw)))
          · exfalso
            have hnot := hRefWrong ns Drv site k hnsLen hD hR hgw
            rw [hcm] at hnot
            exact hnot trivial

/-! ## Section 2: FIR-Level Certified Cells Executable Soundness -/

/-- `Fir.run F` evaluates root `root` on `ns` to a value related to observation `o` via
`CellsBigObsRel ty`. -/
def FirCellsEval (F : Fir.Program) (root : Fir.FunId) (ty : Option (Rt.Sig × Rt.FoTy))
    (ns : List Nat) (o : Option Obs) : Prop :=
  ∃ k v, Fir.run F k root (Fir.litArgs ns) = .ok v ∧ CellsBigObsRel ty v o

/-- `Fir.run F` goes wrong (traps or gets stuck) on `(root, ns)` at some clock. -/
def FirCellsGoesWrong (F : Fir.Program) (root : Fir.FunId) (ns : List Nat) : Prop :=
  ∃ k, (Fir.run F k root (Fir.litArgs ns)).GoesWrong

private theorem fir_callBig_backward {F : Fir.Program} {root : Fir.FunId}
    {ty : Option (Rt.Sig × Rt.FoTy)} {ns : List Nat} {c : Nat → Result (Option Obs)}
    (href : Sem.Behaviour.Refines (CellsBigObsRel ty)
      (Sem.behaviour fun k => Fir.run F k root (Fir.litArgs ns)) (Sem.behaviour c))
    (hmono : Sem.ClockMono c) :
    (∀ k o, c k = .ok o → FirCellsEval F root ty ns o ∨ FirCellsGoesWrong F root ns) ∧
    (¬ FirCellsGoesWrong F root ns → ∀ k, ¬ (c k).GoesWrong) := by
  have hmonoF := Fir.run_mono F root (Fir.litArgs ns)
  refine ⟨fun k o hc => ?_, fun hsafe k hgw => ?_⟩
  · have hbt : Sem.behaviour c = .terminates o :=
      (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : Sem.behaviour (fun k => Fir.run F k root (Fir.litArgs ns)) = bs at href
    cases href with
    | terminates hrel =>
      rename_i v
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoF).mp hsrc
      exact .inl ⟨k', v, hk', hrel⟩
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoF).mp hsrc
      exact .inr ⟨k', by rw [hk']; trivial⟩
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : Sem.behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Sem.behaviour (fun k => Fir.run F k root (Fir.litArgs ns)) = bs at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoF).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoF).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
    | stuck =>
      have hbt : Sem.behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Sem.behaviour (fun k => Fir.run F k root (Fir.litArgs ns)) = bs at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoF).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩

section FirExe

variable {config : Rt.Config} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
  {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lowered : Cfg.Rc.Public.Lowered}

/-- **FIR-level ELF executable soundness (direct backend)**: every finite syscall trace of a
certified cells executable `ce : X86.Exe.Cells.Certified input` satisfies both `PlainShowsBig`
and `PlainExeOutcomeBig` against `Fir.run F`, for arbitrary-size decimal `Nat` arguments. -/
theorem cells_exe_showsBig
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {root : Fir.FunId} {sym : String}
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + 0) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (FirCellsEval F root r0.ty) (FirCellsGoesWrong F root)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hshows := cells_shell_sound ce hroot0 hrm hargs hload hσ
  have hts : ce.checked.plan.placement.textSize = art.encoded.text.size :=
    cells_textSize_of_emit he hobj ce
  have hle5 : sourceFunction.params.length ≤ 5 := harity ▸ ce.arityOk
  have hRef : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
      ns.length = input.arity →
      Drv.Ok ce.checked.plan.placement.textSize →
      (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
      Sem.Behaviour.Refines (CellsBigObsRel r0.ty)
        (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
        (Sem.behaviour ((linkedOf input.object roots Drv site).callBig r0 ns)) := by
    intro ns Drv site hlen hD hsite
    rw [hts] at hD hsite
    exact cells_linkedAt_callBig_refines adm accepted h0 entries exported huser sourceLookup hle5
      hs hv he hapart hreps (L := linkedOf input.object roots Drv site) (r := r0)
      hobj rfl (hrm.1.trans hrootSym) hD hsite (hlen.trans harity)
  refine ⟨hshows, PlainShowsBig.refines_exeBig hroot0 ?_ ?_ hshows⟩
  · intro ns Drv site k o hlen hD hsite hc
    exact (fir_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).1 k o hc
  · intro ns Drv site k hlen hD hsite hsafe
    exact (fir_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).2 hsafe k

/-- **FIR-level ELF executable soundness (optimized + GC backend)**. -/
theorem cells_opt_exe_showsBig
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {root : Fir.FunId} {sym : String}
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + 0) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (exported : root ∈ F.exports) (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (FirCellsEval F root r0.ty) (FirCellsGoesWrong F root)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hshows := cells_shell_sound ce hroot0 hrm hargs hload hσ
  have hts : ce.checked.plan.placement.textSize = art.encoded.text.size :=
    cells_textSize_of_emit he hobj ce
  have hle5 : sourceFunction.params.length ≤ 5 := harity ▸ ce.arityOk
  have hRef : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
      ns.length = input.arity →
      Drv.Ok ce.checked.plan.placement.textSize →
      (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
      Sem.Behaviour.Refines (CellsBigObsRel r0.ty)
        (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
        (Sem.behaviour ((linkedOf input.object roots Drv site).callBig r0 ns)) := by
    intro ns Drv site hlen hD hsite
    rw [hts] at hD hsite
    exact cells_opt_linkedAt_callBig_refines adm accepted h0 entries exported huser sourceLookup
      hle5 ho hs hv he hapart hreps (L := linkedOf input.object roots Drv site) (r := r0)
      hobj rfl (hrm.1.trans hrootSym) hD hsite (hlen.trans harity)
  refine ⟨hshows, PlainShowsBig.refines_exeBig hroot0 ?_ ?_ hshows⟩
  · intro ns Drv site k o hlen hD hsite hc
    exact (fir_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).1 k o hc
  · intro ns Drv site k hlen hD hsite hsafe
    exact (fir_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).2 hsafe k

theorem cells_exe_showsBig_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (FirCellsEval F root r0.ty) (FirCellsGoesWrong F root)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_exe_showsBig adm accepted h0 (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hs hv he hapart hreps ce hobj harity hrootSym hroot0 hrm hargs hload hσ

theorem cells_opt_exe_showsBig_of_none
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (exported : root ∈ F.exports)
    (sourceLookup : F.fun? root = some sourceFunction)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (FirCellsEval F root r0.ty) (FirCellsGoesWrong F root)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_opt_exe_showsBig adm accepted h0 (cellsEntriesCover_of_none hnone) exported
    (userSet_of_export exported fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup ho hs hv he hapart hreps ce hobj harity hrootSym hroot0 hrm hargs hload hσ

end FirExe

/-! ## Section 3: Full Front-to-ELF-Bytes Soundness (`Src → ... → Box.run → plainLowerFir → ELF`) -/

section SrcToExe

/-- **Full counted-cells front retained refinement**: composes any source language `s` refined by
`lam`, `Recheck.anfOf`, `Fir.lowerArr`, `Own.Plain.FirOpt.runRaw`, `Cfg.Rc.NatCells.Box.run`, and
`Own.Plain.plainLowerFir`. -/
theorem cells_source_fir_retained_of {c : Recheck.Cert} {src : Src.Program} {lam : Lam.Program}
    {anf : Anf.Program} {rawFir F : Fir.Program} {copyGate : Own.Plain.CopyGate.Gate}
    {S : Type} [Lang (Nat × List Nat) S] (s : S)
    (hS : Sem.Refines s lam)
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (i : Nat × List Nat) (hi : Recheck.Covered c.mid src lam anf i) :
    Sem.Behaviour.Refines
      (fun value logical => SourceArrFirWitness anf (Lang.obs (S := S) value) logical)
      (Lang.behaviour s i) (Lang.behaviour F i) := by
  subst hF
  have hfront := Sem.RefinesOn.refines_trans hS (Recheck.anfOf_refines hanf) i hi
  have hraw := (lowerArr_retained hfir i).refines (Lang.mono anf i) (Lang.mono rawFir i)
  have hopt := (Own.Plain.FirOpt.runRaw_sim (A := copyGate) rawFir i).refines
    (Lang.mono rawFir i) (Lang.mono (Own.Plain.FirOpt.runRaw copyGate rawFir) i)
  have hbox := (Cfg.Rc.NatCells.Box.run_sim (Own.Plain.FirOpt.runRaw copyGate rawFir) i).refines
    (Lang.mono (Own.Plain.FirOpt.runRaw copyGate rawFir) i)
    (Lang.mono (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i)
  have hplain := (Own.Plain.FirOpt.plainLowerFir_sim
    (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i).refines
    (Lang.mono (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)) i)
    (Lang.mono (Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir))) i)
  have h1 := (hraw.trans hopt).mono fun _ _ ⟨_, hw, heq⟩ => heq ▸ hw
  have h2 := (h1.trans hbox).mono fun _ _ ⟨_, hw, heq⟩ => heq ▸ hw
  have h3 := (h2.trans hplain).mono fun _ _ ⟨_, hw, heq⟩ => heq ▸ hw
  exact (hfront.trans h3).mono fun _ _ ⟨value, observed, retained⟩ =>
    ⟨value, observed.symm, retained⟩

/-- Full counted-cells front retained refinement for `CheckedProgram` (`⟨src, checked⟩`). -/
theorem cells_source_fir_retained {c : Recheck.Cert} {src : Src.Program}
    {checked : Src.Relevance.Checked} {lam : Lam.Program} {st : Lam.Erase.Stats}
    {anf : Anf.Program} {rawFir F : Fir.Program} {copyGate : Own.Plain.CopyGate.Gate}
    (herase : Lam.erase src checked = .ok (lam, st))
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (i : Nat × List Nat) (hi : Recheck.Covered c.mid src lam anf i) :
    Sem.Behaviour.Refines
      (fun value logical => SourceArrFirWitness anf
        (Lang.obs (S := CheckedProgram) value) logical)
      (Lang.behaviour (⟨src, checked⟩ : CheckedProgram) i) (Lang.behaviour F i) :=
  cells_source_fir_retained_of (⟨src, checked⟩ : CheckedProgram)
    (Lam.Erase.Proof.erase_refines herase) hanf hfir hF i hi

/-- `CellsBigObsRel` bridges `SourceArrFirWitness` to `Sem.viewResult` for `treeViewOf`. -/
private theorem cellsBigObsRel_view {anf : Anf.Program} {ty : Option (Rt.Sig × Rt.FoTy)}
    {source : Option Obs} {logical : Fir.Val} {observed : Option Obs}
    (witness : SourceArrFirWitness anf source logical)
    (hobs : CellsBigObsRel ty logical observed) :
    Result.Refines Eq
      (Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 source)
      (.ok observed) := by
  unfold CellsBigObsRel at hobs
  unfold treeViewOf Sem.viewResult
  cases ty with
  | none => exact .ok hobs.symm
  | some pair =>
    obtain ⟨sig, t⟩ := pair
    cases source with
    | none => exact .stuck
    | some srcObs =>
      cases hview : Rt.Rc.Procs.Readback.treeView anf.ctors sig t srcObs with
      | none => simp only [Option.bind_some, hview, Option.map_none]; exact .stuck
      | some target =>
        simp only [Option.bind_some, hview, Option.map_some]
        obtain ⟨_, related, obsEq⟩ := witness.value
        exact .ok (hobs (treeView_of_arrVR related obsEq hview)).symm

/-- Compose `cells_source_fir_retained_of` with any `Fir.run` → `LinkedAt.callBig` behavioural
refinement at root `0`, yielding exact equality refinement from the viewed source language. -/
theorem cells_src_callBig_refines_of {c : Recheck.Cert} {src : Src.Program} {lam : Lam.Program}
    {anf : Anf.Program} {rawFir F : Fir.Program} {copyGate : Own.Plain.CopyGate.Gate}
    {S : Type} [Lang (Nat × List Nat) S] (s : S)
    (hS : Sem.Refines s lam)
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    {root : Fir.FunId} {sourceFunction : Fir.Fun}
    (hexp0 : F.exports[0]? = some root)
    (sourceLookup : F.fun? root = some sourceFunction)
    {L : LinkedAt} {r : Linked.Root} {ns : List Nat}
    (arity : ns.length = sourceFunction.params.length)
    (hcov : Recheck.Covered c.mid src lam anf (0, ns))
    (hback : Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run F clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns))) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨s, treeViewOf anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed S) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  have hfront := cells_source_fir_retained_of s hS hanf hfir hF (0, ns) hcov
  have hfirEq : Lang.behaviour F (0, ns) =
      Sem.behaviour (fun clock => Fir.run F clock root (Fir.litArgs ns)) := by
    show Sem.behaviour (Fir.firRun F (0, ns)) = _
    congr 1
    funext clock
    unfold Fir.firRun
    simp only [hexp0, sourceLookup]
    exact Sem.entryRun_exact arity clock
  rw [hfirEq] at hfront
  have hcomp := hfront.trans hback
  rw [Sem.Viewed.behaviour_eq]
  change Sem.Behaviour.Refines Eq
    ((Lang.behaviour s (0, ns)).then fun value =>
      Sem.viewResult (treeViewOf anf.ctors (fun _ => r.ty)) 0 (Lang.obs value))
    (Sem.behaviour (L.callBig r ns))
  generalize Lang.behaviour s (0, ns) = srcB at hcomp ⊢
  generalize Sem.behaviour (L.callBig r ns) = tgtB at hcomp ⊢
  cases hcomp with
  | terminates hrel =>
    obtain ⟨logical, witness, hobs⟩ := hrel
    exact (cellsBigObsRel_view witness hobs).toBehaviour
  | diverges => exact .diverges
  | trap => exact .trap
  | stuck => exact .stuck
  | resource fl => exact .resource fl

/-- Source-level evaluation predicate of a viewed `CheckedProgram` at root `0`. -/
def SrcCellsEval (src : Src.Program) (checked : Src.Relevance.Checked)
    (ctors : List Lam.CtorInfo) (ty : Option (Rt.Sig × Rt.FoTy))
    (ns : List Nat) (o : Option Obs) : Prop :=
  ∃ k v, Lang.run (⟨src, checked⟩ : CheckedProgram) (0, ns) k = .ok v ∧
    treeViewOf ctors (fun _ => ty) 0 (Lang.obs (S := CheckedProgram) v) = some o

/-- Source-level goes-wrong predicate of a viewed `CheckedProgram` at root `0`. -/
def SrcCellsGoesWrong (src : Src.Program) (checked : Src.Relevance.Checked)
    (ctors : List Lam.CtorInfo) (ty : Option (Rt.Sig × Rt.FoTy)) (ns : List Nat) : Prop :=
  ∃ k, (Lang.run
    (⟨⟨src, checked⟩, treeViewOf ctors (fun _ => ty)⟩ : Sem.Viewed CheckedProgram)
    (0, ns) k).GoesWrong

private theorem src_callBig_backward {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {ns : List Nat} {c : Nat → Result (Option Obs)}
    (href : Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨⟨src, checked⟩, treeViewOf ctors (fun _ => ty)⟩ :
          Sem.Viewed CheckedProgram) (0, ns))
      (Sem.behaviour c))
    (hmono : Sem.ClockMono c) :
    (∀ k o, c k = .ok o →
      SrcCellsEval src checked ctors ty ns o ∨ SrcCellsGoesWrong src checked ctors ty ns) ∧
    (¬ SrcCellsGoesWrong src checked ctors ty ns → ∀ k, ¬ (c k).GoesWrong) := by
  let V : Sem.Viewed CheckedProgram :=
    ⟨⟨src, checked⟩, treeViewOf ctors (fun _ => ty)⟩
  have hmonoV := Lang.mono V (0, ns)
  refine ⟨fun k o hc => ?_, fun hsafe k hgw => ?_⟩
  · have hbt : Sem.behaviour c = .terminates o :=
      (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : Lang.behaviour V (0, ns) = bs at href
    cases href with
    | terminates hEq =>
      subst hEq
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoV).mp hsrc
      obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok hk'
      exact .inl ⟨k', v, hv, hview⟩
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
      exact .inr ⟨k', by rw [hk']; trivial⟩
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : Sem.behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩
    | stuck =>
      have hbt : Sem.behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe ⟨k', by rw [hk']; trivial⟩

section SrcExeTheorems

variable {config : Rt.Config} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
  {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
  {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lowered : Cfg.Rc.Public.Lowered}

/-- **Full end-to-end `Src` → ELF-bytes soundness for counted cells (direct backend)**:
every finite Linux syscall trace of a certified cells executable `ce.checked.bytes` loaded with
`ArgsOk args` satisfies `PlainShowsBig` AND `PlainExeOutcomeBig` directly against `CheckedProgram`
(`Src` evaluation), for arbitrary-size decimal `Nat` arguments. -/
theorem cells_src_exe_showsBig
    {c : Recheck.Cert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {anf : Anf.Program} {rawFir : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate}
    (herase : Lam.erase src checked = .ok (lam, st))
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {root : Fir.FunId} {sym : String}
    (hexp0 : F.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + 0) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → Recheck.Covered c.mid src lam anf (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval src checked anf.ctors r0.ty)
      (SrcCellsGoesWrong src checked anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have exported : root ∈ F.exports := List.mem_of_getElem? hexp0
  have hshows := cells_shell_sound ce hroot0 hrm hargs hload hσ
  have hts : ce.checked.plan.placement.textSize = art.encoded.text.size :=
    cells_textSize_of_emit he hobj ce
  have hle5 : sourceFunction.params.length ≤ 5 := harity ▸ ce.arityOk
  have hRef : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
      ns.length = input.arity →
      Drv.Ok ce.checked.plan.placement.textSize →
      (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => r0.ty)⟩ :
            Sem.Viewed CheckedProgram) (0, ns))
        (Sem.behaviour ((linkedOf input.object roots Drv site).callBig r0 ns)) := by
    intro ns Drv site hlen hD hsite
    rw [hts] at hD hsite
    have hback := cells_linkedAt_callBig_refines adm accepted h0 entries exported huser
      sourceLookup hle5 hs hv he hapart hreps (L := linkedOf input.object roots Drv site)
      (r := r0) hobj rfl (hrm.1.trans hrootSym) hD hsite (hlen.trans harity)
    exact cells_src_callBig_refines_of (⟨src, checked⟩ : CheckedProgram)
      (Lam.Erase.Proof.erase_refines herase) hanf hfir hF hexp0 sourceLookup
      (hlen.trans harity) (hcov ns hlen) hback
  refine ⟨hshows, PlainShowsBig.refines_exeBig hroot0 ?_ ?_ hshows⟩
  · intro ns Drv site k o hlen hD hsite hc
    exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).1 k o hc
  · intro ns Drv site k hlen hD hsite hsafe
    exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).2 hsafe k

/-- **Full end-to-end `Src` → ELF-bytes soundness for counted cells (optimized + GC backend)**. -/
theorem cells_src_opt_exe_showsBig
    {c : Recheck.Cert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {anf : Anf.Program} {rawFir : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate}
    (herase : Lam.erase src checked = .ok (lam, st))
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    {root : Fir.FunId} {sym : String}
    (hexp0 : F.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow
        (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))
        ((cellsBase P functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P)).length + 0) ll)
      (ownTables (cellsTablesOf F P pairs slow).base) (ArrBodyCtorOk (arrTablesOf P pairs)))
    (huser : (Cfg.Rc.NatCells.userSet F slow).contains root = true)
    (sourceLookup : F.fun? root = some sourceFunction)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → Recheck.Covered c.mid src lam anf (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval src checked anf.ctors r0.ty)
      (SrcCellsGoesWrong src checked anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have exported : root ∈ F.exports := List.mem_of_getElem? hexp0
  have hshows := cells_shell_sound ce hroot0 hrm hargs hload hσ
  have hts : ce.checked.plan.placement.textSize = art.encoded.text.size :=
    cells_textSize_of_emit he hobj ce
  have hle5 : sourceFunction.params.length ≤ 5 := harity ▸ ce.arityOk
  have hRef : ∀ (ns : List Nat) (Drv : Driver) (site : Driver.Site),
      ns.length = input.arity →
      Drv.Ok ce.checked.plan.placement.textSize →
      (Drv.withSite site).Ok ce.checked.plan.placement.textSize →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => r0.ty)⟩ :
            Sem.Viewed CheckedProgram) (0, ns))
        (Sem.behaviour ((linkedOf input.object roots Drv site).callBig r0 ns)) := by
    intro ns Drv site hlen hD hsite
    rw [hts] at hD hsite
    have hback := cells_opt_linkedAt_callBig_refines adm accepted h0 entries exported huser
      sourceLookup hle5 ho hs hv he hapart hreps (L := linkedOf input.object roots Drv site)
      (r := r0) hobj rfl (hrm.1.trans hrootSym) hD hsite (hlen.trans harity)
    exact cells_src_callBig_refines_of (⟨src, checked⟩ : CheckedProgram)
      (Lam.Erase.Proof.erase_refines herase) hanf hfir hF hexp0 sourceLookup
      (hlen.trans harity) (hcov ns hlen) hback
  refine ⟨hshows, PlainShowsBig.refines_exeBig hroot0 ?_ ?_ hshows⟩
  · intro ns Drv site k o hlen hD hsite hc
    exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).1 k o hc
  · intro ns Drv site k hlen hD hsite hsafe
    exact (src_callBig_backward (hRef ns Drv site hlen hD hsite)
      ((linkedOf input.object roots Drv site).callBig_mono r0 ns)).2 hsafe k

theorem cells_src_exe_showsBig_of_none
    {c : Recheck.Cert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {anf : Anf.Program} {rawFir : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate}
    (herase : Lam.erase src checked = .ok (lam, st))
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (hexp0 : F.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? root = some sourceFunction)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa lowered.runtime.program = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps = Recheck.NatCells.cellsReps lowered)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → Recheck.Covered c.mid src lam anf (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval src checked anf.ctors r0.ty)
      (SrcCellsGoesWrong src checked anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_src_exe_showsBig herase hanf hfir hF adm accepted hexp0 h0
    (cellsEntriesCover_of_none hnone)
    (userSet_of_export (List.mem_of_getElem? hexp0) fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup hs hv he hapart hreps ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

theorem cells_src_opt_exe_showsBig_of_none
    {c : Recheck.Cert} {src : Src.Program} {checked : Src.Relevance.Checked}
    {lam : Lam.Program} {st : Lam.Erase.Stats} {anf : Anf.Program} {rawFir : Fir.Program}
    {copyGate : Own.Plain.CopyGate.Gate}
    (herase : Lam.erase src checked = .ok (lam, st))
    {cap : Nat} (hanf : Recheck.anfOf c src lam cap = .ok anf)
    (hfir : Fir.lowerArr anf = .ok rawFir)
    (hF : F = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw copyGate rawFir)))
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hnone : ∀ op, slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (hexp0 : F.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? root = some sourceFunction)
    {deny : Lir.Opt.CopyDeny} {optLir : Lir.Program} {trace : Lir.Opt.Trace}
    (ho : OptReplay.optStage deny (Recheck.NatCells.stubCellsProgram lowered.runtime.program)
      trace = .ok optLir)
    {isa : Option Xv.Select.IsaTarget} {xv : Xv.VProgram} {outs : List Xv.Alloc.Output}
    {xl : Xv.LProgram} {bcfg : Backend.Config} {art : Backend.Artifact}
    (hs : Xv.Select.selectFor isa (Lir.Gc.compactExports optLir).1 = .ok xv)
    (hv : Xv.Validate.run bcfg.env xv outs = .ok xl)
    (he : Backend.emit xl bcfg = .ok art)
    (hapart : Backend.SymbolsApart art)
    (hreps : bcfg.reps =
      Lir.Gc.remapReps (Lir.Gc.compactExports optLir).2 (Recheck.NatCells.cellsReps lowered))
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = art.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → Recheck.Covered c.mid src lam anf (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval src checked anf.ctors r0.ty)
      (SrcCellsGoesWrong src checked anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_src_opt_exe_showsBig herase hanf hfir hF adm accepted hexp0 h0
    (cellsEntriesCover_of_none hnone)
    (userSet_of_export (List.mem_of_getElem? hexp0) fun op _ h => by rw [hnone op] at h; cases h)
    sourceLookup ho hs hv he hapart hreps ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

end SrcExeTheorems

end SrcToExe

end IxCC.Recheck.RcReplay
