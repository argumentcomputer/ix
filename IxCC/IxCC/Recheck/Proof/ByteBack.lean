import IxCC.Recheck.Bytes
import IxCC.Recheck.Proof.Back
import IxCC.Rt.Proof.LayList
import IxCC.X86.Exe.Bytes.Proof.Spec

/-! # Backend byte-input theorem (`IxCC.Recheck.Proof.ByteBack`)

Proves that for an artifact produced by `Recheck.runBytes` (where root 0's SysV
export wrapper passes its argument as an untagged `ArgRep.word`), the x86-64
standard-input object call `X86.Exe.Bytes.callBytes` simulates `Fir.run` on
`Rt.Proof.firByteList nilInfo consInfo bs` viewed through `a.front.view 0`:

* `runBytes_parts`, `runBytes_runLir`, `runBytes_init`, `runBytes_root`:
  decomposition of `Recheck.runBytes` mirroring `Recheck.Proof.Parts`.
* `callBytes_sim_fir`: composes `Own.Proof.immortal_refines`,
  `Cfg.Proof.lower_correct`, `Rt.lower_correct_checked`, `Rt.Proof.layList_heapAt`,
  `Rt.view_observe`, `Backend.call_sim_export` (with `bcfg.reps = a.lowered.repsBytes`,
  so root 0 gets `mainReps = [.word]`), and `Recheck.observe_eq`.

Existing `Recheck.run` and `Recheck.back_refines` theorems remain untouched. -/

set_option autoImplicit false

namespace IxCC.Recheck

open IxCC.Sem (Result Obs Lang Sim ClockMono)
open IxCC.X86 (Driver Word Memory)
open IxCC.X86.ObjectEval (Lifted call call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv mainReps)
open IxCC.X86.Exe.Bytes (callBytes rootCallWords layList)
open IxCC.Rt.Proof (CtorOk firByteList layList_congr_inLir layList_heapAt)

/-! ## Parts of `Recheck.runBytes` -/

theorem backTypedBytes_parts {cfg : Config} {l : Rt.Lowered} {root : Ixon.Address} {c : Cert}
    {xv : Xv.VProgram} {xl : Xv.LProgram} {stacked : Xv.Stacking.Stacked} {program : X86.Program}
    {exports : List (String × X86.BlockId)}
    (h : backTypedBytes cfg l root c = .ok (xv, xl, stacked, program, exports)) :
    Xv.Select.selectFor cfg.isa l.program = .ok xv ∧ Xv.Validate.run (replayEnv cfg c) xv c.alloc = .ok xl ∧
      Backend.lay xl (backendConfigBytes cfg l root c) = .ok (stacked, program, exports) := by
  unfold backTypedBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hs : Xv.Select.selectFor cfg.isa l.program with
  | error e => simp [hs] at h
  | ok xv' =>
    simp only [hs] at h
    cases hv : Xv.Validate.program (replayEnv cfg c) xv' c.alloc with
    | error e => simp [hv] at h
    | ok u =>
      simp only [hv] at h
      cases ha : Xv.Alloc.applyProgram xv' c.alloc with
      | error e => simp [ha] at h
      | ok xl' =>
        simp only [ha] at h
        cases hl : Backend.lay xl' (backendConfigBytes cfg l root c) with
        | error e => simp [hl] at h
        | ok r =>
          obtain ⟨st, pr, ex⟩ := r
          simp only [hl, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨rfl, ?_, hl⟩
          unfold Xv.Validate.run
          rw [hv]
          exact ha

theorem runBytes_runLir {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a) :
    ∃ f, runLir cfg P c = .ok f ∧ a.src = f.src ∧ a.checked = f.checked ∧ a.lam = f.lam ∧
      a.anf = f.anf ∧ a.fir = f.fir ∧ a.own = f.own ∧ a.cfg = f.cfg ∧ a.lowered = f.lowered ∧
      a.roots = rootsOf cfg f.src f.cfg f.lowered
        ((List.range f.src.roots.length).zip (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))) := by
  unfold runBytes at h
  cases ht : runTypedBytes cfg P c with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [bind, Except.bind] at h
    cases hc : checkSymbols t.stacked.exports with
    | error e => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      simp only at h
      cases hb : Backend.finish t.xl.main t.stacked t.program t.exports t.provenance with
      | error e => rw [hb] at h; cases h
      | ok b =>
        simp only [hb, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h
        unfold runTypedBytes at ht
        cases hf : runLir cfg P c with
        | error e => rw [hf] at ht; cases ht
        | ok f =>
          rw [hf] at ht
          simp only [bind, Except.bind] at ht
          split at ht
          · cases ht
          · rename_i r _
            simp only [pure, Except.pure, Except.ok.injEq] at ht
            subst ht
            exact ⟨f, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`Recheck.runBytes`, part by part.** -/
theorem runBytes_parts {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a) :
    runLir cfg P c = .ok a.front ∧ ∃ xv : Xv.VProgram,
      Xv.Select.selectFor cfg.isa a.lowered.program = .ok xv ∧ Xv.Validate.run (replayEnv cfg c) xv c.alloc = .ok a.xl ∧
      Backend.emit a.xl (backendConfigBytes cfg a.lowered ((a.src.roots.head?.map (·.1)).getD default) c) =
        .ok a.backend ∧
      Backend.SymbolsApart a.backend := by
  unfold runBytes at h
  cases ht : runTypedBytes cfg P c with
  | error e => rw [ht] at h; cases h
  | ok t =>
    rw [ht] at h
    simp only [bind, Except.bind] at h
    cases hc : checkSymbols t.stacked.exports with
    | error e => rw [hc] at h; cases h
    | ok u =>
      rw [hc] at h
      simp only at h
      cases hb : Backend.finish t.xl.main t.stacked t.program t.exports t.provenance with
      | error e => rw [hb] at h; cases h
      | ok b =>
        simp only [hb, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h
        unfold runTypedBytes at ht
        cases hf : runLir cfg P c with
        | error e => rw [hf] at ht; cases ht
        | ok f =>
          rw [hf] at ht
          simp only [bind, Except.bind] at ht
          split at ht
          · cases ht
          · rename_i r hbt
            obtain ⟨xv, xl, stacked, program, exports⟩ := r
            simp only [pure, Except.pure, Except.ok.injEq] at ht
            subst ht
            obtain ⟨hs, hv, hl⟩ := backTypedBytes_parts hbt
            refine ⟨rfl, xv, hs, hv, ?_, ?_⟩
            · have hsym : Backend.checkSymbols stacked.exports = .ok () := by
                unfold checkSymbols at hc
                unfold Backend.checkSymbols
                split at hc
                · rename_i hsh
                  simp only [sharedSymbol?] at hsh
                  rw [hsh]; rfl
                · cases hc
              exact Backend.emit_of_lay_finish rfl hl hsym hb
            · have := checkSymbols_ok hc
              have hst : b.stacked = stacked := finish_stacked hb
              show (b.stacked.exports.map (·.symbol)).Nodup
              rw [hst]; exact this

theorem runBytes_init {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a)
    {xv : Xv.VProgram} (hs : Xv.Select.selectFor cfg.isa a.lowered.program = .ok xv)
    (hv : Xv.Validate.run (replayEnv cfg c) xv c.alloc = .ok a.xl) :
    ∃ xf, a.xl.funcs[a.lowered.init]? = some xf ∧ xf.conv = .sysvExport Rt.Procs.initSymbol ∧
      xf.params.length = 2 := by
  obtain ⟨hf, -⟩ := runBytes_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := runLir_spec hf
  have hinit := Rt.lower_cxInit hlow
  rw [← (Rt.lower_shape hlow).1] at hinit
  obtain ⟨xf, hxf, hc, hp⟩ := Backend.xl_funcFor hs hv hinit
  exact ⟨xf, hxf, hc, hp⟩

theorem runBytes_root {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a)
    {xv : Xv.VProgram} (hs : Xv.Select.selectFor cfg.isa a.lowered.program = .ok xv)
    (hv : Xv.Validate.run (replayEnv cfg c) xv c.alloc = .ok a.xl)
    {r fn : Nat} {sym : String} (hr : a.lowered.roots[r]? = some (fn, sym)) :
    ∃ xf, a.xl.funcs[fn]? = some xf ∧ xf.conv = .sysvExport sym ∧ xf.params.length = cfgParams a.cfg fn ∧
      fn ≠ a.lowered.init := by
  obtain ⟨hf, -⟩ := runBytes_parts h
  obtain ⟨-, -, -, -, -, -, -, hlow⟩ := runLir_spec hf
  have hshape := Rt.lower_shape hlow
  have hex : fn ∈ a.cfg.exports := by
    show fn ∈ a.front.cfg.exports
    rw [← hshape.2]
    exact List.mem_map.2 ⟨_, List.mem_of_getElem? hr, rfl⟩
  have hlt := runLir_exports_lt hf fn hex
  obtain ⟨fd, F, hfd, hF, hconv, hpar⟩ := Rt.Proof.lower_root_func hlow hr hlt
  obtain ⟨xf, hxf, hc, hp⟩ := Backend.xl_funcFor hs hv hF
  refine ⟨xf, hxf, hc.trans hconv, ?_, ?_⟩
  · rw [hp, hpar]
    show fd.params.length = ((a.cfg.fun? fn).map (·.params.length)).getD 0
    rw [show a.cfg = a.front.cfg from rfl, hfd]; rfl
  · rw [show a.lowered.init = a.front.lowered.init from rfl, hshape.1]
    exact Nat.ne_of_lt hlt

/-! ## Helper: `wrapperArgs` and `ArgsFit` for a single `.word` argument -/

private theorem wrapperArgs_one_word (D : Driver) (w : Word) (bytes : Word → UInt8) :
    Xv.Stacking.Proof.wrapperArgs [.word] (D.core [w] bytes) = [w] :=
  rfl

private theorem argsFit_one_word (core : X86.Core) :
    Xv.Stacking.Proof.ArgsFit [.word] core := by
  intro r rep hm hnat
  simp [Xv.Stacking.sysvArgs] at hm
  rw [hm.2] at hnat
  cases hnat

/-! ## Helper: `callBytes` monotonicity -/

private theorem rootCallWords_mono (L : X86.LinkedAt) (r : X86.Linked.Root) (args : List Word)
    (bytes : Word → UInt8) : ClockMono (rootCallWords L r args bytes) :=
  call_mono _ _ _ _ _

private theorem callBytes_mono (L : X86.LinkedAt) (r : X86.Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes L r bs) := by
  refine ClockMono.bind (call_mono _ _ _ _ _) fun v₀ => ?_
  cases layList L.linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some p => exact ClockMono.bind (rootCallWords_mono _ _ _ _) fun _ => ClockMono.const _

private theorem sim_of_target_resource {α β : Type} {R : α → β → Prop} {f : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} (hm : ClockMono c₂) {k₀ : Nat} {fl : Sem.Resource}
    (hres : c₂ k₀ = .resource fl) : Sim R f c₁ c₂ where
  forward _ _ := ⟨k₀, by rw [hres]; exact .resource fl⟩
  timeout k _ := by
    by_cases ht : c₂ k = .timeout
    · exact .inl ht
    · refine .inr ⟨fl, ?_⟩
      rw [hm.eq_of_ne_timeout ht (by rw [hres]; simp), hres]

/-! ## Backend byte-call simulation (`Fir` → `X86.Exe.Bytes.callBytes`) -/

/-- **Backend byte-input simulation**: for an artifact accepted by `Recheck.runBytes`,
on any driver keeping its contract at both call sites, if `List.nil` and `List.cons`
satisfy the `layList` runtime layout (`CtorOk`, tag 0 fieldless, tag 1 arity-2 boxed),
then `X86.Exe.Bytes.callBytes` on `bs` simulates `Fir.run` on `firByteList ... bs`
viewed at `a.front.view 0`. -/
theorem callBytes_sim_fir {cfg : Config} {P : Src.Program} {c : Cert} {a : Artifact}
    (h : runBytes cfg P c = .ok a)
    {D : Driver} {s : Driver.Site}
    (hD : D.Ok a.backend.encoded.text.size)
    (hsite : (D.withSite s).Ok a.backend.encoded.text.size)
    {fn : Nat} {sym : String} (hr : a.lowered.roots[0]? = some (fn, sym))
    {nilInfo consInfo : Fir.CtorInfo}
    (hNilOk : CtorOk (Rt.Lower.tables a.cfg) nilInfo) (hNilTag : nilInfo.tag = 0)
    (hNilFl : nilInfo.fieldless = true)
    (hConsOk : CtorOk (Rt.Lower.tables a.cfg) consInfo) (hConsTag : consInfo.tag = 1)
    (hConsAr : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    (bs : List UInt8) :
    Sim Eq (fun k => (a.blocks + 1) * (2 * k + 1) + 1)
      (fun k => (Fir.run a.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
        Sem.viewResult a.front.view 0 (Fir.obsV fv))
      (fun k => callBytes (a.linkedAt D s) (rootOf a 0 fn sym) bs k) := by
  obtain ⟨hf, xv, hs, hv, he, hapart⟩ := runBytes_parts h
  obtain ⟨-, -, -, hfir, hown, hcfg, hsw, hlow⟩ := runLir_spec hf
  have hshape := Rt.lower_shape hlow
  obtain ⟨left, mem', hinit, hpost, -⟩ :=
    Rt.init_correct_checked_lir hlow hsw (budget := D.budget) (X86.Driver.regionOk hD) (X86.Driver.lirRegion hD)
  obtain ⟨xi, hxi, hxic, hxip⟩ := runBytes_init h hs hv
  obtain ⟨xf, hxf, hxfc, hxfp, hfn⟩ := runBytes_root h hs hv hr
  let bcfg := backendConfigBytes cfg a.lowered ((a.src.roots.head?.map (·.1)).getD default) c
  have hv' : Xv.Validate.run bcfg.env xv c.alloc = .ok a.xl := hv
  have hinitEq : a.lowered.init = a.cfg.size := hshape.1
  -- `cx_init` simulation under `D`
  let core₀ := D.core [D.size, D.budget] D.initBytes
  have hinv₀ : EntryInv { a.xl with main := a.lowered.init } bcfg.reps core₀ D.ret [D.size, D.budget] D.lirMem D.ctx :=
    { toEntryBase := X86.Driver.entryBase_init hD _
      args := by
        show _ = Xv.Stacking.Proof.wrapperArgs (mainReps { a.xl with main := a.lowered.init } a.lowered.repsBytes) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.repsBytes, beq_self_eq_true, ite_true, Option.getD_some]
        rfl
      fit := by
        show Xv.Stacking.Proof.ArgsFit (mainReps { a.xl with main := a.lowered.init } a.lowered.repsBytes) core₀
        simp only [mainReps, hxi, Xv.Stacking.exportReps, Rt.Lowered.repsBytes, beq_self_eq_true, ite_true, Option.getD_some]
        exact X86.Driver.argsFit_words _ }
  have hsim₀ := Backend.call_sim_exportFor hs hv' he hapart hxi hxic [D.size, D.budget] D.lirMem D.ctx core₀ D.base D.ret
    D.flags hinv₀ hD.retOut
  have hinit' : ∀ k, Lir.eval { a.lowered.program with main := a.lowered.init } k [D.size, D.budget] D.lirMem D.ctx =
      .ok ([left], mem') := by rw [hinitEq]; exact hinit
  -- Root 0 uses `ArgRep.word`!
  have hreps : mainReps { a.xl with main := fn } bcfg.reps = [.word] := by
    show mainReps { a.xl with main := fn } a.lowered.repsBytes = [.word]
    have hhead : a.lowered.roots.head? = some (fn, sym) := by
      rw [List.head?_eq_getElem?]; exact hr
    simp only [mainReps, hxf, Xv.Stacking.exportReps, Rt.Lowered.repsBytes,
      beq_false_of_ne hfn, Bool.false_eq_true, ↓reduceIte, hhead, beq_self_eq_true, Option.getD_some]
  -- Check whether `layList D mem'.bytes bs` succeeds
  cases hlay : layList D mem'.bytes bs with
  | none =>
    -- Every lifted `cx_init` result fails `layList` with `.resource .heap` (or `cx_init` itself hit a resource)
    obtain ⟨k₀, hr₀⟩ := hsim₀.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    change Result.Refines _ _ ((a.linked D).initCall k₀) at hr₀
    generalize hb₀ : (a.linked D).initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      refine sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := fl) ?_
      show ((a.linked D).initCall k₀).bind _ = .resource fl
      rw [hb₀]; rfl
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      refine sim_of_target_resource (callBytes_mono _ _ _) (k₀ := k₀) (fl := .heap) ?_
      show ((a.linked D).initCall k₀).bind _ = .resource .heap
      rw [hb₀, Result.bind_ok]
      dsimp only [Artifact.linkedAt, Artifact.linked]
      rw [hlay₀]
  | some p =>
    obtain ⟨bytes', w⟩ := p
    obtain ⟨H, Pw, v, bump', limit, hImm, hDen, hVal, hHeap, hBudget⟩ :=
      layList_heapAt hNilOk hNilTag hNilFl hConsOk hConsTag hConsAr hConsFl hD hpost hlay
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    -- Front simulation: `Fir` → `Own` → `Cfg` → `Lir` (on `([v], H)` and `([w], mem'')`)
    have hbools : Own.Proof.BoolsOk a.fir := Cfg.Proof.bools_of_lower hfir
    have hgood : Cfg.Proof.Good a.own := by
      show Cfg.Proof.Good a.front.own
      rw [hown]
      exact Cfg.Proof.immortal_good hfir
    have hSimOwn : Sim (Own.ImmRes H) id
        (fun k => Fir.run a.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Own.run .immortal a.own k fn [v] H) := by
      show Sim _ _ _ (fun k => Own.run .immortal a.front.own k fn [v] H)
      rw [hown]
      exact Own.immortal_refines hbools fn hImm (.cons hDen .nil)
    have hSimCfg : Sim Eq id
        (fun k => Own.run .immortal a.own k fn [v] H)
        (fun k => Cfg.run .immortal a.cfg k fn [v] H) := by
      show Sim _ _ _ (fun k => Cfg.run .immortal a.front.cfg k fn [v] H)
      rw [hcfg]
      exact Cfg.lower_correct hgood fn [v] H
    have hCfgOrd : Cfg.Ordered a.cfg := by
      show Cfg.Ordered a.front.cfg
      rw [hcfg]
      exact Cfg.Proof.lower_ordered _
    have hSimFirCfg : Sim (fun fv p => Fir.obsV fv = Own.obsV p) id
        (fun k => Fir.run a.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Cfg.run .immortal a.cfg k fn [v] H) :=
      (hSimOwn.comp (Cfg.run_mono .immortal hCfgOrd fn [v] H) hSimCfg).mono fun fv p ⟨p', hp', heq⟩ => by
        subst heq
        exact (Own.obsV_den hp'.1).symm
    have hSimLir0 : Sim (Rt.Proof.Res a.cfg D.ctx) (· + 1)
        (fun k => Cfg.run .immortal a.cfg k fn [v] H)
        (fun k => Lir.eval { a.lowered.program with main := fn } k [w] mem'' D.ctx) :=
      Rt.lower_correct_checked hlow hsw (.cons hVal .nil) ⟨bump', limit, hHeap⟩
    have hSimFirLir : Sim (fun fv r =>
          ∃ p, Fir.obsV fv = Own.obsV p ∧ Rt.Proof.Res a.cfg D.ctx p r)
        (· + 1)
        (fun k => Fir.run a.fir k fn [firByteList nilInfo consInfo bs])
        (fun k => Lir.eval { a.lowered.program with main := fn } k [w] mem'' D.ctx) :=
      (hSimFirCfg.comp (Lir.eval_mono _ [w] mem'' D.ctx) hSimLir0).mono fun fv r ⟨p, h1, h2⟩ =>
        ⟨p, h1, h2⟩
    -- Lir → X86 via `Backend.call_sim_export` after `cx_init` + `layList`
    let fCont : (Word × Memory) → Nat → Result (Option Obs) := fun v₀ k =>
      match layList D v₀.2.bytes bs with
      | none => .resource .heap
      | some (bytes_m, w_m) =>
        (rootCallWords (a.linkedAt D s) (rootOf a 0 fn sym) [w_m] bytes_m k).map fun v' =>
          (a.linked D).observe (rootOf a 0 fn sym) v'.1 v'.2
    have hmonoCont : ∀ v₀, ClockMono (fCont v₀) := fun v₀ => by
      dsimp only [fCont]
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some p' =>
        exact ClockMono.bind (rootCallWords_mono _ _ _ _) fun _ => ClockMono.const _
    have hSimBack : Sim Eq (fun k => (a.blocks + 1) * (2 * k + 1))
        (fun k => (Lir.eval { a.lowered.program with main := a.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { a.lowered.program with main := fn } k [w] mem'' D.ctx).map fun r' =>
              (entryOf a 0 fn).observe (model D).fuel r'.1 r'.2)
        (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) := by
      refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsim₀ hmonoCont fun ⟨wv, m⟩ hlift => ?_
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → m.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hcongr := layList_congr_inLir hD hag bs
      have hnotNone : layList D m.bytes bs ≠ none := fun hnn => by
        rw [hcongr.1.mp hnn] at hlay; cases hlay
      cases hlaym : layList D m.bytes bs with
      | none => exact absurd hlaym hnotNone
      | some pm =>
        obtain ⟨bytes_m, w_m⟩ := pm
        obtain ⟨hwEq, hbytesEq⟩ := hcongr.2 bytes_m bytes' w_m w hlaym hlay
        subst hwEq
        have hbase : Xv.Stacking.Proof.EntryBase ((D.withSite s).core [w_m] bytes_m) (D.withSite s).ret mem''
            (D.withSite s).ctx := by
          have hr' : mem''.readable = (D.withSite s).inLir := hpost.readable
          have hw' : mem''.writable = (D.withSite s).inLir := hpost.writable
          refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
            (fun x hx => (hbytesEq x hx).symm)
          show bytes_m (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
          have hin48 : D.inLir (D.ctx - 48 + UInt64.ofNat i) = true := by
            show D.lirMem.readable (D.ctx - 48 + UInt64.ofNat i) = true
            rw [← hpost.readable]; exact hpost.budget.readable i hi
          rw [hbytesEq _ hin48]
          exact hBudget i hi
        have hinv : EntryInv { a.xl with main := fn } bcfg.reps ((D.withSite s).core [w_m] bytes_m)
            (D.withSite s).ret [w_m] mem'' D.ctx :=
          { toEntryBase := hbase
            args := by rw [hreps, wrapperArgs_one_word]
            fit := by rw [hreps]; exact argsFit_one_word _ }
        have hsim₁ := (Backend.call_sim_exportFor hs hv' he hapart hxf hxfc [w_m] mem'' D.ctx _ (D.withSite s).base
          (D.withSite s).ret (D.withSite s).flags hinv hsite.retOut).and_source
            (P := fun v => Lir.SamePerms mem'' v.2) fun k v hk => Lir.eval_perms hk
        refine (hsim₁.map_eq (g₁ := fun r' => (entryOf a 0 fn).observe (model D).fuel r'.1 r'.2)
          (g₂ := fun v' => (a.linked D).observe (rootOf a 0 fn sym) v'.1 v'.2) fun v₁ w₁ hvw => ?_).ofEq
          (fun _ => rfl) (fun k => by simp only [fCont, hlaym]; rfl)
        obtain ⟨hlift₁, hperm₁⟩ := hvw
        have hperm' : Lir.SamePerms D.lirMem v₁.2 :=
          ⟨hperm₁.1.trans hpost.readable, hperm₁.2.trans hpost.writable⟩
        exact observe_eq rfl (a.linked D) rfl hlift₁ hperm'
    -- Combine `hSimFirLir` (viewed by `a.front.view 0`) with `hSimBack`!
    have hSimFirObs : Sim Eq (· + 1)
        (fun k => (Fir.run a.fir k fn [firByteList nilInfo consInfo bs]).bind fun fv =>
          Sem.viewResult a.front.view 0 (Fir.obsV fv))
        (fun k => (Lir.eval { a.lowered.program with main := a.lowered.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            (Lir.eval { a.lowered.program with main := fn } k [w] mem'' D.ctx).map fun r' =>
              (entryOf a 0 fn).observe (model D).fuel r'.1 r'.2) := by
      have hmap := hSimFirLir.map_right fun r' => (entryOf a 0 fn).observe (model D).fuel r'.1 r'.2
      refine Sim.ofEq (hmap.bind_left ?_ fun _ => Sem.viewResult_ne_timeout _ _ _)
        (fun _ => rfl) (fun k => by rw [hinit' k, Result.bind_ok])
      intro fv o ⟨r', ⟨p, hobs, hres⟩, ho⟩
      subst ho
      unfold Sem.viewResult
      cases hview : a.front.view 0 (Fir.obsV fv) with
      | none => exact .stuck
      | some o' =>
        rw [hobs] at hview
        have hvo := Rt.view_observe (C := a.cfg) (ctx := D.ctx) (tys := a.front.tys) (r := 0)
          fn (cfgParams a.cfg fn) (model D).fuel hres hview
        exact .ok hvo.symm
    have hCallBytesMono : ClockMono (fun k => ((a.linked D).initCall k).bind fun v₀ => fCont v₀ k) :=
      ClockMono.bind (call_mono _ _ _ _ _) hmonoCont
    have hcomp := (hSimFirObs.comp hCallBytesMono hSimBack).mono (R' := Eq) fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
    exact Sim.ofEq hcomp (fun _ => rfl) (fun _ => rfl)

end IxCC.Recheck
