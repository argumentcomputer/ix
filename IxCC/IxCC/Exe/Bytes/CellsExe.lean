import IxCC.Recheck.Rc.Proof.CellsByteSound
import IxCC.X86.Exe.CellsBytes.Proof.Main
import IxCC.Exe.Bytes.RcExe

/-! # Standalone Counted-Cells Standard-Input Executable Soundness (`IxCC.Exe.Bytes.CellsExe`)

Composes `X86.Exe.CellsBytes.cellsBytes_shell_sound` with `Recheck.RcReplay.soundCells_bytes_at`
(unoptimized `runCellsBytes`) and `Recheck.RcReplay.soundOptCells_bytes_at` (optimized +
GC-compacted `runOptCellsBytes`) into a pure source-level specification (`CellsBytesExeOutcome`)
of every finite Linux syscall trace of a standalone counted-cells `--stdin` ELF executable:

* `cellsBytes_textSize_of_emit`: equality of the embedded text size in a `CellsBytes.Certified`
  executable and `art.encoded.text.size`.
* `CellsBytesExeOutcome` & `CellsBytesShows.refines_exe`: lifts `CellsBytesShows` (over
  `objCellsBytesCall`) to `CellsBytesExeOutcome`, allowing arbitrary-size decimal `Nat` printing
  (or reporting `.heap` when a big-`Nat` cell `≥ 2^63` lacks decimal-conversion scratch room),
  `.notValue` / resource failures, `[]` on timeout, and escaping only when `goesWrong bs` holds.
* `exe_sound`, `opt_exe_sound`, `exeBytesInput_sound`, `opt_exeBytesInput_sound`: end-to-end
  `Src` → ELF-bytes soundness theorems for `runCellsBytes` and `runOptCellsBytes`. -/

set_option autoImplicit false

namespace IxCC.Exe.CellsBytes

open IxCC.Sem (Obs Result Behaviour ClockMono behaviour)
open IxCC.Recheck (Config Root srcByteArray?)
open IxCC.Recheck.RcReplay (CellsArtifact CellsCert CellsOptCert runCellsBytes runOptCellsBytes
  treeViewOf
  runCellsBytes_parts runOptCellsBytes_parts cellsArtifact_exeBytesInput_parts
  cellsHasArray cellsByteArrLayoutOk cellsByteListLayoutOk srcObsCells
  CellsReplayBytesEntriesCover soundCells_bytes_at soundOptCells_bytes_at
  callCellsBytes_mono resultObsBig)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86 (Driver Linked LinkedAt)
open IxCC.X86.Exe (ResultKind fileBase)
open IxCC.X86.Exe.Process (Sys Loaded Trace linkedOf)
open IxCC.X86.Exe.Plain (PrintsResult PlainCallMatchesBig PlainRootMatches)
open IxCC.X86.Exe.Bytes (ByteRefused ReportsMsg startedB ReadsTo ofPlain inputCap)
open IxCC.X86.Exe.CellsBytes (Certified CellsBytesShows callCellsBytes
  cellsBytes_shell_sound cbFileFacts)

/-! ## Text size agreement -/

/-- The text size embedded in a checked `CellsBytes.Certified` executable equals the backend
artifact's encoded text size. -/
theorem cellsBytes_textSize_of_emit {xl : Xv.LProgram} {bcfg : Backend.Config}
    {art : Backend.Artifact} (hemit : Backend.emit xl bcfg = .ok art)
    {input : X86.Exe.Input} (hobj : input.object = art.object) (ce : Certified input) :
    ce.checked.plan.placement.textSize = art.encoded.text.size := by
  obtain ⟨_, he⟩ := Backend.emit_parts hemit
  have ht := he.object.text
  rw [he.encoded] at ht
  obtain ⟨parsed, hp, hsize, -⟩ := (cbFileFacts ce).text
  have hpt : X86.ELFRead.text? art.object = some parsed.text := by
    simp [X86.ELFRead.text?, ← hobj, hp]
  have hEq : parsed.text = art.encoded.text := Option.some.inj (hpt.symm.trans ht)
  exact hsize.symm.trans (congrArg ByteArray.size hEq)

/-! ## Source-level standard-input outcome specification -/

/-- Source-level evaluation predicate of a viewed counted-cells `--stdin` root `c` on input bytes
`bs`. -/
def SrcCellsBytesEval (src : Src.Program) (checked : Src.Relevance.Checked)
    (ctors : List Lam.CtorInfo) (ty : Option (Rt.Sig × Rt.FoTy))
    (ids : Exe.ByteArrayIds) (c : Src.CId) (pArr pList : Src.Slot)
    (bs : List UInt8) (o : Option Obs) : Prop :=
  ∃ vBa k v, srcByteArray? src ids pArr pList bs = some vBa ∧
    Src.run src k c [vBa] = .ok v ∧
    Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (srcObsCells src checked v) = .ok o

/-- Source-level goes-wrong predicate (trap or stuck viewed result) of a counted-cells `--stdin`
root `c` on input bytes `bs`. -/
def SrcCellsBytesGoesWrong (src : Src.Program) (checked : Src.Relevance.Checked)
    (ctors : List Lam.CtorInfo) (ty : Option (Rt.Sig × Rt.FoTy))
    (ids : Exe.ByteArrayIds) (c : Src.CId) (pArr pList : Src.Slot)
    (bs : List UInt8) : Prop :=
  ∃ vBa k, srcByteArray? src ids pArr pList bs = some vBa ∧
    ((Src.run src k c [vBa]).bind fun v =>
      Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (srcObsCells src checked v)).GoesWrong

/-- Source-level observable syscall-trace specification for a standalone counted-cells `--stdin`
ELF executable. -/
def CellsBytesExeOutcome (srcEval : List UInt8 → Option Obs → Prop)
    (goesWrong : List UInt8 → Prop) (result : ResultKind)
    (D cap : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  ByteRefused D σ ∨
  σ <+: startedB D ∨
  ∃ ρ, σ = startedB D ++ ρ ∧
    (ReportsMsg .count ρ ∨
     args = [] ∧
      ((∃ out ρr, ReadsTo cap [] out ρr ∧ ρ <+: ρr) ∨
       ∃ out ρr ρ', ReadsTo cap [] out ρr ∧ ρ = ρr ++ ρ' ∧
        match out with
        | .full => ReportsMsg .tooLarge ρ'
        | .error => ReportsMsg .readFail ρ'
        | .eof bs =>
          (∃ v, PlainCallMatchesBig result (.ok (some (resultObsBig result v))) (.value v) ∧
                srcEval bs (some (resultObsBig result v)) ∧
                ((PrintsResult result v ρ' ∧ (ρ' = [] ∨ (X86.Exe.Plain.renderPlain result v).length < 2 ^ 63)) ∨
                  2 ^ 63 ≤ v ∧ ReportsMsg .heap ρ')) ∨
          (∃ o, PlainCallMatchesBig result (.ok o) .notValue ∧
                srcEval bs o ∧ ReportsMsg .notValue ρ') ∨
          (∃ m, (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∧ ReportsMsg (ofPlain m) ρ') ∨
          ρ' = [] ∨
          goesWrong bs))

/-- Lift `CellsBytesShows` (over `objCellsBytesCall`) to `CellsBytesExeOutcome` via a per-call
two-site `callCellsBytes` soundness & safety theorem at root `0`. -/
theorem refines_exe
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize : Nat} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    {srcEval : List UInt8 → Option Obs → Prop} {goesWrong : List UInt8 → Prop}
    (hroot0 : roots[0]? = some r0)
    (hRefOk : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat) (o : Option Obs),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      callCellsBytes (linkedOf obj roots Drv site) r0 bs k = .ok o →
      srcEval bs o ∨ goesWrong bs)
    (hRefWrong : ∀ (bs : List UInt8) (Drv : Driver) (site : Driver.Site) (k : Nat),
      Drv.Ok textSize → (Drv.withSite site).Ok textSize →
      ¬ goesWrong bs →
      ¬ (callCellsBytes (linkedOf obj roots Drv site) r0 bs k).GoesWrong)
    (hs : CellsBytesShows (linkedOf obj roots) textSize result D cap args σ) :
    CellsBytesExeOutcome srcEval goesWrong result D cap args σ := by
  rcases hs with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  · refine .inr (.inr ⟨ρ, heq, ?_⟩)
    rcases hbody with hcnt | ⟨hargs, hread⟩
    · exact .inl hcnt
    · refine .inr ⟨hargs, ?_⟩
      rcases hread with hmid | ⟨out, ρr, ρ', hto, hρ, hafter⟩
      · exact .inl hmid
      · refine .inr ⟨out, ρr, ρ', hto, hρ, ?_⟩
        cases out with
        | full | error => exact hafter
        | eof bs =>
          rcases hafter with ⟨v, hobj, hpr⟩ | ⟨hobj, hrep⟩ | ⟨m, hobj, hrep⟩ | ⟨_, rfl⟩ | hstuck
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
            subst hrEq
            cases result with
            | nat =>
              rcases hRefOk bs Drv site k (some (.nat v)) hD hR hcm with hse | hgw
              · exact .inl ⟨v, rfl, hse, hpr⟩
              · exact .inr (.inr (.inr (.inr hgw)))
            | enum n =>
              rcases hcm with ⟨hres, hvlt⟩
              rcases hRefOk bs Drv site k (some (.ctor v [])) hD hR hres with hse | hgw
              · exact .inl ⟨v, ⟨rfl, hvlt⟩, hse, hpr⟩
              · exact .inr (.inr (.inr (.inr hgw)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
            subst hrEq
            cases result with
            | nat =>
              rcases hcm with hres | ⟨o, hres, hne⟩
              · rcases hRefOk bs Drv site k none hD hR hres with hse | hgw
                · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
              · rcases hRefOk bs Drv site k (some o) hD hR hres with hse | hgw
                · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
            | enum n =>
              rcases hcm with hres | ⟨o, hres, hne⟩
              · rcases hRefOk bs Drv site k none hD hR hres with hse | hgw
                · exact .inr (.inl ⟨none, .inl rfl, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
              · rcases hRefOk bs Drv site k (some o) hD hR hres with hse | hgw
                · exact .inr (.inl ⟨some o, .inr ⟨o, rfl, hne⟩, hse, hrep⟩)
                · exact .inr (.inr (.inr (.inr hgw)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hobj
            have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
            subst hrEq
            have hfail : (m = .heap ∨ m = .stack ∨ m = .natOverflow) ∨ goesWrong bs := by
              cases result <;> cases m with
              | heap => exact .inl (.inl rfl)
              | stack => exact .inl (.inr (.inl rfl))
              | natOverflow => exact .inl (.inr (.inr rfl))
              | trap =>
                exact .inr (Classical.byContradiction fun hng =>
                  hRefWrong bs Drv site k hD hR hng (by rw [hcm]; trivial))
              | count | numeral | notValue | abi | confine => cases hcm
            rcases hfail with hm | hgw
            · exact .inr (.inr (.inl ⟨m, hm, hrep⟩))
            · exact .inr (.inr (.inr (.inr hgw)))
          · exact .inr (.inr (.inr (.inl rfl)))
          · obtain ⟨Drv, site, r, k, hr0, hD, hR, hcm⟩ := hstuck
            have hrEq : r = r0 := Option.some.inj (hr0.symm.trans hroot0)
            subst hrEq
            exact .inr (.inr (.inr (.inr (Classical.byContradiction fun hng =>
              hRefWrong bs Drv site k hD hR hng (by cases result <;> rw [hcm] <;> trivial)))))

private theorem srcBytes_backward {src : Src.Program} {checked : Src.Relevance.Checked}
    {ctors : List Lam.CtorInfo} {ty : Option (Rt.Sig × Rt.FoTy)}
    {ids : Exe.ByteArrayIds} {constId : Src.CId} {pArr pList : Src.Slot}
    {bs : List UInt8} {vBa : Src.Value} {c : Nat → Result (Option Obs)}
    (hvBa : srcByteArray? src ids pArr pList bs = some vBa)
    (href : Behaviour.Refines Eq
      (behaviour fun k => (Src.run src k constId [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (srcObsCells src checked v))
      (behaviour c))
    (hmono : ClockMono c) :
    (∀ k o, c k = .ok o →
      SrcCellsBytesEval src checked ctors ty ids constId pArr pList bs o ∨
      SrcCellsBytesGoesWrong src checked ctors ty ids constId pArr pList bs) ∧
    (¬ SrcCellsBytesGoesWrong src checked ctors ty ids constId pArr pList bs →
      ∀ k, ¬ (c k).GoesWrong) := by
  let sRun := fun k => (Src.run src k constId [vBa]).bind fun v =>
    Sem.viewResult (treeViewOf ctors (fun _ => ty)) 0 (srcObsCells src checked v)
  have hmonoS : ClockMono sRun :=
    ClockMono.bind (Src.run_mono src constId [vBa]) fun _ => ClockMono.const _
  refine ⟨fun k o hc => ?_, fun hsafe k hgw => ?_⟩
  · have hbt : behaviour c = .terminates o := (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : behaviour sRun = bs0 at href
    cases href with
    | terminates hEq =>
      subst hEq
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoS).mp hsrc
      cases hr : Src.run src k' constId [vBa] with
      | ok v =>
        simp only [sRun, hr, Result.bind_ok] at hk'
        exact .inl ⟨vBa, k', v, hvBa, hr, hk'⟩
      | trap | timeout | resource _ | stuck => simp only [sRun, hr, Result.bind] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
      exact .inr ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : behaviour sRun = bs0 at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩
    | stuck =>
      have hbt : behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : behaviour sRun = bs0 at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoS).mp hsrc
        exact hsafe ⟨vBa, k', hvBa, by change (sRun k').GoesWrong; rw [hk']; trivial⟩

/-! ## Unoptimized & optimized counted-cells `--stdin` executable soundness -/

/-- **Unoptimized counted-cells `--stdin` executable soundness (`runCellsBytes`)**:
every finite trace of `ce : CellsBytes.Certified input` satisfies both `CellsBytesShows` and
`CellsBytesExeOutcome` (escaping only on `SrcCellsBytesGoesWrong`). -/
theorem exe_sound {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
      else cellsByteListLayoutOk a ids) = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hrSym : r0.symbol = r.symbol)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsBytesShows (linkedOf input.object roots) ce.checked.plan.placement.textSize input.result
      (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
    CellsBytesExeOutcome
      (SrcCellsBytesEval a.src a.checked a.anf.ctors r0.ty ids r.const pArr pList)
      (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r0.ty ids r.const pArr pList)
      input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
      args σ := by
  obtain ⟨_, _, hp⟩ := runCellsBytes_parts h
  have hts := cellsBytes_textSize_of_emit hp.emit hobj ce
  have hshows := cellsBytes_shell_sound ce hroot0 hrm hload hσ
  refine ⟨hshows, refines_exe hroot0 (fun bs Drv site k o hD hR hok => ?_)
    (fun bs Drv site k hD hR hng => ?_) hshows⟩
  · rw [hts] at hD hR
    obtain ⟨vBa, -, hvBa, href⟩ := soundCells_bytes_at h hhead hids hlay hnotLib0 entries
      (L := linkedOf input.object roots Drv site) (r0 := r0) hobj rfl hrSym hD hR pArr pList bs
    exact (srcBytes_backward hvBa href (callCellsBytes_mono _ _ _)).1 k o hok
  · rw [hts] at hD hR
    obtain ⟨vBa, -, hvBa, href⟩ := soundCells_bytes_at h hhead hids hlay hnotLib0 entries
      (L := linkedOf input.object roots Drv site) (r0 := r0) hobj rfl hrSym hD hR pArr pList bs
    exact (srcBytes_backward hvBa href (callCellsBytes_mono _ _ _)).2 hng k

/-- **Optimized + GC-compacted counted-cells `--stdin` executable soundness
(`runOptCellsBytes`)**. -/
theorem opt_exe_sound {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
      else cellsByteListLayoutOk a ids) = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hrSym : r0.symbol = r.symbol)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsBytesShows (linkedOf input.object roots) ce.checked.plan.placement.textSize input.result
      (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
    CellsBytesExeOutcome
      (SrcCellsBytesEval a.src a.checked a.anf.ctors r0.ty ids r.const pArr pList)
      (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r0.ty ids r.const pArr pList)
      input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
      args σ := by
  obtain ⟨_, _, hp⟩ := runOptCellsBytes_parts h
  have hts := cellsBytes_textSize_of_emit hp.emit hobj ce
  have hshows := cellsBytes_shell_sound ce hroot0 hrm hload hσ
  refine ⟨hshows, refines_exe hroot0 (fun bs Drv site k o hD hR hok => ?_)
    (fun bs Drv site k hD hR hng => ?_) hshows⟩
  · rw [hts] at hD hR
    obtain ⟨vBa, -, hvBa, href⟩ := soundOptCells_bytes_at h hhead hids hlay hnotLib0 entries
      (L := linkedOf input.object roots Drv site) (r0 := r0) hobj rfl hrSym hD hR pArr pList bs
    exact (srcBytes_backward hvBa href (callCellsBytes_mono _ _ _)).1 k o hok
  · rw [hts] at hD hR
    obtain ⟨vBa, -, hvBa, href⟩ := soundOptCells_bytes_at h hhead hids hlay hnotLib0 entries
      (L := linkedOf input.object roots Drv site) (r0 := r0) hobj rfl hrSym hD hR pArr pList bs
    exact (srcBytes_backward hvBa href (callCellsBytes_mono _ _ _)).2 hng k

/-- One-call `a.exeBytesInput` soundness wrapper for unoptimized `runCellsBytes`. -/
theorem exeBytesInput_sound {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeBytesInput layout = .ok input)
    (ce : Certified input)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ (r : Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      CellsBytesShows
        (linkedOf input.object [{ symbol := r.symbol, params := 1, ty := r.ty }])
        ce.checked.plan.placement.textSize input.result
        (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
      CellsBytesExeOutcome
        (SrcCellsBytesEval a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
        args σ := by
  obtain ⟨r, ids, hhead, hids, hlay, hobj, -, -, -, -, hrm⟩ :=
    cellsArtifact_exeBytesInput_parts hinput
  exact ⟨r, ids, hhead, hids,
    exe_sound h hhead hids hlay hnotLib0 entries ce hobj
      (roots := [{ symbol := r.symbol, params := 1, ty := r.ty }]) rfl hrm rfl pArr pList hload hσ⟩

/-- One-call `a.exeBytesInput` soundness wrapper for optimized + GC `runOptCellsBytes`. -/
theorem opt_exeBytesInput_sound {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeBytesInput layout = .ok input)
    (ce : Certified input)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    (pArr pList : Src.Slot)
    {args : List (List Nat)} {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ (r : Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      CellsBytesShows
        (linkedOf input.object [{ symbol := r.symbol, params := 1, ty := r.ty }])
        ce.checked.plan.placement.textSize input.result
        (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout) args σ ∧
      CellsBytesExeOutcome
        (SrcCellsBytesEval a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        (SrcCellsBytesGoesWrong a.src a.checked a.anf.ctors r.ty ids r.const pArr pList)
        input.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap input.layout)
        args σ := by
  obtain ⟨r, ids, hhead, hids, hlay, hobj, -, -, -, -, hrm⟩ :=
    cellsArtifact_exeBytesInput_parts hinput
  exact ⟨r, ids, hhead, hids,
    opt_exe_sound h hhead hids hlay hnotLib0 entries ce hobj
      (roots := [{ symbol := r.symbol, params := 1, ty := r.ty }]) rfl hrm rfl pArr pList hload hσ⟩

end IxCC.Exe.CellsBytes
