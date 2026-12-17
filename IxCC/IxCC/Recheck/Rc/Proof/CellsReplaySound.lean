import IxCC.Recheck.Rc.Proof.CellsReplayParts
import IxCC.Recheck.Rc.Proof.CellsObjectSound
import IxCC.Recheck.Rc.Proof.CellsExeSound

/-! # End-to-End Replay Soundness for Certified Counted Cells (`CellsReplaySound`)

Composes `CellsReplayParts.runCells_parts` / `runOptCells_parts` with `CellsObjectSound` and
`CellsExeSound` into direct replay-level soundness theorems for `runCells` and `runOptCells`:

* `CellsReplayEntriesCover`: parametric `EntriesCover` callback quantified over the internal
  `CellsAdmission` witness (`main`, `pairs`, `functions`) so downstream callers can plug in either
  a `Nat`-library simulation theorem or `cellsReplayEntriesCover_of_none` without naming internal
  lowering witnesses.
* `runCells_linkedAt_callBig_refines`, `runOptCells_linkedAt_callBig_refines` (+ `_of_none`,
  `_of_nil`): object-level `LinkedAt.callBig` behavioural refinement directly from accepted
  `runCells` / `runOptCells`.
* `runCells_exe_showsBig`, `runOptCells_exe_showsBig` (+ `_of_none`, `_of_nil`): full
  `CheckedProgram` (`Src`) → ELF-bytes `PlainShowsBig ∧ PlainExeOutcomeBig` soundness directly
  from accepted `runCells` / `runOptCells` and `X86.Exe.Cells.Certified`.
* `runCells_exeInput_showsBig`, `runOptCells_exeInput_showsBig` (+ `_of_none`, `_of_nil`):
  one-call executable soundness discharging root lookup, `PlainRootMatches`, arity, and symbol
  wiring directly from `a.exeInput layout = .ok input`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Lang Obs Result Sim)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Proof (ownTables)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86 (Driver Linked LinkedAt)
open IxCC.X86.Exe (ResultKind fileBase)
open IxCC.X86.Exe.Process (Sys ArgsOk Loaded Trace linkedOf started)
open IxCC.X86.Exe.Plain (PlainShowsBig PlainRootMatches)
open IxCC.X86.Exe.Cells (Certified)

/-! ## Section 1: Parametric `EntriesCover` & Replay Front Helpers -/

/-- Parametric `EntriesCover` hypothesis for a counted-cells replay artifact `a` at root index `i`,
quantified over the internal `CellsAdmission` witness (`main`, `pairs`, `functions`). -/
def CellsReplayEntriesCover (cfg : Config) (ll : ListLayout) (a : CellsArtifact) (i : Nat) :
    Prop :=
  ∀ {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func},
    CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
      ll a.slow main pairs functions →
    EntriesCover (cellsTablesOf a.fir a.cfg pairs a.slow).slow
      (cellsStage (cellsTablesOf a.fir a.cfg pairs a.slow) a.cfg pairs
        (Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg))
        ((cellsBase a.cfg functions main ll).funcs.size +
          (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
            (Spec.rootsOf { names := cfg.names } a.cfg)).length + i) ll)
      (ownTables (cellsTablesOf a.fir a.cfg pairs a.slow).base)
      (ArrBodyCtorOk (arrTablesOf a.cfg pairs))

/-- Trivial `CellsReplayEntriesCover` when no `Nat` primitive has a slow library entry. -/
theorem cellsReplayEntriesCover_of_none {cfg : Config} {ll : ListLayout} {a : CellsArtifact}
    {i : Nat} (hnone : ∀ op, a.slow.entry op = none) :
    CellsReplayEntriesCover cfg ll a i :=
  fun _ => cellsEntriesCover_of_none hnone

/-- When `natLibEntries = []`, `NatLib.slowChecked` produces an all-`none` slow-entry table. -/
theorem slowChecked_none_of_nil {F : Fir.Program} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {slow : Rt.NatCells.NatSlow}
    (h : NatLib.slowChecked F [] nUser diags = .ok slow) :
    ∀ op, slow.entry op = none := by
  unfold NatLib.slowChecked at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      intro op
      rfl

/-- `runCellsFront` with empty `Nat` library entries produces an all-`none` slow table. -/
theorem runCellsFront_slow_none_of_nil {cfg : Config} {P : Src.Program} {c : CellsCert}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {f : CellsFront}
    (h : runCellsFront cfg P c [] nUser diags ll = .ok f) :
    ∀ op, f.slow.entry op = none :=
  slowChecked_none_of_nil (runCellsFront_parts h).slowChecked

private theorem boxRun_exports_size (P : Fir.Program) :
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

/-- Every export of an accepted `runCellsFront`'s `fir` resolves to a `Fir.Fun`. -/
theorem cellsFront_export_fun? {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f)
    {root : Fir.FunId} (hexp : root ∈ f.fir.exports) :
    ∃ sfd, f.fir.fun? root = some sfd := by
  have fp := runCellsFront_parts h
  have hrawFields := Fir.Proof.lowerArr_fields fp.fir
  have hrawRoots := (Fir.Proof.lowerArr_ok fp.fir).2.2.2.1
  have hbox := boxRun_exports_size f.optFir
  have hexpRaw : root ∈ f.rawFir.exports := by
    rw [fp.firEq] at hexp
    change root ∈ f.boxedFir.exports at hexp
    rw [fp.boxedFirEq, hbox.1, fp.optFirEq, Own.Plain.FirOpt.runRaw_exports] at hexp
    exact hexp
  have hltRaw : root < f.rawFir.size := by
    rw [hrawFields.1]
    exact hrawRoots root (by rw [← hrawFields.2.1]; exact hexpRaw)
  have hltFir : root < f.fir.size := by
    rw [fp.firEq]
    change root < f.boxedFir.size
    rw [fp.boxedFirEq, hbox.2, fp.optFirEq]
    exact Nat.lt_of_lt_of_le hltRaw (Own.Plain.FirOpt.runRaw_size_le f.rawFir)
  obtain ⟨_, _, _, _, sfd, _, hsfd, -⟩ := Cfg.Rc.generate_entry fp.generate hltFir
  exact ⟨sfd, hsfd⟩

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α} {j : Nat}, (x, j) ∈ l.zipIdx k → x ∈ l
  | [], _, _, _, h => by simp at h
  | a :: as, k, x, j, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | htail
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx htail)

/-- Every entry of `cellsUserRoots slow (Spec.rootsOf config P)` is an exported user root of `F`
belonging to `NatCells.userSet F slow`. -/
theorem cellsUserRoots_export_and_user {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {slow : Rt.NatCells.NatSlow}
    (hgen : Cfg.Rc.generate F bodies = some P)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots slow (Spec.rootsOf config P))[i]? = some (root, sym)) :
    root ∈ F.exports ∧
    (∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root) ∧
    (Cfg.Rc.NatCells.userSet F slow).contains root = true := by
  have hmem := List.mem_of_getElem? hi
  unfold Cfg.Rc.ArrayInline.cellsUserRoots at hmem
  obtain ⟨hrootMem, hfilt⟩ := List.mem_filter.mp hmem
  have hexp : root ∈ F.exports := by
    rw [← Cfg.Rc.generate_exports hgen]
    unfold Spec.rootsOf at hrootMem
    obtain ⟨⟨f, _⟩, hfMem, hfEq⟩ := List.mem_map.mp hrootMem
    have hfeq : f = root := congrArg Prod.fst hfEq
    subst hfeq
    obtain ⟨⟨g, idx⟩, hgMem, hgEq⟩ := List.mem_map.mp hfMem
    have hgeq : g = f := congrArg Prod.fst hgEq
    subst hgeq
    exact mem_of_mem_zipIdx hgMem
  have hnotLib : ∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root := by
    have hany : (Rt.NatCells.natPrims.any fun op => slow.entry op == some root) = false := by
      cases hc : Rt.NatCells.natPrims.any (fun op => slow.entry op == some root)
      · rfl
      · simp [hc] at hfilt
    rw [List.any_eq_false] at hany
    intro op hop heq
    exact hany op hop (by simp [heq])
  exact ⟨hexp, hnotLib, userSet_of_export hexp hnotLib⟩

/-- Exact `roots` field equation for an accepted unoptimized `runCells` artifact. -/
theorem runCells_roots_eq {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))) := by
  unfold runCells at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hs : Xv.Select.selectFor cfg.isa f.lowered.runtime.program with
    | error e => simp [hs] at h
    | ok xv =>
      simp only [hs] at h
      cases hv : Xv.Validate.program (cellsBackendConfig cfg f c.base).env xv c.base.alloc with
      | error e => simp [hv] at h
      | ok u =>
        cases u
        simp only [hv] at h
        cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
        | error e => simp [ha] at h
        | ok xl =>
          simp only [ha] at h
          cases hl : Backend.lay xl (cellsBackendConfig cfg f c.base) with
          | error e => simp [hl] at h
          | ok triple =>
            obtain ⟨stacked, program, exports⟩ := triple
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
                rfl

/-- Exact `roots` field equation for an accepted optimized `runOptCells` artifact. -/
theorem runOptCells_roots_eq {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))) := by
  unfold runOptCells at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c.cells E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : OptReplay.optStage
        (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram f.lowered.runtime.program))
        (stubCellsProgram f.lowered.runtime.program) c.trace with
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
              (cellsOptBackendConfig cfg f c.cells.base gcMap).env xv c.cells.base.alloc with
          | error e => simp [hv] at h
          | ok u =>
            cases u
            simp only [hv] at h
            cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
            | error e => simp [ha] at h
            | ok xl =>
              simp only [ha] at h
              cases hl : Backend.lay xl (cellsOptBackendConfig cfg f c.cells.base gcMap) with
              | error e => simp [hl] at h
              | ok triple =>
                obtain ⟨stacked, program, exports⟩ := triple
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
                    rfl

/-- Unpack an accepted `a.exeInput layout = .ok input` into the first `Root`, object/symbol/arity
equalities, and `PlainRootMatches` for
`{ symbol := input.root, params := input.arity, ty := r.ty }`. -/
theorem cellsArtifact_exeInput_parts {a : CellsArtifact} {layout : X86.Exe.Layout}
    {input : X86.Exe.Input} (h : a.exeInput layout = .ok input) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      input.object = a.backend.object ∧
      input.root = Cfg.Rc.NatCells.placedSymbol r.symbol ∧
      input.arity = r.params ∧
      input.layout = layout ∧
      r.params ≤ Recheck.maxParams ∧
      PlainRootMatches input { symbol := input.root, params := input.arity, ty := r.ty } := by
  unfold CellsArtifact.exeInput NatCells.exeInput CellsArtifact.toProduced at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hhead : a.roots.head? with
  | none => simp [hhead] at h
  | some r =>
    simp only [hhead] at h
    cases hpar : (r.params ≤ Recheck.maxParams && CompileClaim.rootParamsAllNat a.src r) with
    | false => simp [hpar] at h
    | true =>
      have hleMax : r.params ≤ Recheck.maxParams := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpar
        exact hpar.1
      simp only [hpar, ↓reduceIte] at h
      cases hty : r.ty with
      | none => simp [hty] at h
      | some st =>
        obtain ⟨sig, ty⟩ := st
        simp only [hty] at h
        cases ty with
        | arr _ => simp at h
        | nat =>
          simp only at h
          cases hlay : layout.check with
          | false => simp [hlay] at h
          | true =>
            simp only [hlay, ↓reduceIte, Except.ok.injEq] at h
            subst input
            exact ⟨r, rfl, rfl, rfl, rfl, rfl, hleMax, ⟨rfl, rfl, sig, hty⟩⟩
        | ind idx =>
          simp only at h
          cases himm : CompileClaim.isImmortalViewType sig (.ind idx) with
          | false => simp [himm] at h
          | true =>
            simp only [himm, ↓reduceIte] at h
            cases hlay : layout.check with
            | false => simp [hlay] at h
            | true =>
              simp only [hlay, ↓reduceIte, Except.ok.injEq] at h
              subst input
              unfold CompileClaim.isImmortalViewType at himm
              cases hinds : sig.inds[idx]? with
              | none => simp [hinds] at himm
              | some ctors =>
                simp only [hinds, Bool.and_eq_true] at himm
                refine ⟨r, rfl, rfl, rfl, rfl, rfl, hleMax, ⟨rfl, rfl, ?_⟩⟩
                simp only [Option.map_some, Option.getD_some]
                exact ⟨sig, idx, ctors, hty, hinds, rfl, himm.2⟩

/-- Recover the 0-th exported `Fir.FunId`, its `cellsUserRoots` entry at index `0`, and its
parameter-count equality with `r.params` from `a.roots.head? = some r`. -/
private theorem cellsArtifact_root0_of_head {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {r : Root}
    (hfront : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hrootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    (hhead : a.roots.head? = some r)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root) :
    ∃ root sourceFunction,
      a.fir.exports[0]? = some root ∧
      (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
        (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, r.symbol) ∧
      a.fir.fun? root = some sourceFunction ∧
      r.params = sourceFunction.params.length := by
  have fp := runCellsFront_parts hfront
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hfront
  obtain ⟨-, -, hlowRoots, -, -⟩ := cells_lowerPublic_exact adm fp.lowerPublic
  have hexpEq : a.cfg.base.exports = a.fir.exports := Cfg.Rc.generate_exports fp.generate
  rw [hrootsEq] at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr, Recheck.rootsOf] at hhead
  | cons sr0 srs =>
    cases hes : a.cfg.base.exports with
    | nil => simp [hsr, hes, Recheck.rootsOf] at hhead
    | cons root es' =>
      cases hlr : a.lowered.runtime.roots with
      | nil => simp [hsr, hes, hlr, Recheck.rootsOf] at hhead
      | cons lr0 lrs =>
        obtain ⟨fn0, sym0⟩ := lr0
        have hrange :
            List.range (sr0 :: srs).length = 0 :: (List.range srs.length).map (· + 1) := by
          rw [List.length_cons, List.range_succ_eq_map]
        simp only [hsr, hes, hlr, hrange, List.zip_cons_cons, Recheck.rootsOf, List.head?_cons,
          Option.some.injEq] at hhead
        have hsymEq : r.symbol = sym0 := by rw [← hhead]
        have hparEq : r.params = Recheck.cfgParams a.cfg.base root := by rw [← hhead]
        have hexp0 : a.fir.exports[0]? = some root := by
          rw [← hexpEq, hes]; rfl
        have hnotLib := hnotLib0 root hexp0
        have hkeep :
            (!Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = true := by
          have hany :
              (Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = false := by
            rw [List.any_eq_false]
            intro op hop
            simp only [beq_iff_eq]
            exact hnotLib op hop
          rw [hany]; rfl
        have hspecCons : ∃ symSpec rest,
            Spec.rootsOf { names := cfg.names } a.cfg = (root, symSpec) :: rest := by
          unfold Spec.rootsOf
          rw [hes]
          simp only [List.zipIdx_cons, List.map_cons, List.lookup, beq_self_eq_true,
            Option.getD_some]
          exact ⟨_, _, rfl⟩
        obtain ⟨symSpec, rest, hspec⟩ := hspecCons
        have huserCons :
            Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg) =
              (root, symSpec) ::
                rest.filter fun (f, _) =>
                  !Rt.NatCells.natPrims.any fun op => a.slow.entry op == some f := by
          unfold Cfg.Rc.ArrayInline.cellsUserRoots
          rw [hspec, List.filter_cons]
          simp only [hkeep, ↓reduceIte]
        have hsymSpecEq : symSpec = sym0 := by
          dsimp only [CellsArtifact.front] at hlowRoots
          rw [hlr, huserCons] at hlowRoots
          simp only [Cfg.Rc.NatCells.wrappedRoots, List.zipIdx_cons, List.map_cons,
            List.cons.injEq, Prod.mk.injEq] at hlowRoots
          exact hlowRoots.1.2.symm
        obtain ⟨sfd, hsfd⟩ := cellsFront_export_fun? hfront (List.mem_of_getElem? hexp0)
        have hlt : root < a.fir.size := Cfg.Rc.checkScopedProgramN_dense adm.scopedProgram hsfd
        obtain ⟨cfd, _, hcfd, _, source, body, hsrc, -, hlow, -, -⟩ :=
          Cfg.Rc.generate_entry fp.generate hlt
        dsimp only [CellsArtifact.front] at hcfd hsrc hlow
        have hlenEq : r.params = source.params.length := by
          rw [hparEq]
          simp only [Recheck.cfgParams, hcfd, hlow, Cfg.Rc.lowerFunction_params,
            Option.map_some, Option.getD_some, List.length_map]
        refine ⟨root, source, hexp0, ?_, hsrc, hlenEq⟩
        rw [huserCons, hsymEq, hsymSpecEq]
        rfl

/-! ## Section 2: Object-Level `LinkedAt.callBig` Replay Soundness -/

/-- **Unoptimized replay `LinkedAt.callBig` behavioural refinement** (parametric in `EntriesCover`):
directly from an accepted `runCells` artifact, for arbitrary-size `ns : List Nat`. -/
theorem runCells_linkedAt_callBig_refines {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    (entries : CellsReplayEntriesCover cfg ll a i)
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) := by
  have hp := runCells_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCells_admission h
  obtain ⟨hexp, -, huser⟩ := cellsUserRoots_export_and_user hp.frontParts.generate hi
  exact cells_linkedAt_callBig_refines adm hp.frontParts.lowerPublic hi (entries adm)
    hexp huser sourceLookup hle5 (isa := cfg.isa) hp.select hp.validate hp.emit hp.apart rfl
    hobj hinitSym hrSym hD hsite arity

/-- **Optimized + GC replay `LinkedAt.callBig` behavioural refinement** (parametric in
`EntriesCover`): directly from an accepted `runOptCells` artifact, for arbitrary-size
`ns : List Nat`. -/
theorem runOptCells_linkedAt_callBig_refines {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    (entries : CellsReplayEntriesCover cfg ll a i)
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) := by
  have hp := runOptCells_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runOptCells_admission h
  obtain ⟨hexp, -, huser⟩ := cellsUserRoots_export_and_user hp.frontParts.generate hi
  have hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv := by
    rw [hp.compact]; exact hp.select
  have hreps :
      (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).reps =
        Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2
          (Recheck.NatCells.cellsReps a.lowered) := by
    rw [hp.compact]; rfl
  exact cells_opt_linkedAt_callBig_refines adm hp.frontParts.lowerPublic hi (entries adm)
    hexp huser sourceLookup hle5 hp.optStage hs hp.validate hp.emit hp.apart hreps
    hobj hinitSym hrSym hD hsite arity

/-- Unconditional unoptimized replay `LinkedAt.callBig` refinement when no slow entries exist. -/
theorem runCells_linkedAt_callBig_refines_of_none {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    (hnone : ∀ op, a.slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  runCells_linkedAt_callBig_refines h hi (cellsReplayEntriesCover_of_none hnone)
    sourceLookup hle5 hobj hinitSym hrSym hD hsite arity

/-- Unconditional optimized + GC replay `LinkedAt.callBig` refinement when no slow entries exist. -/
theorem runOptCells_linkedAt_callBig_refines_of_none {cfg : Config} {P : Src.Program}
    {c : CellsOptCert} {E : List NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    (hnone : ∀ op, a.slow.entry op = none)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  runOptCells_linkedAt_callBig_refines h hi (cellsReplayEntriesCover_of_none hnone)
    sourceLookup hle5 hobj hinitSym hrSym hD hsite arity

/-- Unconditional unoptimized replay `LinkedAt.callBig` refinement for `natLibEntries = []`. -/
theorem runCells_linkedAt_callBig_refines_of_nil {cfg : Config} {P : Src.Program} {c : CellsCert}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c [] nUser diags ll = .ok a)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  runCells_linkedAt_callBig_refines_of_none h
    (runCellsFront_slow_none_of_nil (runCells_parts h).frontOk)
    hi sourceLookup hle5 hobj hinitSym hrSym hD hsite arity

/-- Unconditional optimized + GC replay `LinkedAt.callBig` refinement for `natLibEntries = []`. -/
theorem runOptCells_linkedAt_callBig_refines_of_nil {cfg : Config} {P : Src.Program}
    {c : CellsOptCert} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c [] nUser diags ll = .ok a)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    (hle5 : sourceFunction.params.length ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol sym)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = sourceFunction.params.length) :
    Sem.Behaviour.Refines (CellsBigObsRel r.ty)
      (Sem.behaviour fun clock => Fir.run a.fir clock root (Fir.litArgs ns))
      (Sem.behaviour (L.callBig r ns)) :=
  runOptCells_linkedAt_callBig_refines_of_none h
    (runCellsFront_slow_none_of_nil (runOptCells_parts h).frontOk)
    hi sourceLookup hle5 hobj hinitSym hrSym hD hsite arity

/-! ## Section 3: Full `Src` → ELF-Bytes Replay Soundness (`PlainShowsBig`, `PlainExeOutcomeBig`) -/

/-- **Unoptimized replay `Src` → ELF-bytes soundness** (parametric in `EntriesCover`): every finite
Linux syscall trace of a certified cells executable built from an accepted `runCells` artifact
satisfies `PlainShowsBig ∧ PlainExeOutcomeBig` directly against `CheckedProgram`. -/
theorem runCells_exe_showsBig {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {root : Fir.FunId} {sym : String}
    (hexp0 : a.fir.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, sym))
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r0.ty)
      (SrcCellsGoesWrong a.src a.checked a.anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hp := runCells_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runCells_admission h
  obtain ⟨st, herase⟩ := hp.frontParts.erase
  obtain ⟨-, -, huser⟩ := cellsUserRoots_export_and_user hp.frontParts.generate h0
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]
    rfl
  exact cells_src_exe_showsBig herase hp.frontParts.anf hp.frontParts.fir hF
    adm hp.frontParts.lowerPublic hexp0 h0 (entries adm) huser sourceLookup
    (isa := cfg.isa) hp.select hp.validate hp.emit hp.apart rfl
    ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

/-- **Optimized + GC replay `Src` → ELF-bytes soundness** (parametric in `EntriesCover`): every
finite Linux syscall trace of a certified cells executable built from an accepted `runOptCells`
artifact satisfies `PlainShowsBig ∧ PlainExeOutcomeBig` directly against `CheckedProgram`. -/
theorem runOptCells_exe_showsBig {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {root : Fir.FunId} {sym : String}
    (hexp0 : a.fir.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, sym))
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r0.ty)
      (SrcCellsGoesWrong a.src a.checked a.anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hp := runOptCells_parts h
  obtain ⟨main, pairs, functions, adm⟩ := runOptCells_admission h
  obtain ⟨st, herase⟩ := hp.frontParts.erase
  obtain ⟨-, -, huser⟩ := cellsUserRoots_export_and_user hp.frontParts.generate h0
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]
    rfl
  have hs : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv := by
    rw [hp.compact]; exact hp.select
  have hreps :
      (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).reps =
        Lir.Gc.remapReps (Lir.Gc.compactExports a.optLir).2
          (Recheck.NatCells.cellsReps a.lowered) := by
    rw [hp.compact]; rfl
  exact cells_src_opt_exe_showsBig herase hp.frontParts.anf hp.frontParts.fir hF
    adm hp.frontParts.lowerPublic hexp0 h0 (entries adm) huser sourceLookup
    hp.optStage hs hp.validate hp.emit hp.apart hreps
    ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

/-- Unconditional unoptimized replay `Src` → ELF-bytes soundness when no slow entries exist. -/
theorem runCells_exe_showsBig_of_none {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    (hnone : ∀ op, a.slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (hexp0 : a.fir.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r0.ty)
      (SrcCellsGoesWrong a.src a.checked a.anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  runCells_exe_showsBig h hexp0 h0 (cellsReplayEntriesCover_of_none hnone) sourceLookup
    ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

/-- Unconditional optimized + GC replay `Src` → ELF-bytes soundness when no slow entries exist. -/
theorem runOptCells_exe_showsBig_of_none {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    (hnone : ∀ op, a.slow.entry op = none)
    {root : Fir.FunId} {sym : String}
    (hexp0 : a.fir.exports[0]? = some root)
    (h0 : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : a.fir.fun? root = some sourceFunction)
    {input : X86.Exe.Input} (ce : Certified input)
    (hobj : input.object = a.backend.object)
    (harity : input.arity = sourceFunction.params.length)
    (hrootSym : input.root = Cfg.Rc.NatCells.placedSymbol sym)
    {roots : List Linked.Root} {r0 : Linked.Root}
    (hroot0 : roots[0]? = some r0) (hrm : PlainRootMatches input r0)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    PlainShowsBig (linkedOf input.object roots) ce.checked.plan.placement.textSize input.arity
      input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r0.ty)
      (SrcCellsGoesWrong a.src a.checked a.anf.ctors r0.ty)
      input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  runOptCells_exe_showsBig h hexp0 h0 (cellsReplayEntriesCover_of_none hnone) sourceLookup
    ce hobj harity hrootSym hroot0 hrm hcov hargs hload hσ

/-! ## Section 4: One-Call `a.exeInput` Soundness Wrappers -/

/-- **One-call unoptimized `runCells` + `a.exeInput` → ELF-bytes soundness**: discharges export
lookup, `cellsUserRoots`, `sourceLookup`, arity, symbol, and `PlainRootMatches` automatically from
`a.exeInput layout = .ok input`. -/
theorem runCells_exeInput_showsBig {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, hobj, hrootSym, harityR, -, -, hrm⟩ := cellsArtifact_exeInput_parts hinput
  obtain ⟨root, sfd, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_of_head (runCells_parts h).frontOk (runCells_roots_eq h) hhead hnotLib0
  have hres := runCells_exe_showsBig h hexp0 h0 entries hsfd ce hobj (harityR.trans hparEq)
    hrootSym (roots := [{ symbol := input.root, params := input.arity, ty := r.ty }])
    rfl hrm hcov hargs hload hσ
  exact ⟨r, hhead, hres.1, hres.2⟩

/-- **One-call optimized + GC `runOptCells` + `a.exeInput` → ELF-bytes soundness**. -/
theorem runOptCells_exeInput_showsBig {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Certified input)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, hobj, hrootSym, harityR, -, -, hrm⟩ := cellsArtifact_exeInput_parts hinput
  obtain ⟨root, sfd, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_of_head (runOptCells_parts h).frontOk (runOptCells_roots_eq h) hhead
      hnotLib0
  have hres := runOptCells_exe_showsBig h hexp0 h0 entries hsfd ce hobj (harityR.trans hparEq)
    hrootSym (roots := [{ symbol := input.root, params := input.arity, ty := r.ty }])
    rfl hrm hcov hargs hload hσ
  exact ⟨r, hhead, hres.1, hres.2⟩

/-- Unconditional one-call unoptimized `runCells` + `a.exeInput` soundness for `E = []`. -/
theorem runCells_exeInput_showsBig_of_nil {cfg : Config} {P : Src.Program} {c : CellsCert}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c [] nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Certified input)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hnone : ∀ op, a.slow.entry op = none :=
    runCellsFront_slow_none_of_nil (runCells_parts h).frontOk
  exact runCells_exeInput_showsBig h hinput ce (cellsReplayEntriesCover_of_none hnone)
    (fun _ _ op _ heq => by rw [hnone op] at heq; cases heq) hcov hargs hload hσ

/-- Unconditional one-call optimized + GC `runOptCells` + `a.exeInput` soundness for `E = []`. -/
theorem runOptCells_exeInput_showsBig_of_nil {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c [] nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : Certified input)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have hnone : ∀ op, a.slow.entry op = none :=
    runCellsFront_slow_none_of_nil (runOptCells_parts h).frontOk
  exact runOptCells_exeInput_showsBig h hinput ce (cellsReplayEntriesCover_of_none hnone)
    (fun _ _ op _ heq => by rw [hnone op] at heq; cases heq) hcov hargs hload hσ

end IxCC.Recheck.RcReplay
