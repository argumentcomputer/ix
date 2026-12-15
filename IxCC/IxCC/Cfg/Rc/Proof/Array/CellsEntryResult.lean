import IxCC.Cfg.Rc.Proof.Array.CellsEntryAct
import IxCC.Cfg.Rc.Proof.Array.CellsTableFacts

/-! # `EntryActivationSpec` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_entry_activation`: in a cells compile, a call of a user function with arguments at its
parameter widths enters block 0 of its consumed function with an activation of its body. The
analogue of `arr_entry_activation`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Lir (Word)
open IxCC.Own.Plain (Ctx)

/-- **The entry of a user function** of a cells compile (`EntryActivationSpec`). The statement
takes `blockAt` (`consumeFunction` keeps each block at its index with its body consumed) and
`hinv` (the register widths of `cellsArrL F` are a trie `insert` built, so the raw registers of
`cellsL F P` are raw in `cellsArrL F`). -/
theorem cells_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program}
    (blockAt : ∀ {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
      {original actual : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets}
      {allowReuse natCells : Bool},
      ArrayNative.consumeFunction P l L f original uniqSets allowReuse natCells = .ok actual →
      ∀ {i : Nat} {block : Cfg.Block}, original.blocks[i]? = some block →
      ∃ body, block.body.mapM (fun instr =>
          ArrayNative.consume P l L f instr uniqSets allowReuse natCells) = .ok body ∧
        actual.blocks[i]? = some { block with body })
    (hinv : Src.NatMap.invNestedB (cellsArrL F).vars = true) :
    EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp := by
  intro adm progOk f source H external addresses mem priv values logical words sourceLookup
    huser den balance hbrw huniq hdun hprivC hprivArgs hslots hword compatible hvalsOk hrepsOk
    arity sourceCallers context callers
  have facts := adm.funFacts
  obtain ⟨body, range, bodyLookup, erased, fresh, scope⟩ :=
    checked_body_shape adm.scopedProgram sourceLookup
  obtain ⟨_, _, checkedBodies, _⟩ := checkScopedProgramN_ownedParts adm.scopedProgram
  obtain ⟨body', bodyLookup', _, typed⟩ := checkedBodies f source range sourceLookup
  have sameBody : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst sameBody
  have rangeP : f < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_blockN adm.scopedProgram range sourceLookup bodyLookup
  obtain ⟨consumedFd, function, starts, consumedLookup, targetLookup, layout⟩ :=
    progOk.user f rangeP (library_false_of_user adm.libraryOk.1 huser)
  obtain ⟨original, originalLookup, receipt⟩ := consumeAll_fun adm.consuming consumedLookup
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst sameOriginal
  obtain ⟨entryBody, entryRun, entryBlock⟩ := blockAt receipt blockLookup
  have wordArity : words.length = ({ block with body := entryBody } : Cfg.Block).params.length :=
    hslots.length_eq.symm.trans (arity.trans length.symm)
  let ps := source.params.map Prod.fst
  let env := Own.bindAll .leaf ps values
  obtain ⟨callee, prior, targetEnv, offset, entered, binding, trace, cursor⟩ :=
    CellsCursor.enter consumedLookup targetLookup layout entryBlock env words wordArity mem context
      callers
  have psEq : ({ block with body := entryBody } : Cfg.Block).params.map Prod.fst = ps := params
  rw [psEq] at binding
  -- the register relation of the entered frame
  have hvw : (cellsTablesOf F P pairs slow).varWidth f = (cellsL F P).varWidth f :=
    funext (cellsTablesOf_varWidth F P pairs slow f)
  have hpw : (cellsTablesOf F P pairs slow).paramWidths f 0 =
      ps.map ((cellsTablesOf F P pairs slow).varWidth f) := by
    rw [hvw]; exact facts.paramWidths f source sourceLookup
  have hslot := paramWord_of_cellSlots (fd := consumedFd) hslots hpw
  have hlenPV : ps.length = values.length := by simp [ps, arity]
  have hb : ∀ x ∈ ps, x < funcFirst bodies f source :=
    fun x hx => functionBounds_params bounds blockLookup x (by rw [params]; exact hx)
  let empty : Cfg.Frame := { fn := f, blk := 0, rest := block.body, env := .leaf }
  obtain ⟨after, hbind, rel⟩ :=
    (CellsEnvRel.empty (R := cellsTablesOf F P pairs slow) (W := cellsW F P) (fd := consumedFd)
      (addresses := addresses) (bound := funcFirst bodies f source) (fr := empty) rfl
      prior).bindParams hslot hlenPV hslots.length_eq hb
  have sameEnv : after = targetEnv := Option.some.inj (hbind.symm.trans binding)
  subst sameEnv
  have hdefs : (consumedFd.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup adm.lowering) rangeP
        consumedLookup)
  let sourceFrame : Cfg.Frame := { fn := f, blk := 0, rest := block.body, env := env }
  have envRel := rel sourceFrame rfl rfl
    (ImmEnv.bindAll (fun _ _ _ h => by simp [Src.NatMap.get?] at h)
      (fun x hx => immVarsOf_param hdefs entryBlock (by rw [psEq]; exact hx)))
    (FrameWL.bindAll (fr := empty)
      (fun _ _ _ h => by simp [empty, Src.NatMap.get?] at h)
      (fun i x v hx hv hm => hword x v
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hx, hv⟩)) hm) rfl rfl)
  obtain ⟨sourceStep, atEntry⟩ := checked_entry_atN adm.scopedProgram range sourceLookup
    bodyLookup lookup blockLookup values arity sourceCallers H
  have hshape := cellsShape_entry (P := P) (bs := borrows.getD f [])
    (us := (uniqs.getD f ([], false)).1)
    (ds := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1)
    (arrLayoutOk_parts adm.arrLayoutOk) (fun x w h => cellsL_varWidth_sub hinv h) sourceLookup
    erased hvalsOk hrepsOk
  have emptyEntry : block.body = [] → entryBody = [] := fun hnil => by
    rw [hnil] at entryRun
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at entryRun
    exact entryRun.symm
  refine ⟨original, block, consumedFd, callee, after, offset, body', lookup, blockLookup, erased,
    entered, trace, sourceStep, ?_⟩
  exact {
    owned := Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
      (borrows.getD f []) (uniqs.getD f ([], false)).1
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1 values logical
      den (by simpa using arity) fresh balance hbrw borrows uniqs (uniqs.getD f ([], false)).2
      F.ctors F.known priv (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hprivC hprivArgs
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
      ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
    typed := typed
    layout := atEntry
    frame := {
      lookup := consumedLookup
      cursor := ⟨entryBody, entryRun, cursor⟩
      env := envRel
      below63 := below63Env_bindAll_of_envOk (Below63Env.empty _ _) den hlenPV hshape.envOk
      bounded := (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den)
      compatible := (ArrFusedCtorOk.empty (arrTablesOf P pairs) _).bindAll _ _ compatible
      fused := fun b hb init c a a' hf hr => by
        rw [entryBlock] at hb
        cases hb
        exact absurd (emptyEntry hr) (fusable_body_ne_nil hf)
      tested := fun b hb init c a a' hf _ _ hr => by
        rw [entryBlock] at hb
        cases hb
        exact absurd (emptyEntry hr) (fusable_body_ne_nil hf) }
    shape := hshape
    scope := scope
    running := rfl
    noToList := fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup
    joinsNoToList := fun _ _ h => nomatch h
    uok := fun _ hx => Or.inr hx
    uniqSetsOk := ArrayUniq.collectProgram_sound F bodies borrows uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true) range sourceLookup bodyLookup
    joinsUniqOk := fun _ h => nomatch h
    uniqDecsOk := ⟨_, DropUniq.collectAll_sound F bodies borrows uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true) range sourceLookup bodyLookup⟩
    joinsDecsOk := fun _ h => nomatch h
    projNotIn := ProjNotIn.entryWith _ _ _ _ _
    slotsNonArr := SlotsNonArr.empty
    user := huser }

end IxCC.Cfg.Rc.Proof.Array.Cells
