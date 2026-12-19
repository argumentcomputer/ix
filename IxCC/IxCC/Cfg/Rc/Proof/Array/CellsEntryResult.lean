import IxCC.Cfg.Rc.Proof.Array.CellsEntryAct
import IxCC.Cfg.Rc.Proof.Array.CellsTableFacts
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult

/-! # `EntryActivationSpec` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_entry_activation`: in a cells compile, a call of a user function with arguments at its
parameter widths enters block 0 of its consumed function with an activation of its body. The
analogue of `arr_entry_activation`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap Slot valueWord)
open IxCC.Rt.Rc.Array (ListLayout UnifiedAllocatorReady ArrKindsPreserved)
open IxCC.Own.Rc (refsIn holdRoots)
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
    (hinv : Src.NatMap.invNestedB (cellsArrL F).vars = true)
    (hptr : CellsPtrEqOk F P pairs borrows slow lp) :
    EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp := by
  intro adm progOk f source H external addresses mem priv values logical words sourceLookup
    huser den balance hbrw huniq hdun hprivC hprivArgs hslots hword compatible hvalsOk hrepsOk
    arity hguardWords sourceCallers context callers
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
  obtain ⟨consumedFd, function, starts, consumedLookup, targetLookup, layout, hung, hguarded⟩ :=
    hptr.userLayout f rangeP (library_false_of_user adm.libraryOk.1 huser)
  obtain ⟨original, originalLookup, receipt⟩ := consumeAll_fun adm.consuming consumedLookup
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst sameOriginal
  obtain ⟨entryBody, entryRun, entryBlock⟩ := blockAt receipt blockLookup
  have wordArity : words.length = ({ block with body := entryBody } : Cfg.Block).params.length :=
    hslots.length_eq.symm.trans (arity.trans length.symm)
  let ps := source.params.map Prod.fst
  let env := Own.bindAll .leaf ps values
  have hguard : ∀ pa pb env0,
      starts.get? 0 ≠ some 0 →
      function.blocks[0]? = some { term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩ } →
      Lir.bindParams {} function.params words = some env0 →
      ∃ wa wb, env0[pa]? = some wa ∧ env0[pb]? = some wb ∧ wa ≠ wb := by
    intro pa pb env0 hne0 hbr0 hbind
    cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f with
    | none => exact False.elim ((hung he).1 pa pb hne0 hbr0)
    | some e =>
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
        PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
      have hfdSame : fd' = source := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      have hparamsLen : function.params.length = e.prefixLen + 2 := by
        obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
        · rw [h1.2.2, List.length_map, length, hlenFd, hpfx']
        · rw [h2.2.2.2.2.2, length, hlenFd, hpfx']
        · rw [h3.2.2, List.length_map, length, hlenFd, hpfx']
        · rw [h4.2.2.2.2.2, length, hlenFd, hpfx']
        · rw [h5.2.2.2.2.2.1, length, hlenFd, hpfx']
      have hparamsNd : function.params.Nodup := by
        obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
        · rw [h1.2.2, params]; exact Own.Plain.fresh_nodup_append List.nodup_nil fresh
        · exact h2.2.2.2.1
        · rw [h3.2.2, params]; exact Own.Plain.fresh_nodup_append List.nodup_nil fresh
        · exact h4.2.2.2.1
        · exact h5.2.2.2.1
      obtain ⟨orig, base, horigNe, _, _, hfnEq⟩ := hguarded e he
      have horigParams : orig.params = function.params := by
        rw [hfnEq, PtrEq.instrumentFuncAtBase_params]
      have horigLen : orig.params.length = e.prefixLen + 2 := by rw [horigParams, hparamsLen]
      obtain ⟨pa', pb', hdrop', hpa', hpb'⟩ := PtrEq.drop_eq_pair_getElem? horigLen
      have hnoLoop : PtrEq.isLoopGuard e orig = false := by
        cases hl : PtrEq.isLoopGuard e orig with
        | false => rfl
        | true =>
          obtain ⟨h0L, _, _, _⟩ :=
            PtrEq.instrumentFuncAtBase_blocks_getElem?_loop (layoutOf P) e base orig hl hdrop'
          rw [← hfnEq] at h0L
          rw [h0L] at hbr0
          cases hbr0
      obtain ⟨hbr', _, _⟩ :=
        PtrEq.instrumentFuncAtBase_blocks_getElem? (layoutOf P) e base orig horigNe hdrop' hnoLoop
      rw [← hfnEq] at hbr'
      rw [hbr'] at hbr0
      cases hbr0
      have hwaLen : words.length = e.prefixLen + 2 := by rw [wordArity, length, hlenFd, hpfx']
      obtain ⟨wa, wb, _, hwa, hwb⟩ := PtrEq.drop_eq_pair_getElem? hwaLen
      refine ⟨wa, wb,
        PtrEq.bindParams_getElem?_of_nodup hparamsNd hbind (horigParams ▸ hpa') hwa,
        PtrEq.bindParams_getElem?_of_nodup hparamsNd hbind (horigParams ▸ hpb') hwb,
        fun hEq => hguardWords e he (by rw [hwa, hwb, hEq])⟩
  have hloopGuard : LoopGuardAt consumedFd function { block with body := entryBody } starts →
      ∀ pfx, words.length = pfx + 2 →
        ∃ wa wb, words[pfx]? = some wa ∧ words[pfx + 1]? = some wb ∧ wa ≠ wb := by
    intro hlg pfx hlenW
    cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f with
    | none => exact False.elim ((hung he).2 consumedFd _ entryBlock hlg)
    | some e =>
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
        PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
      have hfdSame : fd' = source := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      have hpfxEq : pfx = e.prefixLen := by
        have h1 : words.length = source.params.length := wordArity.trans length
        omega
      subst hpfxEq
      obtain ⟨wa, wb, _, hwa, hwb⟩ := PtrEq.drop_eq_pair_getElem? hlenW
      exact ⟨wa, wb, hwa, hwb, fun hEq => hguardWords e he (by rw [hwa, hwb, hEq])⟩
  obtain ⟨callee, prior, targetEnv, offset, entered, binding, trace, cursor⟩ :=
    CellsCursor.enter consumedLookup targetLookup layout entryBlock env words wordArity mem context
      callers hguard hloopGuard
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

private theorem cells_forall2_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, Sem.Forall2 R xs ys →
      ∀ {i : Nat} {x : α} {y : β}, xs[i]? = some x → ys[i]? = some y → R x y
  | _, _, .nil, _, _, _, hx, _ => by simp at hx
  | _, _, .cons hxy _, 0, _, _, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    subst hx hy; exact hxy
  | _, _, .cons _ hrest, i + 1, _, _, hx, hy =>
    cells_forall2_getElem? hrest hx hy

private theorem cells_cellSlots_getElem? {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Word},
      CellSlots addresses ws vs wds →
      ∀ {i : Nat} {v : Own.RVal} {u : Word},
        vs[i]? = some v → wds[i]? = some u →
        CellSlot addresses (ws.getD i none) v u
  | _, _, _, .nil _, _, _, _, hv, _ => by simp at hv
  | ws, _, _, .cons hhead _, 0, _, _, hv, hu => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hu
    subst hv hu
    cases ws <;> simpa using hhead
  | ws, _, _, .cons _ htail, i + 1, _, _, hv, hu => by
    have h1 := cells_cellSlots_getElem? htail hv hu
    cases ws with
    | nil => simpa using h1
    | cons _ _ => simpa using h1

private theorem cells_paramsOk_getElem? {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape},
      Fir.Shape.ParamsOk fs ps σs →
      ∀ {i : Nat} {p : Fir.Var} {σ : Shape.Shape},
        ps[i]? = some p → σs[i]? = some σ → fs.var p = σ
  | _, _, .nil, _, _, _, hp, _ => by simp at hp
  | _, _, .cons _, 0, _, _, hp, hσ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hσ
    subst hp hσ; rfl
  | _, _, .cons hrest, i + 1, _, _, hp, hσ =>
    cells_paramsOk_getElem? hrest hp hσ

private theorem cells_valsOk_getElem? {cert : Fir.Shape.ShapeCert} :
    ∀ {σs : List Shape.Shape} {vs : List Fir.Val},
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs vs →
      ∀ {i : Nat} {σ : Shape.Shape} {v : Fir.Val},
        σs[i]? = some σ → vs[i]? = some v → Fir.Shape.ValOk cert Fir.Shape.arrEnc σ v
  | _, _, .nil, _, _, _, hσ, _ => by simp at hσ
  | _, _, .cons hv _, 0, _, _, hσ, hvi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hvi
    subst hσ hvi; exact hv
  | _, _, .cons _ hrest, i + 1, _, _, hσ, hvi =>
    cells_valsOk_getElem? hrest hσ hvi

private theorem filterMap_ownedIdx_eq {α : Type} (xs : List (α × Nat))
    (brw : Nat → Bool) (isRaw isImm : α → Bool) :
    xs.filterMap (fun (pv, idx) =>
      if brw idx then none else if isRaw pv then none else if isImm pv then none else some idx) =
    xs.filterMap (fun (pv, idx) =>
      if brw idx then none else if (!isRaw pv && !isImm pv) then some idx else none) := by
  congr 1
  funext ⟨pv, idx⟩
  dsimp only
  cases brw idx <;> cases isRaw pv <;> cases isImm pv <;> rfl

private theorem cells_refsIn_ownedIdx_eq {H_pvars : List Fir.Var} {bs : List Bool}
    {values : List Own.RVal} {idxs : List Nat} (isRaw isImm : Fir.Var → Bool)
    (hidxs : idxs = (H_pvars.zipIdx).filterMap fun (pv, idx) =>
      if bs.getD idx false then none else if isRaw pv then none else if isImm pv then none else some idx)
    (hlen : H_pvars.length = values.length)
    (hskip : ∀ idx pv v, H_pvars[idx]? = some pv → values[idx]? = some v →
      bs.getD idx false = false → (!isRaw pv && !isImm pv) = false → ∀ loc, v ≠ .loc loc) :
    ∀ loc, refsIn loc (Own.Plain.selectOwnedVals bs values) =
      refsIn loc (idxs.filterMap fun idx => values[idx]?) := by
  have hkeepEq : idxs = (H_pvars.zipIdx).filterMap fun (pv, idx) =>
      if bs.getD idx false then none else if (!isRaw pv && !isImm pv) then some idx else none := by
    rw [hidxs]
    exact filterMap_ownedIdx_eq (H_pvars.zipIdx) (fun idx => bs.getD idx false) isRaw isImm
  rw [hkeepEq]
  exact PtrEq.refsIn_filterIdx_eq (keep := fun pv _ => !isRaw pv && !isImm pv) hlen hskip

private theorem cells_valsOk_length {cert : Fir.Shape.ShapeCert} :
    ∀ {σs : List Shape.Shape} {vs : List Fir.Val},
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs vs → σs.length = vs.length
  | _, _, .nil => rfl
  | _, _, .cons _ hrest => congrArg Nat.succ (cells_valsOk_length hrest)

private theorem cells_ptrEq_fastPath_prep {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    (calleeLookup : F.fun? f = some calleeSource)
    (he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Word} {w : Word}
    {context base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (represented : CellSlots addresses ((cellsTablesOf F P pairs slow).paramWidths f 0)
      fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : CellsHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w) :
    ∃ trueInfo,
      calleeSource.params.length = e.prefixLen + 2 ∧
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      (∀ idx ∈ e.ownedTaggedIdx, idx < calleeSource.params.length) ∧
      (∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
        fields[idx]? = some v → argumentWords[idx]? = some u → valueWord addresses v = some u) ∧
      (∀ loc, refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields) =
        refsIn loc (e.ownedTaggedIdx.filterMap fun idx => fields[idx]?)) ∧
      (∀ {H' mem' slots' lists' retFrame},
        H'.size = H.size →
        UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' →
        Own.Rc.HeapOk H' →
        Own.Plain.ReachablePreserved H H' ext →
        Own.Plain.PrivPreserved H H' priv →
        ArrKindsPreserved H H' addresses addresses memory mem' →
        (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
          ∃ rc0, H.cell? loc = some (.live rc0 m b)) →
        Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag) →
        ∃ (returned : CellsReturned P pairs lp H addresses memory ext context base limit regionBytes
            (.ctor trueInfo []) F.ctors retU priv ((cellsL F P).retWidth f) ((cellsW F P).ret f)
            ((cellsL F P).cert, ((cellsL F P).cert.fn f).ret)
            (!Own.Plain.mapHasEnsureUnique bodies) retD),
          returned.memory = mem' ∧ returned.frame = retFrame) := by
  have facts := adm.funFacts
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hcertEq : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  have hgen := checkScopedProgramN_generate adm.scopedProgram
  have htables := generate_tables hgen
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  obtain ⟨_, hctorsOk, hfidEq, cand, hcandMem, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', hpfx', _, _, _, hretWordFalse, _, fd', pa, pb, σaVar, retInd, retKs, trueInfo,
      hfdLkp, hlenFd, hdropFd, hwaNone, hwbNone, hwrNone, hvaEq, hwordInj, hretEnum, hnoMeas,
      henumSome, hmemKs, _, hciSome, hneArr, hnz, hns, hkeyEq, harity0, hfieldless,
      htagEq, htagLe, hownedIdx, _⟩ := PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hfdSame : fd' = calleeSource := Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
  subst fd'
  have hlenLog : logical.length = calleeSource.params.length :=
    den.length.symm.trans fieldsArity
  have hvw : (cellsTablesOf F P pairs slow).varWidth f = (cellsL F P).varWidth f :=
    funext (cellsTablesOf_varWidth F P pairs slow f)
  have hpw : (cellsTablesOf F P pairs slow).paramWidths f 0 =
      (calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f) := by
    rw [← hvw]; exact (by rw [hvw]; exact facts.paramWidths f calleeSource calleeLookup)
  have hrepMapped : CellSlots addresses
      ((calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f)) fields argumentWords := by
    rw [← hpw]; exact represented
  have hpsOk : Fir.Shape.ParamsOk ((cellsL F P).cert.fn f)
      (calleeSource.params.map Prod.fst) ((cellsL F P).cert.fn f).params :=
    (congrArg (fun c : Fir.Shape.ShapeCert => Fir.Shape.ParamsOk (c.fn f)
      (calleeSource.params.map Prod.fst) (c.fn f).params) hcertEq).mpr
      (hparts.checked.funs f calleeSource calleeLookup).1
  have hlenMap : (calleeSource.params.map Prod.fst).length = cand.prefixLen + 2 := by
    rw [List.length_map, hlenFd]
  obtain ⟨pa', pb', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
  rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
  obtain ⟨rfl, rfl, _⟩ := hdropFd'
  have hfieldsPfx : fields.length = cand.prefixLen + 2 := fieldsArity.trans hlenFd
  have hlogPfx : logical.length = cand.prefixLen + 2 := hlenLog.trans hlenFd
  obtain ⟨va, vb, _, hvaF, hvbF⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
  obtain ⟨lva, lvb, _, hlva, hlvb⟩ := PtrEq.drop_eq_pair_getElem? hlogPfx
  have hdenA : Own.Proof.Den H va lva := cells_forall2_getElem? den hvaF hlva
  have hdenB : Own.Proof.Den H vb lvb := cells_forall2_getElem? den hvbF hlvb
  have hslotA := cells_cellSlots_getElem? hrepMapped hvaF (hpfx' ▸ hwa)
  have hslotB := cells_cellSlots_getElem? hrepMapped hvbF (hpfx' ▸ hwb)
  have hgetWa : ((calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f)).getD cand.prefixLen none = none := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpaIdx]
    simpa [hcfEq] using hwaNone
  have hgetWb : ((calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f)).getD (cand.prefixLen + 1) none = none := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpbIdx]
    simpa [hcfEq] using hwbNone
  rw [hgetWa] at hslotA
  rw [hgetWb] at hslotB
  have hσLen : ((cellsL F P).cert.fn f).params.length = cand.prefixLen + 2 := by
    have := cells_valsOk_length hvalsOk
    omega
  obtain ⟨σa, σb, _, hσa, hσb⟩ := PtrEq.drop_eq_pair_getElem? hσLen
  have hvalOkA0 : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc σa lva :=
    cells_valsOk_getElem? hvalsOk hσa hlva
  have hvalOkB0 : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc σb lvb :=
    cells_valsOk_getElem? hvalsOk hσb hlvb
  have hσaEq : σa = ((cellsL F P).cert.fn cand.fid).var pa := by
    have h1 := cells_paramsOk_getElem? hpsOk hpaIdx hσa
    rw [hcfEq]; exact h1.symm
  have hσbEq : σb = ((cellsL F P).cert.fn cand.fid).var pb := by
    have h1 := cells_paramsOk_getElem? hpsOk hpbIdx hσb
    rw [hcfEq]; exact h1.symm
  have hwordInjVal :
      (∃ d, Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc (.data d) lva ∧
        Fir.Shape.ValOk (cellsArrL F).cert Fir.Shape.arrEnc (.data d) lvb ∧
        PtrEq.dataWordInj F (cellsArrL F).cert d = true) ∨
      PtrEq.entryCaseWordInj F calleeSource pa pb = true := by
    rcases hwordInj with ⟨d, hda, hdb, hinj⟩ | hent
    · left
      have hda' : ((cellsL F P).cert.fn cand.fid).var pa = .data d := hvaEq.trans hda
      have hvalA' : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (.data d) lva :=
        (hσaEq.trans hda') ▸ hvalOkA0
      have hvalB' : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (.data d) lvb :=
        (hσbEq.trans hdb) ▸ hvalOkB0
      exact ⟨d, hcertEq ▸ hvalA', hcertEq ▸ hvalB', hcertEq ▸ hinj⟩
    · exact .inr hent
  have hctorCompat : ∀ {v : Own.RVal}, ArrValueCtorOk (arrTablesOf P pairs) v →
      ∀ c, v = .ctor0 c → c.key ≠ .arr →
        F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag := by
    intro v hv c hvEq hne
    subst hvEq
    rcases hv with ⟨hcOk, hfl⟩ | harr
    · refine ⟨?_, hfl, hcOk.tag⟩
      have h1 := hcOk.1
      rw [arrTablesOf_ctors, hctorsEq] at h1
      exact h1
    · exfalso; rw [harr] at hne; exact hne rfl
  have hheapCtors : ∀ l r m b, H.cell? l = some (.live r m b) →
      ((b.ctor.key = .arr ∨ F.ctorInfo? b.ctor.key = some b.ctor) ∧
        ∀ u ∈ b.fields, ∀ c, u = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c) := by
    intro l r m b hc
    obtain ⟨hb1, hb2⟩ := calleeHeap.arr.compatible l r m b hc
    refine ⟨?_, fun u hu c huEq => ?_⟩
    · rcases hb1 with ⟨hcOk, _⟩ | ⟨harr, _⟩ | ⟨n, hnat, _⟩
      · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
      · left; rw [harr]; rfl
      · left; rw [hnat]; rfl
    · subst huEq
      rcases hb2 (.ctor0 c) hu with ⟨hcOk, _⟩ | harr
      · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
      · left; rw [harr]; rfl
  have hvalsCtors : ∀ lv ∈ logical, PtrEq.FirValCtorsOk F lv := by
    intro lv hlv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hlv
    have hiF : i < fields.length := by omega
    have hdenI := cells_forall2_getElem? den (List.getElem?_eq_getElem hiF) (List.getElem?_eq_getElem hi)
    refine PtrEq.firValCtorsOk_of_den hheapCtors (fun c hcEq => ?_) hdenI
    have hcm := compatible fields[i] (List.getElem_mem hiF)
    rw [hcEq] at hcm
    rcases hcm with ⟨hcOk, _⟩ | harr
    · right; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
    · left; rw [harr]; rfl
  have hdepth : PtrEq.ctorDepth lva ≤ 1 + regionBytes :=
    PtrEq.ctorDepth_le_region calleeHeap.arr.ready calleeHeap.arr.ordered calleeHeap.arr.extent hdenA
  have houtcome : Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
      (Fir.evalCall F clock f logical = .timeout ∧
        clock < PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes) ∨
      Fir.evalCall F clock f logical = .stuck := by
    rw [← hcfEq]
    have hcandMem' : cand ∈ PtrEq.discoverPtrEqCandsCtorBounded F (cellsArrL F).cert := by
      rwa [← hcertEq]
    have hvalsOk' : Fir.Shape.ValsOk (cellsArrL F).cert Fir.Shape.arrEnc
        ((cellsArrL F).cert.fn cand.fid).params logical := by
      rw [← hcertEq, hcfEq]; exact hvalsOk
    exact PtrEq.evalCall_refl_or_timeout_of_wordInj calleeHeap.arr.ready
      hparts.checked hcandMem' hnoMeas hctorsOk hfdLkp hlenFd hdropFd
      hciSome hneArr hlenLog hvalsOk' hvalsCtors hlva hlvb hdenA hdenB
      (hctorCompat (compatible va (List.mem_of_getElem? hvaF)))
      (hctorCompat (compatible vb (List.mem_of_getElem? hvbF)))
      hslotA hslotB hwordInjVal hdepth
  have hidxBound : ∀ idx ∈ e.ownedTaggedIdx, idx < calleeSource.params.length := by
    intro idx hidx
    rw [hownedIdx] at hidx
    obtain ⟨⟨pv, idx'⟩, hmz, hsome⟩ := List.mem_filterMap.mp hidx
    have hlt : idx' < (calleeSource.params.map Prod.fst).length := by
      obtain ⟨j, hj, hpair⟩ := List.mem_iff_getElem.mp hmz
      simp only [List.getElem_zipIdx, Prod.mk.injEq] at hpair
      simp only [List.length_zipIdx] at hj
      omega
    have hidxEq : idx' = idx := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · split at hsome
          · cases hsome
          · exact Option.some.inj hsome
    rw [← hidxEq]
    rw [List.length_map] at hlt
    exact hlt
  have htagged : ∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
      fields[idx]? = some v → argumentWords[idx]? = some u → valueWord addresses v = some u := by
    intro idx hidx v u hv hu
    rw [hownedIdx] at hidx
    obtain ⟨⟨pv, idx'⟩, hmz, hsome⟩ := List.mem_filterMap.mp hidx
    have hidxEq : idx' = idx := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · split at hsome
          · cases hsome
          · exact Option.some.inj hsome
    subst hidxEq
    have hvwNone : (cellsL F P).varWidth f pv = none := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · split at hsome
        · cases hsome
        · rename_i hwF
          cases hw : (cellsL F P).varWidth cand.fid pv with
          | none => rw [← hcfEq]; exact hw
          | some _ => simp [hw] at hwF
    obtain ⟨j, hj, hpair⟩ := List.mem_iff_getElem.mp hmz
    simp only [List.getElem_zipIdx, Prod.mk.injEq] at hpair
    obtain ⟨rfl, hji⟩ := hpair
    simp only [Nat.zero_add] at hji; subst hji
    simp only [List.length_zipIdx] at hj
    have hpvGet : (calleeSource.params.map Prod.fst)[j]? = some (calleeSource.params.map Prod.fst)[j] :=
      List.getElem?_eq_getElem hj
    have hslot := cells_cellSlots_getElem? hrepMapped hv hu
    have hgetW : ((calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f)).getD j none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpvGet]
      simpa using hvwNone
    rw [hgetW] at hslot
    exact hslot
  have hheapShape : ∀ l r m b, H.cell? l = some (.live r m b) →
      (F.ctorInfo? b.ctor.key = some b.ctor ∧ b.ctor.fieldless = false) ∨
      (b.ctor = Fir.arrInfo b.fields.length ∧ 0 < b.fields.length) ∨
      (∃ n, b = Own.natBody n) := by
    intro l r m b hc
    obtain ⟨hb1, _⟩ := calleeHeap.arr.compatible l r m b hc
    rcases hb1 with ⟨hcOk, hfl⟩ | harr | ⟨n, hnat, _⟩
    · left; refine ⟨?_, hfl⟩; have h1 := hcOk.1; rw [arrTablesOf_ctors, hctorsEq] at h1; exact h1
    · right; left; exact harr
    · right; right; exact ⟨n, hnat⟩
  have hrefs : ∀ loc, refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields) =
      refsIn loc (e.ownedTaggedIdx.filterMap fun idx => fields[idx]?) := by
    refine cells_refsIn_ownedIdx_eq
      (isRaw := fun pv => ((cellsL F P).varWidth f pv).isSome)
      (isImm := fun pv => PtrEq.isGuaranteedImmShape F (cellsL F P).cert (((cellsL F P).cert.fn f).var pv))
      (by rw [hownedIdx, hcfEq]) (by rw [List.length_map, fieldsArity])
      (fun idx pv v hpv hv _ hskip loc => ?_)
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at hskip
    rcases hskip with hraw | himm
    · cases hw : (cellsL F P).varWidth f pv with
      | none => simp [hw] at hraw
      | some sw =>
        have hltW : idx < argumentWords.length := by
          have := (List.getElem?_eq_some_iff.mp hv).1
          have := represented.length_eq
          omega
        have hslot := cells_cellSlots_getElem? hrepMapped hv (List.getElem?_eq_getElem hltW)
        have hgetW : ((calleeSource.params.map Prod.fst).map ((cellsL F P).varWidth f)).getD idx none = some sw := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpv]; simp [hw]
        rw [hgetW] at hslot
        obtain ⟨n, hvEq, _⟩ := hslot.lit
        rw [hvEq]; intro h; cases h
    · have hltL : idx < logical.length := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      have hltS : idx < ((cellsL F P).cert.fn f).params.length := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      have hdenI := cells_forall2_getElem? den hv (List.getElem?_eq_getElem hltL)
      have hσEq := cells_paramsOk_getElem? hpsOk hpv (List.getElem?_eq_getElem hltS)
      have hvalI := cells_valsOk_getElem? hvalsOk (List.getElem?_eq_getElem hltS) (List.getElem?_eq_getElem hltL)
      rw [← hσEq] at hvalI
      exact PtrEq.isGuaranteedImmShape_no_loc himm hdenI hvalI hheapShape loc
  refine ⟨trueInfo, by rw [hlenFd, hpfx'], houtcome, hidxBound, htagged, hrefs, ?_⟩
  intro H' mem' slots' lists' retFrame hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  have hbalRet : Own.Rc.Balance H' ext [.ctor0 trueInfo] := by
    have hb := ready'.idle.balance
    simp only [Rt.Rc.Array.unifiedCursorTokens, Option.toList_none, List.map_nil,
      List.flatten_nil, List.append_nil] at hb
    intro loc
    have := hb loc
    simp only [refsIn] at this ⊢
    exact this
  have hstateRet : CellsHeapState P pairs H' addresses mem' ext [.ctor0 trueInfo]
      context base bump limit regionBytes slots' lists' := by
    refine ⟨⟨ready'.congr_external (funext fun loc => by simp [holdRoots, refsIn]), hok', ?_,
      calleeHeap.arr.extent⟩,
      calleeHeap.packed.transfer calleeHeap.arr.ready hak'
        (fun ℓ rc m b hc _ => let ⟨rc0, hc0⟩ := hback' ℓ rc m b hc; ⟨rc0, m, hc0⟩)⟩
    intro loc r m b hc
    obtain ⟨r0, hc0⟩ := hback' loc r m b hc
    exact calleeHeap.arr.compatible loc r0 m b hc0
  have hretWordF : (cellsW F P).ret f = false := hcfEq ▸ hretWordFalse
  have hcompatRet : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 trueInfo) := by
    left
    refine ⟨⟨?_, ?_, htagLe⟩, hfieldless⟩
    · rw [arrTablesOf_ctors, hctorsEq, hkeyEq]; exact hciSome
    · simp [Rt.Lower.isNatKey, arrTablesOf_known, hknownEq, hkeyEq,
        beq_false_of_ne hnz, beq_false_of_ne hns]
  have huniqRet : retU = true → Own.Plain.UniqVal F.ctors H' ext [.ctor0 trueInfo]
      (.ctor0 trueInfo) (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro _ _ info hinfo
    rw [hkeyEq] at hinfo
    have hci' : Fir.CtorInfo.ofKey F.ctors cand.trueCtor = some trueInfo := hciSome
    rw [hci', Option.some.injEq] at hinfo
    subst hinfo; exact harity0
  have hdunRet : retD = true → Own.Plain.DeepUniqVal F.ctors H' ext [.ctor0 trueInfo]
      (.ctor0 trueInfo) (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro _
    refine ⟨fun _ info hinfo => ?_, fun k hr => False.elim <| by
      have hne : ∀ m, Own.Plain.ReachFromVal H' (.ctor0 trueInfo) m → False := by
        intro m hm; induction hm with
        | root h => cases h
        | step _ _ _ ih => exact ih
      exact hne k hr⟩
    rw [hkeyEq] at hinfo
    have hci' : Fir.CtorInfo.ofKey F.ctors cand.trueCtor = some trueInfo := hciSome
    rw [hci', Option.some.injEq] at hinfo
    subst hinfo; exact harity0
  have hretValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).ret (.ctor trueInfo []) := by
    rw [← hcfEq, hretEnum]
    exact .enum henumSome (hkeyEq.symm ▸ hmemKs)
  have hretRepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses mem')
      ((cellsL F P).cert.fn f).ret (.ctor0 trueInfo) := by
    rw [← hcfEq, hretEnum]
    have hneArrInfo : trueInfo ≠ Fir.arrInfo 0 := by
      intro h; have := congrArg Fir.CtorInfo.key h; rw [hkeyEq] at this; exact hneArr this
    have hbeq : (trueInfo == Fir.arrInfo 0) = false := beq_false_of_ne hneArrInfo
    exact .enum (.ctor (c := trueInfo.key) (fs := [])
      (by simp only [arrRepModel, hbeq, Bool.false_eq_true, ↓reduceIte])
      (by simp only [arrRepModel, hbeq, Bool.false_eq_true, ↓reduceIte])
      (fun _ h => by cases h))
  exact ⟨{
    heap := H', addresses := addresses, memory := mem', bump := bump
    slots := slots', lists := lists', frame := retFrame
    value := .ctor0 trueInfo, word := Rt.ctor0Word e.trueTag
    den := by simp [Own.Proof.Den, Own.Heap.value?, Own.toFir]
    balance := hbalRet
    state := hstateRet
    terminator := hretAt
    represented := by
      have hrw : (cellsL F P).retWidth f = none := hcfEq ▸ hwrNone
      rw [hrw]
      have htagLe' : e.trueTag ≤ Rt.maxTag := htagEq ▸ htagLe
      simp only [CellSlot, CellWord, Rt.Rc.Procs.valueWord, harity0, htagEq, beq_self_eq_true,
        Bool.true_and, decide_eq_true htagLe', ↓reduceIte]
    wordRet := fun h => by rw [hretWordF] at h; cases h
    bounded := trivial
    compatible := hcompatRet
    preserved := Own.Plain.ReachablePreserved.externalPreserved hreach'
    reachable := hreach'
    history := ⟨Nat.le_of_eq hsz'.symm, fun _ _ => rfl⟩
    privPreserved := hpriv'
    retNoPriv := fun _ _ h => by cases h
    uniqRet := huniqRet
    dunRet := hdunRet
    liveBack := ⟨Nat.le_of_eq hsz'.symm, fun loc r m b _ hc => hback' loc r m b hc⟩
    arrKinds := hak'
    retValOk := by dsimp only; exact hretValOk
    retRepOk := by dsimp only; exact hretRepOk }, rfl, rfl⟩

/-- Fast-path execution of a certified `PtrEq`-guarded user function on identical words (`w_a = w_b`)
on the counted-cells route: proves `Fir.evalCall` either returns `.ok (.ctor trueInfo [])` or times
out below `ptrClockScale`, and runs the entry fast path (`0 → 1` or `0 → 1 → 2`) to build a
complete `CellsReturned` witness directly. -/
theorem cells_ptrEq_fastPath_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    (hptr : CellsPtrEqOk F P pairs borrows slow lp)
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    (calleeLookup : F.fun? f = some calleeSource)
    (huser : (NatCells.userSet F slow).contains f = true)
    (he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Word} {w : Word}
    {context base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hprivClosed : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (represented : CellSlots addresses ((cellsTablesOf F P pairs slow).paramWidths f 0)
      fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : CellsHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w)
    (callers' : List Lir.Frame) :
    ∃ callee trueInfo,
      Lir.enter lp f argumentWords = some callee ∧
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      ∃ (returned : CellsReturned P pairs lp H addresses memory ext context base limit regionBytes
          (.ctor trueInfo []) F.ctors retU priv ((cellsL F P).retWidth f) ((cellsW F P).ret f)
          ((cellsL F P).cert, ((cellsL F P).cert.fn f).ret)
          (!Own.Plain.mapHasEnsureUnique bodies) retD)
        (cost : Nat),
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context, stack := callee :: callers' } cost
          { mem := returned.memory, ctx := context, stack := returned.frame :: callers' } := by
  obtain ⟨trueInfo, hsrcLen, houtcome, hidxBound0, htagged, hrefs, mkRet⟩ :=
    cells_ptrEq_fastPath_prep (lp := lp) (clock := clock) (retU := retU) (retD := retD)
      adm calleeLookup he den represented compatible hvalsOk fieldsArity calleeHeap hwa hwb
  obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', _, _, hfidLt, _⟩ := PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hgen := checkScopedProgramN_generate adm.scopedProgram
  have hrangeP : f < P.base.size := by rw [generate_size hgen]; exact hcfEq ▸ hfidLt
  obtain ⟨bodyCallee, rangeF, bodyCalleeLkp, _, freshCallee, _⟩ :=
    checked_body_shape adm.scopedProgram calleeLookup
  obtain ⟨fdC, blkC, lkpC, blkCLkp, paramsEqC, lenEqC, _, _⟩ :=
    checked_entry_blockN adm.scopedProgram rangeF calleeLookup bodyCalleeLkp
  obtain ⟨consumedFd, function, starts, consumedLkp, targetLkp, layout, _, hguarded⟩ :=
    hptr.userLayout f hrangeP (library_false_of_user adm.libraryOk.1 huser)
  obtain ⟨origC, origCLkp, rcptC⟩ := consumeAll_fun adm.consuming consumedLkp
  have horigSame : origC = fdC := Option.some.inj (origCLkp.symm.trans lkpC)
  subst horigSame
  obtain ⟨_, _, entryBlock⟩ := consumeFunction_blockAt rcptC blkCLkp
  obtain ⟨origFunc, baseReg, hrawNe, hbaseGt, _, hfnEq⟩ := hguarded e he
  have hfnLkp : lp.funcs[f]? = some (PtrEq.instrumentFuncAtBase (layoutOf P) e baseReg origFunc) := by
    rw [← hfnEq]; exact targetLkp
  have horigParamsLen : origFunc.params.length = e.prefixLen + 2 := by
    have hpe : function.params = origFunc.params := by
      rw [hfnEq, PtrEq.instrumentFuncAtBase_params]
    rw [← hpe]
    obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
    · rw [h1.2.2, List.length_map, lenEqC, hsrcLen]
    · rw [h2.2.2.2.2.2, lenEqC, hsrcLen]
    · rw [h3.2.2, List.length_map, lenEqC, hsrcLen]
    · rw [h4.2.2.2.2.2, lenEqC, hsrcLen]
    · rw [h5.2.2.2.2.2.1, lenEqC, hsrcLen]
  have horigParamsNd : origFunc.params.Nodup := by
    have hpe : function.params = origFunc.params := by
      rw [hfnEq, PtrEq.instrumentFuncAtBase_params]
    rw [← hpe]
    obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := layout.entry entryBlock
    · rw [h1.2.2, paramsEqC]; exact Own.Plain.fresh_nodup_append List.nodup_nil freshCallee
    · exact h2.2.2.2.1
    · rw [h3.2.2, paramsEqC]; exact Own.Plain.fresh_nodup_append List.nodup_nil freshCallee
    · exact h4.2.2.2.1
    · exact h5.2.2.2.1
  have hlenFields : fields.length = origFunc.params.length := by
    rw [fieldsArity, hsrcLen, horigParamsLen]
  have hlenWords : argumentWords.length = origFunc.params.length :=
    represented.length_eq.symm.trans hlenFields
  obtain ⟨initEnv, hbindInit⟩ := Rt.Proof.bindParams_some ({} : Lir.Env)
    (ps := origFunc.params) (ws := argumentWords) hlenWords.symm
  have henter : Lir.enter lp f argumentWords = some { fn := f, label := 0, pos := 0, env := initEnv } := by
    simp [Lir.enter, hfnLkp, PtrEq.instrumentFuncAtBase_params, hbindInit]
  have hready0 : UnifiedAllocatorReady H addresses memory
      (fun loc => ext loc + refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
      context base bump limit slots lists := by
    have hr := calleeHeap.arr.ready
    simp only [List.append_nil] at hr
    exact hr
  obtain ⟨H', mem', slots', lists', cost, retFrame, _, hsz', ready', hok', hreach', hpriv',
      hak', hback', hstar, hretAt⟩ :=
    PtrEq.ptrEq_fastPath_star (callers := callers') hfnLkp prog.runtime.decWrap prog.runtime.decProc
      hrawNe horigParamsLen horigParamsNd hbaseGt hlenFields hlenWords
      (fun idx hi => by rw [horigParamsLen, ← hsrcLen]; exact hidxBound0 idx hi)
      henter hwa hwb htagged hrefs (fun v hv loc hpl => hprivArgs loc hpl v hv) hready0
      calleeHeap.arr.ordered hprivClosed
  obtain ⟨returned, hmemEq, hfrEq⟩ := mkRet hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  exact ⟨{ fn := f, label := 0, pos := 0, env := initEnv }, trueInfo, henter, houtcome,
    returned, cost, by rw [hmemEq, hfrEq]; exact hstar⟩

/-- Fast-path execution from Block `1` (the loop-header guard) of a certified self-tail-recursive
`PtrEq`-guarded user function on identical words (`w_a = w_b`) on the counted-cells route. -/
theorem cells_ptrEq_loopFastPath_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {f : Nat} {calleeSource : Fir.Fun} {e : PtrEq.PtrEqEntry}
    {origFunc : Lir.Func} {baseReg : Lir.VReg} {prior env1 : Lir.Env}
    (calleeLookup : F.fun? f = some calleeSource)
    (he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e)
    (hfnLkp : lp.funcs[f]? = some (PtrEq.instrumentFuncAtBase (layoutOf P) e baseReg origFunc))
    (hloop : PtrEq.isLoopGuard e origFunc = true)
    (horigParamsLen : origFunc.params.length = e.prefixLen + 2)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory} {ext : Nat → Nat}
    {priv : Nat → Prop} {retU retD : Bool}
    {fields : List Own.RVal} {logical : List Fir.Val} {argumentWords : List Word} {w : Word}
    {context base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hprivClosed : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (represented : CellSlots addresses ((cellsTablesOf F P pairs slow).paramWidths f 0)
      fields argumentWords)
    (compatible : ∀ value ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) value)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (fieldsArity : fields.length = calleeSource.params.length)
    (calleeHeap : CellsHeapState P pairs H addresses memory ext
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ [])
      context base bump limit regionBytes slots lists)
    (hbind1 : Lir.bindParams prior ((List.range origFunc.params.length).map (baseReg + ·))
      argumentWords = some env1)
    (hwa : argumentWords[e.prefixLen]? = some w)
    (hwb : argumentWords[e.prefixLen + 1]? = some w)
    (callers' : List Lir.Frame) :
    ∃ trueInfo,
      (Fir.evalCall F clock f logical = .ok (.ctor trueInfo []) ∨
        (Fir.evalCall F clock f logical = .timeout ∧
          clock < PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes) ∨
        Fir.evalCall F clock f logical = .stuck) ∧
      ∃ (returned : CellsReturned P pairs lp H addresses memory ext context base limit regionBytes
          (.ctor trueInfo []) F.ctors retU priv ((cellsL F P).retWidth f) ((cellsW F P).ret f)
          ((cellsL F P).cert, ((cellsL F P).cert.fn f).ret)
          (!Own.Plain.mapHasEnsureUnique bodies) retD)
        (cost : Nat),
        Sem.Star (Lir.semStep lp)
          { mem := memory, ctx := context,
            stack := { fn := f, label := 1, pos := 0, env := env1 } :: callers' } cost
          { mem := returned.memory, ctx := context, stack := returned.frame :: callers' } := by
  obtain ⟨trueInfo, hsrcLen, houtcome, hidxBound0, htagged, hrefs, mkRet⟩ :=
    cells_ptrEq_fastPath_prep (lp := lp) (clock := clock) (retU := retU) (retD := retD)
      adm calleeLookup he den represented compatible hvalsOk fieldsArity calleeHeap hwa hwb
  have hlenFields : fields.length = origFunc.params.length := by
    rw [fieldsArity, hsrcLen, horigParamsLen]
  have hlenWords : argumentWords.length = origFunc.params.length :=
    represented.length_eq.symm.trans hlenFields
  have hready0 : UnifiedAllocatorReady H addresses memory
      (fun loc => ext loc + refsIn loc (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
      context base bump limit slots lists := by
    have hr := calleeHeap.arr.ready
    simp only [List.append_nil] at hr
    exact hr
  obtain ⟨H', mem', slots', lists', cost, retFrame, _, hsz', ready', hok', hreach', hpriv',
      hak', hback', hstar, hretAt⟩ :=
    PtrEq.ptrEq_loopFastPath_star (callers := callers') hfnLkp prog.runtime.decWrap
      prog.runtime.decProc hloop horigParamsLen hlenFields hlenWords
      (fun idx hi => by rw [horigParamsLen, ← hsrcLen]; exact hidxBound0 idx hi)
      hbind1 hwa hwb htagged hrefs (fun v hv loc hpl => hprivArgs loc hpl v hv) hready0
      calleeHeap.arr.ordered hprivClosed
  obtain ⟨returned, hmemEq, hfrEq⟩ := mkRet hsz' ready' hok' hreach' hpriv' hak' hback' hretAt
  exact ⟨trueInfo, houtcome, returned, cost, by rw [hmemEq, hfrEq]; exact hstar⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
