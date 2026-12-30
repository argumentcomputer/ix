import IxCC.Cfg.Rc.Proof.Array.CellsCtlJumpResult
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsResultMap
import IxCC.Cfg.Rc.Proof.Array.CellsEntryResult

/-! # The tail call of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_tail_result` (`TailResultSpec`): a self tail call is a back edge into block 0
(`CellsCursor.jump_step`, `cells_self_entry`); any other tail call coerces its operands to the
callee's parameter positions and enters the callee (`CellsCursor.tail_step`), directly or under a
call whose result is coerced to the caller's result position. The callee's returned state is
carried to the caller's result position by `CellsResultAt.retMap`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)


section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program}

/-- **The machine side of a self tail call** on the cells route (the analogue of
`arr_self_entry_activation`): the back edge into block 0 coerces the operands to the entry
parameters' positions and enters block 0, paying a step, with the activation of the function's
body over the parameters bound (at the memory after the coercions, `SlowStep`);
or the run stops with heap exhaustion. -/
theorem cells_self_entry {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall source.fn args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn source.fn).params fields)
    (arity : fields.length = sourceFunction.params.length)
    (hptr : CellsPtrEqOk F P pairs borrows slow lp)
    (hnotFast : ∀ e w,
      PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) source.fn = some e →
      e.hasSelfTail = true →
      (fields[e.prefixLen]?.bind (valueWord addresses)) = some w →
      (fields[e.prefixLen + 1]?.bind (valueWord addresses)) = some w → False)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) context base bump limit
      regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Cfg.Frame) (final : Lir.Frame) (cost : Nat) (body : Own.Plain.Code)
        (mem' : X86.Memory) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word),
      Own.Plain.eraseCode body = sourceFunction.body ∧
      CellsActivation F P pairs slow lp H addresses mem' external
        (sourceFunction.params.map Prod.fst)
        (Ctx.entryWith (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
          (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        .leaf (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical)
        (Own.bindAll .leaf (sourceFunction.params.map Prod.fst) fields)
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) [] [] [] body
        (funcFirst bodies source.fn sourceFunction) function after final borrows uniqs
        (uniqs.getD source.fn ([], false)).2 priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
        (arrUniqSetsOf F bodies borrows uniqs true)
        (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
          (uniqs.getD source.fn ([], false)).1)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf) ∧
      after.fn = source.fn ∧
      Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := final :: callers } ∧ 1 ≤ cost ∧
      SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory H addresses mem'
        (holdRoots external (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
        context base bump' limit regionBytes slots' lists') ∨
    FailsHeap lp { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, names0, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let edge : Cfg.Edge := { target := 0, args, back := true }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨body, range, bodyLookup, erased, fresh, entryScope⟩ :=
    checked_body_shape admission.scopedProgram sourceLookup
  obtain ⟨_, _, checkedBodies, _⟩ := checkScopedProgramN_ownedParts admission.scopedProgram
  obtain ⟨body0, bodyLookup0, _, typed⟩ := checkedBodies source.fn sourceFunction range
    sourceLookup
  have sameBody : body0 = body := Option.some.inj (bodyLookup0.symm.trans bodyLookup)
  subst body0
  obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, -,
    bounds⟩ := checked_entry_blockN admission.scopedProgram range sourceLookup bodyLookup
  have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
  subst entryFd
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨entryBody, entryMapping, consumedEntry⟩ :=
    consumed_blockAt admission lookup before.frame.lookup entryBlockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at position
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub sub arguments
  have member : edge ∈ ({ block with body := blockBody } : Cfg.Block).term.edges := by
    simp [block, Cfg.Term.edges]
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  have hwordT := cells_edgeWord
    (facts.funOk source.fn function nativeRange before.frame.lookup) blockMem member
    consumedEntry frameArgs before.frame.env.wl
  have psEq : ({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst =
      sourceFunction.params.map Prod.fst := entryParams
  have hpsOk : Fir.Shape.ParamsOk ((cellsL F P).cert.fn source.fn)
      (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn source.fn).params :=
    (congrArg (fun c : Fir.Shape.ShapeCert => Fir.Shape.ParamsOk (c.fn source.fn)
      (sourceFunction.params.map Prod.fst) (c.fn source.fn).params) (cellsL_cert F P)).mpr
      ((arrLayoutOk_parts admission.arrLayoutOk).checked.funs source.fn sourceFunction
        sourceLookup).1
  have hfit0 := cells_jump_fit facts (H := H) before.shape.envOk (FsRefines.refl _) hpsOk
    hvalsOk frameArgs sourceArgs den
    (by rw [← Own.evalArgs_length ownedEnv arguments, arity]; simp)
  have hword : ∀ (i : Nat) p v, (sourceFunction.params.map Prod.fst)[i]? = some p →
      fields[i]? = some v → (cellsW F P).mem source.fn p = true →
      NatCells.WordLits.IsWord v := by
    intro i p v hp hv hm
    exact hwordT i p v (by rw [psEq]; exact hp) hv hm
  have hlen : ({ entryBlock with body := entryBody } : Cfg.Block).params.length =
      fields.length := entryLength.trans arity.symm
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      ((sourceFunction.params.map Prod.fst).map
        ((cellsTablesOf F P pairs slow).varWidth source.fn)) args := by
    rw [← psEq]
    exact taggedArgs_of_params ((facts.boxTerm source.fn function sourceFunction nativeRange
      before.frame.lookup sourceLookup _ blockMem).1 edge member _ consumedEntry)
      (Nat.le_of_eq (by rw [← Own.evalArgs_length ownedEnv arguments, ← hlen]))
  have hpw := cellsTablesOf_paramWidths_block (F := F) (slow := slow) nativeRange
    before.frame.lookup consumedEntry
  have hfit : ArgsFit (cellsTablesOf F P pairs slow) source.fn
      ((cellsTablesOf F P pairs slow).paramWidths source.fn edge.target) args fields := by
    rw [hpw, psEq]
    exact hfit0 hword htag
  have hps : ∀ p ∈ ({ entryBlock with body := entryBody } : Cfg.Block).params,
      p.1 < funcFirst bodies source.fn sourceFunction := fun p hp =>
    functionBounds_params bounds entryBlockLookup p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hdefs : (function.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup admission.lowering) nativeRange
        before.frame.lookup)
  have imm' := ImmEnv.bindAll (values := fields) before.frame.env.imm
    (fun x hx => immVarsOf_param hdefs consumedEntry hx)
  have wl' : NatCells.WordLits.FrameWL (cellsW F P)
      { fn := source.fn, blk := edge.target,
        rest := ({ entryBlock with body := entryBody } : Cfg.Block).body,
        env := Own.bindAll source.env
          (({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst) fields } :=
    FrameWL.bindAll before.frame.env.wl hwordT rfl rfl
  have hloopGuard : ∀ fnLir starts,
      lp.funcs[source.fn]? = some fnLir →
      LoweredCells (cellsTablesOf F P pairs slow) source.fn function fnLir starts →
      edge.target = 0 → LoopGuardAt function fnLir { entryBlock with body := entryBody } starts →
      ∀ (pfx : Nat) (wds : List Lir.Word),
        CellSlots addresses
          ((({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst).map
            ((cellsTablesOf F P pairs slow).varWidth source.fn))
          fields wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb := by
    intro fnLir starts hfnLkp _ _ hlg pfx wds hslots hlenW
    obtain ⟨cfd, fn0, starts0, hcfd, hfn0, hlay0, hung0, hguarded0⟩ :=
      hptr.userLayout source.fn nativeRange (library_false_of_user admission.libraryOk.1 before.user)
    have hcfdEq : cfd = function := Option.some.inj (hcfd.symm.trans before.frame.lookup)
    subst cfd
    have hfnEq : fn0 = fnLir := Option.some.inj (hfn0.symm.trans hfnLkp)
    subst hfnEq
    cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) source.fn with
    | none =>
      exact False.elim ((hung0 he).2 function _ consumedEntry
        (loopGuardAt_of_lowered consumedEntry hlay0 hlg))
    | some e =>
      obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
      obtain ⟨hfid', hpfx', _, _, _, _, _, fd', pa, pb, _, _, _, _, hfdLkp, hlenFd, hdropFd,
          hwaNone, hwbNone, _⟩ := PtrEq.buildEntry?_spec hbuild
      have hcfEq : cand.fid = source.fn := hfid'.symm.trans hfidEq
      have hfdSame : fd' = sourceFunction :=
        Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
      subst fd'
      have hpfxEq : pfx = e.prefixLen := by
        have := hslots.length_eq
        omega
      subst hpfxEq
      obtain ⟨origFunc, baseReg, horigNe, _, _, hfnInst⟩ := hguarded0 e he
      have hselfTail : e.hasSelfTail = true := by
        cases hst : e.hasSelfTail with
        | true => rfl
        | false =>
          have hnoLoop : PtrEq.isLoopGuard e origFunc = false := by
            simp [PtrEq.isLoopGuard, hst]
          have horigLen : origFunc.params.length = e.prefixLen + 2 := by
            have hpe : fn0.params = origFunc.params := by
              rw [hfnInst, PtrEq.instrumentFuncAtBase_params]
            rw [← hpe, hlg.2.2.2.2.2.1, entryLength, hlenFd, hpfx']
          obtain ⟨pa', pb', hdrop', _, _⟩ := PtrEq.drop_eq_pair_getElem? horigLen
          obtain ⟨hbr0, _, _⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? (layoutOf P) e baseReg
            origFunc horigNe hdrop' hnoLoop
          rw [← hfnInst] at hbr0
          rw [hlg.2.2.1] at hbr0
          cases hbr0
      have hlenMap : (sourceFunction.params.map Prod.fst).length = cand.prefixLen + 2 := by
        rw [List.length_map, hlenFd]
      obtain ⟨pa', pb', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
      rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
      obtain ⟨rfl, rfl, _⟩ := hdropFd'
      have hfieldsPfx : fields.length = e.prefixLen + 2 := by omega
      obtain ⟨va, vb, _, hvaF, hvbF⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
      obtain ⟨wa, wb, _, hwa, hwb⟩ := PtrEq.drop_eq_pair_getElem? hlenW
      have hvw : (cellsTablesOf F P pairs slow).varWidth source.fn = (cellsL F P).varWidth source.fn :=
        funext (cellsTablesOf_varWidth F P pairs slow source.fn)
      rw [psEq, hvw] at hslots
      have hslotA := hslots.get hvaF hwa
      have hslotB := hslots.get hvbF hwb
      have hgetWa : ((sourceFunction.params.map Prod.fst).map ((cellsL F P).varWidth source.fn)).getD
          e.prefixLen none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpaIdx]
        simpa [hcfEq] using hwaNone
      have hgetWb : ((sourceFunction.params.map Prod.fst).map ((cellsL F P).varWidth source.fn)).getD
          (e.prefixLen + 1) none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpbIdx]
        simpa [hcfEq] using hwbNone
      rw [hgetWa] at hslotA
      rw [hgetWb] at hslotB
      refine ⟨wa, wb, hwa, hwb, fun hEq => ?_⟩
      subst hEq
      exact hnotFast e wa he hselfTail
        (by rw [hvaF, Option.bind_some]; exact hslotA)
        (by rw [hvbF, Option.bind_some]; exact hslotB)
  rcases CellsCursor.jump_step before.frame.lookup consumedBlock position finished rfl
      consumedEntry before.frame.env (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit hpw hlen hps imm' wl' hloopGuard (heap.slowHeap balance)
      before.running callers with
    ⟨cost, offset, env', mem', bump', slots', lists', costBound, trace, nextCursor, nextEnv,
      step⟩ | failure
  · rw [psEq] at nextCursor nextEnv
    let after : Cfg.Frame := {
      fn := source.fn
      blk := 0
      rest := entryBlock.body
      env := Own.bindAll source.env (sourceFunction.params.map Prod.fst) fields }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := env' }
    have compatible := before.frame.compatible.args (edge_live consumedBlock member) frameArgs
    obtain ⟨-, entryAt⟩ := checked_entry_atN admission.scopedProgram range sourceLookup
      bodyLookup lookup entryBlockLookup fields arity [] H
    have hrepsOk' : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem'))
        ((cellsL F P).cert.fn source.fn).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered step.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨w, -, hd⟩ := den.get hi
          exact ⟨⟨w, hd⟩, Own.Plain.dens_bounded den v hv⟩)
    have shape := cellsShape_entry (P := P) (bs := borrows.getD source.fn [])
      (us := (uniqs.getD source.fn ([], false)).1)
      (ds := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn
        ([], false)).1)
      (arrLayoutOk_parts admission.arrLayoutOk) (fun x w h => admission.varWidth_sub h)
      sourceLookup erased hvalsOk hrepsOk'
    have frame : CellsFrameState F P pairs slow lp addresses H
        (funcFirst bodies source.fn sourceFunction) function after final
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      CellsFrameState.at_block before.frame.lookup consumedEntry entryMapping nextCursor nextEnv
        (below63Env_bindAll_of_envOk before.frame.below63 den (by simp [arity]) shape.envOk)
        (before.frame.bounded.bindAll _ (before.frame.bounded.args args frameArgs))
        (before.frame.compatible.bindAll _ _ compatible)
    refine .inl ⟨after, final, cost, body, mem', bump', slots', lists', erased, ?_, rfl,
      trace, by simpa [edge] using costBound, step⟩
    exact {
      owned := Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
        (borrows.getD source.fn []) (uniqs.getD source.fn ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1
        fields logical den (by simpa using arity) fresh balance hbrw borrows uniqs
        (uniqs.getD source.fn ([], false)).2 F.ctors F.known priv
        (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun before.owned.privClosed hprivArgs
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf)
      typed := typed
      layout := entryAt.extend (Cfg.Proof.Sub.bindAll (Cfg.Proof.sub_leaf source.env)
        (sourceFunction.params.map Prod.fst) fields)
      frame := frame
      shape := shape
      scope := entryScope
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
      user := before.user }
  · exact .inr failure

/-- **A self tail call** on the cells route: the back edge enters block 0 (`cells_self_entry`),
paying a step, and the body's run at the clock below is that of the call; its result position is
the caller's, with the callee's uniqueness and deep-uniqueness promises weakened to the caller's
(`hretU`, `hretD`). -/
theorem cells_self_tail {clock : Nat}
    (smaller : ∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    (hptr : CellsPtrEqOk F P pairs borrows slow lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall source.fn args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD source.fn []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (uniqs.getD source.fn ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD source.fn [])
        (Own.Plain.zipAnd (uniqs.getD source.fn ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn source.fn).params fields)
    (arity : fields.length = sourceFunction.params.length)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields) context base bump limit
      regionBytes slots lists)
    (hretU : retUniq = true → (uniqs.getD source.fn ([], false)).2 = true)
    (hretD : retDun = true →
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2 = true)
    (callers : List Lir.Frame) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical) [] sourceFunction.body)
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  by_cases hfast : ∃ e w,
      PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) source.fn = some e ∧
      e.hasSelfTail = true ∧
      (fields[e.prefixLen]?.bind (valueWord addresses)) = some w ∧
      (fields[e.prefixLen + 1]?.bind (valueWord addresses)) = some w
  · obtain ⟨e, w, he, hselfTail, hwaF, hwbF⟩ := hfast
    obtain ⟨fd, names0, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
      cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
    let edge : Cfg.Edge := { target := 0, args, back := true }
    let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
    have blockLookup : fd.blocks[source.blk]? = some block := by
      simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?]
        using sourceLayout
    have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
    obtain ⟨body, range, bodyLookup, -, -, -⟩ :=
      checked_body_shape admission.scopedProgram sourceLookup
    obtain ⟨entryFd, entryBlock, entryLookup, entryBlockLookup, entryParams, entryLength, -,
      -⟩ := checked_entry_blockN admission.scopedProgram range sourceLookup bodyLookup
    have sameEntry : entryFd = fd := Option.some.inj (entryLookup.symm.trans lookup)
    subst entryFd
    obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
    obtain ⟨entryBody, -, consumedEntry⟩ :=
      consumed_blockAt admission lookup before.frame.lookup entryBlockLookup
    obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
    rw [finished] at consumeRest
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
    subst rest
    have hsrc : { source with rest := [] } = source := by cases source; simp_all
    rw [hsrc] at position
    have programSize : P.base.size = F.size :=
      generate_size (checkScopedProgramN_generate admission.scopedProgram)
    have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
    have frameArgs : Own.evalArgs source.env args = some fields :=
      Cfg.Proof.evalArgs_sub sub arguments
    have member : edge ∈ ({ block with body := blockBody } : Cfg.Block).term.edges := by
      simp [block, Cfg.Term.edges]
    have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
      List.mem_of_getElem? consumedBlock
    have hwordT := cells_edgeWord
      (facts.funOk source.fn function nativeRange before.frame.lookup) blockMem member
      consumedEntry frameArgs before.frame.env.wl
    have psEq : ({ entryBlock with body := entryBody } : Cfg.Block).params.map Prod.fst =
        sourceFunction.params.map Prod.fst := entryParams
    have hpsOk : Fir.Shape.ParamsOk ((cellsL F P).cert.fn source.fn)
        (sourceFunction.params.map Prod.fst) ((cellsL F P).cert.fn source.fn).params :=
      (congrArg (fun c : Fir.Shape.ShapeCert => Fir.Shape.ParamsOk (c.fn source.fn)
        (sourceFunction.params.map Prod.fst) (c.fn source.fn).params) (cellsL_cert F P)).mpr
        ((arrLayoutOk_parts admission.arrLayoutOk).checked.funs source.fn sourceFunction
          sourceLookup).1
    have hfit0 := cells_jump_fit facts (H := H) before.shape.envOk (FsRefines.refl _) hpsOk
      hvalsOk frameArgs sourceArgs den
      (by rw [← Own.evalArgs_length ownedEnv arguments, arity]; simp)
    have hword : ∀ (i : Nat) p v, (sourceFunction.params.map Prod.fst)[i]? = some p →
        fields[i]? = some v → (cellsW F P).mem source.fn p = true →
        NatCells.WordLits.IsWord v := by
      intro i p v hp hv hm
      exact hwordT i p v (by rw [psEq]; exact hp) hv hm
    have hlen : ({ entryBlock with body := entryBody } : Cfg.Block).params.length =
        fields.length := entryLength.trans arity.symm
    have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
        ((sourceFunction.params.map Prod.fst).map
          ((cellsTablesOf F P pairs slow).varWidth source.fn)) args := by
      rw [← psEq]
      exact taggedArgs_of_params ((facts.boxTerm source.fn function sourceFunction nativeRange
        before.frame.lookup sourceLookup _ blockMem).1 edge member _ consumedEntry)
        (Nat.le_of_eq (by rw [← Own.evalArgs_length ownedEnv arguments, ← hlen]))
    have hpw := cellsTablesOf_paramWidths_block (F := F) (slow := slow) nativeRange
      before.frame.lookup consumedEntry
    have hfit : ArgsFit (cellsTablesOf F P pairs slow) source.fn
        ((cellsTablesOf F P pairs slow).paramWidths source.fn 0) args fields := by
      rw [show (0 : Nat) = edge.target from rfl, hpw, psEq]
      exact hfit0 hword htag
    obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
    obtain ⟨hfid', hpfx', _, _, _, _, _, fd', pa, pb, _, _, _, _, hfdLkp, hlenFd, hdropFd,
        hwaNone, hwbNone, _⟩ := PtrEq.buildEntry?_spec hbuild
    have hcfEq : cand.fid = source.fn := hfid'.symm.trans hfidEq
    have hfdSame : fd' = sourceFunction :=
      Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans sourceLookup)
    subst fd'
    obtain ⟨cfd, fnLir, starts, hcfd, hfnLkp0, hlay0, _, hguarded0⟩ :=
      hptr.userLayout source.fn nativeRange (library_false_of_user admission.libraryOk.1 before.user)
    have hcfdEq : cfd = function := Option.some.inj (hcfd.symm.trans before.frame.lookup)
    subst cfd
    obtain ⟨origFunc, baseReg, _, _, hselfLoop, hfnInst⟩ := hguarded0 e he
    have hloop : PtrEq.isLoopGuard e origFunc = true := by
      simp [PtrEq.isLoopGuard, hselfTail, hselfLoop hselfTail]
    have hpe : fnLir.params = origFunc.params := by
      rw [hfnInst, PtrEq.instrumentFuncAtBase_params]
    have horigParamsLen : origFunc.params.length = e.prefixLen + 2 := by
      rw [← hpe]
      obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | h5⟩ := hlay0.entry consumedEntry
      · rw [h1.2.2, List.length_map, entryLength, hlenFd, hpfx']
      · rw [h2.2.2.2.2.2, entryLength, hlenFd, hpfx']
      · rw [h3.2.2, List.length_map, entryLength, hlenFd, hpfx']
      · rw [h4.2.2.2.2.2, entryLength, hlenFd, hpfx']
      · rw [h5.2.2.2.2.2.1, entryLength, hlenFd, hpfx']
    obtain ⟨pa', pb', hdrop', _, _⟩ := PtrEq.drop_eq_pair_getElem? horigParamsLen
    obtain ⟨hblk0, hblk1, _, _⟩ :=
      PtrEq.instrumentFuncAtBase_blocks_getElem?_loop (layoutOf P) e baseReg origFunc hloop hdrop'
    rw [← hfnInst] at hblk0 hblk1
    rw [← hpe] at hblk0
    have hb1len : ((List.range origFunc.params.length).map (baseReg + ·)).length =
        ({ entryBlock with body := entryBody } : Cfg.Block).params.length := by
      simp [horigParamsLen, entryLength, hlenFd, hpfx']
    rcases CellsCursor.jump_to_loop_guard before.frame.lookup consumedBlock consumedEntry
        hfnLkp0 hblk0 hblk1 position finished rfl rfl hb1len before.frame.env
        (facts.immT source.fn function before.frame.lookup)
        (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
        frameArgs hfit hlen (heap.slowHeap balance) before.running callers with
      ⟨costJ, wds, ρ1, ρg, mem', bump', slots', lists', hcost1, hslots, hbindG, traceJump,
        step⟩ | failure
    · have hlenMap : (sourceFunction.params.map Prod.fst).length = cand.prefixLen + 2 := by
        rw [List.length_map, hlenFd]
      obtain ⟨pa'', pb'', hdropFd', hpaIdx, hpbIdx⟩ := PtrEq.drop_eq_pair_getElem? hlenMap
      rw [hdropFd, List.cons.injEq, List.cons.injEq] at hdropFd'
      obtain ⟨rfl, rfl, _⟩ := hdropFd'
      have hfieldsPfx : fields.length = e.prefixLen + 2 := by omega
      have hwdsPfx : wds.length = e.prefixLen + 2 := hslots.length_eq.symm.trans hfieldsPfx
      obtain ⟨va, vb, _, hvaF', hvbF'⟩ := PtrEq.drop_eq_pair_getElem? hfieldsPfx
      obtain ⟨wa, wb, _, hwaW, hwbW⟩ := PtrEq.drop_eq_pair_getElem? hwdsPfx
      have hvw : (cellsTablesOf F P pairs slow).varWidth source.fn =
          (cellsL F P).varWidth source.fn :=
        funext (cellsTablesOf_varWidth F P pairs slow source.fn)
      have hslotsM : CellSlots addresses
          ((sourceFunction.params.map Prod.fst).map ((cellsL F P).varWidth source.fn))
          fields wds := by
        have h1 := hslots
        rw [show (0 : Nat) = edge.target from rfl, hpw, psEq, hvw] at h1
        exact h1
      have hslotA := hslotsM.get hvaF' hwaW
      have hslotB := hslotsM.get hvbF' hwbW
      have hgetWa : ((sourceFunction.params.map Prod.fst).map ((cellsL F P).varWidth source.fn)).getD
          e.prefixLen none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpaIdx]
        simpa [hcfEq] using hwaNone
      have hgetWb : ((sourceFunction.params.map Prod.fst).map ((cellsL F P).varWidth source.fn)).getD
          (e.prefixLen + 1) none = none := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hpfx', hpbIdx]
        simpa [hcfEq] using hwbNone
      rw [hgetWa] at hslotA
      rw [hgetWb] at hslotB
      have hwaEq : wa = w := by
        rw [hvaF', Option.bind_some, hslotA] at hwaF
        exact Option.some.inj hwaF
      have hwbEq : wb = w := by
        rw [hvbF', Option.bind_some, hslotB] at hwbF
        exact Option.some.inj hwbF
      subst hwaEq hwbEq
      have heapAfter : CellsHeapState P pairs H addresses mem' external
          (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields ++ []) context base bump'
          limit regionBytes slots' lists' := by
        rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
      have compatible := before.frame.compatible.args (edge_live consumedBlock member) frameArgs
      have hfnInstLkp : lp.funcs[source.fn]? =
          some (PtrEq.instrumentFuncAtBase (layoutOf P) e baseReg origFunc) := by
        rw [← hfnInst]; exact hfnLkp0
      obtain ⟨trueInfo, houtcome, returned, costF, traceFast⟩ :=
        cells_ptrEq_loopFastPath_result (clock := clock) (retU := retUniq) (retD := retDun)
          admission prog sourceLookup he hfnInstLkp hloop horigParamsLen den before.owned.privClosed
          hprivArgs hslots compatible hvalsOk arity heapAfter hbindG hwaW hwbW callers
      have hevalCallEq : Fir.evalCall F clock source.fn logical =
          Sem.later clock fun k => Fir.eval F k
            (Fir.bindAll .leaf (sourceFunction.params.map Prod.fst) logical) []
            sourceFunction.body := by
        rw [Fir.evalCall_of F clock sourceLookup logical]
        unfold Fir.callFun
        rw [ite_eq_left (den.length.symm.trans arity)]
      rcases houtcome with hok | ⟨hto, hlt⟩ | hst
      · refine cellsResultAt_of_eq (r' := .ok (.ctor trueInfo [])) (by rw [← hevalCallEq, hok]) ?_
        exact CellsResultAt.prefix traceJump (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
          step.kinds (Nat.le_add_right _ _) (.inl ⟨returned, costF, traceFast⟩)
      · refine cellsResultAt_of_eq (r' := .timeout) (by rw [← hevalCallEq, hto]) ?_
        exact .inl (Sem.Reaches.timeout_of_star traceJump (by
          rw [PtrEq.div_scale_eq_zero hlt]; omega))
      · refine cellsResultAt_of_eq (r' := .stuck) (by rw [← hevalCallEq, hst]) trivial
    · exact CellsResultAt.of_failsHeap failure
  · rcases cells_self_entry admission facts sourceLookup before arguments sourceArgs den
        balance hbrw huniq hdun hprivArgs hvalsOk hrepsOk arity hptr
        (fun e w he hst hwa hwb => hfast ⟨e, w, he, hst, hwa, hwb⟩) heap callers with
      ⟨⟨afn, ablk, arest, aenv⟩, final, cost, body, mem', bump', slots', lists', erased,
        activation, sameFn, trace, cost1, step⟩ | failure
    · dsimp only at sameFn
      subst sameFn
      cases clock with
      | zero =>
        simp only [Sem.later_zero]
        exact CellsTimeoutOrHeap.star trace (fun h => by simp only [Nat.zero_div] at h; omega)
      | succ k =>
        simp only [Sem.later_succ]
        have heapAfter : CellsHeapState P pairs H addresses mem' external
            (Own.Plain.selectOwnedVals (borrows.getD source.fn []) fields ++ []) context base bump'
            limit regionBytes slots' lists' := by
          rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
        have hnext := smaller k (Nat.lt_succ_self _) [] body H addresses external
          (uniqs.getD source.fn ([], false)).2 priv .leaf []
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD source.fn .leaf)
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD source.fn ([], false)).2
          ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD source.fn .leaf)
          (ArrayUniq.funEntryUniq (sourceFunction.params.map Prod.fst) (borrows.getD source.fn [])
            (uniqs.getD source.fn ([], false)).1)
          (sourceFunction.params.map Prod.fst) _ .leaf _ _ _ [] [] sourceFunction function
          ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump' limit regionBytes slots' lists'
          callers sourceLookup activation heapAfter
        rw [erased] at hnext
        exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
          step.kinds (by
            have := PtrEq.div_scale_succ_le k
              (PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
              (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
            omega)
          (CellsResultAt.retMap hnext fun _ r => .inl ⟨{ r with
            uniqRet := fun hr => r.uniqRet (hretU hr)
            dunRet := fun hr => r.dunRet (hretD hr) }, 0, .refl _⟩)
    · exact CellsResultAt.of_failsHeap failure

/-- **The fit of a tail call's operands** at the callee's parameter positions (the `hfit` of
`CellsCursor.tail_step`): the parameters' certified shapes hold the logical arguments, the
word-defined parameters receive words (`FunOk.tcall`), and a tagged parameter receives no word
operand (the word-boxing check's `tcall` clause). -/
theorem cells_tail_fit (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs
      functions)
    (facts : CellsFunFacts F bodies P pairs slow) {src f : Nat} {args : List Fir.Arg}
    {sourceFunction calleeSource : Fir.Fun} {function gd : Cfg.Fun} {b : Cfg.Block}
    (range : src < P.base.size) (consumedLookup : (consumed P pairs).fun? src = some function)
    (sourceLookup : F.fun? src = some sourceFunction) (blockMem : b ∈ function.blocks)
    (hterm : b.term = .tcall f args) (calleeLookup : F.fun? f = some calleeSource)
    (calleeConsumed : (consumed P pairs).fun? f = some gd) {H : Own.Heap true} {ρ : Own.Env}
    {sourceEnv : Fir.Env} {fields : List Own.RVal} {logical : List Fir.Val}
    (envOk : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn src)
      sourceEnv)
    (hvs : Own.evalArgs ρ args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (hwl : ∀ y v, (cellsW F P).mem src y = true → ρ.get? y = some v →
      NatCells.WordLits.IsWord v)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (arity : fields.length = calleeSource.params.length) :
    ArgsFit (cellsTablesOf F P pairs slow) src
      ((cellsTablesOf F P pairs slow).paramWidths f 0) args fields := by
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  have hpsOk : Fir.Shape.ParamsOk ((cellsL F P).cert.fn f)
      (calleeSource.params.map Prod.fst) ((cellsL F P).cert.fn f).params :=
    (congrArg (fun c : Fir.Shape.ShapeCert => Fir.Shape.ParamsOk (c.fn f)
      (calleeSource.params.map Prod.fst) (c.fn f).params) hcert).mpr
      ((arrLayoutOk_parts admission.arrLayoutOk).checked.funs f calleeSource calleeLookup).1
  have hkeepG : ∀ p sw, (cellsL F P).varWidth f p = some sw →
      NatCells.keepsRaw sw (((cellsL F P).cert.fn f).var p) ((cellsW F P).mem f p) = true :=
    fun p sw h => (congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw sw ((c.fn f).var p)
      ((cellsW F P).mem f p) = true) hcert).mpr (facts.keepsVar f p sw h)
  have hkeepF : ∀ y, (cellsTablesOf F P pairs slow).varWidth src y = some .w64 →
      NatCells.keepsRaw .w64 (((cellsL F P).cert.fn src).var y) ((cellsW F P).mem src y) =
        true := by
    intro y h
    rw [cellsTablesOf_varWidth] at h
    exact (congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw .w64 ((c.fn src).var y)
      ((cellsW F P).mem src y) = true) hcert).mpr (facts.keepsVar src y .w64 h)
  have hparams := consumed_params admission calleeLookup calleeConsumed
  have hword := cells_paramWord
    ((facts.funOk src function range consumedLookup).tcall b blockMem f args hterm).1
    calleeConsumed hvs hwl
  rw [hparams] at hword
  have hbox := facts.boxTerm src function sourceFunction range consumedLookup sourceLookup b
    blockMem
  rw [hterm] at hbox
  exact cells_call_argsFit (facts.paramWidths f calleeSource calleeLookup)
    (by rw [← Own.evalArgs_length ρ hvs, arity]; simp) hvs den
    (cells_params_valOk (FsRefines.refl _) hpsOk hvalsOk) hkeepG hword hkeepF
    (fun i y w ha hw => envOk y w (firEvalArgs_get sourceArgs ha hw)) hbox.2.1

/-- **A raw result of the callee at the caller's raw width**: the caller's result shape (below
which the callee's lies) keeps it raw at `w` (`keepsRet`), so it is a natural below `w`. -/
theorem cells_ret_fitRaw (facts : CellsFunFacts F bodies P pairs slow) {src : Nat}
    {w : Src.Width} (hw : (cellsL F P).retWidth src = some w) {H : Own.Heap true}
    {value : Own.RVal} {logical : Fir.Val} (den : Own.Proof.Den H value logical)
    (hv : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn src).ret
      logical)
    (hword : (cellsW F P).ret src = true → NatCells.WordLits.IsWord value) :
    ∃ n, value = .lit (.nat n) ∧ n < w.size ∧ ((cellsW F P).ret src = false → n < 2 ^ 63) :=
  rawFit ((congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw w (c.fn src).ret
    ((cellsW F P).ret src) = true) (cellsL_cert F P)).mpr (facts.keepsRet src w hw)) den hv hword

/-- A value's word at one result width is its word at another of the same rawness, given that
the value fits the other raw width. -/
theorem cellSlot_sameRaw {addresses : AddressMap} {ws wf : Option Src.Width}
    {v : Own.RVal} {w : Lir.Word} (h : CellSlot addresses wf v w)
    (hsame : ws.isSome = wf.isSome)
    (hfit : ∀ sw, ws = some sw → ∃ n, v = .lit (.nat n) ∧ n < sw.size) :
    CellSlot addresses ws v w := by
  cases ws with
  | none => cases wf with
    | none => exact h
    | some _ => cases hsame
  | some sw => cases wf with
    | none => cases hsame
    | some wf =>
      obtain ⟨n, rfl, -, hwEq⟩ := RawW.RawValW.lit h
      obtain ⟨m, hm, hlt⟩ := hfit sw rfl
      simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
      subst hm
      exact ⟨hlt, hwEq⟩

section ret
variable {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory}
  {external : Nat → Nat} {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
  {priv : Nat → Prop} {strictCtor0 retUniq retDun retUniq₁ retDun₁ : Bool}
  {cert : Fir.Shape.ShapeCert} {σs σf : Shape.Shape} {ws wf : Option Src.Width}
  {wordS wordF : Bool}

/-- **The direct tail call's result at the caller's position**: the callee returns into the
caller's caller at its result width `wf`, which has the rawness of the caller's `ws` (`hsame`);
a raw result fits the caller's width (`hfit`); the callee's result shape `σf` is below the
caller's `σs`. -/
theorem cells_tail_ret_direct (hsame : ws.isSome = wf.isSome)
    (hfit : ∀ sw, ws = some sw → ∀ (H' : Own.Heap true) (v : Own.RVal),
      Own.Proof.Den H' v logical → Fir.Shape.ValOk cert Fir.Shape.arrEnc σs logical →
      (wordS = true → NatCells.WordLits.IsWord v) → ∃ n, v = .lit (.nat n) ∧ n < sw.size)
    (hretLe : σf.le σs = true)
    (hrep : ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σf v →
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σs v)
    (hwordRet : wordS = true → wordF = true)
    (hretU : retUniq = true → retUniq₁ = true) (hretD : retDun = true → retDun₁ = true)
    {callers : List Lir.Frame}
    (r : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
      logical F.ctors retUniq₁ priv wf wordF (cert, σf) strictCtor0 retDun₁) :
    (∃ (r' : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
        logical F.ctors retUniq priv ws wordS (cert, σs) strictCtor0 retDun) (cost : Nat),
      Sem.Star (Lir.semStep lp) { mem := r.memory, ctx := context, stack := r.frame :: callers }
        cost { mem := r'.memory, ctx := context, stack := r'.frame :: callers }) ∨
    FailsHeap lp { mem := r.memory, ctx := context, stack := r.frame :: callers } := by
  have hretValOk : Fir.Shape.ValOk cert Fir.Shape.arrEnc σs logical :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σf σs logical hretLe r.retValOk
  have hword : wordS = true → NatCells.WordLits.IsWord r.value :=
    fun h => r.wordRet (hwordRet h)
  exact .inl ⟨{ r with
    represented := cellSlot_sameRaw r.represented hsame fun sw hs =>
      hfit sw hs r.heap r.value r.den hretValOk hword
    wordRet := hword
    uniqRet := fun hr => r.uniqRet (hretU hr)
    dunRet := fun hr => r.dunRet (hretD hr)
    retValOk := hretValOk
    retRepOk := hrep _ _ _ _ r.retRepOk }, 0, .refl _⟩

/-- The cell word of a natural at a tagged result position, as code reads it. -/
theorem cellSlot_none_natRep {addresses : AddressMap} {wf : Option Src.Width}
    {v : Own.RVal} {w : Lir.Word} {n : Nat} {mem : X86.Memory}
    (h : CellSlot addresses wf v w) (hf : wf = none) (hv : v = .lit (.nat n)) :
    NatRep mem n w := by
  subst hf hv
  exact cellWord_natRep h

/-- **The wrapped tail call's result at the caller's position**: the callee returns into the
caller's frame (`callerFrame`), which coerces its result from the callee's width `wf` to the
caller's `ws` and returns (`hpost`, the coercion clause of `CellsCursor.tail_step`); a raw result
fits the caller's width (`hfit`) and a tagged one below a raw `.w64` callee result is below
`2^63` (`h63`). -/
theorem cells_tail_ret_wrapped {callerFrame : Lir.Frame} {callers : List Lir.Frame}
    (hpost : ∀ {addresses' : AddressMap} {mem'' : X86.Memory} {res : Own.RVal}
        {retW : Lir.Word} {afterCallee : Lir.Frame},
      Rt.Proof.RetAt lp afterCallee retW →
      CellSlot addresses' wf res retW →
      (∀ w, ws = some w → wf = none →
        ∃ n, res = .lit (.nat n) ∧ n < w.size ∧ NatRep mem'' n retW) →
      (ws = none → wf = some .w64 → ∀ n, res = .lit (.nat n) → n < 2 ^ 63) →
      ∃ finalFrame finalW,
        Sem.Star (Lir.semStep lp)
          { mem := mem'', ctx := context, stack := afterCallee :: callerFrame :: callers } 0
          { mem := mem'', ctx := context, stack := finalFrame :: callers } ∧
        Rt.Proof.RetAt lp finalFrame finalW ∧
        CellSlot addresses' ws res finalW)
    (hfit : ∀ sw, ws = some sw → ∀ (H' : Own.Heap true) (v : Own.RVal),
      Own.Proof.Den H' v logical → Fir.Shape.ValOk cert Fir.Shape.arrEnc σs logical →
      (wordS = true → NatCells.WordLits.IsWord v) → ∃ n, v = .lit (.nat n) ∧ n < sw.size)
    (h63 : ws = none → wf = some .w64 → ∀ (H' : Own.Heap true) (v : Own.RVal),
      Own.Proof.Den H' v logical → Fir.Shape.ValOk cert Fir.Shape.arrEnc σf logical →
      (wordF = true → NatCells.WordLits.IsWord v) → ∀ n, v = .lit (.nat n) → n < 2 ^ 63)
    (hretLe : σf.le σs = true)
    (hrep : ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σf v →
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σs v)
    (hwordRet : wordS = true → wordF = true)
    (hretU : retUniq = true → retUniq₁ = true) (hretD : retDun = true → retDun₁ = true)
    (r : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
      logical F.ctors retUniq₁ priv wf wordF (cert, σf) strictCtor0 retDun₁) :
    (∃ (r' : CellsReturned P pairs lp H addresses mem external context base limit regionBytes
        logical F.ctors retUniq priv ws wordS (cert, σs) strictCtor0 retDun) (cost : Nat),
      Sem.Star (Lir.semStep lp)
        { mem := r.memory, ctx := context, stack := r.frame :: callerFrame :: callers }
        cost { mem := r'.memory, ctx := context, stack := r'.frame :: callers }) ∨
    FailsHeap lp
      { mem := r.memory, ctx := context, stack := r.frame :: callerFrame :: callers } := by
  have hretValOk : Fir.Shape.ValOk cert Fir.Shape.arrEnc σs logical :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σf σs logical hretLe r.retValOk
  have hword : wordS = true → NatCells.WordLits.IsWord r.value :=
    fun h => r.wordRet (hwordRet h)
  have nat : ∀ w, ws = some w → wf = none →
      ∃ n, r.value = .lit (.nat n) ∧ n < w.size ∧ NatRep r.memory n r.word := by
    intro w hs hf
    obtain ⟨n, hn, hlt⟩ := hfit w hs r.heap r.value r.den hretValOk hword
    exact ⟨n, hn, hlt, cellSlot_none_natRep r.represented hf hn⟩
  obtain ⟨finalFrame, finalW, post, retAt, slot⟩ := hpost (mem'' := r.memory) r.terminator
    r.represented nat (fun hs hf n hn => h63 hs hf r.heap r.value r.den r.retValOk r.wordRet n hn)
  exact .inl ⟨{ r with
    frame := finalFrame
    word := finalW
    terminator := retAt
    represented := slot
    wordRet := hword
    uniqRet := fun hr => r.uniqRet (hretU hr)
    dunRet := fun hr => r.dunRet (hretD hr)
    retValOk := hretValOk
    retRepOk := hrep _ _ _ _ r.retRepOk }, 0, post⟩

end ret

/-- `CellsCursor.tail_step` with the result widths of caller and callee named (`ws`, `wf`). -/
theorem cells_tail_dispatch {R : Rt.NatCells.CellTables} {P' : Cfg.Program} {lp' : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P'.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P' lp' source target)
    (empty : source.rest = []) {g : Nat} {as : List Fir.Arg} (hterm : block.term = .tcall g as)
    {ok : Own.Body → Prop}
    {W : WordDefs.WordDefs} {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env as = some vs)
    (hfit : ArgsFit R source.fn (R.paramWidths g 0) as vs)
    {ws wf : Option Src.Width} (hws : R.retWidth source.fn = ws) (hwf : R.retWidth g = wf)
    {H : Own.Heap true} {mem : X86.Memory} {ext : Nat → Nat} {context base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost wds mem' bump' slots' lists',
      CellSlots addresses (R.paramWidths g 0) vs wds ∧
      SlowStep ok H addresses mem H addresses mem' ext context base bump' limit regionBytes
        slots' lists' ∧
      ∀ {callee : Lir.Frame}, Lir.enter lp' g wds = some callee →
        (ws.isSome = wf.isSome ∧
          Sem.Star (Lir.semStep lp') { mem, ctx := context, stack := target :: callers }
            (cost + 1) { mem := mem', ctx := context, stack := callee :: callers }) ∨
        (∃ callerFrame : Lir.Frame,
          Sem.Star (Lir.semStep lp') { mem, ctx := context, stack := target :: callers }
            (cost + 1) { mem := mem', ctx := context, stack := callee :: callerFrame :: callers } ∧
          ∀ {addresses' : AddressMap} {mem'' : X86.Memory} {res : Own.RVal}
              {retW : Lir.Word} {afterCallee : Lir.Frame},
            Rt.Proof.RetAt lp' afterCallee retW →
            CellSlot addresses' wf res retW →
            (∀ w, ws = some w → wf = none →
              ∃ n, res = .lit (.nat n) ∧ n < w.size ∧ NatRep mem'' n retW) →
            (ws = none → wf = some .w64 → ∀ n, res = .lit (.nat n) → n < 2 ^ 63) →
            ∃ finalFrame finalW,
              Sem.Star (Lir.semStep lp')
                { mem := mem'', ctx := context, stack := afterCallee :: callerFrame :: callers } 0
                { mem := mem'', ctx := context, stack := finalFrame :: callers } ∧
              Rt.Proof.RetAt lp' finalFrame finalW ∧
              CellSlot addresses' ws res finalW)) ∨
    FailsHeap lp' { mem, ctx := context, stack := target :: callers } := by
  subst hws hwf
  exact CellsCursor.tail_step lookup blockLookup cursor empty hterm env himmT supply
    hvs hfit inv running callers

/-- **A tail call of another function** on the cells route: `CellsCursor.tail_step` coerces the
operands to the callee's parameter positions (`cells_tail_fit`) and enters the callee, whose
activation (`entry`) runs at the clock below; its result returns directly at the callee's width
(`cells_tail_ret_direct`) or through the caller's coercion of it (`cells_tail_ret_wrapped`). -/
theorem cells_other_tail {clock : Nat}
    (entry : EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp)
    (smaller : ∀ k, k < clock → CellsPhysicalAtClock F P pairs slow lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {f : Nat} {calleeSource : Fir.Fun}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    (hptr : CellsPtrEqOk F P pairs borrows slow lp)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.tcall f args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {fields : List Own.RVal} {logical : List Fir.Val}
    (arguments : Own.evalArgs ownedEnv args = some fields)
    (sourceArgs : Fir.evalArgs sourceEnv args = some logical)
    (den : Sem.Forall2 (Own.Proof.Den H) fields logical)
    (balance : Balance H external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) fields →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (uniqs.getD f ([], false)).1 fields →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1)
        fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn f).params fields)
    (arity : fields.length = calleeSource.params.length)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields) context base bump limit
      regionBytes slots lists)
    (self : f ≠ source.fn) (calleeLookup : F.fun? f = some calleeSource)
    (hretLe : (((cellsL F P).cert.fn f).ret).le ((cellsL F P).cert.fn source.fn).ret = true)
    (hrep : ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        ((cellsL F P).cert.fn f).ret v →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        ((cellsL F P).cert.fn source.fn).ret v)
    (hretU : retUniq = true → (uniqs.getD f ([], false)).2 = true)
    (hretD : retDun = true →
      ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2 = true)
    (callers : List Lir.Frame) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body)
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  obtain ⟨fd, names0, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  let block : Cfg.Block := { params, body := acc.reverse, term := .tcall f args }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, self, ↓reduceIte, Cfg.Fun.block?]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at position
  have terminal : ({ block with body := blockBody } : Cfg.Block).term = .tcall f args := rfl
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub sub arguments
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  obtain ⟨calleeBody, calleeRangeF, -⟩ := checked_body_shape admission.scopedProgram calleeLookup
  have calleeRange : f < P.base.size := by simpa only [programSize] using calleeRangeF
  have huser : (NatCells.userSet F slow).contains f = true :=
    admission.libraryOk.2.2 source.fn sourceFunction f before.user sourceLookup
      (((consumedFromFir_of_admission admission) source.fn function sourceFunction
        before.frame.lookup sourceLookup _ blockMem).2.1 f args terminal calleeRangeF)
  obtain ⟨gd, -, -, calleeConsumed, -, -⟩ :=
    prog.user f calleeRange (library_false_of_user admission.libraryOk.1 huser)
  have hfit := cells_tail_fit admission facts nativeRange before.frame.lookup sourceLookup
    blockMem terminal calleeLookup calleeConsumed before.shape.envOk frameArgs sourceArgs den
    before.frame.env.wl hvalsOk arity
  have hwordI := cells_paramWord
    ((facts.funOk source.fn function nativeRange before.frame.lookup).tcall _ blockMem f args
      terminal).1 calleeConsumed frameArgs before.frame.env.wl
  rw [consumed_params admission calleeLookup calleeConsumed] at hwordI
  have hword : ∀ p v, (p, v) ∈ (calleeSource.params.map Prod.fst).zip fields →
      (cellsW F P).mem f p = true → NatCells.WordLits.IsWord v := by
    intro p v hm hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    exact hwordI i p v hi.1 hi.2 hw
  have argsLive : ∀ a ∈ args,
      LiveArg (Fused (cellsTablesOf F P pairs slow).base function) a := fun a ha =>
    fused_term_live consumedBlock (args := args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [terminal]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have compatible := before.frame.compatible.args argsLive frameArgs
  rcases cells_tail_dispatch (R := cellsTablesOf F P pairs slow) before.frame.lookup
      consumedBlock position finished terminal before.frame.env
      (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit (facts.retWidth source.fn nativeRange) (facts.retWidth f calleeRange)
      (heap.slowHeap balance) before.running callers with
    ⟨cost, wds, mem', bump', slots', lists', represented, step, hdispatch⟩ | failure
  · have hrepsOk' : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem'))
        ((cellsL F P).cert.fn f).params fields :=
      valRepOks_preserve heap.arr.ready heap.arr.ordered step.kinds (LiveBack.refl H) hrepsOk
        (fun v hv => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨w, -, hd⟩ := den.get hi
          exact ⟨⟨w, hd⟩, Own.Plain.dens_bounded den v hv⟩)
    have heapAfter : CellsHeapState P pairs H addresses mem' external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields ++ []) context base bump' limit
        regionBytes slots' lists' := by
      rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
    have hwordRet : (cellsW F P).ret source.fn = true → (cellsW F P).ret f = true :=
      ((facts.funOk source.fn function nativeRange before.frame.lookup).tcall _ blockMem f args
        terminal).2
    have hbox := facts.boxTerm source.fn function sourceFunction nativeRange before.frame.lookup
      sourceLookup _ blockMem
    rw [terminal] at hbox
    by_cases hfast : ∃ e w, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e ∧
        wds[e.prefixLen]? = some w ∧ wds[e.prefixLen + 1]? = some w
    · obtain ⟨e, w, he, hwa, hwb⟩ := hfast
      obtain ⟨callee, trueInfo, entered, houtcome, returned, _, traceFast⟩ :=
        cells_ptrEq_fastPath_result (clock := clock) admission prog hptr calleeLookup huser he den
          before.owned.privClosed hprivArgs represented compatible hvalsOk arity heapAfter hwa hwb
          callers
      have hevalCallEq : Fir.evalCall F clock f logical =
          Sem.later clock fun k => Fir.eval F k
            (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body := by
        rw [Fir.evalCall_of F clock calleeLookup logical]
        unfold Fir.callFun
        rw [ite_eq_left (den.length.symm.trans arity)]
      rcases hdispatch entered with ⟨hsame, traceT⟩ | ⟨callerFrame, traceT, hpost⟩
      · rcases houtcome with hok | ⟨hto, hlt⟩ | hst
        · refine cellsResultAt_of_eq (r' := .ok (.ctor trueInfo [])) (by rw [← hevalCallEq, hok]) ?_
          refine CellsResultAt.prefix traceT (Own.Plain.ReachablePreserved.refl H external)
            Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
            step.kinds (Nat.le_add_right _ _) ?_
          rcases cells_tail_ret_direct hsame
              (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
                fun _ h => ⟨h.1, h.2.1⟩)
              hretLe hrep hwordRet hretU hretD returned with ⟨r', _, traceR⟩ | hfh
          · exact .inl ⟨r', _, traceFast.trans traceR⟩
          · exact .inr (FailsHeap.prefix traceFast hfh)
        · refine cellsResultAt_of_eq (r' := .timeout) (by rw [← hevalCallEq, hto]) ?_
          exact .inl (Sem.Reaches.timeout_of_star traceT (by
            rw [PtrEq.div_scale_eq_zero hlt]; omega))
        · refine cellsResultAt_of_eq (r' := .stuck) (by rw [← hevalCallEq, hst]) trivial
      · obtain ⟨callee1, trueInfo1, entered1, houtcome1, returned1, _, traceFast1⟩ :=
          cells_ptrEq_fastPath_result (clock := clock) admission prog hptr calleeLookup huser he den
            before.owned.privClosed hprivArgs represented compatible hvalsOk arity heapAfter hwa hwb
            (callerFrame :: callers)
        have hce : callee1 = callee := Option.some.inj (entered1.symm.trans entered)
        subst hce
        rcases houtcome1 with hok1 | ⟨hto1, hlt1⟩ | hst1
        · refine cellsResultAt_of_eq (r' := .ok (.ctor trueInfo1 [])) (by rw [← hevalCallEq, hok1]) ?_
          refine CellsResultAt.prefix traceT (Own.Plain.ReachablePreserved.refl H external)
            Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
            step.kinds (Nat.le_add_right _ _) ?_
          rcases cells_tail_ret_wrapped hpost
              (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
                fun _ h => ⟨h.1, h.2.1⟩)
              (fun hs hf _ v d hv hw n hn => by
                obtain ⟨m, hm, -, hsmall⟩ := cells_ret_fitRaw facts hf d hv hw
                rw [hn] at hm
                simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
                subst hm
                exact hsmall (hbox.2.2 ((facts.retWidth source.fn nativeRange).trans hs)))
              hretLe hrep hwordRet hretU hretD returned1 with ⟨r', _, traceR⟩ | hfh
          · exact .inl ⟨r', _, traceFast1.trans traceR⟩
          · exact .inr (FailsHeap.prefix traceFast1 hfh)
        · refine cellsResultAt_of_eq (r' := .timeout) (by rw [← hevalCallEq, hto1]) ?_
          exact .inl (Sem.Reaches.timeout_of_star traceT (by
            rw [PtrEq.div_scale_eq_zero hlt1]; omega))
        · refine cellsResultAt_of_eq (r' := .stuck) (by rw [← hevalCallEq, hst1]) trivial
    · have hguardSlow : ∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
          wds[e.prefixLen]? ≠ wds[e.prefixLen + 1]? := by
        intro e he hEq
        obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
        obtain ⟨hfid', hpfx', _, _, _, _, _, fd', _, _, _, _, _, _, hfdLkp, hlenFd, _⟩ :=
          PtrEq.buildEntry?_spec hbuild
        have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
        have hfdSame : fd' = calleeSource :=
          Option.some.inj ((hcfEq ▸ hfdLkp).symm.trans calleeLookup)
        subst fd'
        have hltA : e.prefixLen < wds.length := by
          have := represented.length_eq
          omega
        exact hfast ⟨e, wds[e.prefixLen]'hltA, he,
          List.getElem?_eq_getElem hltA, hEq.symm.trans (List.getElem?_eq_getElem hltA)⟩
      obtain ⟨-, block0, consumedFd, callee, targetEnv, offset, body, -, -, erased, entered,
        traceE, -, activation⟩ := entry admission prog calleeLookup huser den balance hbrw huniq
          hdun before.owned.privClosed hprivArgs represented hword compatible hvalsOk hrepsOk'
          arity hguardSlow [] context callers
      rcases hdispatch entered with ⟨hsame, traceT⟩ | ⟨callerFrame, traceT, hpost⟩
      · have trace := traceT.trans traceE
        cases clock with
        | zero =>
          simp only [Sem.later_zero]
          exact CellsTimeoutOrHeap.star trace (fun h => by simp only [Nat.zero_div] at h; omega)
        | succ k =>
          simp only [Sem.later_succ]
          have hnext := smaller k (Nat.lt_succ_self _) [] body H addresses external
            (uniqs.getD f ([], false)).2 priv .leaf []
            ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
            ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
            (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) (borrows.getD f [])
              (uniqs.getD f ([], false)).1)
            (calleeSource.params.map Prod.fst) _ .leaf _ _ _ [] [] calleeSource consumedFd
            { fn := f, blk := 0, rest := block0.body,
              env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
            { fn := f, label := offset, pos := 0, env := targetEnv }
            mem' context base bump' limit regionBytes slots' lists' callers calleeLookup
            activation heapAfter
          rw [erased] at hnext
          exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
            step.kinds (by
              have := PtrEq.div_scale_succ_le k
                (PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
                (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
              omega)
            (CellsResultAt.retMap hnext fun _ r => cells_tail_ret_direct hsame
              (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
                fun _ h => ⟨h.1, h.2.1⟩)
              hretLe hrep hwordRet hretU hretD r)
      · obtain ⟨-, block1, consumedFd1, callee1, targetEnv1, offset1, body1, -, -, erased1,
          entered1, traceE1, -, activation1⟩ := entry admission prog calleeLookup huser den
            balance hbrw huniq hdun before.owned.privClosed hprivArgs represented hword compatible
            hvalsOk hrepsOk' arity hguardSlow [] context (callerFrame :: callers)
        have hce : callee1 = callee := Option.some.inj (entered1.symm.trans entered)
        subst hce
        have trace := traceT.trans traceE1
        cases clock with
        | zero =>
          simp only [Sem.later_zero]
          exact CellsTimeoutOrHeap.star trace (fun h => by simp only [Nat.zero_div] at h; omega)
        | succ k =>
          simp only [Sem.later_succ]
          have hnext := smaller k (Nat.lt_succ_self _) [] body1 H addresses external
            (uniqs.getD f ([], false)).2 priv .leaf []
            ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
            ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
            ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
            (ArrayUniq.funEntryUniq (calleeSource.params.map Prod.fst) (borrows.getD f [])
              (uniqs.getD f ([], false)).1)
            (calleeSource.params.map Prod.fst) _ .leaf _ _ _ [] [] calleeSource consumedFd1
            { fn := f, blk := 0, rest := block1.body,
              env := Own.bindAll .leaf (calleeSource.params.map Prod.fst) fields }
            { fn := f, label := offset1, pos := 0, env := targetEnv1 }
            mem' context base bump' limit regionBytes slots' lists' (callerFrame :: callers)
            calleeLookup activation1 heapAfter
          rw [erased1] at hnext
          exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
            Own.Plain.PrivPreserved.refl ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H)
            step.kinds (by
              have := PtrEq.div_scale_succ_le k
                (PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
                (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
              omega)
            (CellsResultAt.retMap hnext fun _ r => cells_tail_ret_wrapped hpost
              (fun _ hs _ _ d hv hw => (cells_ret_fitRaw facts hs d hv hw).imp
                fun _ h => ⟨h.1, h.2.1⟩)
              (fun hs hf _ v d hv hw n hn => by
                obtain ⟨m, hm, -, hsmall⟩ := cells_ret_fitRaw facts hf d hv hw
                rw [hn] at hm
                simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
                subst hm
                exact hsmall (hbox.2.2 ((facts.retWidth source.fn nativeRange).trans hs)))
              hretLe hrep hwordRet hretU hretD r)
  · exact CellsResultAt.of_failsHeap failure

end
/-- A representation at a result shape `σ` is one at `τ` when `σ` flows to `τ`. -/
theorem retRep_of_flow {cert : Fir.Shape.ShapeCert} {σ τ : Shape.Shape}
    (hbox : Fir.ShapeInfer.allBoxedTableOk cert (Fir.ShapeInfer.allBoxedTable cert) = true)
    (hle : σ.le τ = true)
    (hfl : Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable cert) σ τ = true) :
    ∀ (H' : Own.Heap true) (addresses' : AddressMap) (mem' : X86.Memory) v,
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') σ v →
      RawW.ValRepOk cert (arrRepModel H' addresses' mem') τ v := fun _ _ _ _ h =>
  flowOkRep_sound_rep hbox (ShapeLeRep.of_le hle) hfl h

/-- **`.tcall f args`** on the cells route (the analogue of `arr_tail_result`): the operands are
taken from the owned context (`takeOwnedUniqueArgs_tail_sem`) and the call is a back edge into
block 0 for `f = source.fn` (`cells_self_tail`), otherwise a tail call of the callee
(`cells_other_tail`). -/
theorem cells_tail_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow)
    (entry : EntryActivationSpec F bodies P borrows uniqs ll slow main pairs functions lp)
    (hptr : CellsPtrEqOk F P pairs borrows slow lp) :
    TailResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro admission prog smaller sourceJoins f args H addresses external retUniq priv rslots
    slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before heap
  have scope : (Own.Plain.signatures F).lookup f = some args.length ∧
      args.all (Own.Plain.argIn live) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true] using before.scope
  obtain ⟨calleeSource, -, calleeLookup, calleeArity⟩ := Own.Plain.signatures_lookup scope.1
  obtain ⟨hretU, Γ', taken, htb, closed⟩ := Own.Plain.checkCode_tcall before.typed
  obtain ⟨hretD, hdA⟩ := Own.Plain.checkCode_tcall_dun before.typed
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, hw₁, hbrw, huniq,
    havArgs⟩ := Own.Plain.takeOwnedUniqueArgs_tail_sem before.owned taken htb closed
  have hdunCall : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
      (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) fields →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) fields) v
        (!Own.Plain.mapHasEnsureUnique bodies) := by
    intro v hv
    obtain ⟨hvU, hvD⟩ := Own.Plain.selectUniqueVals_zipAnd _ _ _ fields v hv
    obtain ⟨a, ha, hev⟩ := Own.Plain.Ctx.dunArgs_vals hdA ownArgs v hvD
    exact (before.owned.argDun_val ha hev).of_uniqVal (huniq v hvU)
  obtain ⟨toks₁, tokens₁, roots₁⟩ := inv₁.roots
  have none := Own.Plain.closed_nil tokens₁ closed
  subst none
  have empty := Own.Plain.EnvRoots.nil_inv roots₁
  subst empty
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hw₁.rset).closed_nil (Own.Plain.closed_rset closed)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have hprivArgs : ∀ l, priv l → ∀ v, v ∈ fields → v ≠ .loc l := by
    intro l hl v hv hEq
    subst hEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    have hlen := Own.evalArgs_length ownedEnv ownArgs
    have hia : i < args.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hia⟩
    have hev := ownEvalArgs_get ownArgs ha hi
    cases a with
    | lit _ | erased => simp [Own.evalArg] at hev
    | var y => exact before.owned.privNoVar l hl y (havArgs y (List.mem_of_getElem? ha)) hev
  have refs' : Own.Plain.SameRefs roots (Own.Plain.selectOwnedVals (borrows.getD f []) fields) :=
    by simpa using refs
  have balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) fields) :=
    refs'.balance (by simpa using before.owned.counts)
  have heap' : CellsHeapState P pairs H addresses memory external
      (Own.Plain.selectOwnedVals (borrows.getD f []) fields) context base bump limit regionBytes
      slots lists :=
    ⟨⟨by rw [← holdRoots_sameRefs refs']; simpa using heap.arr.ready, heap.arr.ordered,
      heap.arr.compatible, heap.arr.extent⟩, heap.packed⟩
  have arity := source_call_arity scope.1 calleeLookup sourceArgs
  have fieldsArity : fields.length = calleeSource.params.length :=
    (Own.evalArgs_length ownedEnv ownArgs).trans calleeArity.symm
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
      (arrLayoutOk_parts admission.arrLayoutOk).allBoxedOk
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | tcall hargsOk hretLe =>
  rw [href.retEq] at hretLe
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical :=
    cellsShape_args_valOk henvFs hargsOk sourceArgs
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory))
      ((cellsL F P).cert.fn f).params fields :=
    cellsShape_args_valRepOk hbox before.shape href hargsOk hflows.1 ownArgs havArgs
  have hrep := retRep_of_flow hbox hretLe hflows.2
  have result : Fir.eval F clock sourceEnv sourceJoins (.tcall f args) =
      Sem.later clock fun k => Fir.eval F k
        (Fir.bindAll .leaf (calleeSource.params.map Prod.fst) logical) [] calleeSource.body := by
    rw [Fir.eval_tcall, sourceArgs]
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    rw [Fir.evalCall_of F clock calleeLookup logical]
    unfold Fir.callFun
    rw [ite_eq_left arity]
  refine cellsResultAt_of_eq (by simpa only [Own.Plain.eraseCode] using result) ?_
  by_cases self : f = source.fn
  · subst self
    have sameCallee : calleeSource = sourceFunction :=
      Option.some.inj (calleeLookup.symm.trans sourceLookup)
    subst sameCallee
    exact cells_self_tail smaller admission prog hptr facts sourceLookup before ownArgs sourceArgs
      den balance hbrw huniq hdunCall hprivArgs hvalsOk hrepsOk fieldsArity heap' hretU hretD
      callers
  · exact cells_other_tail entry smaller admission prog hptr facts sourceLookup before ownArgs
      sourceArgs den balance hbrw huniq hdunCall hprivArgs hvalsOk hrepsOk fieldsArity heap' self
      calleeLookup hretLe hrep hretU hretD callers

end IxCC.Cfg.Rc.Proof.Array.Cells
