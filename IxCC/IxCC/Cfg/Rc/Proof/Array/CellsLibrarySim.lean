import IxCC.Cfg.Rc.Proof.Array.CellsLibraryRowsB
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryEntry
import IxCC.Cfg.Rc.Proof.Array.CellsWholeCode

/-! # Whole-code library simulation and `EntriesCover` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Whole-code library simulation and `EntriesCover` discharge for admitted cells compiles:
* `lib_bind_result`, `eval_physical_lib`, `checked_physical_lib`: whole-code simulation of every
  library function (`(NatCells.libSet F slow).contains f = true`) on `cellsStageRaw` → `cellsStage`
  at every clock, where every library `natOverflow` stop is mapped to `.heap` by `LibStopped`.
* `libEntrySim_of_admission`: discharges `LibEntrySim` for every slow-path library entry on
  `cellsStage`.
* `cellsEntriesCover_of_admission`: discharges `EntriesCover` on `cellsStage` from
  `CellsAdmission` and `NatLibEqns`.
* `checked_physical_cells_of_natLib`: whole-code simulation of an admitted cells compile at every
  clock with its `Nat` library entries installed. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap)
open IxCC.Own.Rc (Balance refsIn)

/-! ## Whole-code induction for library functions -/

section Induction
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp' lp : Lir.Program}

/-- **A binding** in a library function, dispatched over the five right-hand sides. -/
theorem lib_bind_result
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp)
    {clock : Nat}
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {sourceJoins : List Fir.JEntry} {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code}
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.bind x rhs k) borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  cases rhs with
  | arg arg => exact lib_arg_result facts adm prog next
  | ctor ctor args => exact lib_alloc_result facts adm prog next
  | proj y key i => exact lib_proj_result facts adm prog next
  | prim op args =>
    cases op with
    | word w op => exact lib_word_result facts adm prog next
    | arr op => exact lib_arrPrim_result facts adm prog next
    | _ =>
      exact lib_prim_result facts adm prog (fun _ _ h => by cases h) (fun _ h => by cases h) next
  | call f args => exact lib_call_result facts adm prog smaller next

/-- **Whole-code simulation of a library function at `clock`**, given every library activation's
code at the clocks below: well-founded induction on
`((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)`. -/
theorem eval_physical_lib
    (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : LibProgramOk F P pairs slow lp' lp) (clock : Nat)
    (smaller : ∀ k, k < clock → LibPhysicalAtClock F P pairs slow lp' lp k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins code borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  match code with
  | .act (.inc x n) k =>
    exact lib_inc_result facts x n adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .act (.dec x) k =>
    exact lib_dec_result facts x adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .reset s x ctor fields uniq k =>
    exact lib_reset_result facts s x ctor fields uniq adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .reuse x s ctor args uniq k =>
    exact lib_reuse_result facts x s ctor args uniq adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .dropSlot s k =>
    exact lib_dropSlot_result s adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .ensureUnique dst src k =>
    exact lib_ensureUnique_result facts dst src adm prog sourceJoins k
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .bind x rhs k =>
    exact lib_bind_result facts adm prog smaller
      (eval_physical_lib facts adm prog clock smaller sourceJoins k)
  | .jp j params captured rec body cont =>
    apply lib_declare_result
    intro sourceEnv
    exact eval_physical_lib facts adm prog clock smaller
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins) cont
  | .jmp j args =>
    apply lib_jump_result facts adm prog smaller sourceJoins j args
    intro entry rest found free body erased
    have := Fir.jump_measure found free
    exact eval_physical_lib facts adm prog clock smaller (entry.after rest) body
  | .case x alts dflt =>
    apply lib_case_result facts adm prog sourceJoins x alts dflt
    intro body smallerBody
    exact eval_physical_lib facts adm prog clock smaller sourceJoins body
  | .ret arg => exact lib_ret_result facts adm prog sourceJoins arg
  | .tcall f args => exact lib_tail_result facts adm prog smaller sourceJoins f args
  | .trap => exact lib_trap_result adm prog sourceJoins
termination_by ((Own.Plain.eraseCode code).size + Fir.jweight sourceJoins, sizeOf code)
decreasing_by
  all_goals simp_wf
  all_goals rw [Prod.lex_def]
  all_goals first
    | (right; refine ⟨rfl, ?_⟩; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.reset.sizeOf_spec]; omega)
    | (right; refine ⟨rfl, ?_⟩; simp only [Own.Plain.Code.dropSlot.sizeOf_spec]; omega)
    | (left; rw [erased]; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size] at *; omega)
    | (left; simp only [Own.Plain.eraseCode, Fir.Code.size, Fir.jweight, Fir.JEntry.weight,
        Bool.false_eq_true, ↓reduceIte] at *; omega)

/-- **Whole-code simulation of every library function at every clock** on `cellsStage`. -/
theorem checked_physical_lib
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) :
    ∀ clock, LibPhysicalAtClock F P pairs slow
      (cellsStageRaw (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      clock borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller =>
    intro sourceJoins code
    exact eval_physical_lib adm.funFacts adm (adm.libProgramOk rs entry) clock smaller
      sourceJoins code

/-- **Whole-code simulation of every library function at every clock** on `cellsPtrEqStage`. -/
theorem checked_physical_lib_ptrEq
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) :
    ∀ clock, LibPhysicalAtClock F P pairs slow
      (cellsPtrEqStageRaw F P pairs borrows slow rs entry ll)
      (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      clock borrows bodies uniqs (Own.Plain.ownSigs F bodies borrows uniqs true).duns := by
  intro clock
  induction clock using Nat.strongRecOn with
  | ind clock smaller =>
    intro sourceJoins code
    exact eval_physical_lib adm.funFacts adm (adm.libProgramOk_ptrEq rs entry) clock smaller
      sourceJoins code

end Induction

/-! ## Export-entry helpers for `libEntrySim_of_admission` -/

private theorem cellSlots_of_all_none {addresses : AddressMap} :
    ∀ {ws : List (Option Src.Width)} {vs : List RVal} {words : List Lir.Word},
      ws.all (·.isNone) = true →
      ListRel (CellWord addresses) vs words →
      CellSlots addresses ws vs words
  | ws, [], [], _, .nil => .nil ws
  | ws, _ :: _, _ :: _, hall, .cons h1 hrest => by
    have hhd : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws' =>
        simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at hall
        exact hall.1
    have htl : ws.tail.all (·.isNone) = true := by
      cases ws with
      | nil => rfl
      | cons _ ws' =>
        simp only [List.all_cons, Bool.and_eq_true] at hall
        exact hall.2
    exact .cons (by rw [hhd]; exact h1) (cellSlots_of_all_none htl hrest)

private theorem den_of_natIn {H : Heap true} {v : RVal} {n : Nat}
    (h : v.natIn H = some n) : Own.Proof.Den H v (.lit (.nat n)) := by
  cases v with
  | lit l =>
    cases l with
    | nat m =>
      simp only [RVal.natIn, Option.some.injEq] at h
      subst h
      exact Own.Proof.den_lit H (.nat m)
    | str _ => simp [RVal.natIn] at h
  | erased | ctor0 _ => simp [RVal.natIn] at h
  | loc l =>
    rw [RVal.natIn_loc] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        unfold Own.Proof.Den Own.Heap.value?
        rw [Own.toFir_succ_loc, hc]
        simp [h]

private theorem den_of_natArgsIn {H : Heap true} :
    ∀ {vs : List RVal} {ns : List Nat},
      Own.Plain.natArgsIn H vs = some ns →
      Sem.Forall2 (Own.Proof.Den H) vs (Fir.Descent.lits ns)
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [Own.Plain.natArgsIn] at h
  | v :: vs, ns, h => by
    simp only [Own.Plain.natArgsIn] at h
    cases hv : v.natIn H with
    | none => simp [hv] at h
    | some n =>
      cases hvs : Own.Plain.natArgsIn H vs with
      | none => simp [hv, hvs] at h
      | some ns' =>
        simp only [hv, hvs, Option.some.injEq] at h
        subst h
        exact .cons (den_of_natIn hv) (den_of_natArgsIn hvs)

private theorem allBoxed_of_natIn {H : Heap true} {addresses : AddressMap} {mem : X86.Memory}
    {v : RVal} {n : Nat} (h : v.natIn H = some n) :
    RawW.AllBoxed (arrRepModel H addresses mem) v := by
  cases v with
  | lit _ => exact .atom rfl rfl
  | erased | ctor0 _ => simp [RVal.natIn] at h
  | loc l =>
    rw [RVal.natIn_loc] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live rc m b =>
        simp only [hc] at h
        cases b with | mk ctor fields =>
        cases fields with
        | nil => simp [Own.natCellAt, Own.natCell?] at h
        | cons x xs =>
          cases x with
          | lit lit =>
            cases lit with
            | nat k =>
              cases xs with
              | nil =>
                simp only [Own.natCellAt, Own.natCell?] at h
                split at h
                · next hci =>
                  obtain ⟨rfl, -⟩ := hci
                  exact .ctor (c := .arr) (fs := [.lit (.nat k)])
                    (by simp [arrRepModel, hc, Own.natInfo, Fir.arrInfo])
                    (by simp [arrRepModel, hc, Own.natInfo, Fir.arrInfo])
                    (fun u hu => by
                      simp only [List.mem_singleton] at hu; subst hu; exact .atom rfl rfl)
                · cases h
              | cons _ _ => simp [Own.natCellAt, Own.natCell?] at h
            | str _ => simp [Own.natCellAt, Own.natCell?] at h
          | loc _ | ctor0 _ | erased => simp [Own.natCellAt, Own.natCell?] at h

private theorem allBoxed_of_natArgsIn {H : Heap true} {addresses : AddressMap} {mem : X86.Memory} :
    ∀ {vs : List RVal} {ns : List Nat},
      Own.Plain.natArgsIn H vs = some ns →
      ∀ v ∈ vs, RawW.AllBoxed (arrRepModel H addresses mem) v
  | [], _, _, _, hv => nomatch hv
  | v :: vs, ns, h, u, hu => by
    simp only [Own.Plain.natArgsIn] at h
    cases hv : v.natIn H with
    | none => simp [hv] at h
    | some n =>
      cases hvs : Own.Plain.natArgsIn H vs with
      | none => simp [hv, hvs] at h
      | some ns' =>
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact allBoxed_of_natIn hv
        · exact allBoxed_of_natArgsIn hvs u hu'

private theorem compatible_of_natArgsIn {tables : RTables} {H : Heap true} :
    ∀ {vs : List RVal} {ns : List Nat},
      Own.Plain.natArgsIn H vs = some ns →
      ∀ v ∈ vs, ArrValueCtorOk tables v
  | [], _, _, _, hv => nomatch hv
  | v :: vs, ns, h, u, hu => by
    simp only [Own.Plain.natArgsIn] at h
    cases hv : v.natIn H with
    | none => simp [hv] at h
    | some n =>
      cases hvs : Own.Plain.natArgsIn H vs with
      | none => simp [hv, hvs] at h
      | some ns' =>
        rcases List.mem_cons.mp hu with rfl | hu'
        · cases u with
          | lit _ | loc _ => trivial
          | ctor0 _ | erased => simp [RVal.natIn] at hv
        · exact compatible_of_natArgsIn hvs u hu'

private theorem lib_export_valsOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {logical : List Fir.Val},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → logical.length = ps.length →
      Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs logical
  | [], [], [], .nil, _, _ => .nil
  | p :: ps, _ :: σs, w :: ws, .cons hps, hall, hlen => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any w) (lib_export_valsOk hps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by simpa using hlen))
  | _ :: _, _, [], .cons _, _, hlen => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen => by simp at hlen

private theorem lib_export_repsOk {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel RVal}
    {fs : Fir.Shape.FunShapes} :
    ∀ {ps : List Fir.Var} {σs : List Shape.Shape} {values : List RVal},
      Fir.Shape.ParamsOk fs ps σs → (∀ p ∈ ps, fs.var p = .any) → values.length = ps.length →
      (∀ v ∈ values, RawW.AllBoxed rep v) →
      Sem.Forall2 (RawW.ValRepOk cert rep) σs values
  | [], [], [], .nil, _, _, _ => .nil
  | p :: ps, _ :: σs, v :: vs, .cons hps, hall, hlen, hbox => by
    have hp : fs.var p = .any := hall p List.mem_cons_self
    rw [hp]
    exact .cons (.any (hbox v List.mem_cons_self))
      (lib_export_repsOk hps (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        (by simpa using hlen) (fun u hu => hbox u (List.mem_cons_of_mem _ hu)))
  | _ :: _, _, [], .cons _, _, hlen, _ => by simp at hlen
  | [], [], _ :: _, .nil, _, hlen, _ => by simp at hlen

/-! ## Library-entry simulation and `EntriesCover` -/

section Closing
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func}

/-- **Every admitted cells compile satisfies `LibEntrySim`** on `cellsStage`: entering any
exported slow-path library entry `g` from a `SlowHeap` state on `Nat` arguments produces
`CellsResultAt` matching `Fir.run F (clock + 1) g (lits ns)` at every clock. -/
theorem libEntrySim_of_admission (rs : List (Fir.FunId × String)) (entry : Nat) :
    LibEntrySim F bodies P borrows uniqs ll slow main pairs functions rs entry := by
  intro adm op hop g hg hexp sourceG hfd H1 addresses mem ext ctx base bump limit regionBytes
    slots lists vs ws ns hws hns hnsLen hslow1
  dsimp only
  let lp' := cellsPtrEqStageRaw F P pairs borrows slow rs entry ll
  let lp := cellsPtrEqStage F P pairs borrows slow rs entry ll
  have prog : LibProgramOk F P pairs slow lp' lp := adm.libProgramOk_ptrEq rs entry
  have hlib : (NatCells.libSet F slow).contains g = true :=
    NatCells.reachFrom_roots (List.mem_filterMap.mpr ⟨op, hop, hg⟩)
  have hden : Sem.Forall2 (Own.Proof.Den H1) vs (Fir.Descent.lits ns) := den_of_natArgsIn hns
  have harity : vs.length = sourceG.params.length :=
    hden.length.trans (by simpa [Fir.Descent.lits] using hnsLen)
  have hownedParts := checkScopedProgramN_ownedParts adm.scopedProgram
  have hallB := Own.Plain.borrowsValid_export hownedParts.2.2.2.1 hexp
  have hallU := Own.Plain.uniqsValid_export hownedParts.2.2.2.2 hexp
  have hallD := Own.Plain.zipAnd_all_false_left _
    ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD g ([], false)).1 hallU
  have hownEq : Own.Plain.selectOwnedVals (borrows.getD g []) vs = vs :=
    Own.Plain.selectOwnedVals_all_false _ _ hallB
  obtain ⟨hheap0, hbal0⟩ := CellsHeapState.of_slowHeap (roots := vs) hslow1
  have hbal : Balance H1 ext (Own.Plain.selectOwnedVals (borrows.getD g []) vs) := by
    rw [hownEq]; exact hbal0
  have hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD g []) vs →
      Own.Plain.ReachableFrom H1 ext v :=
    fun _ hm => by rw [Own.Plain.selectBorrowedVals_all_false _ _ hallB] at hm; cases hm
  have huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD g [])
      (uniqs.getD g ([], false)).1 vs →
      Own.Plain.UniqVal F.ctors H1 ext (Own.Plain.selectOwnedVals (borrows.getD g []) vs) v
        (!Own.Plain.mapHasEnsureUnique bodies) :=
    fun _ hm => by rw [Own.Plain.selectUniqueVals_all_false _ _ _ hallU] at hm; cases hm
  have hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD g [])
      (Own.Plain.zipAnd (uniqs.getD g ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD g ([], false)).1) vs →
      Own.Plain.DunVal F.ctors H1 ext (Own.Plain.selectOwnedVals (borrows.getD g []) vs) v
        (!Own.Plain.mapHasEnsureUnique bodies) :=
    fun _ hm => by rw [Own.Plain.selectUniqueVals_all_false _ _ _ hallD] at hm; cases hm
  have habi := adm.entryAbi hop hg
  have hslots : CellSlots addresses ((libTablesOf F P pairs slow).paramWidths g 0) vs ws :=
    cellSlots_of_all_none habi.1 hws
  have hgen := checkScopedProgramN_generate adm.scopedProgram
  have hrangeF : g < F.size := checkScopedProgramN_dense adm.scopedProgram hfd
  have hrangeP : g < P.base.size := by rw [generate_size hgen]; exact hrangeF
  have hexpC : g ∈ (consumed P pairs).exports := by
    change g ∈ P.base.exports
    rw [generate_exports hgen]
    exact hexp
  have hwdRoot := (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).roots g hexpC
  have hretWord : (cellsW F P).ret g = false := hwdRoot.1
  have hretNone : (cellsL F P).retWidth g = none := by
    have h1 := Option.isNone_iff_eq_none.mp habi.2
    rw [adm.funFacts.retWidth g hrangeP] at h1
    exact h1
  have hword : ∀ x v, (x, v) ∈ (sourceG.params.map Prod.fst).zip vs →
      (cellsW F P).mem g x = true → NatCells.WordLits.IsWord v := by
    intro x v hmem hmx
    obtain ⟨orig, act, hbase, hcf, hcons⟩ := cellsConsumeAll_entry adm.consuming hrangeP
    obtain ⟨body0, -, hbody0, -, -, -⟩ := checked_body_shape adm.scopedProgram hfd
    obtain ⟨fd0, blk0, hbase0, hblk0, hparams0, -, -, -⟩ :=
      checked_entry_blockN adm.scopedProgram hrangeF hfd hbody0
    have hsame : orig = fd0 := Option.some.inj (hbase.symm.trans hbase0)
    subst hsame
    have hactParams : act.params = sourceG.params.map Prod.fst := by
      rw [(consumeFunction_vars_params hcf).2]
      simp only [Cfg.Fun.params, List.head?_eq_getElem?, hblk0, Option.map_some, Option.getD_some]
      exact hparams0
    have hxIn : x ∈ act.params := by
      rw [hactParams]
      exact (List.of_mem_zip hmem).1
    have hfalse := hwdRoot.2 act hcons x hxIn
    rw [hfalse] at hmx
    cases hmx
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hpsOk := (hparts.checked.funs g sourceG hfd).1
  have hparamsAny : ∀ p ∈ sourceG.params.map Prod.fst,
      ((cellsArrL F).cert.fn g).var p = .any := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ((hparts.exportsOk hexp hfd).2 p hp).2
  have hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn g).params (Fir.Descent.lits ns) := by
    rw [cellsL_cert F P]
    exact lib_export_valsOk hpsOk hparamsAny (by simpa [Fir.Descent.lits] using hnsLen)
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H1 addresses mem))
      ((cellsL F P).cert.fn g).params vs := by
    rw [cellsL_cert F P]
    exact lib_export_repsOk hpsOk hparamsAny (by simpa using harity) (allBoxed_of_natArgsIn hns)
  obtain ⟨fd, block, consumedFd, callee, targetEnv, offset, body, -, -, erased, entered, trace, _,
    activation⟩ :=
    lib_entry_activation adm prog hfd hlib hden hbal hbrw huniq hdun
      (Own.Plain.IsoClosed.empty _) (fun _ h => False.elim h) hslots hword
      (compatible_of_natArgsIn hns) hvalsOk hrepsOk harity [] ctx []
  have enteredLp : Lir.enter lp g ws = some callee := by
    rw [enter_libStopped prog.libStopped]
    exact entered
  unfold Lir.enter at enteredLp
  cases hgF : lp.funcs[g]? with
  | none => simp [hgF] at enteredLp
  | some gF =>
    simp only [hgF, bind, Option.bind] at enteredLp
    cases hbind : Lir.bindParams {} gF.params ws with
    | none => simp [hbind] at enteredLp
    | some env =>
      simp only [hbind, Option.some.injEq] at enteredLp
      refine ⟨gF, env, rfl, hbind, fun clock => ?_⟩
      have hbody := checked_physical_lib_ptrEq adm rs entry clock [] body H1 addresses ext
        (uniqs.getD g ([], false)).2 (fun _ => False) .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD g .leaf)
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD g ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD g .leaf)
        (ArrayUniq.funEntryUniq (sourceG.params.map Prod.fst) (borrows.getD g [])
          (uniqs.getD g ([], false)).1)
        (sourceG.params.map Prod.fst)
        (Own.Plain.Ctx.entryWith (sourceG.params.map Prod.fst) (borrows.getD g [])
          (uniqs.getD g ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD g ([], false)).1) .leaf
        (Fir.bindAll .leaf (sourceG.params.map Prod.fst) (Fir.Descent.lits ns))
        (Own.bindAll .leaf (sourceG.params.map Prod.fst) vs)
        (Own.Plain.selectOwnedVals (borrows.getD g []) vs) [] [] sourceG consumedFd
        { fn := g, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (sourceG.params.map Prod.fst) vs }
        { fn := g, label := offset, pos := 0, env := targetEnv }
        mem ctx base bump limit regionBytes slots lists [] hfd activation
        (by simpa only [List.append_nil, hownEq] using hheap0)
      rw [erased, hretNone, hretWord] at hbody
      have hsrcArity : (Fir.Descent.lits ns).length = sourceG.params.length := by
        simpa [Fir.Descent.lits] using hnsLen
      rw [Fir.run_eq, Fir.evalCall_of F (clock + 1) hfd, Fir.callFun, ite_eq_left hsrcArity]
      simp only [Sem.later]
      have htraceLp : Sem.Star (Lir.semStep lp)
          { mem, ctx, stack := [{ fn := g, label := 0, pos := 0, env }] } 0
          (Lir.atState mem ctx g offset 0 targetEnv []) := by
        rw [enteredLp]
        exact Star.libStopped prog.libStopped trace
      exact CellsResultAt.prefix htraceLp
        (Own.Plain.ReachablePreserved.refl H1 ext)
        Own.Plain.PrivPreserved.refl
        (HeapHistory.refl H1.size addresses)
        (LiveBack.refl H1)
        (arrKindsPreserved_refl H1 addresses mem)
        (by omega) hbody

/-- **The full `EntriesCover` bundle of an admitted cells compile**, directly from
`CellsAdmission` and `NatLibEqns`. -/
theorem cellsEntriesCover_of_admission
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (heq : NatLibEqns F slow) (rs : List (Fir.FunId × String)) (entry : Nat) :
    EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      (ownTables (cellsTablesOf F P pairs slow).base)
      (ArrBodyCtorOk (arrTablesOf P pairs)) :=
  cellsEntriesCover_of_librarySim adm heq (libEntrySim_of_admission rs entry)

/-- **Whole-code simulation of an admitted cells compile with its `Nat` library entries
installed**, at every clock, discharging `EntriesCover` via `cellsEntriesCover_of_admission`. -/
theorem checked_physical_cells_of_natLib
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (heq : NatLibEqns F slow) (rs : List (Fir.FunId × String)) (entry : Nat) :
    ∀ clock, CellsPhysicalAtClock F P pairs slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) clock borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns :=
  checked_physical_cells_of_entries adm rs entry (cellsEntriesCover_of_admission adm heq rs entry)

end Closing

end IxCC.Cfg.Rc.Proof.Array.Cells
