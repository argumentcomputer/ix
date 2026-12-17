import IxCC.Cfg.Rc.Proof.Array.CellsCtlSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlDispatch
import IxCC.Cfg.Rc.Proof.Array.CellsFrameAtBlock
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult

/-! # The `case` result of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_case_result` proves `CaseResultSpec` (the analogue of `arr_case_result`). The model
selects the alternative of the scrutinee's constructor; the machine runs the block's `switch`
terminator, lowered in one of three ways (`Rt.NatCells.blockCodeRaw`):

* the block is not `fusable`: the tag switch (`CellsCursor.switch_step`);
* the block ends with a comparison tested with a library entry: the comparison ran as an
  instruction, and the tag switch reads its `Bool` (`TestedWord`);
* otherwise the comparison is fused into the branch (`CellsCursor.fused_step`).

Neither step stops. The selected block is entered at the same heap and memory
(`CellsFrameState.at_block`), and the alternative's code runs there by the induction
hypothesis (`CellsResultAt.prefix`).

The frame at a fused block gives the rest: the bound of the fused comparison's operands
(`FusedDoneCells`), and the tested comparison's `Bool` as a constructor the tables admit
(`TestedWord`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## The model's selection -/

private theorem cellsCase_ownCase_erase (x : Fir.Var) (key : Key.CtorKey) {Δ : JCtx} {Γ : Ctx}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known}
    {jUniqs : Own.Plain.JUniq} {allowUniqReset natCells : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun} :
    ∀ (alts : List Own.Plain.Alt) (d : Option Own.Plain.Code),
    Own.Plain.checkAlts Δ Γ x alts borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    Own.Plain.checkOpt Δ Γ d borrows uniqs retUniq ctors known jUniqs allowUniqReset
      natCells duns retDun jDuns = .ok () →
    ∀ fbody, firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt d) = some fbody →
    ∃ body Γb, ownCase key alts d = some body ∧ Own.Plain.eraseCode body = fbody ∧
      checkCode Δ Γb body borrows uniqs retUniq ctors known jUniqs allowUniqReset
        natCells duns retDun jDuns = .ok () ∧
      (Γb = Γ ∨ Γb = Γ.setCtor x key)
  | [], none, _, _, fbody, h => by simp [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase] at h
  | [], some c, _, ho, fbody, h => by
    simp only [Own.Plain.eraseAlts, Own.Plain.eraseOpt, firCase, Option.some.injEq] at h
    exact ⟨c, Γ, rfl, h, by simpa [Own.Plain.checkOpt] using ho, Or.inl rfl⟩
  | .mk tag b :: rest, d, ha, ho, fbody, h => by
    obtain ⟨tb, tr⟩ := Own.Plain.checkAlts_cons ha
    simp only [Own.Plain.eraseAlts, firCase] at h
    by_cases ht : tag = key
    · subst ht
      simp only [↓reduceIte, Option.some.injEq] at h
      exact ⟨b, Γ.setCtor x tag, by simp [ownCase], h, tb, Or.inr rfl⟩
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
        cellsCase_ownCase_erase x key rest d tr ho fbody h
      exact ⟨body, Γb, by simp [ownCase, ht, chosen], erased, typed, hΓb⟩

private theorem cellsCase_firCase_hasToList {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.altsHaveToList alts = false) (hd : Fir.optHasToList d = false)
    (hsel : firCase key alts d = some body) : body.hasToList = false := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.optHasToList] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.altsHaveToList, Bool.or_eq_false_iff] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem cellsCase_firCase_codeFlows {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {tbl : Array Bool} {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.ShapeInfer.altsFlowsData F cert tbl fs alts = true)
    (hd : Fir.ShapeInfer.optFlowsData F cert tbl fs d = true)
    (hsel : firCase key alts d = some body) :
    Fir.ShapeInfer.codeFlowsData F cert tbl fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Fir.ShapeInfer.optFlowsData] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Fir.ShapeInfer.altsFlowsData, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem cellsCase_firCase_arrCode {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt}
    {d : Option Fir.Code} {body : Fir.Code}
    (hal : Raw.arrAltsConsistent F cert fs alts = true)
    (hd : Raw.arrOptConsistent F cert fs d = true)
    (hsel : firCase key alts d = some body) :
    Raw.arrCodeConsistent F cert fs body = true := by
  induction alts with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel
      subst hsel; simpa [Raw.arrOptConsistent] using hd
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [Raw.arrAltsConsistent, Bool.and_eq_true] at hal
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hal.1
      · exact ih hal.2 hsel

private theorem cellsCase_firCase_codeOk {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code}
    {body : Fir.Code}
    (hal : Fir.Shape.AltsOk F cert fs alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) : Fir.Shape.CodeOk F cert fs body := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact hc
  | cons a rest ih =>
    cases hal with
    | cons hb hrest =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel; exact hb
      · exact ih hrest hsel

private theorem cellsCase_firCase_codeOkBound {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {fact : Fir.Shape.NatBoundFact}
    {key : Key.CtorKey} {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hal : Fir.Shape.AltsOkBound F cert fs fact alts) (hd : Fir.Shape.OptOk F cert fs d)
    (hsel : firCase key alts d = some body) :
    Fir.Shape.CodeOk F cert fs body ∨
      (fact.matchesKey F.known key = true ∧
        Fir.Shape.CodeOk F cert (fs.refineVar fact.var fact.bound) body) := by
  induction alts with
  | nil =>
    cases hd with
    | absent => simp [firCase] at hsel
    | present hc => simp only [firCase, Option.some.injEq] at hsel; subst hsel; exact .inl hc
  | cons a rest ih =>
    cases a with
    | mk k b =>
      cases hal with
      | cons hb hrest =>
        simp only [firCase] at hsel
        split at hsel
        · rename_i hkeq
          simp only [Option.some.injEq] at hsel; subst hsel; subst hkeq
          cases hm : fact.matchesKey F.known k with
          | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at hb; exact .inl hb
          | true => simp only [hm, ↓reduceIte] at hb; exact .inr ⟨rfl, hb⟩
        · exact ih hrest hsel

private theorem cellsCase_firCase_nonNatSwitchVars {K : Lam.Known} {key : Key.CtorKey}
    {alts : List Fir.Alt} {d : Option Fir.Code} {body : Fir.Code}
    (hsel : firCase key alts d = some body) {s : Src.NatSet} {y : Nat}
    (hy : (Raw.nonNatSwitchVars K body .leaf).contains y = true) :
    (Raw.nonNatSwitchOpt K d (Raw.nonNatSwitchAlts K alts s)).contains y = true := by
  induction alts generalizing s with
  | nil =>
    cases d with
    | none => simp [firCase] at hsel
    | some c =>
      simp only [firCase, Option.some.injEq] at hsel; subst hsel
      exact nonNatSwitchVars_of_leaf K c s y hy
  | cons a rest ih =>
    cases a with
    | mk k b =>
      simp only [firCase] at hsel
      split at hsel
      · simp only [Option.some.injEq] at hsel; subst hsel
        exact nonNatSwitchOpt_mono K d _ y
          (nonNatSwitchAlts_mono K rest _ y (nonNatSwitchVars_of_leaf K b s y hy))
      · exact ih hsel

private theorem cellsCase_uniqSetsOk {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : ArrayUniq.UniqSetMap} {U : Src.NatSet}
    {key : Key.CtorKey} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    {body : Own.Plain.Code}
    (hal : ArrayUniq.UniqSetsOkAlts uniqs ctors jUniqs umap U alts)
    (hd : ArrayUniq.UniqSetsOkOpt uniqs ctors jUniqs umap U dflt)
    (hch : ownCase key alts dflt = some body) :
    ArrayUniq.UniqSetsOk uniqs ctors jUniqs umap U body := by
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hal.2 hch

private theorem cellsCase_uniqDecsOk {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {jUniqs : Own.Plain.JUniq} {umap : DropUniq.UniqDecMap} {U : Src.NatSet}
    {x : Fir.Var} {key : Key.CtorKey} {alts : List Own.Plain.Alt}
    {dflt : Option Own.Plain.Code} {body : Own.Plain.Code}
    (h : DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U (.case x alts dflt))
    (hch : ownCase key alts dflt = some body) :
    DropUniq.UniqDecsOkSome uniqs ctors jUniqs umap U body := by
  obtain ⟨sb, hal, hd⟩ := h.alts
  refine ⟨sb, ?_⟩
  clear h
  induction alts with
  | nil =>
    cases dflt with
    | none => simp [ownCase] at hch
    | some c => simp only [ownCase, Option.some.injEq] at hch; subst hch; exact hd
  | cons a rest ih =>
    cases a with | mk k b =>
    simp only [ownCase] at hch
    split at hch
    · cases hch; exact hal.1
    · exact ih hch hal.2

/-! ## The switch of the block -/

private theorem cellsCase_armEdges_args_nil (alts : List Own.Alt) :
    ∀ (next : Nat) (ke : Key.CtorKey × Cfg.Edge),
      ke ∈ Cfg.Lower.armEdges next alts → ke.2.args = [] := by
  induction alts with
  | nil => intro _ _ hm; cases hm
  | cons a rest ih =>
    cases a with
    | mk _ body =>
      intro next ke hm
      simp only [Cfg.Lower.armEdges, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · rfl
      · exact ih _ ke hm'

private theorem cellsCase_armEdges_keys (n first : Nat) (ctors : List Lam.CtorInfo)
    (sb : Nat) (alts : List Own.Plain.Alt) (next : Nat) :
    (Cfg.Lower.armEdges next (skeletonAlts n first alts ctors sb)).map Prod.fst =
      (Own.Plain.eraseAlts alts).map (·.key) := by
  induction alts generalizing first next with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | mk key body =>
      simp only [skeletonAlts, Own.Plain.eraseAlts, Cfg.Lower.armEdges, List.map_cons]
      exact congrArg (key :: ·) (ih _ _)

/-- The switch a `case` lowers to: its edges carry no arguments, their keys are the source
alternatives' keys, and its fallback carries no arguments. -/
private theorem cellsCase_edges {F : Fir.Program} {P : Program} {source : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var} {alts : List Own.Plain.Alt}
    {default : Option Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (sourceState : At F P source ρ saved (.case x alts default) rslots)
    {fd : Cfg.Fun} {block : Cfg.Block} {edges : List (Key.CtorKey × Cfg.Edge)}
    {fallback : Option Cfg.Edge}
    (sourceLookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block)
    (terminal : block.term = .switch x edges fallback) :
    (∀ ke ∈ edges, ke.2.args = []) ∧
      edges.map Prod.fst = (Own.Plain.eraseAlts alts).map (·.key) ∧
      (∀ e, fallback = some e → e.args = []) := by
  obtain ⟨fd0, scope0, ps0, acc0, next0, first0, lo0, sb0, lkp0, _, lay0, _⟩ := sourceState
  have hfdEq : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
  subst fd0
  simp only [skeleton, Cfg.Proof.Impl] at lay0
  let edges0 := Cfg.Lower.armEdges next0 (skeletonAlts P.base.size first0 alts F.ctors sb0)
  let count0 := Cfg.Lower.countAlts (skeletonAlts P.base.size first0 alts F.ctors sb0)
  let fallback0 := default.map fun _ => ({ target := next0 + count0 } : Cfg.Edge)
  let block0 : Cfg.Block :=
    { params := ps0, body := acc0.reverse, term := .switch x edges0 fallback0 }
  have h1 : fd.blocks[source.blk]? = some block0 := by
    cases default <;>
      simpa only [Cfg.Fun.block?, Cfg.Proof.caseTerm, skeletonOpt, edges0, fallback0,
        count0, block0, Option.map_none, Option.map_some] using lay0.1
  have hblkEq : block0 = block := Option.some.inj (h1.symm.trans blockLookup)
  have htermEq : block0.term = .switch x edges fallback := hblkEq ▸ terminal
  simp only [block0, Cfg.Term.switch.injEq] at htermEq
  obtain ⟨-, hE, hD⟩ := htermEq
  refine ⟨?_, ?_, ?_⟩
  · rw [← hE]; exact cellsCase_armEdges_args_nil _ next0
  · rw [← hE]; exact cellsCase_armEdges_keys _ _ _ _ _ next0
  · rw [← hD]
    intro e' he'
    cases default with
    | none => simp [fallback0] at he'
    | some _ =>
      simp only [fallback0, Option.map_some, Option.some.injEq] at he'
      subst he'; rfl

/-- The scrutinee of a `case` is not raw, or the alternatives are `Nat`'s. -/
private theorem cellsCase_hxOk {F : Fir.Program} {P : Program} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code}
    (shape : CellsShapeState F (cellsL F P) H addresses memory f Γ sourceEnv ownedEnv
      sourceJoins ownedJoins (.case x alts dflt)) :
    (cellsL F P).varWidth f x = none ∨
      (F.known.natZero ≠ F.known.natSucc ∧ Own.Plain.eraseAlts alts ≠ [] ∧
        ∀ a ∈ Own.Plain.eraseAlts alts,
          F.known.natZero = some a.key ∨ F.known.natSucc = some a.key) := by
  by_cases hnat : Raw.isNatCaseAlts F.known (Own.Plain.eraseAlts alts) = true
  · right
    simp only [Raw.isNatCaseAlts, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hnat
    exact ⟨hnat.1.1, hnat.1.2, hnat.2⟩
  · left
    apply shape.noSwitchRaw x
    simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars, hnat, Bool.false_eq_true,
      ↓reduceIte]
    exact nonNatSwitchOpt_mono F.known _ _ x
      (nonNatSwitchAlts_mono F.known _ _ x
        (by simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]))

private theorem cellsCase_useCounts_ge_two {fd : Cfg.Fun} {i j : Nat} {bi bj : Cfg.Block}
    {x : Nat} (hi : fd.blocks[i]? = some bi) (hj : fd.blocks[j]? = some bj) (hne : i ≠ j)
    (h1 : x ∈ blockUses bi) (h2 : x ∈ blockUses bj) :
    2 ≤ (useCounts fd).getD x 0 := by
  rw [useCounts_getD, List.count_flatMap]
  have hsum := two_le_sum_map (fun b => (blockUses b).count x) hne hi hj
  have hc1 : 1 ≤ (blockUses bi).count x := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (blockUses bj).count x := List.count_pos_iff.mpr h2
  change _ ≤ (fd.blocks.map fun b => (blockUses b).count x).sum
  omega

/-- **The scrutinee of a switch of a block that is not `fusable` is not fused**: the fused
register of another block is read only by that block's switch. -/
private theorem cellsCase_notFused {T : Tables} {fd : Cfg.Fun} {i : Nat} {block : Cfg.Block}
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (blockLookup : fd.blocks[i]? = some block) (hterm : block.term = .switch x alts d)
    (hf : fusable T (useCounts fd) block = none) : ¬ Fused T fd x := by
  intro hfx
  obtain ⟨blk', b', pre', c', a', b'', alts', d', hbl', hfus', htm'⟩ := hfx
  have huniq : blk' = i := by
    obtain ⟨y', op', alts'', d'', hbody', _, htm'', hcnt, _⟩ := fusable_some hfus'
    have hyx : y' = x := by rw [htm'] at htm''; cases htm''; rfl
    subst y'
    by_cases hne : blk' = i
    · exact hne
    · exfalso
      have huse1 : x ∈ blockUses b' := by
        simp only [blockUses, List.mem_append, htm']; right; simp [Cfg.Check.termVars]
      have huse2 : x ∈ blockUses block := by
        simp only [blockUses, List.mem_append, hterm]; right; simp [Cfg.Check.termVars]
      have hge2 : 2 ≤ (useCounts fd).getD x 0 :=
        cellsCase_useCounts_ge_two hbl' blockLookup hne huse1 huse2
      omega
  subst huniq; rw [blockLookup] at hbl'; cases hbl'; rw [hf] at hfus'; cases hfus'

/-- **The tag switch of the cell lowering** (`CellsCursor.switch_step` with the dispatch of
`cells_switch_dispatch`), the selected key told apart from the array key by the lowering of the
switch itself. -/
private theorem cellsCase_switch_step {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = [])
    {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    (hterm : block.term = .switch x alts d)
    (hxOk : R.varWidth source.fn x = none ∨
      (R.base.known.natZero ≠ R.base.known.natSucc ∧ alts ≠ [] ∧
        ∀ ke ∈ alts, R.base.known.natZero = some ke.1 ∨ R.base.known.natSucc = some ke.1))
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    (unfused : ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
      (Rt.NatCells.fusedTested source.fn R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true)
    {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (tested : TestedWord R fd block addresses source target.env)
    (supply : bound ≤ supOf fd)
    {H : Own.Heap true} {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (mem : X86.Memory) (context : Lir.Word)
    (callers : List Lir.Frame)
    {base bump limit : Lir.Word} {external : Nat → Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (pins : pinsApart R.base.known = true) (accepted : switchOk R.base alts d = true)
    (compatible : ArrValueCtorOk R.base v) (compatibleHeap : ArrHeapCtorOk R.base H)
    (harrNone : keyKind R.base .arr = none) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv :=
  CellsCursor.switch_step lookup blockLookup cursor empty hterm hxOk haltsNil hdNil unfused env
    tested supply hval hctor hsel targetBlockLookup htpNil running mem context callers
    (fun hF held hrun hl ho hC hfresh hword _ =>
      let ⟨_, hw, hx⟩ := hword
      cells_switch_dispatch hF held hrun hl ho hC ready hfresh hw hx hctor hsel pins
        accepted compatible compatibleHeap (arr_selectEdge_ne_arr hrun harrNone accepted hsel))

/-! ## The step -/

private theorem cellsCase_frame_rest {source : Cfg.Frame} (h : source.rest = []) :
    { source with rest := [] } = source := by
  cases source; simp_all

private theorem cellsCase_base {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} : (cellsTablesOf F P pairs slow).base = arrTablesOf P pairs := by
  rw [cellsTablesOf_eq]
  rfl

/-- **The machine's side of `.case x alts dflt`**: from an activation at the case whose model
selects the alternative `body` for the scrutinee's constructor `key`, the machine reaches the
head of the selected block, with the frame state there, at the same heap and memory. -/
theorem cells_case_entry {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program}
    (facts : CellsFunFacts F bodies P pairs slow)
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.case x alts dflt) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns)
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word}
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (supply : bound ≤ supOf function)
    {key : Key.CtorKey} {body : Own.Plain.Code} (chosen : ownCase key alts dflt = some body)
    {value : Own.RVal} (ownedLookup : ownedEnv.get? x = some value) {fields : List Own.RVal}
    (ctor : value.asCtor F.known H = some (key, fields)) (callers : List Lir.Frame) :
    ∃ (t : Nat) (rest : List Cfg.Instr) (final : Lir.Frame) (cost : Nat),
      At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots ∧
      CellsFrameState F P pairs slow lp addresses H bound function
        { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true) ∧
      Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers }
        cost { mem := memory, ctx := context, stack := final :: callers } ∧
      final.dsts = [] := by
  obtain ⟨fd0, _, _, _, _, _, _, _, lkp0, -, _, _, lexical, -⟩ := before.layout
  obtain ⟨fd, block, edges, fallback, edge, tb, sourceLookup, blockLookup, finished, terminal,
    choice, -, -, targetLookup, noParams, enteredLayout⟩ := case_layout before.layout chosen
  have hfd : fd0 = fd := Option.some.inj (lkp0.symm.trans sourceLookup)
  subst fd0
  obtain ⟨haltsNil, hkeys, hdNil⟩ := cellsCase_edges before.layout sourceLookup blockLookup terminal
  obtain ⟨original, originalLookup, receipt⟩ :=
    consumeAll_fun admission.consuming before.frame.lookup
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans sourceLookup)
  subst original
  obtain ⟨cbody, -, cblock⟩ := consumeFunction_blockAt receipt blockLookup
  obtain ⟨tbody, tmapping, ctarget⟩ := consumeFunction_blockAt receipt targetLookup
  obtain ⟨rest0, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest0
  rw [cellsCase_frame_rest finished] at position
  have cterm : ({ block with body := cbody } : Cfg.Block).term = .switch x edges fallback :=
    terminal
  have hval : source.env.get? x = some value := lexical x value ownedLookup
  have hbase := cellsCase_base (F := F) (P := P) (pairs := pairs) (slow := slow)
  have hknown : (cellsTablesOf F P pairs slow).base.known = F.known := by
    rw [hbase, arrTablesOf_known]
    exact congrArg Own.Tables.known
      (generate_tables (checkScopedProgramN_generate admission.scopedProgram))
  have hctor : value.asCtor (cellsTablesOf F P pairs slow).base.known H = some (key, fields) := by
    rw [hknown]; exact ctor
  have hxOk : (cellsTablesOf F P pairs slow).varWidth source.fn x = none ∨
      ((cellsTablesOf F P pairs slow).base.known.natZero ≠
          (cellsTablesOf F P pairs slow).base.known.natSucc ∧ edges ≠ [] ∧
        ∀ ke ∈ edges, (cellsTablesOf F P pairs slow).base.known.natZero = some ke.1 ∨
          (cellsTablesOf F P pairs slow).base.known.natSucc = some ke.1) := by
    rw [cellsTablesOf_varWidth, hknown]
    rcases cellsCase_hxOk before.shape with hnone | ⟨hdisj, hneNil, hnatAlts⟩
    · exact .inl hnone
    · refine .inr ⟨hdisj, ?_, ?_⟩
      · intro hempty
        subst hempty
        exact hneNil (List.map_eq_nil_iff.mp hkeys.symm)
      · intro ke hke
        have hmemK : ke.1 ∈ (Own.Plain.eraseAlts alts).map (·.key) := by
          rw [← hkeys]; exact List.mem_map.mpr ⟨ke, hke, rfl⟩
        obtain ⟨a, ha, hkeyEq⟩ := List.mem_map.mp hmemK
        rw [← hkeyEq]
        exact hnatAlts a ha
  obtain ⟨pins, accepted⟩ :=
    arr_admitted_switch_checks pairs admission.switches sourceLookup blockLookup terminal
  have pinsR : pinsApart (cellsTablesOf F P pairs slow).base.known = true := by
    rw [hbase]; exact pins
  have acceptedR : switchOk (cellsTablesOf F P pairs slow).base edges fallback = true := by
    rw [hbase]; exact accepted
  have heapR : ArrHeapCtorOk (cellsTablesOf F P pairs slow).base H := by
    rw [hbase]; exact heap.arr.compatible
  have arrNone : keyKind (cellsTablesOf F P pairs slow).base .arr = none := by
    rw [hbase]
    exact arr_keyKind_arr_none (by simpa using admission.noArrCtor) admission.noArrNatZero
      admission.noArrNatSucc
  have finish : (∃ cost targetEnv offset,
      edge.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers } cost
        (Lir.atState memory context source.fn offset 0 targetEnv callers) ∧
      CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
        { fn := source.fn, blk := edge.target, rest := tbody, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses bound
        { fn := source.fn, blk := edge.target, rest := tbody, env := source.env }
        targetEnv) →
      ∃ (t : Nat) (rest : List Cfg.Instr) (final : Lir.Frame) (cost : Nat),
        At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots ∧
        CellsFrameState F P pairs slow lp addresses H bound function
          { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true) ∧
        Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers }
          cost { mem := memory, ctx := context, stack := final :: callers } ∧
        final.dsts = [] := by
    rintro ⟨cost, targetEnv, offset, -, trace, nextCursor, nextEnv⟩
    exact ⟨edge.target, tb.body, { fn := source.fn, label := offset, pos := 0, env := targetEnv },
      cost, enteredLayout,
      CellsFrameState.at_block before.frame.lookup ctarget tmapping nextCursor nextEnv
        before.frame.below63 before.frame.bounded before.frame.compatible,
      trace, rfl⟩
  cases hf : fusable (cellsTablesOf F P pairs slow).base (useCounts function)
      { block with body := cbody } with
  | none =>
    have hnotFused := cellsCase_notFused cblock cterm hf
    exact finish (cellsCase_switch_step before.frame.lookup cblock position finished cterm hxOk
      haltsNil hdNil (fun _ _ _ _ h => by rw [hf] at h; cases h) before.frame.env
      (before.frame.tested _ cblock) supply hval hctor choice ctarget noParams before.running
      memory context callers heap.arr.ready pinsR acceptedR
      (before.frame.compatible x value hval hnotFused) heapR arrNone)
  | some q =>
    obtain ⟨init, c, a, a'⟩ := q
    cases ht : (Rt.NatCells.fusedTested source.fn (cellsTablesOf F P pairs slow) c a a' &&
        ((cellsTablesOf F P pairs slow).slow.entry (Rt.NatCells.compareOp c)).isSome) with
    | true =>
      rw [Bool.and_eq_true] at ht
      obtain ⟨_, _, _, tested⟩ := before.frame.tested _ cblock init c a a' hf ht.1 ht.2 finished
        x edges fallback cterm value hval
      exact finish (cellsCase_switch_step before.frame.lookup cblock position finished cterm hxOk
        haltsNil hdNil (fun _ _ _ _ h => by rw [hf] at h; cases h; rw [Bool.and_eq_true]; exact ht)
        before.frame.env (before.frame.tested _ cblock) supply hval hctor choice ctarget noParams
        before.running memory context callers heap.arr.ready pinsR acceptedR
        tested heapR arrNone)
    | false =>
      have sites := admission.entrySites source.fn function before.frame.lookup
        (by rw [cellsTablesOf_slow]; exact admission.libraryOk.1.sharing _ before.user)
      exact finish (CellsCursor.fused_step before.frame.lookup cblock position finished hf ht
        (sites.2.2 _ (List.mem_of_getElem? cblock) init c a a' hf) cterm haltsNil hdNil
        (facts.immT source.fn function before.frame.lookup) before.frame.env supply
        (heap.slowHeap before.owned.counts) (before.frame.fused _ cblock)
        hval hctor choice ctarget noParams before.running callers)


/-! ## The model and the induction step -/

/-- The activation of the selected alternative: the activation at the case with the context
`Γb` of the alternative and the code `body`, at the frame the machine's step reaches. -/
private theorem cellsCase_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {slow : Rt.NatCells.NatSlow} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {x : Fir.Var}
    {alts : List Own.Plain.Alt} {dflt : Option Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet} {strictCtor0 : Bool}
    {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.case x alts dflt) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns)
    {key : Key.CtorKey} {body : Own.Plain.Code} {Γb : Ctx}
    (chosen : ownCase key alts dflt = some body)
    (selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) =
      some (Own.Plain.eraseCode body))
    (typed : checkCode Δ Γb body borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 true
      duns retDun jDuns = .ok ())
    (hΓb : Γb = Γ ∨ Γb = Γ.setCtor x key)
    {logical : Fir.Val} {fields : List Fir.Val} (lookup : sourceEnv.get? x = some logical)
    (constructor : logical.asCtor F.known = some (key, fields))
    {value : Own.RVal} {ownFields : List Own.RVal} (ownedLookup : ownedEnv.get? x = some value)
    (ownCtor : value.asCtor F.known H = some (key, ownFields))
    {t : Nat} {rest : List Cfg.Instr} {final : Lir.Frame}
    (layout : At F P { source with blk := t, rest } ownedEnv ownedJoins body rslots)
    (frame : CellsFrameState F P pairs slow lp addresses H bound function
      { source with blk := t, rest } final (arrUniqSetsOf F bodies borrows uniqs true))
    (running : final.dsts = []) :
    CellsActivation F P pairs slow lp H addresses memory external live Γb Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins body bound function { source with blk := t, rest } final
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      uniqVars strictCtor0 duns retDun jDuns := by
  have parts : x ∈ live ∧ Own.Plain.scopeAlts (Own.Plain.signatures F) live
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseAlts alts) = true ∧
      Own.Plain.scopeOpt (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
        (Own.Plain.eraseOpt dflt) = true := by
    have caseScope : Own.Plain.scopeOk (Own.Plain.signatures F) live
        (Own.Plain.stackArities sourceJoins)
        (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt)) = true := before.scope
    simpa [Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using caseScope
  have ownedB : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γb sourceEnv
      ownedEnv roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known
      priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns := by
    rcases hΓb with rfl | rfl
    · exact before.owned
    · exact before.owned.setCtor parts.1 ownedLookup ownCtor
  have huokB : ArrayUniq.UOk Γb uniqVars := by
    rcases hΓb with rfl | rfl
    · exact before.uok
    · exact before.uok.setCtor x key
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hnextCode : ∃ fs' : Fir.Shape.FunShapes,
      FsRefines fs' ((cellsL F P).cert.fn source.fn) ∧
      CellsCodeOk F (cellsL F P) fs' sourceEnv (Own.Plain.eraseCode body) ∧
      Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs' sourceEnv := by
    rcases hco0 with hcodeOk | ⟨b, fact, alts', d', rv, hEq, hgetB, hbound, haltsB, hdB⟩
    · cases hcodeOk with | case haltsOk hoptOk =>
      exact ⟨fs, href, .inl (cellsCase_firCase_codeOk haltsOk hoptOk selected), henvFs⟩
    · simp only [Own.Plain.eraseCode, Fir.Code.case.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      have hrvEq : rv = logical := Option.some.inj (hgetB.symm.trans lookup)
      subst hrvEq
      rcases cellsCase_firCase_codeOkBound haltsB hdB selected with hplain | ⟨hmatch, hrefBody⟩
      · exact ⟨fs, href, .inl hplain, henvFs⟩
      · obtain ⟨n, hgetVar, hltN⟩ := hbound key fields constructor hmatch
        exact ⟨fs.refineVar fact.var fact.bound, href.refineVar fact.var fact.bound,
          .inl hrefBody, Fir.Proof.Shape.envOk_refineVar henvFs hgetVar hltN⟩
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hΓbAvail : ∀ z, Γb.avail z = true → Γ.avail z = true := by
    intro z hz
    rcases hΓb with rfl | rfl
    · exact hz
    · simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setCtor, Own.Plain.Ctx.tokens_eq,
        Own.Plain.Ctx.borrowed_eq] at hz ⊢
      exact hz
  have hshapeB : CellsShapeState F (cellsL F P) H addresses memory source.fn Γb sourceEnv
      ownedEnv sourceJoins ownedJoins body := {
    codeOk := hnextCode
    codeFlows := cellsCase_firCase_codeFlows hflows.1 hflows.2 selected
    arrCode := cellsCase_firCase_arrCode harrC.1 harrC.2 selected
    noSwitchRaw := fun y hy => by
      apply before.shape.noSwitchRaw y
      simp only [Own.Plain.eraseCode, Raw.nonNatSwitchVars]
      exact cellsCase_firCase_nonNatSwitchVars selected hy
    envOk := before.shape.envOk
    envRepOk := fun z v hz hv => before.shape.envRepOk z v (hΓbAvail z hz) hv
    immEnvRepOk := before.shape.immEnvRepOk
    joinsOk := before.shape.joinsOk
    joinsImmRepOk := before.shape.joinsImmRepOk }
  exact {
    owned := ownedB
    typed := typed
    layout := layout
    frame := frame
    shape := hshapeB
    scope := firCase_scope parts.2.1 parts.2.2 selected
    running := running
    noToList := fun hno => by
      obtain ⟨hal, hd⟩ := code_hasToList_case (before.noToList hno)
      exact cellsCase_firCase_hasToList hal hd selected
    joinsNoToList := before.joinsNoToList
    uok := huokB
    uniqSetsOk := cellsCase_uniqSetsOk before.uniqSetsOk.1 before.uniqSetsOk.2 chosen
    joinsUniqOk := before.joinsUniqOk
    uniqDecsOk := cellsCase_uniqDecsOk before.uniqDecsOk chosen
    joinsDecsOk := before.joinsDecsOk
    projNotIn := by
      rcases hΓb with rfl | ⟨_, rfl⟩
      · exact before.projNotIn
      · exact before.projNotIn
    slotsNonArr := by
      rcases hΓb with rfl | ⟨_, rfl⟩
      · exact before.slotsNonArr
      · exact before.slotsNonArr
    user := before.user }

/-- **`.case x alts dflt`** on the cells route: the model
selects an alternative, the machine runs the block's switch (`cells_case_entry`) to the selected
block, and the alternative's code has its `CellsResultAt` there (`next`). -/
theorem cells_case_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow) :
    CaseResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro admission _ sourceJoins x alts dflt next H addresses external retUniq priv rslots
    slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins
    (.case x (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt))) _ _ _ _ _ _ _ _
  rw [Fir.eval_case]
  obtain ⟨hneed, typedAlts, typedOpt⟩ := Own.Plain.checkCode_case before.typed
  cases lookup : sourceEnv.get? x with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some logical =>
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    cases constructor : logical.asCtor F.known with
    | none => trivial
    | some pair =>
      obtain ⟨key, fields⟩ := pair
      simp only []
      rw [firCase_eval]
      cases selected : firCase key (Own.Plain.eraseAlts alts) (Own.Plain.eraseOpt dflt) with
      | none => trivial
      | some fbody =>
        simp only []
        obtain ⟨body, Γb, chosen, erased, typed, hΓb⟩ :=
          cellsCase_ownCase_erase x key alts dflt typedAlts typedOpt fbody selected
        subst erased
        obtain ⟨value, actualLogical, ownedLookup, logicalLookup, den⟩ :=
          before.owned.den x (Own.Plain.Ctx.need_avail hneed)
        have equal : actualLogical = logical := Option.some.inj (logicalLookup.symm.trans lookup)
        subst actualLogical
        obtain ⟨ownFields, ownCtor, _⟩ :=
          (Own.Plain.Values.asCtor_den F.known den).1 key fields constructor
        obtain ⟨t, rest, final, cost, layout, frame, trace, running⟩ :=
          cells_case_entry facts admission before heap
            (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
            chosen ownedLookup ownCtor callers
        have activation := cellsCase_activation before chosen selected typed hΓb lookup
          constructor ownedLookup ownCtor layout frame running
        have smaller : (Own.Plain.eraseCode body).size <
            (Own.Plain.eraseCode (.case x alts dflt)).size := by
          have size := firCase_size selected
          simp only [Own.Plain.eraseCode, Fir.Code.size]
          omega
        have hnext := next body smaller H addresses external retUniq priv rslots slotVals
          jUniqs retDun jDuns uniqVars live Γb Δ sourceEnv ownedEnv roots lex ownedJoins
          sourceFunction function { source with blk := t, rest } final memory context base bump
          limit regionBytes slots lists callers sourceLookup activation heap
        exact CellsResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          Own.Plain.PrivPreserved.refl (HeapHistory.refl _ _) (LiveBack.refl H)
          (arrKindsPreserved_refl H addresses memory) (by omega) hnext

end IxCC.Cfg.Rc.Proof.Array.Cells
