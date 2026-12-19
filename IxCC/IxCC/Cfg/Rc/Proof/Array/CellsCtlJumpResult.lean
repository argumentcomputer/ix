import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsFrameAtBlock
import IxCC.Cfg.Rc.Proof.Array.CellsEnvEnter
import IxCC.Cfg.Rc.Proof.Array.CellsEntryAct
import IxCC.Cfg.Rc.Proof.Array.CellsCallArgs
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.ControlSteps

/-! # The jump of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_jump_result` (`JumpResultSpec`): a `jump` to a join point coerces its operands to the
join's parameter positions (`CellsCursor.jump_step`, `cells_jump_entry`) and runs the join body
from its activation (`cells_jump_shape`, `cells_jump_fit`), composed with `CellsResultAt.prefix`
across the memory the coercions leave (`CellsShapeState.move`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Tables and operands at a block's parameters -/

theorem cellTables_paramWidths_block {l : Native.Layout} {L : Raw.ArrLayout}
    {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow}
    {bounded bounded63 : Src.NatMap Src.NatSet}
    {g b : Nat} {fd : Cfg.Fun} {blk : Cfg.Block} (hg : g < l.sourceCount)
    (hfd : consumed.fun? g = some fd) (hblk : fd.blocks[b]? = some blk) :
    (NatCells.cellTables l L consumed slow bounded bounded63).paramWidths g b =
      (blk.params.map Prod.fst).map (L.varWidth g) := by
  simp only [NatCells.cellTables, ArrayNative.rawTables, hg, ↓reduceIte, hfd, hblk,
    List.map_map]
  rfl

/-- The parameter widths of a block of a source function are its parameters' widths. -/
theorem cellsTablesOf_paramWidths_block {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {g b : Nat} {fd : Cfg.Fun}
    {blk : Cfg.Block} (hg : g < P.base.size) (hfd : (consumed P pairs).fun? g = some fd)
    (hblk : fd.blocks[b]? = some blk) :
    (cellsTablesOf F P pairs slow).paramWidths g b =
      (blk.params.map Prod.fst).map ((cellsTablesOf F P pairs slow).varWidth g) := by
  have hvw : (cellsTablesOf F P pairs slow).varWidth g = (cellsL F P).varWidth g :=
    funext (cellsTablesOf_varWidth F P pairs slow g)
  rw [hvw, cellsTablesOf_eq]
  exact cellTables_paramWidths_block (l := layoutOf P) hg hfd hblk

/-- **`ArgsFit` of operands passed at the positions `ws`** of parameters `ps` (the analogue of
`cells_call_argsFit` at any parameter list): `keepsRaw` at the raw parameters, words at the
word-defined ones, and for an operand register kept raw at `.w64` passed at a tagged position,
`keepsRaw` at its shape and the word-boxing check. -/
theorem cells_params_argsFit {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {src g : Nat} {ps : List Nat}
    {ws : List (Option Src.Width)}
    {vw : Nat → Option Src.Width} {σf σg : Nat → Shape.Shape} {args : List Fir.Arg}
    {vs : List Own.RVal} {logical : List Fir.Val} {ρ : Own.Env}
    (hpw : ws = ps.map vw) (hlen : args.length = ps.length)
    (hvs : Own.evalArgs ρ args = some vs) (hden : Sem.Forall2 (Own.Proof.Den H) vs logical)
    (hparam : ∀ (i : Nat) p w, ps[i]? = some p → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σg p) w)
    (hkeepG : ∀ p sw, vw p = some sw → NatCells.keepsRaw sw (σg p) (W.mem g p) = true)
    (hword : ∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v → W.mem g p = true →
      NatCells.WordLits.IsWord v)
    (hkeepF : ∀ y, R.varWidth src y = some .w64 →
      NatCells.keepsRaw .w64 (σf y) (W.mem src y) = true)
    (hvar : ∀ (i : Nat) y w, args[i]? = some (.var y) → logical[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (σf y) w)
    (hbox : NatCells.TaggedArgsOk W src ws args) :
    ArgsFit R src ws args vs := by
  have hlv : args.length = vs.length := (Own.evalArgs_length ρ hvs).symm
  refine argsFit_of_get hlv fun i a v ha hv => ?_
  obtain ⟨w, hw, hd⟩ := hden.get hv
  have hi : i < ps.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨p, hp⟩ : ∃ p, ps[i]? = some p := ⟨_, List.getElem?_eq_getElem hi⟩
  have hpos : ws[i]? = some (vw p) := by
    rw [hpw, List.getElem?_map, hp]; rfl
  have hget : ws.getD i none = vw p := by
    rw [List.getD_eq_getElem?_getD, hpos]; rfl
  rw [hget]
  cases hvw : vw p with
  | some sw =>
    obtain ⟨n, hn, hlt, -⟩ := rawFit (hkeepG p sw hvw) hd (hparam i p w hp hw) (hword i p v hp hv)
    exact ⟨n, hn, hlt⟩
  | none =>
    intro y hy hy64 n hn
    subst hy hn
    have hwf : W.mem src y = false := by
      cases h : W.mem src y with
      | false => rfl
      | true =>
        exact absurd (⟨y, rfl, h⟩ : NatCells.WordOperand W src (.var y))
          (hbox i _ ha (hget.trans hvw))
    have hk := hkeepF y hy64
    rw [hwf] at hk
    obtain ⟨m, hm, -, h63⟩ := rawFit hk hd (hvar i y w ha hw) (fun h => by cases h)
    simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hm
    subst hm
    exact h63 rfl

/-- **A word-defined block parameter receives a word**: the edge's operand at that position is a
word source of the function (`FunOk.edge`), whose word-defined registers hold words. -/
theorem cells_edgeWord {P' : Cfg.Program} {l : Native.Layout} {L : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {f : Nat} {fd : Cfg.Fun} {b t : Cfg.Block} {e : Cfg.Edge}
    {vs : List Own.RVal} {ρ : Own.Env}
    (hok : NatCells.WordLits.FunOk P' l L W f fd) (hb : b ∈ fd.blocks) (he : e ∈ b.term.edges)
    (ht : fd.blocks[e.target]? = some t) (hvs : Own.evalArgs ρ e.args = some vs)
    (hwl : ∀ y v, W.mem f y = true → ρ.get? y = some v → NatCells.WordLits.IsWord v) :
    ∀ (i : Nat) p v, (t.params.map Prod.fst)[i]? = some p → vs[i]? = some v →
      W.mem f p = true → NatCells.WordLits.IsWord v := by
  intro i p v hp hv hm
  have hlen := Own.evalArgs_length ρ hvs
  have hi : i < e.args.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨a, ha⟩ : ∃ a, e.args[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
  have hev := ownEvalArgs_get hvs ha hv
  rw [List.getElem?_map] at hp
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hw := hok.edge b hb e he t ht q a
    (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hq, ha⟩)) hm
  cases a with
  | var y => exact hwl y v hw hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev
      subst hev
      simp only [WordDefs.wordArg, decide_eq_true_eq] at hw
      exact ⟨n, hw, rfl⟩
    | str _ => simp [WordDefs.wordArg] at hw
  | erased => simp [WordDefs.wordArg] at hw

/-- The certified shapes of block parameters `ps` bound to `ws`, at the function's shapes. -/
theorem cells_params_valOk {cert : Fir.Shape.ShapeCert} {fs base : Fir.Shape.FunShapes}
    {ps : List Fir.Var} {σs : List Shape.Shape} {ws : List Fir.Val}
    (href : FsRefines fs base) (hps : Fir.Shape.ParamsOk fs ps σs)
    (hws : Fir.Shape.ValsOk cert Fir.Shape.arrEnc σs ws) :
    ∀ (i : Nat) p w, ps[i]? = some p → ws[i]? = some w →
      Fir.Shape.ValOk cert Fir.Shape.arrEnc (base.var p) w := by
  intro i p w hp hw
  rw [paramsOk_eq hps] at hws
  have h := valsOk_get hws (by rw [List.getElem?_map, hp]; rfl) hw
  exact Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert _ _ w (href.var_le p) h
/-! ## The shape state across a step that keeps the heap -/

/-- **A shape state after a step that keeps the heap and the array kinds** (the coercions of an
edge, which may write fresh cells): each available register's representation is kept, given
that its value denotes in the heap; immediates are representation-irrelevant. -/
theorem CellsShapeState.move {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code}
    (before : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      code)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hak : ArrKindsPreserved H H addresses addresses mem mem')
    (hden : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
      ∃ w, Own.Proof.Den H v w) :
    CellsShapeState F L H addresses mem' f Γ sourceEnv ownedEnv sourceJoins ownedJoins code where
  codeOk := before.codeOk
  codeFlows := before.codeFlows
  arrCode := before.arrCode
  noSwitchRaw := before.noSwitchRaw
  envOk := before.envOk
  envRepOk := fun x v hx hv => by
    obtain ⟨w, hw⟩ := hden x v hx hv
    exact ValRepOk_preserve hready hHok hak (LiveBack.refl H).2 (before.envRepOk x v hx hv)
      ⟨w, hw⟩ (Own.Plain.den_bounded hw)
  immEnvRepOk := fun x v hv himm => ValRepOk_imm_irrel himm (before.immEnvRepOk x v hv himm)
  joinsOk := before.joinsOk
  joinsImmRepOk := fun je hje x v hv himm =>
    ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje x v hv himm)
/-! ## The jump -/

private theorem jumpFrame_rest {source : Cfg.Frame} (h : source.rest = []) :
    { source with rest := [] } = source := by
  cases source; simp_all

/-- `TaggedArgsOk` at the widths of a block's parameters, from the terminator's edge clause of
the word-boxing check. -/
theorem taggedArgs_of_params {W : WordDefs.WordDefs} {f : Nat} {vw : Nat → Option Src.Width}
    {ps : List (Fir.Var × Own.PSig)} {as : List Fir.Arg}
    (h : ∀ p a, (p, a) ∈ ps.zip as → vw p.1 = none → ¬ NatCells.WordOperand W f a)
    (hlen : as.length ≤ ps.length) :
    NatCells.TaggedArgsOk W f ((ps.map Prod.fst).map vw) as := by
  intro i a ha hw
  have hi : i < ps.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp ha).1 hlen
  have hp : ps[i]? = some ps[i] := List.getElem?_eq_getElem hi
  refine h ps[i] a (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, ha⟩)) ?_
  simp only [List.getD_eq_getElem?_getD, List.map_map, List.getElem?_map, hp, Option.map_some,
    Option.getD_some, Function.comp_apply] at hw
  exact hw

/-- A block of a source function of an admitted compile, in the consumed function, with its body
consumed (at any index; `CellsActivation.consumedBlock` is the frame's own block). -/
theorem consumed_blockAt {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {fd function : Cfg.Fun} (lookup : P.base.fun? f = some fd)
    (consumedLookup : (consumed P pairs).fun? f = some function) {i : Nat} {block : Cfg.Block}
    (blockLookup : fd.blocks[i]? = some block) :
    ∃ body, block.body.mapM (fun instr =>
        ArrayNative.consume P (layoutOf P) (cellsL F P) f instr
          (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok body ∧
      function.blocks[i]? = some { block with body } := by
  obtain ⟨original, originalLookup, receipt⟩ := consumeAll_fun admission.consuming consumedLookup
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  exact consumeFunction_blockAt receipt blockLookup

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program}

/-- **The machine side of `.jmp j args`** on the cells route (the analogue of
`arr_jump_entry`): the edge coerces the operands to the target block's parameter positions and
enters the block, paying at least the join's charge, with the frame state of the join body (at
the memory after the edge's coercions, `SlowStep`); or the run stops with heap
exhaustion. The operands' fit is asked of `hfit`, given the words of the word-defined parameters
and the word-boxing check at the tagged ones. -/
theorem cells_jump_entry {H : Own.Heap true} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx}
    {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal} {lex : Own.Plain.Joins}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId}
    {args : List Fir.Arg} {sourceFunction : Fir.Fun} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.jmp j args)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {eo : Own.Plain.JEntry} {resto : List Own.Plain.JEntry}
    (found : Own.Plain.lookupJ j ownedJoins = some (eo, resto))
    {vs : List Own.RVal} (arguments : Own.evalArgs ownedEnv args = some vs)
    (arity : vs.length = eo.params.length)
    (hbelow63 : Below63Env (cellsTablesOf F P pairs slow) source.fn
      (Own.bindAll source.env eo.params vs))
    (hfit : (∀ (i : Nat) p v, eo.params[i]? = some p → vs[i]? = some v →
        (cellsW F P).mem source.fn p = true → NatCells.WordLits.IsWord v) →
      NatCells.TaggedArgsOk (cellsW F P) source.fn
        (eo.params.map ((cellsTablesOf F P pairs slow).varWidth source.fn)) args →
      ArgsFit (cellsTablesOf F P pairs slow) source.fn
        (eo.params.map ((cellsTablesOf F P pairs slow).varWidth source.fn)) args vs)
    {ext : Nat → Nat} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory ext context base
      bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Cfg.Frame) (final : Lir.Frame) (cost : Nat) (mem' : X86.Memory)
        (bump' : Lir.Word) (slots' : List Slot) (lists' : Nat → List Lir.Word),
      At F P after (Own.bindAll eo.env eo.params vs) (eo.after resto) eo.body .leaf ∧
      CellsFrameState F P pairs slow lp addresses H (funcFirst bodies source.fn sourceFunction)
        function after final (arrUniqSetsOf F bodies borrows uniqs true) ∧
      Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := final :: callers } ∧
      eo.charged.toNat ≤ cost ∧ final.dsts = [] ∧ after.fn = source.fn ∧
      SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory H addresses mem' ext
        context base bump' limit regionBytes slots' lists') ∨
    FailsHeap lp { mem := memory, ctx := context, stack := target :: callers } := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, sourceRange, sourceLayout,
    cursor, sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  obtain ⟨bj, scope', ps, loEntry, loBody, bodyFirst, label, idEq, previous, lower,
    paramsEq, chargeRec, bodyLayout, savedSub, savedBelow, psLower, bodyLower, bodySlot, psUpper,
    bodyNames, bodyVb, bodyRc, hbj⟩ := joins.lookup found
  let edge : Cfg.Edge := { target := bj, args, back := eo.charged }
  let block : Cfg.Block := { params, body := acc.reverse, term := .jump edge }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Proof.jumpTerm, Cfg.Fun.block?, label, edge, block]
      using sourceLayout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  obtain ⟨terminal, targetLookup⟩ := Cfg.Proof.impl_head bodyLayout
  let targetBlock : Cfg.Block := {
    params := ps
    body := Cfg.Proof.spine (skeleton P.base.size bodyFirst eo.body F.ctors slotBase)
    term := terminal }
  have targetLookup' : fd.blocks[bj]? = some targetBlock := by
    simpa only [Cfg.Fun.block?, List.reverse_nil, List.nil_append] using targetLookup
  obtain ⟨blockBody, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨targetBody, targetMapping, consumedTarget⟩ :=
    consumed_blockAt admission lookup before.frame.lookup targetLookup'
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rw [jumpFrame_rest finished] at position
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  have nativeRange : source.fn < P.base.size := by simpa only [programSize] using sourceRange
  have frameArgs : Own.evalArgs source.env args = some vs :=
    Cfg.Proof.evalArgs_sub sub arguments
  have member : edge ∈ ({ block with body := blockBody } : Cfg.Block).term.edges := by
    simp [block, Cfg.Term.edges]
  have blockMem : ({ block with body := blockBody } : Cfg.Block) ∈ function.blocks :=
    List.mem_of_getElem? consumedBlock
  have hwordT := cells_edgeWord
    (facts.funOk source.fn function nativeRange before.frame.lookup) blockMem member
    consumedTarget frameArgs before.frame.env.wl
  have hpsEq : ({ targetBlock with body := targetBody } : Cfg.Block).params.map Prod.fst =
      eo.params := paramsEq.symm
  have hword : ∀ (i : Nat) p v, eo.params[i]? = some p → vs[i]? = some v →
      (cellsW F P).mem source.fn p = true → NatCells.WordLits.IsWord v := by
    intro i p v hp hv hm
    exact hwordT i p v (by rw [hpsEq]; exact hp) hv hm
  have hargsLen : args.length ≤
      ({ targetBlock with body := targetBody } : Cfg.Block).params.length :=
    Nat.le_of_eq (by rw [← Own.evalArgs_length ownedEnv arguments, arity, ← hpsEq,
      List.length_map])
  have htag : NatCells.TaggedArgsOk (cellsW F P) source.fn
      (eo.params.map ((cellsTablesOf F P pairs slow).varWidth source.fn)) args := by
    rw [← hpsEq]
    exact taggedArgs_of_params ((facts.boxTerm source.fn function sourceFunction nativeRange
      before.frame.lookup sourceLookup _ blockMem).1 edge member _ consumedTarget) hargsLen
  have hpw := cellsTablesOf_paramWidths_block (F := F) (slow := slow) nativeRange
    before.frame.lookup consumedTarget
  have hfit' : ArgsFit (cellsTablesOf F P pairs slow) source.fn
      ((cellsTablesOf F P pairs slow).paramWidths source.fn edge.target) args vs := by
    rw [hpw, hpsEq]
    exact hfit hword htag
  have hlen : ({ targetBlock with body := targetBody } : Cfg.Block).params.length =
      vs.length := by
    dsimp only [targetBlock]; rw [arity, paramsEq]; simp
  have hps : ∀ p ∈ ({ targetBlock with body := targetBody } : Cfg.Block).params,
      p.1 < funcFirst bodies source.fn sourceFunction := fun p hp =>
    checked_block_paramsN admission.scopedProgram sourceRange sourceLookup lookup targetLookup'
      p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hdefs : (function.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup admission.lowering) nativeRange
        before.frame.lookup)
  have imm' := ImmEnv.bindAll (values := vs) before.frame.env.imm
    (fun x hx => immVarsOf_param hdefs consumedTarget hx)
  have wl' : NatCells.WordLits.FrameWL (cellsW F P)
      { fn := source.fn, blk := edge.target,
        rest := ({ targetBlock with body := targetBody } : Cfg.Block).body,
        env := Own.bindAll source.env
          (({ targetBlock with body := targetBody } : Cfg.Block).params.map Prod.fst) vs } :=
    FrameWL.bindAll before.frame.env.wl hwordT rfl rfl
  rcases CellsCursor.jump_step before.frame.lookup consumedBlock position finished rfl
      consumedTarget before.frame.env (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameArgs hfit' hpw hlen hps imm' wl'
      (fun _ _ _ _ h0 => absurd h0 (Nat.ne_of_gt hbj)) inv before.running callers with
    ⟨cost, offset, env', mem', bump', slots', lists', costBound, trace, nextCursor, nextEnv,
      step⟩ | failure
  · let after : Cfg.Frame := { source with
      blk := bj
      rest := targetBlock.body
      env := Own.bindAll source.env (ps.map Prod.fst) vs }
    let final : Lir.Frame := { fn := source.fn, label := offset, pos := 0, env := env' }
    have restored : At F P after (Own.bindAll eo.env eo.params vs) (eo.after resto) eo.body
        .leaf := by
      refine ⟨fd, _, ps, [], bj + 1, bodyFirst, loBody, slotBase, lookup, sourceRange, bodyLayout,
        rfl, ?_, ?_, ⟨bodySlot, loSlot.2.1, Nat.zero_lt_succ _⟩, SlotSub.leaf slotBase _, bodyNames,
        bodyVb, bodyRc, ?_⟩
      · rw [paramsEq]; exact Cfg.Proof.Sub.bindAll savedSub _ _
      · apply Cfg.Proof.below_bindAll
          (fun y value hy => Nat.lt_of_lt_of_le (savedBelow y value hy) bodyLower) ?_ vs
        intro y hy; rw [paramsEq] at hy
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact psUpper p hp
      · have agree : ∀ y, y < loEntry →
            (Own.bindAll source.env (ps.map Prod.fst) vs).get? y = source.env.get? y := by
          intro y hy
          apply Cfg.Proof.bindAll_get_notin
          intro memberY
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp memberY
          exact (Nat.not_lt_of_ge (psLower p hp)) hy
        have tail := (previous.agree agree).mono bodyLower
        unfold Own.Plain.JEntry.after
        cases recCase : eo.isRec with
        | false => simpa [recCase] using tail
        | true =>
          simp only [↓reduceIte]
          have self := Joins.cons (e := { eo with charged := true }) (ps := ps) (bj := bj)
            (previous.agree agree) bodyLower paramsEq (fun _ => recCase)
            (by simpa [recCase] using bodyLayout)
            (fun y value hy => by rw [agree y (savedBelow y value hy)]; exact savedSub y value hy)
            savedBelow psLower bodyLower bodySlot psUpper bodyNames bodyVb bodyRc hbj
          simpa [recCase] using self
    have compatible := before.frame.compatible.args (edge_live consumedBlock member) frameArgs
    have bounded := before.frame.bounded.args args frameArgs
    have frame : CellsFrameState F P pairs slow lp addresses H
        (funcFirst bodies source.fn sourceFunction) function after final
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      CellsFrameState.at_block before.frame.lookup consumedTarget targetMapping nextCursor nextEnv
        (by rw [← paramsEq]; exact hbelow63)
        (before.frame.bounded.bindAll _ bounded)
        (before.frame.compatible.bindAll _ _ compatible)
    exact .inl ⟨after, final, cost, mem', bump', slots', lists', restored, frame, trace,
      costBound, rfl, rfl, step⟩
  · exact .inr failure

end
/-! ## The model side of the jump -/

/-- **The shape state of the join body** entered by `.jmp j args` (at the heap, address map and
memory of the jump), with the join's parameter shapes and the arguments' shapes there. -/
theorem cells_jump_shape {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {j : Fir.JoinId} {args : List Fir.Arg}
    (before : CellsShapeState F L H addresses memory f Γ sourceEnv ownedEnv sourceJoins
      ownedJoins (.jmp j args))
    (hbox : Fir.ShapeInfer.allBoxedTableOk L.cert (Fir.ShapeInfer.allBoxedTable L.cert) = true)
    {entry : Fir.JEntry} {rest : List Fir.JEntry}
    (found : Fir.lookupJ j sourceJoins = some (entry, rest))
    {eo : Own.Plain.JEntry} {resto : List Own.Plain.JEntry}
    (ownedLookup : Own.Plain.lookupJ j ownedJoins = some (eo, resto))
    (params : eo.params = entry.params) {vs : List Own.RVal} {ws : List Fir.Val}
    (ownArgs : Own.evalArgs ownedEnv args = some vs)
    (sourceArgs : Fir.evalArgs sourceEnv args = some ws)
    (havArgs : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    {Γb : Ctx} {lexd : List Fir.Var}
    (hΓbCases : ∀ y, Γb.avail y = true →
      y ∈ entry.params ∨ Γb.isImm y = true ∨ (y ∈ lexd ∧ Γ.avail y = true))
    (hLexAgree : ∀ c, c ∈ lexd → eo.env.get? c = ownedEnv.get? c)
    (hLexFresh : ∀ c, c ∈ lexd → c ∉ entry.params)
    (immOk : ∀ y, Γb.isImm y = true →
      ∃ v, (Own.bindAll eo.env eo.params vs).get? y = some v ∧ Own.Plain.ImmVal v)
    (erased : Own.Plain.eraseCode eo.body = entry.body) :
    ∃ fsJ : Fir.Shape.FunShapes, FsRefines fsJ (L.cert.fn f) ∧
      Fir.Shape.ParamsOk fsJ entry.params (fsJ.join j) ∧
      Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (fsJ.join j) ws ∧
      CellsShapeState F L H addresses memory f Γb (Fir.bindAll entry.env entry.params ws)
        (Own.bindAll eo.env eo.params vs) (entry.after rest) (eo.after resto) eo.body := by
  obtain ⟨fs, href, hco0, henvFs⟩ := before.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | jmp hargsOk =>
  have hmemE := lookupJ_mem found
  have hmemO := lookupJ_own_mem ownedLookup
  obtain ⟨fsJ, hrefJ, hpsJ, hbodyJ, hflowsJ, harrJ, hnswJ, henvJ⟩ :=
    before.joinsOk entry hmemE.1
  have hid : entry.id = j := Own.Plain.Fir.lookupJ_id found
  have hjoinEq : fs.join j = fsJ.join j := by
    rw [href.join_eq j, hrefJ.join_eq j]
  have hpsOkJ : Fir.Shape.ParamsOk fsJ entry.params (fsJ.join j) := hid ▸ hpsJ
  have hvalsOk : Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (fsJ.join j) ws := by
    rw [← hjoinEq]
    exact cellsShape_args_valOk henvFs hargsOk sourceArgs
  have hrepsOk : Sem.Forall2 (RawW.ValRepOk L.cert (arrRepModel H addresses memory))
      (fsJ.join j) vs := by
    rw [← hjoinEq]
    exact cellsShape_args_valRepOk hbox before href hargsOk
      (by rw [href.join_eq j]; exact before.codeFlows) ownArgs havArgs
  have henvFsJ : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc fsJ
      (Fir.bindAll entry.env entry.params ws) :=
    Fir.Proof.Shape.envOk_bindAll entry.params _ ws entry.env henvJ hpsOkJ hvalsOk
  refine ⟨fsJ, hrefJ, hpsOkJ, hvalsOk, {
    codeOk := ⟨fsJ, hrefJ, .inl (erased ▸ hbodyJ), henvFsJ⟩
    codeFlows := by rw [erased]; exact hflowsJ
    arrCode := by rw [erased]; exact harrJ
    noSwitchRaw := fun y hy => by rw [erased] at hy; exact hnswJ y hy
    envOk := fun z w hz => Fir.Proof.Shape.leSound Fir.Shape.arrEnc L.cert
      _ _ w (hrefJ.var_le z) (henvFsJ z w hz)
    envRepOk := fun y val hy hv => by
      rcases hΓbCases y hy with hp | himm | ⟨hlex, hav0⟩
      · rw [params] at hv
        exact (hrefJ.valRepOk_iff y val).mp
          (cellsShape_bindAll_repOk hpsOkJ hrepsOk y val hp hv)
      · obtain ⟨v', hv', himmV⟩ := immOk y himm
        have hEqV : v' = val := Option.some.inj (hv'.symm.trans hv); subst hEqV
        rw [params] at hv
        exact (hrefJ.valRepOk_iff y v').mp (cellsShape_bindAll_immRepOk hpsOkJ hrepsOk
          (fun z u hz hu => (hrefJ.valRepOk_iff z u).mpr
            (before.joinsImmRepOk eo hmemO.1 z u hz hu)) y v' hv himmV)
      · rw [params, Own.Plain.get_bindAll_untouched _ _ _ _ (hLexFresh y hlex),
          hLexAgree y hlex] at hv
        exact before.envRepOk y val hav0 hv
    immEnvRepOk := fun y v hv himmV => by
      rw [params] at hv
      exact (hrefJ.valRepOk_iff y v).mp (cellsShape_bindAll_immRepOk hpsOkJ hrepsOk
        (fun z u hz hu => (hrefJ.valRepOk_iff z u).mpr
          (before.joinsImmRepOk eo hmemO.1 z u hz hu)) y v hv himmV)
    joinsOk := fun je hje => by
      rcases hmemE.2 je hje with hmem | rfl
      · exact before.joinsOk je hmem
      · exact ⟨fsJ, hrefJ, hpsJ, hbodyJ, hflowsJ, harrJ, hnswJ, henvJ⟩
    joinsImmRepOk := fun je hje z u hz hu => by
      rcases hmemO.2.2 je hje with hmem | rfl
      · exact before.joinsImmRepOk je hmem z u hz hu
      · exact before.joinsImmRepOk eo hmemO.1 z u hz hu }⟩

/-- **The fit of a jump's operands** at the join's parameter positions (the `hfit` of
`cells_jump_entry`): the parameters' certified shapes hold the logical arguments, and an operand
register is at its own certified shape. -/
theorem cells_jump_fit {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow}
    (facts : CellsFunFacts F bodies P pairs slow) {H : Own.Heap true} {f : Nat}
    {sourceEnv : Fir.Env} {ρ : Own.Env} {fsJ : Fir.Shape.FunShapes} {ps : List Fir.Var}
    {σs : List Shape.Shape} {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    (envOk : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f)
      sourceEnv)
    (hrefJ : FsRefines fsJ ((cellsL F P).cert.fn f)) (hps : Fir.Shape.ParamsOk fsJ ps σs)
    (hws : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc σs ws)
    (hvs : Own.evalArgs ρ args = some vs) (sourceArgs : Fir.evalArgs sourceEnv args = some ws)
    (hden : Sem.Forall2 (Own.Proof.Den H) vs ws) (hlen : args.length = ps.length) :
    (∀ (i : Nat) p v, ps[i]? = some p → vs[i]? = some v →
        (cellsW F P).mem f p = true → NatCells.WordLits.IsWord v) →
      NatCells.TaggedArgsOk (cellsW F P) f
        (ps.map ((cellsTablesOf F P pairs slow).varWidth f)) args →
      ArgsFit (cellsTablesOf F P pairs slow) f
        (ps.map ((cellsTablesOf F P pairs slow).varWidth f)) args vs := by
  intro hword htag
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  have hkeep : ∀ p sw, (cellsTablesOf F P pairs slow).varWidth f p = some sw →
      NatCells.keepsRaw sw (((cellsL F P).cert.fn f).var p) ((cellsW F P).mem f p) = true := by
    intro p sw h
    rw [cellsTablesOf_varWidth] at h
    exact (congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw sw ((c.fn f).var p)
      ((cellsW F P).mem f p) = true) hcert).mpr (facts.keepsVar f p sw h)
  exact cells_params_argsFit (cert := (cellsL F P).cert) (σf := ((cellsL F P).cert.fn f).var)
    (σg := ((cellsL F P).cert.fn f).var) rfl hlen hvs hden (cells_params_valOk hrefJ hps hws)
    hkeep hword (fun y h => hkeep y .w64 h)
    (fun i y w ha hw => envOk y w (firEvalArgs_get sourceArgs ha hw)) htag
/-- **`.jmp j args`** on the cells route: the edge enters the join body (`cells_jump_entry`) with
its activation, whose run (the join's body at `clock`, or at a smaller clock when the join
charges a step) is that of the jump; or the run stops with heap exhaustion. -/
theorem cells_jump_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow) :
    JumpResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro admission prog smaller sourceJoins j args next H addresses external retUniq priv rslots
    slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.jmp j args)) _ _ _ _ _ _ _ _
  rw [Fir.eval_jmp]
  obtain ⟨captured, Γ₁, Γ₂, hΔ, h1, h2, h3⟩ := Own.Plain.checkCode_jmp_with before.typed
  cases found : Fir.lookupJ j sourceJoins with
  | none => simp only [Sem.Result.ofOption, Sem.Result.bind]; trivial
  | some pair =>
    obtain ⟨entry, rest⟩ := pair
    simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
    obtain ⟨vs, ws, eo, resto, ownArgs, sourceArgs, lengths, ownedLookup, params, charged, hds,
      havArgs, body⟩ := arr_jump_body_refs before.owned hΔ h1 h2 h3
        (Own.Plain.checkCode_jmp_dun before.typed) found
    obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
    have hw1 : Γ₁.Weaker Γ := by
      split at h1
      · exact Own.Plain.Ctx.takeArgs_weaker h1
      · exact Own.Plain.Ctx.takeOwnedUniqueArgs_weaker h1
    have hsnil := (hsk.same ((Own.Plain.Ctx.takeVars_weaker h2).rset.trans
      hw1.rset)).closed_nil (Own.Plain.closed_rset h3)
    subst hsnil
    have hsv := Own.Plain.EnvRoots.nil_inv hsr
    subst hsv
    simp only [sourceArgs, Sem.Result.bind_ok]
    by_cases length : ws.length = entry.params.length
    · obtain ⟨Δb, Γb, lexd, lexb, owned', state, typed, erased, scope, refs,
        hΓbCases, hLexAgree, hLexFresh, hparamU, hpnuJ⟩ := body length
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, sub, -⟩ := before.layout
      have arity : vs.length = eo.params.length := by rw [params, lengths]; exact length
      obtain ⟨fsJ, hrefJ, hpsOkJ, hvalsOk, shapeJ⟩ := cells_jump_shape before.shape
        ((congrArg (fun c : Fir.Shape.ShapeCert =>
          Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true)
          (cellsL_cert F P)).mpr (arrLayoutOk_parts admission.arrLayoutOk).allBoxedOk)
        found ownedLookup params ownArgs sourceArgs havArgs hΓbCases hLexAgree hLexFresh
        state.immOk erased
      have hfit := cells_jump_fit facts (H := H) before.shape.envOk hrefJ hpsOkJ hvalsOk
        (Cfg.Proof.evalArgs_sub sub ownArgs) sourceArgs hds
        (by rw [← Own.evalArgs_length ownedEnv ownArgs, lengths]; exact length)
      have heap' : CellsHeapState P pairs H addresses memory external owned'
          context base bump limit regionBytes slots lists :=
        ⟨⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready, heap.arr.ordered,
          heap.arr.compatible, heap.arr.extent⟩, heap.packed⟩
      have balance : Balance H external owned' :=
        refs.balance (by simpa using before.owned.counts)
      rcases cells_jump_entry admission facts sourceLookup before ownedLookup ownArgs arity
          (by
            rw [params]
            exact below63Env_bindAll_of_envOk before.frame.below63 hds
              (by rw [← params]; exact arity.symm) shapeJ.envOk)
          (by rw [params]; exact hfit) (heap'.slowHeap balance) callers with entered | failure
      · obtain ⟨⟨afn, ablk, arest, aenv⟩, final, cost, mem', bump', slots', lists',
          afterLayout, afterFrame, trace, costBound, running, sameFn, step⟩ := entered
        dsimp only at sameFn
        subst sameFn
        have hmemO := lookupJ_own_mem ownedLookup
        have shape' := shapeJ.move heap'.arr.ready heap'.arr.ordered step.kinds
          (fun x v hx hv => by
            obtain ⟨v', w, hv', -, hd⟩ := state.den x hx
            exact ⟨w, (Option.some.inj (hv'.symm.trans hv)) ▸ hd⟩)
        have activation : CellsActivation F P pairs slow lp H addresses mem' external
            (lexd ++ entry.params) Γb Δb (Fir.bindAll entry.env entry.params ws)
            (Own.bindAll eo.env eo.params vs) owned' lexb (entry.after rest) (eo.after resto)
            eo.body (funcFirst bodies source.fn sourceFunction) function
            ⟨source.fn, ablk, arest, aenv⟩ final borrows uniqs retUniq priv .leaf [] jUniqs
            (arrUniqSetsOf F bodies borrows uniqs true)
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id []))
            (!Own.Plain.mapHasEnsureUnique bodies)
            (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns := {
          owned := state
          typed := typed
          layout := afterLayout
          frame := afterFrame
          shape := shape'
          scope := by rw [erased]; exact scope
          running := running
          noToList := fun hno => by
            rw [erased]; exact (lookupJ_hasToList (before.joinsNoToList hno) found).1
          joinsNoToList := fun hno => (lookupJ_hasToList (before.joinsNoToList hno) found).2
          uok := by rw [params, hmemO.2.1]; exact ArrayUniq.UOk.joinEntry hparamU
          uniqSetsOk := before.joinsUniqOk eo hmemO.1
          joinsUniqOk := fun je hje => by
            rcases hmemO.2.2 je hje with hmem | rfl
            · exact before.joinsUniqOk je hmem
            · exact before.joinsUniqOk eo hmemO.1
          uniqDecsOk := before.joinsDecsOk eo hmemO.1
          joinsDecsOk := fun je hje => by
            rcases hmemO.2.2 je hje with hmem | rfl
            · exact before.joinsDecsOk je hmem
            · exact before.joinsDecsOk eo hmemO.1
          projNotIn := hpnuJ _
          slotsNonArr := SlotsNonArr.empty
          user := before.user }
        have heapAfter : CellsHeapState P pairs H addresses mem' external (owned' ++ [])
            context base bump' limit regionBytes slots' lists' := by
          rw [List.append_nil]; exact (CellsHeapState.of_slowHeap step.inv).1
        have hreach : Own.Plain.ReachablePreserved H H external :=
          Own.Plain.ReachablePreserved.refl H external
        have hpriv : Own.Plain.PrivPreserved H H priv := Own.Plain.PrivPreserved.refl
        have history : HeapHistory H.size addresses H.size addresses :=
          ⟨Nat.le_refl _, fun _ _ => rfl⟩
        simp only [Fir.jumpTo, ite_eq_left length]
        rw [← erased]
        cases isCharged : entry.charged with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnext := next entry rest found isCharged eo.body erased H addresses external
            retUniq priv .leaf [] jUniqs retDun jDuns
            (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) (lexd ++ entry.params) Γb
            Δb _ _ owned' lexb _ sourceFunction function
            ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump' limit
            regionBytes slots' lists' callers sourceLookup activation heapAfter
          exact CellsResultAt.prefix trace hreach hpriv history (LiveBack.refl H) step.kinds
            (by omega) hnext
        | true =>
          simp only [↓reduceIte]
          have hcost1 : 1 ≤ cost := by
            simpa only [charged, isCharged, Bool.toNat_true] using costBound
          cases clock with
          | zero =>
            simp only [Sem.later_zero]
            exact CellsTimeoutOrHeap.star trace (fun h => by simp only [Nat.zero_div] at h; omega)
          | succ k =>
            simp only [Sem.later_succ]
            have hnext := smaller k (Nat.lt_succ_self _) (entry.after rest) eo.body H addresses
              external retUniq priv .leaf [] jUniqs retDun jDuns
              (ArrayUniq.joinEntryUniq eo.params (jUniqs.getD eo.id [])) (lexd ++ entry.params)
              Γb Δb _ _ owned' lexb _ sourceFunction function
              ⟨source.fn, ablk, arest, aenv⟩ final mem' context base bump'
              limit regionBytes slots' lists' callers sourceLookup activation heapAfter
            exact CellsResultAt.prefix trace hreach hpriv history (LiveBack.refl H) step.kinds
              (by
                have := PtrEq.div_scale_succ_le k
                  (PtrEq.ptrClockScale F (cellsArrL F).cert regionBytes)
                  (PtrEq.ptrClockScale_pos F (cellsArrL F).cert regionBytes)
                omega) hnext
      · exact CellsResultAt.of_failsHeap failure
    · simp only [Fir.jumpTo, ite_eq_right length]; trivial

end IxCC.Cfg.Rc.Proof.Array.Cells
