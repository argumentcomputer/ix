import IxCC.Cfg.Rc.Proof.Array.CellsCtlSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsCtlEdge
import IxCC.Cfg.Rc.Proof.Array.CellsCtlRet
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGates
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsLitSpec
import IxCC.Cfg.Rc.Proof.Array.BasicSteps
import IxCC.Cfg.Rc.Proof.NatCells.BoxGate
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt

/-! # Control results of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Proofs of the terminator specs of `CellsCtlSpecs.lean`:

* `cells_trap_result` (`TrapResultSpec`), from `CellsCursor.trap`;
* `cells_ret_result` (`RetResultSpec`), from `CellsCursor.ret`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- `consumeFunction` keeps each block at its index, with its body consumed. -/
theorem consumeFunction_blockAt {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {original actual : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets}
    {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f original uniqSets allowReuse natCells = .ok actual)
    {i : Nat} {block : Cfg.Block} (blockLookup : original.blocks[i]? = some block) :
    ∃ body, block.body.mapM (fun instr =>
        ArrayNative.consume P l L f instr uniqSets allowReuse natCells) = .ok body ∧
      actual.blocks[i]? = some { block with body } := by
  unfold ArrayNative.consumeFunction at h
  cases hb : original.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun instr =>
        ArrayNative.consume P l L f instr uniqSets allowReuse natCells)
      pure { b with body }) with
  | error e => rw [hb] at h; cases h
  | ok blocks =>
    rw [hb] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst actual
    obtain ⟨result, hr, hi⟩ := (Rt.Proof.except_mapM hb).2 blockLookup
    cases hm : block.body.mapM (fun instr =>
        ArrayNative.consume P l L f instr uniqSets allowReuse natCells) with
    | error e => rw [hm] at hr; cases hr
    | ok body =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
      subst result
      exact ⟨body, rfl, hi⟩

/-- `CellsCodeOk` of a code that is not a `case` is `CodeOk`. -/
theorem cellsCodeOk_of_nonCase {F : Fir.Program} {L : Raw.ArrLayout} {fs : Fir.Shape.FunShapes}
    {sourceEnv : Fir.Env} {c : Fir.Code} (h : CellsCodeOk F L fs sourceEnv c)
    (hne : ∀ b alts d, c ≠ .case b alts d) : Fir.Shape.CodeOk F L.cert fs c := by
  rcases h with hco | ⟨b, _, alts, d, _, heq, _⟩
  · exact hco
  · exact absurd heq (hne b alts d)

/-- The block an activation of the cell lowering is in, in the consumed function: the source
block's terminator, with its body consumed. -/
theorem CellsActivation.consumedBlock {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {S : StaticSet} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block) :
    ∃ body, block.body.mapM (fun instr =>
        ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
          (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok body ∧
      function.blocks[source.blk]? = some { block with body } := by
  obtain ⟨original, originalLookup, receipt⟩ :=
    consumeAll_fun admission.consuming before.frame.lookup
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  exact consumeFunction_blockAt receipt blockLookup

private theorem ctlFrame_rest {source : Cfg.Frame} (h : source.rest = []) :
    { source with rest := [] } = source := by
  cases source; simp_all

/-- **`.trap`** on the cells route. -/
theorem cells_trap_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat} :
    TrapResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro admission _ sourceJoins H addresses S external retUniq priv rslots slotVals jUniqs retDun
    jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source
    target memory context base bump limit regionBytes slots lists callers _ before _
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Fir.eval F clock sourceEnv sourceJoins .trap)
    _ _ _ _ _ _ _ _
  rw [Fir.eval_trap]
  obtain ⟨fd, scopeNames, params, acc, next, supply, lower, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, names, vb, rc, saved⟩ := before.layout
  have finished : source.rest = [] := by simpa only [skeleton, Cfg.Proof.spine] using cursor
  let block : Cfg.Block := { params, body := acc.reverse, term := .trap }
  have blockLookup : fd.blocks[source.blk]? = some block := by
    simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout
  obtain ⟨body, -, targetBlock⟩ := before.consumedBlock admission lookup blockLookup
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := ctlFrame_rest finished
  rw [hsrc] at position
  exact .inl ⟨0, _, .refl _,
    CellsCursor.trap before.frame.lookup targetBlock position finished rfl before.running memory
      context callers⟩

private theorem ctlCellTables_varWidth (l : Native.Layout) (L : Raw.ArrLayout)
    (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) (bounded : Src.NatMap Src.NatSet)
    (f x : Nat) :
    (NatCells.cellTables l L consumed slow bounded).varWidth f x = L.varWidth f x :=
  rfl

private theorem ctlTables_varWidth {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} :
    (cellsTablesOf F P pairs slow).varWidth f x = (cellsL F P).varWidth f x := by
  rw [cellsTablesOf_eq, ctlCellTables_varWidth]

/-- A value at a shape the layout keeps raw at width `sw` is a natural literal below `sw.size`,
given that a word-defined one is a word; one not word-defined is below `2^63`. -/
private theorem ctlRawFit {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal}
    {w : Fir.Val} {σ : Shape.Shape} {sw : Src.Width} {word : Bool}
    (hk : NatCells.keepsRaw sw σ word = true) (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hword : word = true → NatCells.WordLits.IsWord v) :
    ∃ n, v = .lit (.nat n) ∧ n < sw.size ∧ (word = false → n < 2 ^ 63) := by
  have hle : σ.le (.natLt sw.size) = true := by
    simp only [NatCells.keepsRaw, Bool.and_eq_true] at hk
    exact hk.1
  obtain ⟨n, hn, hin, hcase⟩ := ValOk_of_den_natLt_cells hden hv hle
  cases word with
  | true =>
    obtain ⟨m, -, rfl⟩ := hword rfl
    rcases hcase with h | ⟨-, l, -, -, h, -⟩
    · exact ⟨n, h, hn, fun h => by cases h⟩
    · cases h
  | false =>
    have h63 := (fit_of_keepsRaw hk hden hv n hin).2
    rcases hcase with h | ⟨hge, -⟩
    · exact ⟨n, h, hn, fun _ => h63⟩
    · unfold Own.natCellMin at hge
      omega

/-- **Where a terminator runs**: an activation at the terminator `term` of a block (no code
before it) is at the end of the consumed function's block `b` with that terminator, at a
`CellsCursor` of the frame itself; the frame's environment extends the owned one. -/
theorem CellsActivation.term_site {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {S : StaticSet} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {term : Cfg.Term}
    (hterm : ∀ (fd : Cfg.Fun) (scope : Cfg.Lower.JScope) (params : List (Fir.Var × Own.PSig))
      (acc : List Cfg.Instr) (next first slotBase : Nat),
      Cfg.Proof.Impl fd.block? source.fn scope source.blk params acc next
        (skeleton P.base.size first code F.ctors slotBase) →
      source.rest = Cfg.Proof.spine (skeleton P.base.size first code F.ctors slotBase) →
      source.rest = [] ∧ fd.blocks[source.blk]? = some { params, body := acc.reverse, term }) :
    ∃ b, function.blocks[source.blk]? = some b ∧ b.term = term ∧ source.rest = [] ∧
      CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp source target ∧
      source.fn < P.base.size ∧ EnvSub ownedEnv source.env := by
  obtain ⟨fd, scopeNames, params, acc, next, first, lower, slotBase, lookup, range, layout, cursor,
    sub, -⟩ := before.layout
  obtain ⟨finished, blockLookup⟩ := hterm fd scopeNames params acc next first slotBase layout cursor
  obtain ⟨body, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  rw [ctlFrame_rest finished] at position
  exact ⟨_, consumedBlock, rfl, finished, position, by simpa only [programSize] using range, sub⟩

/-- **The model side of `.ret arg`**: the argument's owned value and its source value, which
denote each other; the value is the only root left (balanced, the heap relation at `[value]`); it
is no private cell, unique (deep-unique) when the signature says so, and it has the certified
result shape and its representation there. -/
theorem CellsActivation.ret_value {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {S : StaticSet} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.ret arg) bound function source target borrows
      uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists S) :
    ∃ value logical, Own.evalArg ownedEnv arg = some value ∧
      Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      CellsHeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists S ∧
      (∀ k, priv k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0) ∧
      Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        ((cellsL F P).cert.fn source.fn).ret logical ∧
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
        ((cellsL F P).cert.fn source.fn).ret value := by
  obtain ⟨hretU, Γ', ht, hcl⟩ := Own.Plain.checkCode_ret before.typed
  have hretD := Own.Plain.checkCode_ret_dun before.typed
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv ht
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.counts)
  have havArg : ∀ y, arg = .var y → Γ.avail y = true := by
    intro y hy; subst hy
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
  have retNoPriv : ∀ k, priv k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y => exact before.owned.privNoVar k hk y (havArg y rfl) ownValue
  have uniqRet : retUniq = true →
      Own.Plain.UniqVal F.ctors H external [value] value strictCtor0 := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have dunRet : retDun = true →
      Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0 := by
    intro hrd
    cases arg with
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at ownValue; subst ownValue
      exact ⟨trivial, fun _ hr =>
        False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | var y =>
      obtain ⟨u', hu', hdu⟩ := before.owned.dunOk y (hretD hrd y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hdu.1.sameRefs (fun k => by simpa using refs k)
  have heap' : CellsHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists S :=
    ⟨⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready, heap.arr.ordered,
      heap.arr.compatible, heap.arr.extent⟩, heap.statics, heap.home, heap.packed⟩
  have hparts := arrLayoutOk_parts admission.arrLayoutOk
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := by
    simp only [cellsL, NatCells.cellsLayout]
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | ret hargOk =>
  have hretValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).ret logical := by
    rw [← href.retEq]
    exact Fir.Proof.Shape.argSound henvFs hargOk sourceValue
  have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
      hparts.allBoxedOk
  exact ⟨value, logical, ownValue, sourceValue, den, balance, heap', retNoPriv, uniqRet, dunRet,
    hretValOk, href.flowOkRep_sound_rep hbox
      (by rw [← href.retEq]; exact ShapeLeRep.of_le (argOk_le hargOk))
      before.shape.codeFlows (cellsShape_arg_valRepOk before.shape ownValue havArg)⟩

/-- **The returned operand fits the function's result position** (`ArgFit`): a raw result is a
natural below its width (the layout keeps the result raw only at a shape that bounds it, a
word-defined result being a word); a tagged result read from a raw 64-bit register is below
`2^63` (the register is not word-defined, by the word-boxing check of the terminator). -/
theorem cells_ret_fit {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow}
    (facts : CellsFunFacts F bodies P pairs slow) {f : Nat} {function : Cfg.Fun}
    {b : Cfg.Block} {arg : Fir.Arg} (hterm : b.term = .ret arg)
    (box : NatCells.BoxTermOk (cellsTablesOf F P pairs slow).toRawTables (cellsW F P) f function
      b.term)
    (range : f < P.base.size) {H : Own.Heap true} {value : Own.RVal} {logical : Fir.Val}
    (den : Own.Proof.Den H value logical) {sourceEnv : Fir.Env}
    (envOk : Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f)
      sourceEnv)
    (sourceValue : Fir.Arg.eval sourceEnv arg = some logical)
    (retValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc ((cellsL F P).cert.fn f).ret
      logical)
    (wordRet : (cellsW F P).ret f = true → NatCells.WordLits.IsWord value) :
    ArgFit (cellsTablesOf F P pairs slow) f ((cellsTablesOf F P pairs slow).retWidth f) arg
      value := by
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := by
    simp only [cellsL, NatCells.cellsLayout]
  have hretW : (cellsTablesOf F P pairs slow).retWidth f = (cellsL F P).retWidth f :=
    facts.retWidth f range
  rw [hretW]
  cases hrw : (cellsL F P).retWidth f with
  | some sw =>
    have hk : NatCells.keepsRaw sw ((cellsL F P).cert.fn f).ret ((cellsW F P).ret f) = true :=
      (congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw sw (c.fn f).ret
        ((cellsW F P).ret f) = true) hcert).mpr (facts.keepsRet f sw hrw)
    obtain ⟨n, rfl, hn, -⟩ := ctlRawFit hk den retValOk wordRet
    exact ⟨n, rfl, hn⟩
  | none =>
    intro y hy hw n hv
    subst hy
    have hw' : (cellsL F P).varWidth f y = some .w64 := by
      rw [ctlTables_varWidth] at hw; exact hw
    have hnotW : (cellsW F P).mem f y = false := by
      have hbox := box.2
      rw [hterm] at hbox
      have hnone : (cellsTablesOf F P pairs slow).toRawTables.retWidth f = none := by
        rw [← hrw, ← hretW]
      cases hm : (cellsW F P).mem f y with
      | false => rfl
      | true => exact absurd ⟨y, rfl, hm⟩ (hbox hnone)
    have hk : NatCells.keepsRaw .w64 (((cellsL F P).cert.fn f).var y)
        ((cellsW F P).mem f y) = true :=
      (congrArg (fun c : Fir.Shape.ShapeCert => NatCells.keepsRaw .w64 ((c.fn f).var y)
        ((cellsW F P).mem f y) = true) hcert).mpr (facts.keepsVar f y .w64 hw')
    obtain ⟨m, hm, -, h63⟩ := ctlRawFit hk den (envOk y logical sourceValue)
      (fun h => by rw [hnotW] at h; cases h)
    subst hv
    cases hm
    exact h63 hnotW

/-- **The returned state of a `ret` step**: the heap and address map are the activation's, the
memory and static set those after the result's coercion (`SlowStep`), the result word in the
function's result position. -/
def cellsReturnedOfStep {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap true} {retW : Option Src.Width} {retWord : Bool}
    {cert : Fir.Shape.ShapeCert} {σ : Shape.Shape}
    {addresses : AddressMap} {memory mem' : X86.Memory} {S S' : StaticSet}
    {external ext0 : Nat → Nat} {context base bump0 bump' limit : Lir.Word}
    {regionBytes : Nat} {slots0 slots' : List Slot}
    {lists0 lists' : Nat → List Lir.Word} {logical : Fir.Val} {ctors : List Lam.CtorInfo}
    {retUniq : Bool} {priv : Nat → Prop} {strictCtor0 retDun : Bool} {value : Own.RVal}
    {word : Lir.Word} {after : Lir.Frame}
    (den : Own.Proof.Den H value logical) (balance : Balance H external [value])
    (step : SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory S H addresses mem'
      (Own.Rc.holdRoots external [value]) context base bump' limit regionBytes slots' lists' S')
    (hslot : CellSlot addresses S' retW value word)
    (ret : Rt.Proof.RetAt lp after word)
    (wordRet : retWord = true → NatCells.WordLits.IsWord value)
    (compatible : ArrValueCtorOk (arrTablesOf P pairs) value)
    (retNoPriv : ∀ k, priv k → value ≠ .loc k)
    (uniqRet : retUniq = true → Own.Plain.UniqVal ctors H external [value] value strictCtor0)
    (dunRet : retDun = true → Own.Plain.DeepUniqVal ctors H external [value] value strictCtor0)
    (retValOk : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical)
    (ready : UnifiedAllocatorReady H addresses memory ext0 context base bump0 limit slots0 lists0)
    (ordered : Own.Rc.HeapOk H)
    (retRepOk : RawW.ValRepOk cert (arrRepModel H addresses memory) σ value) :
    CellsReturned P pairs lp H addresses memory S external context base limit regionBytes logical
      ctors retUniq priv retW retWord (cert, σ) strictCtor0 retDun where
  heap := H
  addresses := addresses
  memory := mem'
  statics := S'
  bump := bump'
  slots := slots'
  lists := lists'
  frame := after
  value := value
  word := word
  den := den
  balance := balance
  state := (CellsHeapState.of_slowHeap step.inv).1
  grown := step.statics
  terminator := ret
  represented := hslot
  wordRet := wordRet
  bounded := Own.Plain.den_bounded den
  compatible := compatible
  preserved := fun _ _ _ h => h
  reachable := Own.Plain.ReachablePreserved.refl H external
  history := ⟨Nat.le_refl _, fun _ _ => rfl⟩
  privPreserved := Own.Plain.PrivPreserved.refl
  retNoPriv := retNoPriv
  uniqRet := uniqRet
  dunRet := dunRet
  liveBack := LiveBack.refl H
  arrKinds := step.kinds
  retValOk := retValOk
  retRepOk := ValRepOk_preserve ready ordered step.kinds (fun _ r _ _ _ h => ⟨r, h⟩) retRepOk
    ⟨logical, den⟩ (Own.Plain.den_bounded den)

/-- **What the `ret` step reads of the returned operand**: its constructor facts, that it is a
word when the function's result is word-defined, and that it fits the result position. -/
theorem CellsActivation.ret_operand {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow}
    {lp : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {S : StaticSet} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun}
    (facts : CellsFunFacts F bodies P pairs slow)
    (before : CellsActivation F P pairs slow lp H addresses memory S external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    {b : Cfg.Block} (consumedBlock : function.blocks[source.blk]? = some b) {arg : Fir.Arg}
    (hb : b.term = .ret arg) (nativeRange : source.fn < P.base.size) {value : Own.RVal}
    {logical : Fir.Val} (frameValue : Own.evalArg source.env arg = some value)
    (den : Own.Proof.Den H value logical) (sourceValue : Fir.Arg.eval sourceEnv arg = some logical)
    (retValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).ret logical) :
    ArrValueCtorOk (arrTablesOf P pairs) value ∧
      ((cellsW F P).ret source.fn = true → NatCells.WordLits.IsWord value) ∧
      ArgFit (cellsTablesOf F P pairs slow) source.fn
        ((cellsTablesOf F P pairs slow).retWidth source.fn) arg value := by
  have blockMem : b ∈ function.blocks := List.mem_of_getElem? consumedBlock
  have argLive : Rt.Proof.LiveArg
      (Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function) arg :=
    fused_term_live consumedBlock (args := [arg]) (fun x member => by
      simp only [Rt.Proof.otherUses, List.mem_append]
      exact .inr (by simpa [hb, Cfg.Check.termVars] using Rt.Proof.argVars_of_mem member))
      arg (by simp)
  have compatible : ArrValueCtorOk (arrTablesOf P pairs) value := by
    cases arg with
    | var y => exact before.frame.compatible y value frameValue (argLive y rfl)
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at frameValue; subst frameValue; trivial
  have wordRet : (cellsW F P).ret source.fn = true → NatCells.WordLits.IsWord value :=
    fun hw => NatCells.WordLits.wordArg_word before.frame.env.wl
      ((facts.funOk source.fn function nativeRange before.frame.lookup).ret _ blockMem arg hb hw)
      frameValue
  exact ⟨compatible, wordRet, cells_ret_fit facts hb
    (facts.boxTerm source.fn function sourceFunction nativeRange before.frame.lookup sourceLookup _
      blockMem) nativeRange den before.shape.envOk sourceValue retValOk wordRet⟩

/-- **A returned run**: a run to a `ret` of the result word, with the returned state of
`cellsReturnedOfStep`, is the `CellsResultAt` of a source answer. -/
theorem cellsResultAt_of_ret {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap true} {retW : Option Src.Width} {retWord : Bool}
    {cert : Fir.Shape.ShapeCert} {σ : Shape.Shape}
    {addresses : AddressMap} {memory mem' : X86.Memory} {S S' : StaticSet}
    {external ext0 : Nat → Nat} {context base bump0 bump' limit : Lir.Word}
    {regionBytes clock cost : Nat} {slots0 slots' : List Slot}
    {lists0 lists' : Nat → List Lir.Word} {logical : Fir.Val} {ctors : List Lam.CtorInfo}
    {retUniq : Bool} {priv : Nat → Prop} {strictCtor0 retDun : Bool} {value : Own.RVal}
    {word : Lir.Word} {after target : Lir.Frame} {callers : List Lir.Frame}
    {slotW : Option Src.Width}
    {result : Sem.Result Fir.Val} (hres : result = .ok logical) (hW : slotW = retW)
    (den : Own.Proof.Den H value logical) (balance : Balance H external [value])
    (step : SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory S H addresses mem'
      (Own.Rc.holdRoots external [value]) context base bump' limit regionBytes slots' lists' S')
    (hslot : CellSlot addresses S' slotW value word)
    (ret : Rt.Proof.RetAt lp after word)
    (trace : Sem.Star (Lir.semStep lp) { mem := memory, ctx := context, stack := target :: callers }
      cost { mem := mem', ctx := context, stack := after :: callers })
    (wordRet : retWord = true → NatCells.WordLits.IsWord value)
    (compatible : ArrValueCtorOk (arrTablesOf P pairs) value)
    (retNoPriv : ∀ k, priv k → value ≠ .loc k)
    (uniqRet : retUniq = true → Own.Plain.UniqVal ctors H external [value] value strictCtor0)
    (dunRet : retDun = true → Own.Plain.DeepUniqVal ctors H external [value] value strictCtor0)
    (retValOk : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical)
    (ready : UnifiedAllocatorReady H addresses memory ext0 context base bump0 limit slots0 lists0)
    (ordered : Own.Rc.HeapOk H)
    (retRepOk : RawW.ValRepOk cert (arrRepModel H addresses memory) σ value) :
    CellsResultAt P pairs lp H addresses memory S external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers result ctors retUniq
      priv retW retWord (cert, σ) strictCtor0 retDun := by
  subst hres hW
  exact .inl ⟨cellsReturnedOfStep den balance step hslot ret wordRet compatible retNoPriv uniqRet
    dunRet retValOk ready ordered retRepOk, cost, trace⟩

/-- **`.ret arg`** on the cells route: the argument is coerced to the function's result position
and returned (`CellsCursor.ret`), or the run stops with heap exhaustion. -/
theorem cells_ret_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}
    (facts : CellsFunFacts F bodies P pairs slow) :
    RetResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro admission prog sourceJoins arg H addresses S external retUniq priv rslots slotVals jUniqs
    retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
    source target memory context base bump limit regionBytes slots lists callers sourceLookup
    before heap
  obtain ⟨value, logical, ownValue, sourceValue, den, balance, heap', retNoPriv, uniqRet, dunRet,
    hretValOk, hretRepOk0⟩ := before.ret_value admission heap
  obtain ⟨b, consumedBlock, hb, finished, position, nativeRange, sub⟩ :=
    before.term_site admission (term := .ret arg)
      (fun _ _ _ _ _ _ _ layout cursor =>
        ⟨by simpa only [skeleton, Cfg.Proof.spine] using cursor,
          by simpa only [skeleton, Cfg.Proof.Impl, Cfg.Fun.block?] using layout⟩)
  have frameValue := Cfg.Proof.evalArg_sub sub ownValue
  obtain ⟨compatible, wordRet, hfit1⟩ := before.ret_operand facts sourceLookup consumedBlock hb
    nativeRange frameValue den sourceValue hretValOk
  obtain ⟨t, hleaf, hfns⟩ := prog.leaf
  rcases CellsCursor.ret before.frame.lookup consumedBlock position finished hb
      (natLitSpec_of_fns hfns (ArrBodyCtorOk (arrTablesOf P pairs))) hleaf before.frame.env
      (facts.immT source.fn function before.frame.lookup)
      (facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup)
      frameValue (.cons hfit1 (.nil _)) (heap'.slowHeap balance) before.running callers with
    ⟨cost, after, word, mem', bump', slots', lists', S', trace, hslot, ret, step⟩ | failure
  · have hres : Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.ret arg)) =
        .ok logical := by
      simp only [Own.Plain.eraseCode, Fir.eval_ret, sourceValue, Sem.Result.ofOption]
    exact cellsResultAt_of_ret hres (facts.retWidth source.fn nativeRange) den balance step hslot
      ret trace wordRet compatible retNoPriv uniqRet dunRet hretValOk heap'.arr.ready
      heap'.arr.ordered hretRepOk0
  · exact CellsResultAt.of_failsHeap failure

end IxCC.Cfg.Rc.Proof.Array.Cells
