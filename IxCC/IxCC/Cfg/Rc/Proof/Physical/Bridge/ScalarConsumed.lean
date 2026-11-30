import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarCursor
import IxCC.Cfg.Rc.Proof.Native.FrameState
import IxCC.Cfg.Rc.Proof.Native.Fieldless

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
open IxCC IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower
open IxCC.Rt.Rc.Procs IxCC.Cfg.Rc IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Lir (Word)

theorem consume_prim_not_arr {P : Program} {layout : Layout} {x : Nat}
    {op : Lam.Prim} {args : List Fir.Arg} {actual : Cfg.Instr}
    (accepted : consume P layout (.bind x (.fir (.prim op args))) = .ok actual) :
    op.isArr = false := by
  cases op with
  | arr _ =>
    simp [consume, reserved, isReuseOp, throw, throwThe, MonadExceptOf.throw] at accepted
  | _ => rfl

theorem consume_pure {P : Program} {layout : Layout} {x : Nat} {rhs : Own.Rhs}
    (pureRhs : PureRhs rhs) {actual : Cfg.Instr}
    (accepted : consume P layout (.bind x rhs) = .ok actual) : actual = .bind x rhs := by
  match rhs, pureRhs with
  | .fir (.arg a), _ =>
    simpa [consume, reserved, isReuseOp, pure, Except.pure] using accepted.symm
  | .fir (.prim op args), _ =>
    cases op with
    | arr _ =>
      simp [consume, reserved, isReuseOp, throw, throwThe, MonadExceptOf.throw] at accepted
    | _ =>
      simpa [consume, reserved, isReuseOp, pure, Except.pure] using accepted.symm
  | .alloc c args kind, fieldless =>
    change c.fieldless = true at fieldless
    have zero : c.arity = 0 := by simpa only [Fir.CtorInfo.fieldless, beq_iff_eq] using fieldless
    exact (consume_fieldless zero accepted).2.2.2.2.2.2.2
  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

theorem tablesOf_boolsOk (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    BoolsOk (tablesOf P pairs) := by
  exact tables_boolsOk (consumed P pairs)

/-- Every pure binding accepted by the flow check is either tagged (`TaggedPure`) or on the raw
path (`RawPure`). -/
theorem pure_cases_of_flows {P : Program} {pairs : List (Nat × Cfg.Fun)} {f x : Nat} {rhs : Own.Rhs}
    (pureRhs : PureRhs rhs)
    (flows : Raw.instrOk P.raw (consumed P pairs) f (.bind x rhs) = true) :
    TaggedPure (tablesOf P pairs) f x rhs ∨ RawPure (tablesOf P pairs) f x rhs := by
  match rhs, pureRhs with
  | .fir (.arg a), _ =>
    cases hrx : P.raw.isRaw f x with
    | true =>
      have flows' : Raw.argFits (P.raw.isRaw f) true a = true := by
        simpa [Raw.instrOk, hrx] using flows
      exact .inr ⟨hrx, flows'⟩
    | false =>
      have flows' : Raw.argFits (P.raw.isRaw f) false a = true := by
        simpa [Raw.instrOk, hrx] using flows
      refine .inl ⟨hrx, ?_, fun _ _ h => by cases h⟩
      intro y hy
      cases a with
      | var z =>
        simp only [Cfg.Check.rhsVars, Cfg.Check.argVars, List.mem_singleton] at hy
        subst hy
        simpa [Raw.argFits, tablesOf_rawVar] using flows'
      | lit _ | erased => simp [Cfg.Check.rhsVars, Cfg.Check.argVars] at hy
  | .fir (.prim op as), _ =>
    cases hr : rawPrim (tablesOf P pairs) f x op as with
    | true =>
      refine .inr ⟨hr, fun hcmp => ?_⟩
      cases op <;> simp [compareOf] at hcmp
      all_goals simpa [Raw.instrOk, tablesOf_rawVar] using flows
    | false =>
      have hvars : (tablesOf P pairs).rawVar f x = false ∧
          ∀ y ∈ Cfg.Check.argVars as, (tablesOf P pairs).rawVar f y = false := by
        cases op with
        | word w o =>
          cases w with
          | w64 =>
            simp only [rawPrim, Bool.or_eq_false_iff] at hr
            exact ⟨hr.1, hasRawVar_arg_false hr.2⟩
          | w8 | w16 | w32 =>
            simp only [Raw.instrOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
              Cfg.Check.rhsVars] at flows
            exact flows
        | natBeq | natBle | natBlt =>
          simp only [Raw.instrOk, Bool.not_eq_true'] at flows
          simp only [rawPrim] at hr
          exact ⟨flows, hasRawVar_arg_false hr⟩
        | _ =>
          simp only [Raw.instrOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
            Cfg.Check.rhsVars] at flows
          exact flows
      exact .inl ⟨hvars.1, hvars.2, fun op' as' h => by cases h; exact hr⟩
  | .alloc c args kind, _ =>
    simp only [Raw.instrOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at flows
    exact .inl ⟨flows.1, flows.2, fun _ _ h => by cases h⟩
  | .fir (.call ..), impossible | .fir (.ctor ..), impossible | .fir (.proj ..), impossible
  | .proj .., impossible => exact False.elim impossible

/-- The full source map, its real bound and constructor compatibility survive
an actual consumed scalar instruction. Every code/operand receipt comes from
the cursor; the resource branch is the emitted target failure. -/
theorem frame_step {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (consuming : consumeAll P = .ok pairs) (rawChecked : Raw.rawOk P.raw (consumed P pairs) = true)
    (pow : lp.funcs[(tablesOf P pairs).natPow]? = some Procs.natPow)
    (gcd : lp.funcs[(tablesOf P pairs).natGcd]? = some Procs.natGcd)
    {addresses : AddressMap} {bound size : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : FrameState P pairs lp addresses size bound fd source target)
    (supply : bound ≤ supOf fd)
    {x : Nat} {rhs : Own.Rhs} {tail : List Cfg.Instr}
    (head : source.rest = .bind x rhs :: tail) (pureRhs : PureRhs rhs) (real : x < bound)
    {H H' : Own.Heap} {value : Own.RVal}
    (effect : Own.evalRhs .rc P.base.tables source.env H rhs = .ok (value, H'))
    (running : target.dsts = [])
    (mem : X86.Memory) (context : Word) (callers : List Lir.Frame) :
    H' = H ∧
    ((∃ charge after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) {mem, ctx := context, stack := target :: callers} charge
        {mem, ctx := context, stack := after :: callers} ∧
      FrameState P pairs lp addresses size bound fd
        {source with rest := tail, env := source.env.insert x value} after ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        FusedDone (tablesOf P pairs) fd block
          {source with rest := tail, env := source.env.insert x value}) ∨
    Sem.Fails (Lir.semStep lp) {mem, ctx := context, stack := target :: callers}) := by
  obtain ⟨actual, rest, accepted, remaining, position⟩ := before.cursor.next head
  have identical := consume_pure pureRhs accepted
  subst actual
  have sourceEffect : Own.evalRhs .rc (ownTables (tablesOf P pairs)) source.env H rhs =
      .ok (value, H') := effect
  have range := consumed_lookup_lt consuming before.lookup
  have flows : TaggedPure (tablesOf P pairs) source.fn x rhs ∨
      RawPure (tablesOf P pairs) source.fn x rhs :=
    pure_cases_of_flows pureRhs (before.cursor.instrOk head accepted rawChecked range)
  obtain ⟨same, result⟩ := cursor_step (source := {source with rest := .bind x rhs :: rest})
    (tablesOf_boolsOk P pairs) pow gcd before.lookup position
    before.words before.raws before.compatible before.bounded supply rfl pureRhs real flows
    sourceEffect mem context callers
  refine ⟨same, ?_⟩
  have initial : ({mem, ctx := context, stack := target :: callers} : Lir.State) =
      Lir.atState mem context target.fn target.label target.pos target.env callers :=
    state_eq rfl running
  rcases result with ⟨charge, after, afterRunning, trace, next, words, raws, ctors, bounded, done⟩ |
      failed
  · have final : ({mem, ctx := context, stack := after :: callers} : Lir.State) =
        Lir.atState mem context after.fn after.label after.pos after.env callers :=
      state_eq rfl afterRunning
    refine .inl ⟨charge, after, afterRunning, ?_,
      ⟨before.lookup, ⟨rest, remaining, next⟩, words, raws, bounded, ctors⟩, ?_⟩
    · rw [initial, final]
      exact trace
    · intro block blockLookup init cond a b fused empty
      have tailEmpty : tail = [] := empty
      rw [tailEmpty] at remaining
      have restEmpty : rest = [] := by simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using remaining.symm
      exact done block blockLookup init cond a b fused restEmpty
  · exact .inr (by rw [initial]; exact failed)




end IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar
