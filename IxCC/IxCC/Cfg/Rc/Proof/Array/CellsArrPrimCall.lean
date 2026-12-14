import IxCC.Cfg.Rc.Proof.Array.CellsStepArrPrim
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # The procedure of an array primitive on the cells route (`IxCC.Cfg.Rc.Proof.Array.Cells`)

What the caller of a consumed array primitive knows of the procedure it calls (the static-kind
wrapper, the count-free `set`/`push`, or `ofLimbs`), as the `ProcOutcome` premise of
`CellsCursor.step_arrPrim`: the procedure's return with the facts `ArrPrimPost`, a trap, or a
stop with heap exhaustion. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Rt IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap Slot)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **The facts of an array procedure's return** of `resW` in `mem'`, called from `mem₁` with
the reserved slots `slots₁`: the allocator invariant at the evaluator's heap `H'` and external
counts `ext'`, the result's word at the operation's return width, the old cells' addresses and
array kinds kept, the result's array kind, and the memory's permissions unchanged. -/
def ArrPrimPost (k : ElemKind) (op : Src.ArrOp) (H H' : Own.Heap true) (res : Own.RVal)
    (addresses : AddressMap) (ext' : Nat → Nat) (context base limit : Word) (mem₁ : Memory)
    (slots₁ : List Slot) (resW : Word) (mem' : Memory) (addresses' : AddressMap) : Prop :=
  ∃ (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word),
    UnifiedAllocatorReady H' addresses' mem' ext' context base bump' limit slots' lists' ∧
    ReservedKept slots₁ slots' ∧
    ArrResRel addresses' (arrOpRetWidth k op) res resW ∧
    (∀ l, l < H.size → addresses' l = addresses l) ∧
    ArrKindsPreserved H H' addresses addresses' mem₁ mem' ∧
    ArrResKindOk op k addresses' mem' res ∧
    mem'.readable = mem₁.readable ∧
    mem'.writable = mem₁.writable

/-- The facts of an array procedure's return at some address map (`ArrPrimPost`). -/
def ArrPrimRet (k : ElemKind) (op : Src.ArrOp) (H H' : Own.Heap true) (res : Own.RVal)
    (addresses : AddressMap) (ext' : Nat → Nat) (context base limit : Word) (mem₁ : Memory)
    (slots₁ : List Slot) (resW : Word) (mem' : Memory) : Prop :=
  ∃ addresses' : AddressMap,
    ArrPrimPost k op H H' res addresses ext' context base limit mem₁ slots₁ resW mem' addresses'

/-- **The outcome of an array wrapper as a `ProcOutcomeOk`.** When every element of a packed
64-bit `toList` operand is below `2^63` (`hbelow`), the wrapper's resource stop is heap
exhaustion (`ArrStopOk.eq_heap`). -/
theorem ProcOutcomeOk.of_arrCall {lp : Lir.Program} {fn : Lir.FunId} {entryEnv : Lir.Env}
    {k : ElemKind} {op : Src.ArrOp} {H H' : Own.Heap true} {res : Own.RVal}
    {addresses : AddressMap} {mem : Memory} {ext' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {vs : List Own.RVal}
    (h : ArrCallOutcomeK lp fn entryEnv k op H H' res addresses mem ext' context base bump limit
      slots vs)
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ProcOutcomeOk lp fn entryEnv mem context
      (ArrPrimRet k op H H' res addresses ext' context base limit mem slots) := by
  rcases h with ⟨resW, mem', bump', addresses', slots', lists', c, hret, hready, hkept, hrel,
    haddr, hkinds, hkind, hr, hw⟩ | ⟨r, hok, hstop⟩
  · exact .inl ⟨c, resW, mem', hret, addresses', bump', slots', lists', hready, hkept, hrel,
      haddr, hkinds, hkind, hr, hw⟩
  · have hr := hok.eq_heap hbelow
    subst hr
    exact .inr hstop

/-- **The outcome of an array wrapper as a `ProcOutcome`.** When every element of a packed 64-bit
`toList` operand is below `2^63` (`hbelow`), the wrapper's resource stop is heap exhaustion
(`ArrStopOk.eq_heap`). -/
theorem ProcOutcome.of_arrCall {lp : Lir.Program} {fn : Lir.FunId} {entryEnv : Lir.Env}
    {k : ElemKind} {op : Src.ArrOp} {H H' : Own.Heap true} {res : Own.RVal}
    {addresses : AddressMap} {mem : Memory} {ext' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {vs : List Own.RVal}
    (h : ArrCallOutcomeK lp fn entryEnv k op H H' res addresses mem ext' context base bump limit
      slots vs)
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ProcOutcome lp fn entryEnv mem context
      (ArrPrimRet k op H H' res addresses ext' context base limit mem slots) := by
  rcases ProcOutcomeOk.of_arrCall h hbelow with hok | hheap
  · exact .inl hok
  · exact .inr (.inr hheap)

/-- **A trapping array procedure as a `ProcOutcome`.** -/
theorem ProcOutcome.of_trap {lp : Lir.Program} {fn : Lir.FunId} {entryEnv : Lir.Env}
    {mem : Memory} {context : Word} {Post : Word → Memory → Prop}
    (h : ArrTrapOutcome lp fn entryEnv mem context) :
    ProcOutcome lp fn entryEnv mem context Post :=
  .inr (.inl h)

/-- **The operands' words as the wrapper reads them**: a cell word at a tagged position is the
value's word. -/
theorem cellSlots_slotsRelW {addresses : AddressMap}
    {ws : List (Option Src.Width)} {vs : List Own.RVal} {words : List Word}
    (h : CellSlots addresses ws vs words) : SlotsRelW addresses ws vs words := by
  induction h with
  | nil ws => exact .nil ws
  | @cons ws v vs w wds hv _ ih =>
    refine .cons ?_ ih
    cases hw : ws.headD none with
    | none => simp only [hw] at hv ⊢; exact hv
    | some sw => simp only [hw] at hv ⊢; exact hv

/-- **The wrapper's argument relation** from the operands' words at the widths the cell tables
give the callee (`arrExpectedParamWidths`). -/
theorem arrArgsRel_of_expected {addresses : AddressMap} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal} {words : List Word}
    (hlen : vs.length = (arrOpParamWidths k op).length)
    (h : SlotsRelW addresses (arrExpectedParamWidths k op) vs words) :
    ArrArgsRel addresses (arrOpParamWidths k op) vs words := by
  cases k with
  | boxed =>
    exact arrArgsRel_of_slotsRelW_nil (by cases op <;> simp [arrOpParamWidths]) hlen h
  | packed pw =>
    cases op with
    | empty | size | toLimbs | ofLimbs =>
      exact arrArgsRel_of_slotsRelW_nil (by simp [arrOpParamWidths]) hlen h
    | _ => exact arrArgsRel_of_slotsRelW_mapped hlen h

/-- **The static-kind wrapper of `(k, op)` as a `ProcOutcome`** (`arr_wrapper_specN`), from the
heap state after the operands' coercion. A run that `evalArr` gives a result returns it or stops
with heap exhaustion; a run that `evalArr` traps traps. -/
theorem arrPrim_call_wrapper {lp : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk lp t wrapId ll) (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {k : ElemKind} {op : Src.ArrOp} {callee : Lir.FunId} (hcid : wrapId k op = some callee)
    (hsup : routeArrOp k op = true) (htoListPin : op = .toList → lc.isSome = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses (arrOpParamWidths k op) vs words)
    (hkIn : ArrInputsKindOk H lc addresses mem k op vs)
    (hev : Own.Plain.evalArr H op vs lc = .ok (res, H') ∨ Own.Plain.evalArr H op vs lc = .trap)
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcome lp callee entryEnv mem context
        (ArrPrimRet k op H H' res addresses (arrNextExternal ext op vs res) context base limit
          mem slots) := by
  obtain ⟨fn, wObj, hid, hfn, hokArm, htrapArm⟩ :=
    arr_wrapper_specN hok hll hlc hsup htoListPin ready ordered hc0 hcons hdup hbnd hargs hkIn
  rw [hcid, Option.some.injEq] at hid
  subst hid
  rcases hev with hev | hev
  · obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
    exact ⟨wObj, entryEnv, hfn, hbind, ProcOutcome.of_arrCall hout hbelow⟩
  · obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
    exact ⟨wObj, entryEnv, hfn, hbind, ProcOutcome.of_trap hout⟩

/-- **The count-free `set` of a uniquely held array as a `ProcOutcome`**
(`arr_wrapSetUniq_spec`). -/
theorem arrPrim_call_setUniq {lp : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk lp t wrapId ll) {k : ElemKind} {callee : Lir.FunId}
    (hfn : lp.funcs[callee]? = some (ArrayUniq.wrapSetUniqFunc t.boxed.ops.dec k))
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig .set).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses (arrOpParamWidths k .set) vs words)
    (hkIn : ArrInputsKindOk H none addresses mem k .set vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H .set vs lc = .ok (res, H') ∨
      Own.Plain.evalArr H .set vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcome lp callee entryEnv mem context
        (ArrPrimRet k .set H H' res addresses (arrNextExternal ext .set vs res) context base
          limit mem slots) := by
  obtain ⟨wObj, hfnW, hokArm, htrapArm⟩ := arr_wrapSetUniq_spec (lc := lc) hok hfn ready ordered
    hc0 hcons hdup hbnd hargs hkIn huniqA
  rcases hev with hev | hev
  · obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcome.of_arrCall hout (fun h => by cases h)⟩
  · obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcome.of_trap hout⟩

/-- **The count-free `push` onto a uniquely held packed array as a `ProcOutcome`**
(`arr_wrapPushUniq_spec`). -/
theorem arrPrim_call_pushUniq {lp : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk lp t wrapId ll) {pw : X86.Width} {pushFn callee : Lir.FunId}
    (hpu : lp.funcs[pushFn]? = some (Ops.pushUniq (t.packed pw).ops (.packed pw)))
    (hfn : lp.funcs[callee]? = some (wrapPushUniqRawK (t.forKind (.packed pw)) (.packed pw) pushFn))
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig .push).args vs) ≤
      ext k')
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed pw) .push) vs words)
    (hkIn : ArrInputsKindOk H none addresses mem (.packed pw) .push vs)
    (huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H .push vs lc = .ok (res, H') ∨
      Own.Plain.evalArr H .push vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcome lp callee entryEnv mem context
        (ArrPrimRet (.packed pw) .push H H' res addresses (arrNextExternal ext .push vs res)
          context base limit mem slots) := by
  obtain ⟨wObj, hfnW, hokArm, htrapArm⟩ := arr_wrapPushUniq_spec (lc := lc) hok hpu hfn ready
    ordered hc0 hcons hargs hkIn huniqA
  rcases hev with hev | hev
  · obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcome.of_arrCall hout (fun h => by cases h)⟩
  · obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcome.of_trap hout⟩

/-- `ofLimbs` does not trap. -/
theorem evalArr_ofLimbs_ne_trap {H : Own.Heap true} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} : Own.Plain.evalArr H .ofLimbs vs lc ≠ .trap := by
  have hofOpt : ∀ {α : Type} {o : Option α}, Sem.Result.ofOption o ≠ .trap := by
    intro α o; cases o <;> simp [Sem.Result.ofOption]
  intro he
  unfold Own.Plain.evalArr at he
  cases hop : Src.ArrOp.ofLimbs.eval (Own.pmodel H lc) (vs.map .val) with
  | trap => exact absurd (Src.ArrOp.eval_trap hop) (by decide)
  | stuck | timeout | resource _ => simp [hop] at he
  | ok pv =>
    simp only [hop] at he
    cases pv with
    | val u => exact hofOpt he
    | arr ps | list ps =>
      match vs, hop with
      | [a], hop =>
        simp only [List.map, Src.ArrOp.eval] at hop
        split at hop <;> (try split at hop) <;> simp [Own.pmodel] at hop
      | [], hop | _ :: _ :: _, hop => simp [Src.ArrOp.eval] at hop

/-- **`ofLimbs` as a `ProcOutcome`** (`wrapOfLimbsK_spec`): the result is owned, so the external
counts gain its reference. -/
theorem arrPrim_call_ofLimbs {lp : Lir.Program} {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hok : ArrWrapperOk lp t wrapId ll) {callee : Lir.FunId}
    (hfn : lp.funcs[callee]? = some (wrapOfLimbs (t.forKind (.packed .w64))))
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hargs : ArrArgsRel addresses (arrOpParamWidths (.packed .w64) .ofLimbs) vs words)
    (hkIn : ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (hev : Own.Plain.evalArr H .ofLimbs vs lc = .ok (res, H') ∨
      Own.Plain.evalArr H .ofLimbs vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcome lp callee entryEnv mem context
        (ArrPrimRet (.packed .w64) .ofLimbs H H' res addresses
          (fun k => ext k + Own.Rc.refsIn k [res]) context base limit mem slots) := by
  rcases hev with hev | hev
  · rw [evalArr_lc_irrel (by decide) (by decide)] at hev
    obtain ⟨w0, rfl, hout⟩ := wrapOfLimbsK_spec hok hfn ready ordered hc0 hargs hkIn hev
    exact ⟨_, env1 w0, hfn, rfl, ProcOutcome.of_arrCall hout (fun h => by cases h)⟩
  · exact absurd hev evalArr_ofLimbs_ne_trap

/-- The external counts after `ofLimbs` gain the result's reference: its operand is read. -/
theorem arrNextExternal_ofLimbs (ext : Nat → Nat) (vs : List Own.RVal) (res : Own.RVal) :
    arrNextExternal ext .ofLimbs vs res = fun k => ext k + Own.Rc.refsIn k [res] := by
  funext k
  rcases vs with _ | ⟨a, vs⟩ <;>
    simp [arrNextExternal, arrResTokens, Own.Plain.arrSig, Own.Plain.consumedVals, Own.Rc.refsIn]

/-- **`consume` of an array primitive in the cells mode**: a call of the count-free `set`, the
count-free `push`, or the static-kind procedure of `(k, op)` (with `ofLimbs` resolved). -/
theorem cellsConsume_arrPrim {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x : Nat}
    {op : Src.ArrOp} {args : List Fir.Arg} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (hc : ArrayNative.consume P l L f (.bind x (.fir (.prim (.arr op) args))) uniqSets allowReuse
      true = .ok out) :
    ∃ callee,
      (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee ∧
      args.length = op.arity ∧ out = .bind x (.fir (.call callee args)) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true,
    ↓reduceIte] at hc
  cases hcid : (if op == .set && uniqSets.isUniqSet f x then
      some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
    else if op == .push && ArrayNative.staticPush L uniqSets f x args then
      ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
    else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) with
  | none =>
    simp only [hcid, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hc
    cases hc
  | some callee =>
    simp only [hcid] at hc
    by_cases har : (args.length == op.arity) = true
    · simp only [har, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      exact ⟨callee, rfl, beq_iff_eq.mp har, hc.symm⟩
    · simp [har, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

/-- **The procedure a consumed array primitive calls, as a `ProcOutcome`**: the count-free `set`
or `push` of a uniquely held array, `ofLimbs`, or the static-kind wrapper of `(k, op)`, read off
the runtime procedures (`hrun`), the wrappers (`hwrap`) and `ofLimbs` (`hofl`) of `lp`. -/
theorem arrPrim_call {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    (hofl : lp.funcs[ArrayNative.ofLimbsId l]? =
      some (wrapOfLimbs ((ArrayNative.staticFns l).forKind (.packed .w64))))
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op) vs words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .ok (res, H') ∨ Own.Plain.evalArr H op vs lc = .trap)
    (hbelow : op = .toList → ArrayNative.arrOpKind L f x op args true = .packed .w64 →
      ∀ a qs, vs = [a] → a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcome lp callee entryEnv mem context
        (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
          (arrNextExternal ext op vs res) context base limit mem slots) := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
    subst hopS hcid
    exact arrPrim_call_setUniq hwrap (hrun.wrapSetUniq _) ready ordered hc0 hcons hdup hbnd hargs
      (by cases vs <;> exact hkIn) (huniqA (.inl hu)) hev
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush L uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    subst hopP
    generalize hk : ArrayNative.arrOpKind L f x .push args true = k at hcid hargs hkIn ⊢
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      cases pw <;>
        exact arrPrim_call_pushUniq hwrap (hrun.opsPushUniq _) (hrun.wrapPushUniq _) ready
          ordered hc0 hcons hargs (by cases vs <;> exact hkIn) (huniqA (.inr hp)) hev
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hol : op = .ofLimbs
  · subst hol
    generalize hk : ArrayNative.arrOpKind L f x .ofLimbs args true = k at hcid hargs ⊢
    have hkw : k = .packed .w64 ∧ callee = ArrayNative.ofLimbsId l := by
      revert hcid
      cases k with
      | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
      | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, eq_comm]
    obtain ⟨rfl, rfl⟩ := hkw
    rw [arrNextExternal_ofLimbs]
    exact arrPrim_call_ofLimbs hwrap hofl ready ordered hc0 hargs (hkInL rfl) hev
  · exact arrPrim_call_wrapper hwrap hll hlc hcid (hsup hol) htoListPin ready ordered hc0 hcons
      hdup hbnd hargs hkIn hev hbelow

/-- **The non-trapping procedure a consumed array primitive calls** (`evalArr = .ok`), returning
`ProcOutcomeOk` (returns with `ArrPrimRet` or stops with heap exhaustion; no trap arm). -/
theorem arrPrim_call_ok {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    (hofl : lp.funcs[ArrayNative.ofLimbsId l]? =
      some (wrapOfLimbs ((ArrayNative.staticFns l).forKind (.packed .w64))))
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word} {res : Own.RVal}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op) vs words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (hkInL : op = .ofLimbs → ∀ l, Own.RVal.loc l ∈ vs → LiveArrKind addresses mem l (.packed .w64))
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .ok (res, H'))
    (hbelow : op = .toList → ArrayNative.arrOpKind L f x op args true = .packed .w64 →
      ∀ a qs, vs = [a] → a.asArr H = some qs → ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ProcOutcomeOk lp callee entryEnv mem context
        (ArrPrimRet (ArrayNative.arrOpKind L f x op args true) op H H' res addresses
          (arrNextExternal ext op vs res) context base limit mem slots) := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
    subst hopS hcid
    obtain ⟨wObj, hfnW, hokArm, -⟩ := arr_wrapSetUniq_spec (lc := lc) hwrap (hrun.wrapSetUniq _)
      ready ordered hc0 hcons hdup hbnd hargs (by cases vs <;> exact hkIn) (huniqA (.inl hu))
    obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcomeOk.of_arrCall hout (fun h => by cases h)⟩
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush L uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    subst hopP
    generalize hk : ArrayNative.arrOpKind L f x .push args true = k at hcid hargs hkIn ⊢
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      cases pw with
      | w8 | w16 | w32 | w64 =>
        obtain ⟨wObj, hfnW, hokArm, -⟩ := arr_wrapPushUniq_spec (lc := lc) hwrap
          (hrun.opsPushUniq _) (hrun.wrapPushUniq _) ready ordered hc0 hcons hargs
          (by cases vs <;> exact hkIn) (huniqA (.inr hp))
        obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
        exact ⟨wObj, entryEnv, hfnW, hbind, ProcOutcomeOk.of_arrCall hout (fun h => by cases h)⟩
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hol : op = .ofLimbs
  · subst hol
    generalize hk : ArrayNative.arrOpKind L f x .ofLimbs args true = k at hcid hargs ⊢
    have hkw : k = .packed .w64 ∧ callee = ArrayNative.ofLimbsId l := by
      revert hcid
      cases k with
      | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
      | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, eq_comm]
    obtain ⟨rfl, rfl⟩ := hkw
    rw [arrNextExternal_ofLimbs]
    rw [evalArr_lc_irrel (by decide) (by decide)] at hev
    obtain ⟨w0, rfl, hout⟩ := wrapOfLimbsK_spec hwrap hofl ready ordered hc0 hargs (hkInL rfl) hev
    exact ⟨_, env1 w0, hofl, rfl, ProcOutcomeOk.of_arrCall hout (fun h => by cases h)⟩
  · obtain ⟨fn, wObj, hid, hfn, hokArm, -⟩ :=
      arr_wrapper_specN hwrap hll hlc (hsup hol) htoListPin ready ordered hc0 hcons hdup hbnd
        hargs hkIn
    rw [hcid, Option.some.injEq] at hid
    subst hid
    obtain ⟨entryEnv, hbind, hout⟩ := hokArm hev
    exact ⟨wObj, entryEnv, hfn, hbind, ProcOutcomeOk.of_arrCall hout hbelow⟩

/-- **The trapping procedure a consumed array primitive calls** (`evalArr = .trap`), returning
`ArrTrapOutcome` directly. -/
theorem arrPrim_call_trap {lp : Lir.Program} {l : Layout} {L : Raw.ArrLayout}
    {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg}
    {ll : ListLayout} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hrun : ArrayInline.ArrRuntimeFuncs l lp)
    (hwrap : ArrWrapperOk lp (ArrayNative.staticFns l)
      (fun k op => ArrayNative.arrStaticOpId l k op true) ll)
    (hll : ll.ok = true) (hlc : ListCtorsMatch ll lc)
    {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hsup : op ≠ .ofLimbs → routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true)
    (htoListPin : op = .toList → lc.isSome = true)
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext context base bump limit slots lists)
    (ordered : Own.Rc.HeapOk H) {vs : List Own.RVal} {words : List Word}
    (hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hcons : ∀ k', Own.Rc.refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      ext k')
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H v) (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hargs : ArrArgsRel addresses
      (arrOpParamWidths (ArrayNative.arrOpKind L f x op args true) op) vs words)
    (hkIn : ArrInputsKindOk H lc addresses mem (ArrayNative.arrOpKind L f x op args true) op vs)
    (huniqA : (op == .set && uniqSets.isUniqSet f x) = true ∨
        (op == .push && ArrayNative.staticPush L uniqSets f x args) = true →
      ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b))
    (hev : Own.Plain.evalArr H op vs lc = .trap) :
    ∃ wObj entryEnv, lp.funcs[callee]? = some wObj ∧
      Lir.bindParams {} wObj.params words = some entryEnv ∧
      ArrTrapOutcome lp callee entryEnv mem context := by
  by_cases hu : (op == .set && uniqSets.isUniqSet f x) = true
  · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
    have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
    subst hopS hcid
    obtain ⟨wObj, hfnW, -, htrapArm⟩ := arr_wrapSetUniq_spec (lc := lc) hwrap (hrun.wrapSetUniq _)
      ready ordered hc0 hcons hdup hbnd hargs (by cases vs <;> exact hkIn) (huniqA (.inl hu))
    obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
    exact ⟨wObj, entryEnv, hfnW, hbind, hout⟩
  simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hp : (op == .push && ArrayNative.staticPush L uniqSets f x args) = true
  · simp only [hp, ↓reduceIte] at hcid
    have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    subst hopP
    generalize hk : ArrayNative.arrOpKind L f x .push args true = k at hcid hargs hkIn ⊢
    cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hcid
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
      subst hcid
      cases pw with
      | w8 | w16 | w32 | w64 =>
        obtain ⟨wObj, hfnW, -, htrapArm⟩ := arr_wrapPushUniq_spec (lc := lc) hwrap
          (hrun.opsPushUniq _) (hrun.wrapPushUniq _) ready ordered hc0 hcons hargs
          (by cases vs <;> exact hkIn) (huniqA (.inr hp))
        obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
        exact ⟨wObj, entryEnv, hfnW, hbind, hout⟩
  simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
  by_cases hol : op = .ofLimbs
  · subst hol; exact absurd hev evalArr_ofLimbs_ne_trap
  · obtain ⟨fn, wObj, hid, hfn, -, htrapArm⟩ :=
      arr_wrapper_specN hwrap hll hlc (hsup hol) htoListPin ready ordered hc0 hcons hdup hbnd
        hargs hkIn
    rw [hcid, Option.some.injEq] at hid
    subst hid
    obtain ⟨entryEnv, hbind, hout⟩ := htrapArm hev
    exact ⟨wObj, entryEnv, hfn, hbind, hout⟩

/-- A consumed array primitive other than `ofLimbs` has a static-kind route. -/
theorem cells_routeArrOp {l : Layout} {L : Raw.ArrLayout} {uniqSets : ArrayUniq.ProgramUniqSets}
    {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg} {callee : Lir.FunId}
    (hcid : (if op == .set && uniqSets.isUniqSet f x then
        some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args true))
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then
        ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args true)
       else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args true) op true) =
        some callee)
    (hol : op ≠ .ofLimbs) :
    routeArrOp (ArrayNative.arrOpKind L f x op args true) op = true := by
  by_cases hop : op = .toLimbs
  · subst hop
    revert hcid
    cases ArrayNative.arrOpKind L f x .toLimbs args true with
    | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
    | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, routeArrOp]
  · refine routeArrOp_of_supported ?_ _
    cases op <;> (try exact absurd rfl hop) <;> (try exact absurd rfl hol) <;>
      simp [ArrayNative.arrStaticOpId, supportedArrOp, arrOpIndex, packedOpIndex] at hcid ⊢
    all_goals (split at hcid <;> simp at hcid)

/-- The elements of an array value denote, pairwise, the elements of the array it denotes. -/
theorem den_asArr_elems {H : Own.Heap true} {a : Own.RVal} {w : Fir.Val} {qs : List Own.RVal}
    (hden : Own.Proof.Den H a w) (has : a.asArr H = some qs) :
    ∃ ws, w.asArr = some ws ∧ Sem.Forall2 (Own.Proof.Den H) qs ws := by
  cases a with
  | lit _ => simp [Own.RVal.asArr] at has
  | erased => simp [Own.RVal.asArr] at has
  | ctor0 c =>
    simp only [Own.RVal.asArr] at has
    split at has
    · cases has
      have hw : w = .ctor c [] :=
        Option.some.inj (hden.symm.trans (Own.Proof.den_ctor0 H c))
      subst hw
      exact ⟨[], by simp [Fir.Val.asArr, *], .nil⟩
    · cases has
  | loc ℓ =>
    obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
    simp only [Own.RVal.asArr, hc] at has
    split at has
    · rename_i hkey
      cases has
      rcases hcase with ⟨n, hn, _⟩ | ⟨_, ws, rfl, hws⟩
      · simp [Own.natCellAt, hkey.2] at hn
      · exact ⟨ws, by simp [Fir.Val.asArr, hkey.1], Own.Proof.dens_of_toFirList (Nat.le_succ _) hws⟩
    · cases has

/-- The elements of a live array of packed kind `w` are literals below `2 ^ w.bits`. -/
theorem arrElems_lit_of_packed {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hp : PackedLitsAt H addresses mem) {w : X86.Width} {a : Own.RVal} {qs : List Own.RVal}
    (hk : ∀ l, a = .loc l → LiveArrKind addresses mem l (.packed w))
    (has : a.asArr H = some qs) :
    ∀ q ∈ qs, ∃ n, n < 2 ^ w.bits ∧ q = .lit (.nat n) := by
  cases a with
  | lit _ => simp [Own.RVal.asArr] at has
  | erased => simp [Own.RVal.asArr] at has
  | ctor0 c =>
    simp only [Own.RVal.asArr] at has
    split at has
    · cases has; intro q hq; cases hq
    · cases has
  | loc ℓ =>
    simp only [Own.RVal.asArr] at has
    cases hc : H.cell? ℓ with
    | none => simp [hc] at has
    | some cell =>
      cases cell with
      | dead => simp [hc] at has
      | live r m b =>
        simp only [hc] at has
        split at has
        · rename_i hkey
          cases has
          obtain ⟨_, slot, -, -, _, hlc⟩ := ready.idle.live_slot hc
          have hctor : b.ctor = Fir.arrInfo b.fields.length := by
            cases hlc with
            | ctor hk' _ _ => exact absurd hkey.1 hk'
            | arr hctor _ _ _ _ _ _ _ => exact hctor
            | nat n hbody _ _ hcell _ =>
              subst hbody
              simp [Own.natCell?, Own.natBody, Own.natInfo, hcell.ge] at hkey
          exact hp ℓ w r m b hc hctor (hk ℓ rfl)
        · cases has

/-- **Elements below a bound**: literal elements of an array value whose denotation has the shape
`.arr e len` with `e ≤ natLt b` are below `b`. -/
theorem arrElems_below {H : Own.Heap true} {cert : Fir.Shape.ShapeCert} {e : Shape.Shape}
    {len : Option Nat} {a : Own.RVal} {w : Fir.Val} {qs : List Own.RVal} {b : Nat}
    (hden : Own.Proof.Den H a w) (hok : Fir.Shape.ValOk cert Fir.Shape.arrEnc (.arr e len) w)
    (hle : e.le (.natLt b) = true) (has : a.asArr H = some qs)
    (hlit : ∀ q ∈ qs, ∃ n, q = .lit (.nat n)) :
    ∀ q ∈ qs, ∃ n, n < b ∧ q = .lit (.nat n) := by
  obtain ⟨ws, hw, hf⟩ := den_asArr_elems hden has
  obtain ⟨xs, hxs, hel, hlen⟩ := Fir.Proof.Shape.valOk_arr_inv hok
  have hxw : xs = ws := Option.some.inj (hxs.symm.trans hw)
  subst hxw
  clear hw hxs has hden hlen hok
  induction hf with
  | nil => intro q hq; cases hq
  | @cons q wq qs' ws' hq hrest ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · obtain ⟨n, rfl⟩ := hlit _ List.mem_cons_self
      obtain ⟨m, hm, hlt⟩ := valOk_natLt_natIn hq (hel wq List.mem_cons_self) hle
      simp [Own.RVal.natIn] at hm
      exact ⟨n, hm ▸ hlt, rfl⟩
    · exact ih (fun x hx => hlit x (List.mem_cons_of_mem _ hx))
        (fun x hx => hel x (List.mem_cons_of_mem _ hx)) u hu'

/-- **The elements a packed 64-bit `toList` reads are naturals below `2^63`**, given the
operand's denotation at an array shape whose elements are certified below `2^63`. This is the
`hbelow` premise of `ArrStopOk.eq_heap`. -/
theorem arrPrim_toListBelow {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {ctx base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hp : PackedLitsAt H addresses mem) {cert : Fir.Shape.ShapeCert}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {k : ElemKind} {op : Src.ArrOp}
    {vs : List Own.RVal} (hkIn : ArrInputsKindOk H lc addresses mem k op vs)
    (hshape : op = .toList → k = .packed .w64 → ∀ a, vs = [a] →
      ∃ w e len, Own.Proof.Den H a w ∧
        Fir.Shape.ValOk cert Fir.Shape.arrEnc (.arr e len) w ∧ e.le (.natLt (2 ^ 63)) = true) :
    op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n) := by
  intro hop hk a qs hvs has
  obtain ⟨w, e, len, hden, hok, hle⟩ := hshape hop hk a hvs
  subst hop hk hvs
  have hlit := arrElems_lit_of_packed ready hp hkIn has
  exact arrElems_below hden hok hle has fun q hq => by
    obtain ⟨n, _, rfl⟩ := hlit q hq
    exact ⟨n, rfl⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
