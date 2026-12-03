import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Physical.AllocWrapper
import IxCC.Cfg.Rc.Proof.Physical.AllocationFailure
import IxCC.Cfg.Rc.Proof.Physical.ReservedHeader
import IxCC.Cfg.Rc.Proof.Physical.NativeMarkers
import IxCC.Cfg.Rc.Proof.Physical.CheckedPrefix
import IxCC.Cfg.Rc.Proof.Physical.PrefixHeap
import IxCC.Cfg.Rc.Proof.Physical.ReuseResult
import IxCC.Cfg.Rc.Proof.Physical.BindLayout
import IxCC.Cfg.Rc.Proof.Physical.FrameTransport
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarCursor
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.Projection
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Ordinary
import IxCC.Cfg.Rc.Proof.Native.CtorBinding
import IxCC.Cfg.Rc.Proof.Physical.CallResume
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ProjectionActivation
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Owned.Actions
import IxCC.Own.Plain.Proof.Owned.Array
import IxCC.Own.Plain.Proof.Owned.Binds
import IxCC.Own.Plain.Proof.Owned.Inversion
import IxCC.Own.Plain.Proof.Owned.Rhs
import IxCC.Own.Plain.Proof.Owned.Reset
import IxCC.Own.Plain.Proof.Scalars
import IxCC.Own.Plain.Proof.NonCall
import IxCC.Fir.Proof.Unfold

/-! # Certified RC Array Physical Step Lemmas (Actions, Bindings, Allocation, Projection, Array Ops)

Proves the physical simulation steps for all non-control-flow `Own.Plain.Code` constructors on the
certified RC array route (`ArrActivation` / `ArrHeapState` / `ArrResultAt`):
* `inc` via `incrementWrapper` + `Procs.inc` + `UnifiedAllocatorReady.inc_or_fails`;
* `dec` and `dropSlot` via `decrementWrapper` + `Gen.decArr` + `decArr_release_unified`;
* `reset` / `reuse` ruled out by `arrConsume_not_reuse`;
* scalar bindings (`arg`, fieldless `ctor`, non-array `prim`) via `maskEmptyArrEnv` +
  `Scalar.cursor_step`;
* non-fieldless constructor allocations (`ctor.arity > 0`) via `allocation_wrapper_success` /
  `allocation_wrapper_failure` + `UnifiedAllocatorReady.install_fresh_cell`;
* projections (`.proj y key i`) via `Rt.Lower.proj` + `UnifiedLiveCell.ctor`;
* all 10 supported array primitives (`.prim (.arr op) args`) via `Own.Plain.OwnedState.arr_step` +
  `arrRaw_wrapperOk` + `arr_wrapper_spec` + `ArrHeapCtorOk.evalArr`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Generic Consumed-Cursor, Bound, and Heap Helpers -/

theorem arrConsumed_call_live
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (consuming : ArrayNative.consume P (layoutOf P) instruction = .ok (.bind x (.fir (.call callee args))))
    {function : Cfg.Fun}
    (sourceLookup : (consumed P pairs).fun? source.fn = some function) :
    ∀ arg ∈ args, Rt.Proof.LiveArg (Rt.Proof.Fused (arrTablesOf P pairs) function) arg := by
  obtain ⟨actual, rest, decision, _, position⟩ := cursor.next head
  rw [consuming] at decision
  cases decision
  obtain ⟨fd, block, _, _, _, _, _, _, lookup, blockLookup,
    _, _, _, _, _, _, _, _, _, ⟨pre, body⟩, _, _, _⟩ := position
  rw [sourceLookup] at lookup
  cases lookup
  apply fused_call_live (x := x) (callee := callee) blockLookup
  rw [← body]; simp

theorem arrConsumed_call_done {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : ArrConsumedCursor P pairs lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (accepted : ArrayNative.consume P (layoutOf P) instruction = .ok (.bind x (.fir (.call callee args))))
    (env : Own.Env) :
    ∀ block, fd.blocks[source.blk]? = some block →
      Rt.Proof.FusedDone (arrTablesOf P pairs) fd block { source with rest := tail, env } := by
  obtain ⟨actual, rest, accepted', remaining, position⟩ := cursor.next head
  rw [accepted] at accepted'
  cases accepted'
  obtain ⟨fd', block, function, starts, off, chunk, state, final, lookup', blockLookup,
    _, _, _, _, _, _, _, _, _, ⟨pre, body⟩, _⟩ := position
  rw [lookup] at lookup'
  cases lookup'
  intro block' blockLookup' init cond a b fused empty
  rw [blockLookup] at blockLookup'
  cases blockLookup'
  have tailEmpty : tail = [] := empty
  rw [tailEmpty] at remaining
  have restEmpty : rest = [] := by
    simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using remaining.symm
  rw [restEmpty] at body
  obtain ⟨y, op, _, _, impossible, _⟩ := fused_last fused body
  simp only [Cfg.Instr.bind.injEq] at impossible
  cases impossible.2

theorem arrChecked_consumed_sup {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} {source : Fir.Fun} {original actual : Cfg.Fun}
    (range : f < F.size) (sourceLookup : F.fun? f = some source)
    (originalLookup : P.base.fun? f = some original)
    (receipt : ArrayNative.consumeFunction P (layoutOf P) original = .ok actual) :
    funcFirst bodies f source ≤ Rt.Proof.supOf actual := by
  obtain ⟨orig, _, origLookup, _, source', body, sourceLookup', bodyLookup, lowering, _⟩ :=
    checked_entry (checkScopedProgram_parts checked).1 range
  have hs : source' = source := Option.some.inj (sourceLookup'.symm.trans sourceLookup)
  have ht : orig = original := Option.some.inj (origLookup.symm.trans originalLookup)
  subst source'; subst orig
  have vars : original.vars = source.vars + Own.Plain.slotBound body + actionCount body := by
    rw [lowering]; rfl
  have retained := (arrConsume_function_parts receipt).2.2.1
  rw [funcFirst_eq bodyLookup]
  unfold Rt.Proof.supOf
  omega

theorem arrChecked_binding_bounds {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {pairs : List (Nat × Cfg.Fun)} (consuming : ArrayNative.consumeAll P = .ok pairs)
    {source : Cfg.Frame} {sourceFd : Fir.Fun} {actualFd : Cfg.Fun}
    (sourceLookup : F.fun? source.fn = some sourceFd)
    (actualLookup : (consumed P pairs).fun? source.fn = some actualFd)
    {env : Own.Env} {joins : List Own.Plain.JEntry} {x : Nat} {rhs : Fir.Rhs}
    {cont : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (atBind : At F P source env joins (.bind x rhs cont) rslots)
    (pureRhs : Scalar.PureRhs (Own.immRhs rhs)) :
    funcFirst bodies source.fn sourceFd ≤ Rt.Proof.supOf actualFd ∧
      x < funcFirst bodies source.fn sourceFd := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    _, _, _, _, _, _, _, _⟩ := atBind
  have size := generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have rangeP : source.fn < P.base.size := by rw [size]; exact range
  obtain ⟨original, actual, lookup', consume, actualLookup'⟩ := arrConsumeAll_entry consuming rangeP
  have eqOriginal : original = fd := Option.some.inj (lookup'.symm.trans lookup)
  have eqActual : actual = actualFd := Option.some.inj (actualLookup'.symm.trans actualLookup)
  subst original; subst actual
  refine ⟨arrChecked_consumed_sup checked range sourceLookup lookup consume, ?_⟩
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block (checked_source_bounds checked range sourceLookup lookup) blockLookup
  have member : Cfg.Instr.bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.bind x rhs cont) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have binding := List.all_eq_true.mp bound.2.1 _ member
  have ordinary := Scalar.pure_unreserved P.base.size x pureRhs
  have nonReuse := Scalar.pure_nonReuse P.base.size x pureRhs
  simp only [instrBound, ordinary, nonReuse, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at binding
  exact binding.1

theorem canDup_of_den_unified {H : Own.Heap} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : Own.RVal} {w : Fir.Val} (hd : Own.Proof.Den H v w) : CanDup H v := by
  cases v with
  | lit _ | ctor0 _ | erased => trivial
  | loc l =>
    unfold Own.Proof.Den Own.Heap.value? at hd
    cases hcl : H.cell? l with
    | none => simp [Own.toFir, hcl] at hd
    | some c =>
      cases c with
      | dead => simp [Own.toFir, hcl] at hd
      | live rc m bd =>
        obtain ⟨rfl, _⟩ := ready.idle.placed l rc m bd hcl
        obtain ⟨_, _, _, _, _, hlc⟩ := ready.idle.live_slot hcl
        show 0 < Own.Rc.dynCount H l
        simp only [Own.Rc.dynCount, hcl]
        exact hlc.positive

theorem arr_fusedWords_insertAbsent {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {source : Own.Env} {target : Lir.Env}
    (h : FusedWords addresses D bound source target) {dummy : Nat}
    (habs : source.get? dummy = none) (w : Lir.Word) :
    FusedWords addresses D bound source (target.insert dummy w) where
  dom := h.dom
  word := fun {x v} hx hnd => by
    have hne : x ≠ dummy := fun heq => by rw [heq, habs] at hx; cases hx
    obtain ⟨wx, hvw, hreg⟩ := h.word hx hnd
    exact ⟨wx, hvw, by rw [Lir.env_insert_ne _ _ hne.symm]; exact hreg⟩

private theorem arr_envRoots_perm {ρ : Own.Env} :
    ∀ {xs ys : List Nat} {vs₁ : List RVal}, xs.Perm ys →
      Own.Plain.EnvRoots ρ xs vs₁ →
      ∃ vs₂, Own.Plain.EnvRoots ρ ys vs₂ ∧ Own.Plain.SameRefs vs₁ vs₂
  | [], [], vs₁, .nil, h1 => by
    rw [Own.Plain.EnvRoots.nil_inv h1]
    exact ⟨[], Own.Plain.EnvRoots.nil ρ, Own.Plain.SameRefs.refl []⟩
  | a :: xs, _ :: ys, vs₁, .cons _ hp, h1 => by
    obtain ⟨v, vs₁', ha, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨vs₂', hr2, hs⟩ := arr_envRoots_perm hp hr1
    exact ⟨v :: vs₂', Own.Plain.EnvRoots.cons ha hr2, fun l => by
      have := hs l; simp only [refsIn]; omega⟩
  | b :: a :: xs, _ :: _ :: _, vs₁, .swap _ _ _, h1 => by
    obtain ⟨vb, rest₁, hb, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨va, tail₁, ha, hr1', rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp hr1
    exact ⟨va :: vb :: tail₁, Own.Plain.EnvRoots.cons ha (Own.Plain.EnvRoots.cons hb hr1'),
      fun l => by simp only [refsIn]; omega⟩
  | _, _, _, .trans hp1 hp2, h1 => by
    obtain ⟨vm, hm, hs1⟩ := arr_envRoots_perm hp1 h1
    obtain ⟨v2, h2, hs2⟩ := arr_envRoots_perm hp2 hm
    exact ⟨v2, h2, fun l => (hs1 l).trans (hs2 l)⟩

private theorem arr_slotVals_erase_sameRefs {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
    {slotVals slotVals' : List RVal} {s : Nat} {sv : RVal}
    (hs1 : ∃ keys, Own.Plain.Ctx.SlotKeys Γ keys ∧ Own.Plain.EnvRoots rslots keys slotVals)
    (hs2 : ∃ keys', Own.Plain.Ctx.SlotKeys Γ' keys' ∧ Own.Plain.EnvRoots (rslots.erase s) keys' slotVals')
    (hsv : rslots.get? s = some sv) (hscont : Γ.rset.contains s = true)
    (hrset : Γ'.rset = Γ.rset.erase s) :
    Own.Plain.SameRefs slotVals (sv :: slotVals') := by
  obtain ⟨skeys, hsk, hsroots⟩ := hs1
  obtain ⟨skeys', hsk', hsroots'⟩ := hs2
  obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont (Γ' := Γ') hrset
  obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
  have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
    hsroots₁_old.congr (fun s' hs' => by
      have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
      simp [Src.NatMap.get?_erase, hne])
  have hperm : (skeys.erase s).Perm skeys' :=
    (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
      rw [hsk₁.mem s', hsk'.mem s'])
  obtain ⟨slotVals₂, hsroots₂, hsr⟩ := arr_envRoots_perm hperm hsroots₁
  have heq : slotVals₂ = slotVals' := Option.some.inj (hsroots₂.symm.trans hsroots')
  subst heq
  intro l; have h1 := hssame l; have h2 := hsr l; simp only [refsIn] at h1 ⊢; omega

private theorem arr_bindParams_range_aux : ∀ (n off : Nat) (env : Lir.Env) (ws : List Lir.Word)
    (_hlen : ws.length = n),
    ∃ env', Lir.bindParams env ((List.range n).map (off + ·)) ws = some env' ∧
      (∀ r < off, env'[r]? = env[r]?) ∧
      (∀ j (hj : j < n), env'[off + j]? = some (ws[j]'(by omega)))
  | 0, _, env, [], _ => ⟨env, rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, off, env, w :: ws, hlen => by
    have hmap : (List.range (n + 1)).map (off + ·) = off :: (List.range n).map ((off + 1) + ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
    obtain ⟨env', hbp, hlo, hhi⟩ := arr_bindParams_range_aux n (off + 1) (env.insert off w) ws (by simpa using hlen)
    refine ⟨env', by rw [hmap]; simpa [Lir.bindParams] using hbp, fun r hr => ?_, fun j hj => ?_⟩
    · rw [hlo r (by omega), Lir.env_insert_ne _ _ (by omega)]
    · cases j with
      | zero => simpa using (hlo off (by omega)).trans (by simp)
      | succ j' =>
        have := hhi j' (by omega)
        simpa [show off + (j' + 1) = off + 1 + j' by omega] using this

private theorem arr_bindParams_range (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
    ∃ env', Lir.bindParams {} (List.range n) ws = some env' ∧
      ∀ j (hj : j < n), env'[j]? = some (ws[j]'(by omega)) := by
  obtain ⟨env', hbp, _, hset⟩ := arr_bindParams_range_aux n 0 {} ws hlen
  refine ⟨env', ?_, fun j hj => by simpa using hset j hj⟩
  simpa using hbp

theorem arr_state_eq {mem : X86.Memory} {context : Lir.Word} {frame : Lir.Frame}
    {callers : List Lir.Frame} (running : frame.dsts = []) :
    ({ mem, ctx := context, stack := frame :: callers } : Lir.State) =
      Lir.atState mem context frame.fn frame.label frame.pos frame.env callers := by
  cases frame; simp_all [Lir.atState]

theorem arr_balance_ext_eq {H : Own.Heap} {e₁ e₂ : Nat → Nat}
    (h1 : Balance H e₁ []) (h2 : Balance H e₂ []) : e₁ = e₂ := by
  funext k
  have b1 := h1 k
  have b2 := h2 k
  simp only [refsIn, Nat.add_zero] at b1 b2
  omega

theorem arr_evalArgs_bounded {H : Own.Heap} {ρ : Own.Env} {args : List Fir.Arg} {vs : List RVal}
    (hb : Own.Plain.EnvBounded H.size ρ) (hev : Own.evalArgs ρ args = some vs) :
    ∀ v ∈ vs, Own.Plain.Bounded H.size v := by
  induction args generalizing vs with
  | nil => simp [Own.evalArgs] at hev; subst hev; simp
  | cons a rest ih =>
    cases ha : Own.evalArg ρ a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases hr : Own.evalArgs ρ rest with
      | none => simp [Own.evalArgs, ha, hr] at hev
      | some vr =>
        simp only [Own.evalArgs, ha, hr, Option.some.injEq] at hev
        subst hev
        intro u hu
        rcases List.mem_cons.mp hu with hu0 | hu'
        · rw [hu0]
          cases a with
          | var y => exact hb y v0 ha
          | lit _ => cases ha; trivial
          | erased => cases ha; trivial
        · exact ih hr u hu'

theorem arr_listRel_placeFresh {addresses : AddressMap} {H : Own.Heap} {addr : Lir.Word}
    {vs : List RVal} {ws : List Lir.Word}
    (hb : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hr : ListRel (fun v w => valueWord addresses v = some w) vs ws) :
    ListRel (fun v w => valueWord (placeAddr addresses H.size addr) v = some w) vs ws := by
  induction hr with
  | nil => exact .nil
  | @cons v w vs' ws' hvw hrest ih =>
    refine .cons ?_ (ih (fun u hu => hb u (List.mem_cons_of_mem _ hu)))
    have hbv := hb v List.mem_cons_self
    cases v with
    | lit l => cases l <;> exact hvw
    | ctor0 _ | erased => exact hvw
    | loc l =>
      have hne : l ≠ H.size := Nat.ne_of_lt hbv
      simpa [valueWord, placeAddr, hne] using hvw

theorem arr_source_stage_len (P : Program) (source : Nat → Lir.Func) :
    ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
  simp [layoutOf]

/-! ## Section 2: Unified `inc`, `dec`, `dropSlot`, and Rejected `reset` / `reuse` -/

/-- Calling `incrementWrapper` over `UnifiedAllocatorReady` at a `marker _ dummy (.inc x 1)`. -/
theorem arr_inc_marker_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} (sourceFn : Nat → Lir.Func) (main : Nat)
    {ll : ListLayout} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs (arrSourceStage P sourceFn main ll) source target)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.inc x 1) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value) (permission : CanDup H value)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {bound : Nat}
    (registers : FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function) bound
      source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem',
      Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (fun k => external k + refsIn k [value])
        context base bump limit slots lists ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } 2
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } ∧
      ArrConsumedCursor P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } ∧
      FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function) bound
        source.env (target.env.insert dummy 1)) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size dummy (.inc x 1)) =
      .ok (.bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
    arrConsume_inc P (layoutOf P) dummy x
  have hlive : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function x :=
    arrConsumed_call_live cursor head hcons sourceLookup (.var x) (by simp) x rfl
  obtain ⟨word, hvw, hreg⟩ := registers.word frameLookup hlive
  rcases cursor.call head hcons mem context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    have hopEq : Rt.Lower.operands source.fn [.var x, .lit (.nat 1)] = .ok (some [.v x, .imm 3]) := rfl
    rw [hopEq] at hop; cases hop
    have hlen := arr_source_stage_len P sourceFn
    have hwrap : lp.funcs[(layoutOf P).incWrapper]? = some (incrementWrapper (layoutOf P).incProc) :=
      arrRaw_inc_wrapper hlen main ll
    have hproc : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc :=
      arrRaw_inc_proc hlen main ll
    have hevalArgs : Lir.evalArgs target.env [.v x, .imm 3] = some [word, 3] := by
      simp [Lir.evalArgs, Lir.Arg.eval, hreg]
    have hwrapId : (layoutOf P).incWrapper = P.base.size := rfl
    rw [hwrapId] at hwrap
    let wEnv : Lir.Env := (({} : Lir.Env).insert 0 word).insert 1 3
    have henterWrap : Lir.enter lp P.base.size [word, 3] =
        some { fn := P.base.size, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, incrementWrapper, Lir.bindParams, wEnv]
    have hcall1 : Lir.step lp { mem, ctx := context, stack := target :: callers } =
        .next
          { mem, ctx := context,
            stack := { fn := P.base.size, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [dummy] } :: callers }
          true := by
      have hst := Lir.step_call (mem := mem) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterWrap
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    have henterProc : Lir.enter lp (layoutOf P).incProc [word] =
        some { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } := by
      simp [Lir.enter, hproc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv]
    have hw0 : wEnv[0]? = some word := by
      show ((({} : Lir.Env).insert 0 word).insert 1 3)[0]? = some word
      rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_self]
    have hcall2 := increment_wrapper_call (p := lp) (mem := mem) (ctx := context)
      (rest := { target with pos := target.pos + 1, dsts := [dummy] } :: callers)
      hwrap hw0 henterProc
    rcases ready.inc_or_fails hproc hvw permission with
      ⟨H', mem', hincH, _, hready', _, hret0⟩ | hfail
    · have hprocStar := hret0 { fn := P.base.size, label := 0, pos := 1, env := wEnv, dsts := [] }
        ({ target with pos := target.pos + 1, dsts := [dummy] } :: callers) rfl
      have hretWrap := marker_return (p := lp) (g := P.base.size) (callee := (layoutOf P).incProc)
        (dummy := dummy) (env := wEnv)
        (caller := { target with pos := target.pos + 1, dsts := [dummy] }) (rest := callers)
        (mem := mem') (ctx := context) hwrap rfl rfl
      have hstar : Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := target :: callers } 2
          { mem := mem', ctx := context,
            stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } := by
        have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
          (Sem.Star.single (Lir.semStep_next.mpr hcall2))
        have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
        simpa using h12.trans h34
      refine .inl ⟨H', mem', hincH, hready', hstar,
        cont.withEnvs source.env (target.env.insert dummy 1) [],
        arr_fusedWords_insertAbsent registers absent 1⟩
    · refine .inr ?_
      have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
        (Sem.Star.single (Lir.semStep_next.mpr hcall2))
      exact reaches_resource_fails (Sem.Reaches.star h12 (hfail _ 0))
  · exact .inr (by rw [arr_state_eq running]; exact failure)

/-- Calling `decrementWrapper` → `Gen.decArr` over `UnifiedAllocatorReady`. -/
theorem arr_dec_marker_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} (sourceFn : Nat → Lir.Func) (main : Nat)
    {ll : ListLayout} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs (arrSourceStage P sourceFn main ll) source target)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat}
    (registers : FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function) bound
      source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' charges,
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } (2 + charges)
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } ∧
      ArrConsumedCursor P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } ∧
      FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function) bound
        source.env (target.env.insert dummy 1)) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size dummy (.dec x)) =
      .ok (.bind dummy (.fir (.call (P.base.size + 1) [.var x]))) :=
    arrConsume_dec P (layoutOf P) dummy x
  have hlive : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function x :=
    arrConsumed_call_live cursor head hcons sourceLookup (.var x) (by simp) x rfl
  obtain ⟨word, hvw, hreg⟩ := registers.word frameLookup hlive
  rcases cursor.call head hcons mem context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    have hopEq : Rt.Lower.operands source.fn [.var x] = .ok (some [.v x]) := rfl
    rw [hopEq] at hop; cases hop
    have hlen := arr_source_stage_len P sourceFn
    have hwrap : lp.funcs[(layoutOf P).decWrapper]? = some (decrementWrapper (layoutOf P).decProc) :=
      arrRaw_dec_wrapper hlen main ll
    have hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
      arrRaw_dec_proc hlen main ll
    have hevalArgs : Lir.evalArgs target.env [.v x] = some [word] := by
      simp [Lir.evalArgs, Lir.Arg.eval, hreg]
    have hwrapId : (layoutOf P).decWrapper = P.base.size + 1 := rfl
    rw [hwrapId] at hwrap
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
    have henterWrap : Lir.enter lp (P.base.size + 1) [word] =
        some { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, decrementWrapper, Lir.bindParams, wEnv]
    have hcall1 : Lir.step lp { mem, ctx := context, stack := target :: callers } =
        .next
          { mem, ctx := context,
            stack := { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [dummy] } :: callers }
          true := by
      have hst := Lir.step_call (mem := mem) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterWrap
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    have henterProc : Lir.enter lp (layoutOf P).decProc [word] =
        some { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word } := by
      simp [Lir.enter, hproc, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
    have hw0 : wEnv[0]? = some word := by simp [wEnv]
    have hcall2 := decrement_wrapper_call (p := lp) (mem := mem) (ctx := context)
      (rest := { target with pos := target.pos + 1, dsts := [dummy] } :: callers)
      hwrap hw0 henterProc
    obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, hret0⟩ :=
      decArr_release_unified hproc ready hvw
    have hprocStar := hret0 { fn := P.base.size + 1, label := 0, pos := 1, env := wEnv, dsts := [] }
      ({ target with pos := target.pos + 1, dsts := [dummy] } :: callers) rfl
    have hretWrap := marker_return (p := lp) (g := P.base.size + 1) (callee := (layoutOf P).decProc)
      (dummy := dummy) (env := wEnv)
      (caller := { target with pos := target.pos + 1, dsts := [dummy] }) (rest := callers)
      (mem := mem') (ctx := context) hwrap rfl rfl
    have hstar : Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := target :: callers } (2 + charges)
        { mem := mem', ctx := context,
          stack := { target with pos := target.pos + 1, env := target.env.insert dummy 1, dsts := [] } :: callers } := by
      have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
        (Sem.Star.single (Lir.semStep_next.mpr hcall2))
      have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
      have hcomp := h12.trans h34
      simpa [Bool.toNat, show 1 + 1 + (charges + 0) = 2 + charges by omega] using hcomp
    exact .inl ⟨H', mem', slots', lists', charges, hdrop, hready', hstar,
      cont.withEnvs source.env (target.env.insert dummy 1) [],
      arr_fusedWords_insertAbsent registers absent 1⟩
  · exact .inr (by rw [arr_state_eq running]; exact failure)

section Actions
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.act (.inc x n) k`** on the certified RC array route. -/
theorem arr_physical_inc
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkCode_inc before.typed
  obtain ⟨value, H', owned', rfl, ownLookup, permission, ownAction, state, preserved, hreach, refs, hpriv⟩ :=
    Own.Plain.inc_step_refs before.owned hinc
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.inc x 1) :: tail := by
    simpa [encodePrefix] using head
  rcases arr_inc_marker_step (arrRawSource config P pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup permission heap.ready before.frame.words
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', hincH, ready', trace, cursor', words'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.inc x 1] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
      intro l; have h1 := refs l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
    have hready'' : UnifiedAllocatorReady H' addresses mem' (holdRoots external (owned' ++ slotVals))
        context base bump limit slots lists := by
      refine ready'.congr_external ?_
      funext l; have h1 := refsAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
    have heap' : ArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots lists :=
      ⟨hready'', actions_heapOk heap.ordered hsingle, heap.compatible.changeCount hincH, heap.extent⟩
    have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size first (.inc x 1)) =
        .ok (.bind first (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
      arrConsume_inc P (layoutOf P) first x
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrRawSource config P pairs) main ll) H' addresses external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv rslots slotVals :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl,
        arrConsumed_call_done before.frame.lookup before.frame.cursor head' hcons source.env,
        before.noToList, before.joinsNoToList⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals live Γ' Δ sourceEnv ownedEnv owned'
        lex ownedJoins sourceFunction function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots lists callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.act (.dec x) k`** on the certified RC array route (via unified `Gen.decArr`). -/
theorem arr_physical_dec
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkCode_dec before.typed
  obtain ⟨value, H', owned', ownLookup, refs, ownAction, state, preserved, hreach, hpriv⟩ :=
    Own.Plain.dec_step_refs before.owned hdec
  have frameLookup : source.env.get? x = some value := before.lexical.1 x value ownLookup
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  obtain ⟨first, tail, head, after, absent⟩ :=
    checked_prefix_cursor admission.scopedProgram layout sourceLookup before.frame.words
  have head' : source.rest = marker P.base.size first (.dec x) :: tail := by
    simpa [encodePrefix] using head
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  rcases arr_dec_marker_step (arrRawSource config P pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup hreadySplit before.frame.words
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', charges, hdrop, ready', trace, cursor', words'⟩ := stepped
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hdrop, Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have hsingle : Own.Plain.evalActions ownedEnv H [.dec x] = .ok H' := by
      simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
    have hsize : H'.size = H.size := actions_size hsingle
    have heap' : ArrHeapState P pairs H' addresses mem' external (owned' ++ slotVals)
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', actions_heapOk heap.ordered hsingle, heap.compatible.dropAll H [value] hdrop, heap.extent⟩
    have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size first (.dec x)) =
        .ok (.bind first (.fir (.call (P.base.size + 1) [.var x]))) :=
      arrConsume_dec P (layoutOf P) first x
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrRawSource config P pairs) main ll) H' addresses external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv rslots slotVals :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl,
        arrConsumed_call_done before.frame.lookup before.frame.cursor head' hcons source.env,
        before.noToList, before.joinsNoToList⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals live Γ' Δ sourceEnv ownedEnv owned'
        lex ownedJoins sourceFunction function { source with rest := tail }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.reset`** is rejected by `ArrayNative.consume` (`arrConsume_not_reuse`). -/
theorem arr_physical_reset
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {s : Nat} {x : Fir.Var} {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool}
    {k : Own.Plain.Code} :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.reset s x ctor fields uniq k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  exfalso
  obtain ⟨_, _, _, _, _, first, _, slotBase, _, _, _, cursor, _, _, _, _, _, _, _, _⟩ := before.layout
  have hhead : source.rest = resetMarker P.base.size (slotBase + s) x
      (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact arrConsume_not_reuse hcons (isReuseOp_resetMarker ..)

/-- **`.reuse`** is rejected by `ArrayNative.consume` (`arrConsume_not_reuse`). -/
theorem arr_physical_reuse
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {s : Nat} {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool}
    {k : Own.Plain.Code} :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.reuse x s ctor args uniq k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  exfalso
  obtain ⟨_, _, _, _, _, first, _, slotBase, _, _, _, cursor, _, _, _, _, _, _, _, _⟩ := before.layout
  have hhead : source.rest = reuseMarker P.base.size x (slotBase + s)
      (heapCtorIndex F.ctors ctor.key) uniq args ::
      Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) := cursor
  obtain ⟨_, _, hcons, _, _⟩ := before.frame.cursor.next hhead
  exact arrConsume_not_reuse hcons (isReuseOp_reuseMarker ..)

/-- **`.dropSlot s k`** releases slot `s` via unified `Gen.decArr`. -/
theorem arr_physical_dropSlot
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {s : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.dropSlot s k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false =>
      simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop; exact ⟨rfl, rfl⟩
  obtain ⟨hscont, hΓ'rset⟩ := hdropInv
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.dropSlot_step before.owned hdrop
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := before.layout
  have head : source.rest = marker P.base.size first (.dec (slotBase + s)) ::
      Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.dropSlot s k) F.ctors slotBase)) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound : funcFirst bodies source.fn sourceFunction ≤ first :=
    (checked_marker_bounds admission.scopedProgram range sourceLookup lookup blockLookup
      member (reserved_marker P.base.size first (.dec (slotBase + s)))
      (decode_marker P.base.size first (.dec (slotBase + s)))).1
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub s sv hsv
  have hdropH : Own.Rc.dropAll H [sv] = some H' := by
    unfold Own.Plain.evalDropVal at hev
    cases hd : Own.Rc.dropAll H [sv] with
    | none => simp [hd, Sem.Result.ofOption] at hev
    | some H₂ => simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev; rfl
  have hsrSlots := arr_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont hΓ'rset
  have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
    intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (roots ++ slotVals') l + refsIn l [sv])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := hsrAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
  rcases arr_dec_marker_step (arrRawSource config P pairs) main before.frame.cursor head
      before.frame.lookup frameLookup hreadySplit before.frame.words
      (before.frame.words.reserved_absent markerBound) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', charges, hdrop2, ready', trace, cursor', words'⟩ := stepped
    rw [hdropH] at hdrop2; cases hdrop2
    have hdropSize : H'.size = H.size := dropAll_size H [sv] hdropH
    have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
      balance_hold.mp (hsrAll.balance before.owned.counts)
    have hdropOk : Own.Rc.HeapOk H' := by
      obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.ordered
      rw [hdropH] at hda₃; cases hda₃; exact hok₃
    have heap' : ArrHeapState P pairs H' addresses mem' external (roots ++ slotVals')
        context base bump limit regionBytes slots' lists' :=
      ⟨ready', hdropOk, heap.compatible.dropAll H [sv] hdropH, heap.extent⟩
    have hcons : ArrayNative.consume P (layoutOf P) (marker P.base.size first (.dec (slotBase + s))) =
        .ok (.bind first (.fir (.call (P.base.size + 1) [.var (slotBase + s)]))) :=
      arrConsume_dec P (layoutOf P) first (slotBase + s)
    have afterLayout : At F P { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        ownedEnv ownedJoins k (rslots.erase s) :=
      ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc,
        nextB, first + 1, lo, slotBase, lookup, range, impl_after_dropSlot layout, rfl,
        sub, below, loSlot, slotSub.erase s, scopedNames, vb, rc, joins⟩
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrRawSource config P pairs) main ll) H' addresses external
        live Γ' Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] }
        borrows uniqs retUniq priv (rslots.erase s) slotVals' :=
      ⟨state, typed, afterLayout,
        ⟨before.frame.lookup, cursor', words', by rw [hdropSize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        before.scope, rfl,
        arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons source.env,
        before.noToList, before.joinsNoToList⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ (by omega)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' live Γ' Δ sourceEnv
        ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        { target with pos := target.pos + 1, env := target.env.insert first 1, dsts := [] } mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

end Actions

/-! ## Section 3: Scalar Bindings (`arg`, fieldless `ctor`, non-array `prim`) via `maskEmptyArrEnv` -/

private theorem arr_fusedCtorOk_from_mask {tables : Rt.Lower.Tables} {F : Nat → Prop} {ρ : Own.Env}
    (h : FusedCtorOk tables F (maskEmptyArrEnv ρ)) : ArrFusedCtorOk tables F ρ := by
  intro x v hx hnf
  have hm := h x (maskEmptyArrVal v) (by rw [maskEmptyArrEnv_get?, hx]; rfl) hnf
  cases v with
  | lit _ | loc _ | erased => trivial
  | ctor0 c =>
    by_cases hc : c = Fir.arrInfo 0
    · exact Or.inr hc
    · exact Or.inl (by simpa [maskEmptyArrVal, hc, ValueCtorOk] using hm)

/-- Execute any pure scalar instruction (`arg`, fieldless `alloc`, or non-array `prim`)
by running `Scalar.cursor_step` on the empty-array-masked environment `maskEmptyArrEnv source.env`. -/
theorem arr_scalar_frame_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (pow : lp.funcs[(arrTablesOf P pairs).natPow]? = some Rt.Procs.natPow)
    (gcd : lp.funcs[(arrTablesOf P pairs).natGcd]? = some Rt.Procs.natGcd)
    {addresses : AddressMap} {bound size : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : ArrFrameState P pairs lp addresses size bound fd source target)
    (supply : bound ≤ Rt.Proof.supOf fd)
    {x : Nat} {rhs : Own.Rhs} {tail : List Cfg.Instr}
    (head : source.rest = .bind x rhs :: tail) (pureRhs : Scalar.PureRhs rhs)
    (hnotArrPrim : ∀ op args, rhs = .fir (.prim (.arr op) args) → False)
    (real : x < bound)
    {H : Own.Heap} {value : Own.RVal}
    (effect : Own.evalRhs .rc P.base.tables source.env H rhs = .ok (value, H))
    (running : target.dsts = [])
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ charge after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } charge
        { mem, ctx := context, stack := after :: callers } ∧
      ArrFrameState P pairs lp addresses size bound fd
        { source with rest := tail, env := source.env.insert x value } after ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) fd block
          { source with rest := tail, env := source.env.insert x value }) ∨
    Sem.Fails (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨actual, rest, accepted, remaining, position⟩ := before.cursor.next head
  have hactual : actual = .bind x rhs := by
    match rhs, pureRhs with
    | .fir (.arg a), _ => rw [arrConsume_arg] at accepted; cases accepted; rfl
    | .fir (.prim op args), _ =>
      cases op with
      | arr a => exact False.elim (hnotArrPrim a args rfl)
      | _ => rw [arrConsume_prim_nonArr P (layoutOf P) x (fun _ h => by cases h)] at accepted; cases accepted; rfl
    | .alloc c args kind, fieldless =>
      obtain ⟨_, _, _, _, _, _, _, _, _, hcase⟩ := arrConsume_alloc accepted
      rcases hcase with ⟨_, hEq⟩ | ⟨hflF, _⟩
      · exact hEq
      · change c.fieldless = true at fieldless; rw [hflF] at fieldless; cases fieldless
    | .fir (.call ..), imp | .fir (.ctor ..), imp | .fir (.proj ..), imp | .proj .., imp =>
      exact False.elim imp
  subst actual
  have hmaskEff : Own.evalRhs .rc (Rt.Proof.ownTables (arrTablesOf P pairs))
      (maskEmptyArrEnv source.env) H rhs = .ok (maskEmptyArrVal value, H) := by
    match rhs, pureRhs with
    | .fir (.arg a), _ =>
      simp only [Own.evalRhs] at effect ⊢
      cases ha : Own.evalArg source.env a with
      | none => simp [ha] at effect
      | some v =>
        simp only [ha, Sem.Result.ok.injEq, Prod.mk.injEq] at effect
        obtain ⟨rfl, _⟩ := effect
        rw [evalArg_maskEmptyArrEnv, ha]; rfl
    | .fir (.prim op args), _ =>
      simp only [Own.evalRhs] at effect ⊢
      cases has : Own.evalArgs source.env args with
      | none => simp [has] at effect
      | some vs =>
        simp only [has] at effect
        cases hp : Own.primResult P.base.tables op vs with
        | ok v' =>
          simp only [hp, Sem.Result.map, Sem.Result.ok.injEq, Prod.mk.injEq] at effect
          obtain ⟨rfl, _⟩ := effect
          rw [evalArgs_maskEmptyArrEnv, has]
          have ⟨hpm1, hpm2⟩ := primResult_mask (T := P.base.tables) hnoArr op vs hp
          simp only [Option.map_some, arrTablesOf_ownTables, hpm1, hpm2]; rfl
        | stuck | trap | timeout | resource _ => simp [hp, Sem.Result.map, Sem.Result.bind, Sem.Result.ofOption] at effect
    | .alloc c args kind, fieldless =>
      change c.fieldless = true at fieldless
      simp only [Own.evalRhs] at effect ⊢
      cases has : Own.evalArgs source.env args with
      | none => simp [has] at effect
      | some vs =>
        simp only [has, fieldless, ↓reduceIte] at effect
        by_cases hlen : vs.length = c.arity
        · simp only [hlen, ↓reduceIte, Sem.Result.ok.injEq, Prod.mk.injEq] at effect
          obtain ⟨rfl, _⟩ := effect
          have hne : c ≠ Fir.arrInfo 0 := by
            obtain ⟨_, _, _, _, _, hneArr, _⟩ := arrConsume_alloc accepted
            intro heq; exact hneArr (by rw [heq]; rfl)
          rw [evalArgs_maskEmptyArrEnv, has]
          simp [fieldless, hlen, maskEmptyArrVal, hne]
        · simp [hlen] at effect
    | .fir (.call ..), imp | .fir (.ctor ..), imp | .fir (.proj ..), imp | .proj .., imp =>
      exact False.elim imp
  have hnoRaw := arrTablesOf_noRaw P pairs
  have hwordsMask : FusedWords addresses (Omit (arrTablesOf P pairs) source.fn fd) bound
      (maskEmptyArrEnv source.env) target.env :=
    (fusedWords_to_mask before.words).ofFused
  have hrawsMask : RawWords ((arrTablesOf P pairs).rawVar source.fn)
      (maskEmptyArrEnv source.env) target.env :=
    RawWords.of_noRaw (hnoRaw.1 source.fn)
  have hctorMask : FusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
      (maskEmptyArrEnv source.env) :=
    fusedCtorOk_to_mask before.compatible
  have hboundMask : Own.Plain.EnvBounded size (maskEmptyArrEnv source.env) :=
    envBounded_maskEmptyArrEnv before.bounded
  obtain ⟨_, result⟩ := Scalar.cursor_step
    (source := { source with rest := .bind x rhs :: rest, env := maskEmptyArrEnv source.env })
    (arrTablesOf_boolsOk P pairs) pow gcd before.lookup
    (position.withEnvs (maskEmptyArrEnv source.env) target.env target.dsts)
    hwordsMask hrawsMask hctorMask hboundMask supply rfl pureRhs real (.inl (hnoRaw.1 source.fn))
    hmaskEff mem context callers
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  rcases result with ⟨charge, after, afterRun, trace, nextCur, words', _, ctors', bounded', done⟩ | failed
  · have hfinal := arr_state_eq (mem := mem) (context := context) (callers := callers) afterRun
    have hwords' : FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) fd) bound
        (source.env.insert x value) after.env := by
      rw [← maskEmptyArrEnv_insert] at words'
      exact fusedWords_from_mask (words'.toFused (hnoRaw.1 source.fn))
    have hctors' : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) fd)
        (source.env.insert x value) := by
      rw [← maskEmptyArrEnv_insert] at ctors'
      exact arr_fusedCtorOk_from_mask ctors'
    have hbound' : Own.Plain.EnvBounded size (source.env.insert x value) := by
      intro y v hy
      by_cases hyx : y = x
      · subst hyx; rw [Src.NatMap.get?_insert_self] at hy; cases hy
        have hb := bounded' y (maskEmptyArrVal value) (Src.NatMap.get?_insert_self ..)
        cases value with
        | loc l => exact hb
        | lit _ | ctor0 _ | erased => trivial
      · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy; exact before.bounded y v hy
    refine .inl ⟨charge, after, afterRun, by rw [hinit, hfinal]; exact trace,
      ⟨before.lookup, ⟨rest, remaining, nextCur.withEnvs (source.env.insert x value) after.env after.dsts⟩,
        hwords', hbound', hctors'⟩, ?_⟩
    intro block hblk init cond a b hf hempty
    have ht : tail = [] := hempty
    rw [ht] at remaining
    have hr : rest = [] := by
      simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using remaining.symm
    obtain ⟨y, op, va, vb, res, hbody, hevM, hprimM, hgetM⟩ := done block hblk init cond a b hf hr
    rw [← maskEmptyArrEnv_insert, maskEmptyArrEnv_get?] at hgetM
    cases hget0 : (source.env.insert x value).get? y with
    | none => simp [hget0] at hgetM
    | some v0 =>
      simp only [hget0, Option.map_some, Option.some.injEq] at hgetM
      rw [← maskEmptyArrEnv_insert, evalArgs_maskEmptyArrEnv] at hevM
      cases hev0 : Own.evalArgs (source.env.insert x value) [a, b] with
      | none => simp [hev0] at hevM
      | some vs0 =>
        simp only [hev0, Option.map_some, Option.some.injEq] at hevM
        cases vs0 with
        | nil => cases hevM
        | cons va0 rest0 =>
          cases rest0 with
          | nil => cases hevM
          | cons vb0 rest1 =>
            cases rest1 with
            | cons _ _ => cases hevM
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hevM
              obtain ⟨rfl, rfl⟩ := hevM
              have hsameP : Own.primResult (Rt.Proof.ownTables (arrTablesOf P pairs)) op [va0, vb0] =
                  .ok res := by
                have hnat : Own.natArgs [maskEmptyArrVal va0, maskEmptyArrVal vb0] = Own.natArgs [va0, vb0] :=
                  natArgs_maskEmptyArrVal [va0, vb0]
                simpa [Own.primResult, hnat] using hprimM
              have hresNeErased : res ≠ .erased := by
                have hpt := hsameP
                rw [arrTablesOf_ownTables] at hpt
                unfold Own.primResult at hpt
                cases hn : Own.natArgs [va0, vb0] with
                | none => simp [hn] at hpt
                | some ns =>
                  simp only [hn] at hpt
                  cases hs : op.sem ns with
                  | none => simp [hs] at hpt
                  | some pv =>
                    cases pv with
                    | nat n => simp only [hs, Sem.Result.ok.injEq] at hpt; rw [← hpt]; intro h; cases h
                    | bool b' =>
                      simp only [hs] at hpt
                      cases hk : (if b' then P.base.tables.known.boolTrue else P.base.tables.known.boolFalse) with
                      | none => simp [hk] at hpt
                      | some kk =>
                        simp only [hk] at hpt
                        unfold Own.ctor0Of Fir.CtorInfo.ofKey at hpt
                        cases hf' : P.base.tables.ctors.find? (·.key == kk) with
                        | none => simp [hf', Sem.Result.ofOption] at hpt
                        | some info =>
                          simp only [hf', Option.map_some] at hpt
                          split at hpt
                          · simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hpt; rw [← hpt]; intro h; cases h
                          · simp [Sem.Result.ofOption] at hpt
              have hresEq : v0 = res := by
                cases v0 with
                | lit _ | loc _ => exact hgetM
                | erased => exact absurd hgetM.symm hresNeErased
                | ctor0 c =>
                  by_cases hc : c = Fir.arrInfo 0
                  · subst hc; simp only [maskEmptyArrVal, ↓reduceIte] at hgetM
                    exact absurd hgetM.symm hresNeErased
                  · simpa [maskEmptyArrVal, hc] using hgetM
              subst hresEq
              exact ⟨y, op, va0, vb0, v0, hbody, rfl, hsameP, hget0⟩
  · exact .inr (by rw [hinit]; exact failed)

section ScalarSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.bind x (.arg arg) k`** on the certified RC array route. -/
theorem arr_argument_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_arg]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.arg arg) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.argIn live arg = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using before.scope
    obtain ⟨fresh, _, bodyScope⟩ := scope
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    have sourceArg : arg.eval sourceEnv = some logical :=
      Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
    obtain ⟨value, owned', lexicalArg, state, refs⟩ :=
      Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
    have fullArg : Own.evalArg source.env arg = some value :=
      Cfg.Proof.evalArg_sub before.lexical.1 lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    have hlen := arr_source_stage_len P (arrRawSource config P pairs)
    have hpow : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natPow]? =
        some Rt.Procs.natPow := arrRaw_natPow hlen main ll
    have hgcd : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natGcd]? =
        some Rt.Procs.natGcd := arrRaw_natGcd hlen main ll
    have effect : Own.evalRhs .rc P.base.tables source.env H (.fir (.arg arg)) = .ok (value, H) := by
      simp [Own.evalRhs, fullArg]
    rcases arr_scalar_frame_step admission.noArrCtor hpow hgcd before.frame supply head trivial
        (fun _ _ h => by cases h) real effect before.running memory context callers with
        scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : ArrActivation F P pairs
          (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused,
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
      have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
        Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
      have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ArrResultAt.of_fails failed

/-- **`.bind x (.ctor ctor args) k`** with `ctor.arity = 0` on the certified RC array route. -/
theorem arr_fieldless_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_ctor]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.ctor ctor args) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
    obtain ⟨fresh, rhsScope, bodyScope⟩ := scope
    have arity : args.length = ctor.arity := by
      simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
      exact rhsScope.1.1.1.1
    have empty : args = [] := List.length_eq_zero_iff.mp (arity.trans zero)
    subst args
    have logicalEqual : Fir.Val.ctor ctor [] = logical := by
      simpa [Fir.evalRhs, Fir.evalArgs, zero] using evaluation
    subst logical
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    have hΓ : (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) = Γ' := by
      simpa [Own.Plain.bindCtx, zero] using hbind
    subst hΓ
    have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x])
        (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
        (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex Δ
        sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals := by
      cases hcv : Own.Plain.ctor0Valid F.ctors ctor with
      | true =>
        simp only [↓reduceIte]
        exact before.owned.pre.bindImmUniq fresh (Own.Proof.den_ctor0 H ctor)
          ⟨(fun _ h => by cases h), Own.Plain.ctor0Valid_ok hcv⟩ before.owned.counts
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact before.owned.pre.bindImm fresh (Own.Proof.den_ctor0 H ctor)
          (fun _ h => by cases h) before.owned.counts
    have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have pureRhs : Scalar.PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    have effect : Own.evalRhs .rc P.base.tables source.env H (Own.immRhs (.ctor ctor [])) =
        .ok (.ctor0 ctor, H) := by
      simp [Own.immRhs, Own.evalRhs, Own.evalArgs, zero, fieldless]
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout pureRhs
    have hlen := arr_source_stage_len P (arrRawSource config P pairs)
    have hpow : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natPow]? =
        some Rt.Procs.natPow := arrRaw_natPow hlen main ll
    have hgcd : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natGcd]? =
        some Rt.Procs.natGcd := arrRaw_natGcd hlen main ll
    rcases arr_scalar_frame_step admission.noArrCtor hpow hgcd before.frame supply head pureRhs
        (fun _ _ h => by cases h) real effect before.running memory context callers with
        scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : ArrActivation F P pairs
          (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
          external (live ++ [x])
          (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
          (sourceEnv.insert x (.ctor ctor []))
          (ownedEnv.insert x (.ctor0 ctor)) roots lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction)
          function { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, continuation (.ctor0 ctor), frame, bodyScope, running, fused,
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
      exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals (live ++ [x])
          (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
          (sourceEnv.insert x (.ctor ctor []))
          (ownedEnv.insert x (.ctor0 ctor)) roots lex ownedJoins sourceFunction function
          { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after memory context
          base bump limit regionBytes slots lists callers sourceLookup activation heap)
    · exact ArrResultAt.of_fails failed

/-- **`.bind x (.prim op args) k`** for any non-array primitive (`op.isArr = false`). -/
theorem arr_scalar_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Lam.Prim) (notArr : op.isArr = false) (args : List Fir.Arg)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args) notArr with
    stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    obtain ⟨fresh, _, bodyScope⟩ := scope
    have pins := Own.Plain.checkBoolPins_sound
      (checkScopedProgram_ownedParts admission.scopedProgram).2.1
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed notArr
    obtain ⟨u, hneed, hΓ⟩ := Own.Plain.except_bind_ok hbind
    have hΓ := Own.Plain.except_pure_ok hΓ
    subst hΓ
    have havail := Own.Plain.Ctx.needArgs_avail hneed
    obtain ⟨values, logicalArgs, arguments, sourceArgs, denArgs⟩ :=
      Own.Plain.needArgs_sem before.owned.den havail
    have primitive : Fir.primResult F op logicalArgs = .ok logical := by
      simpa only [Fir.evalRhs, sourceArgs] using evaluation
    obtain ⟨value, result, den, immediate⟩ :=
      Own.Plain.primResult_immUniq pins denArgs notArr primitive
    have argsImmediate := Own.Plain.primResult_args_immUniq denArgs notArr primitive
    obtain ⟨owned', pre', refs⟩ := before.owned.pre.immArgs (Own.Plain.primImmArgs op args.length)
      args (fun y hy => by
        refine ⟨havail y hy, ?_⟩
        obtain ⟨v, _, hv, _, _⟩ := before.owned.den y (havail y hy)
        exact ⟨v, hv, argsImmediate v (Own.Plain.evalArgs_mem arguments hy hv)⟩)
    have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (owned' ++ slotVals) :=
      Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
    have state := pre'.bindImmUniq fresh den immediate (refsAll.balance before.owned.counts)
    have lexicalEffect : Own.evalRhs .rc ({ ctors := F.ctors, known := F.known } : Own.Tables)
        ownedEnv H (.fir (.prim op args)) = .ok (value, H) := by
      simp [Own.evalRhs, arguments, result, Sem.Result.map]
    have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
    have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.fir (.prim op args)) =
        .ok (value, H) := by
      rw [htables]; exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 lexicalEffect
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    have hlen := arr_source_stage_len P (arrRawSource config P pairs)
    have hpow : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natPow]? =
        some Rt.Procs.natPow := arrRaw_natPow hlen main ll
    have hgcd : (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[(arrTablesOf P pairs).natGcd]? =
        some Rt.Procs.natGcd := arrRaw_natGcd hlen main ll
    rcases arr_scalar_frame_step admission.noArrCtor hpow hgcd before.frame supply head trivial
        (fun a _ h => by cases h; cases notArr) real fullEffect before.running
        memory context callers with scalar | failed
    · obtain ⟨charge, after, running, trace, frame, fused⟩ := scalar
      have activation : ArrActivation F P pairs
          (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses
          external (live ++ [x])
          ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, continuation value, frame, bodyScope, running, fused,
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
      have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
        (HeapHistory.refl _ _) (by omega)
        (next H addresses external retUniq priv rslots slotVals (live ++ [x])
          ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ArrResultAt.of_fails failed

end ScalarSteps

/-! ## Section 4: Constructor Allocation (`ctor.arity > 0`) on `UnifiedAllocatorReady` -/

private theorem publishFields_memFrame {mem : X86.Memory} {a : Lir.Word} {words : Nat → Lir.Word}
    {count cls : Nat} (hfit : a.toNat + classBytes cls < 2 ^ 63)
    (hbytes : 8 * (count + 1) ≤ classBytes cls) :
    MemFrame mem (publishFields mem a words (List.range count)) (CellBytes a cls) := by
  have hgen : ∀ (idxs : List Nat) (m : X86.Memory),
      (∀ i ∈ idxs, i < count) →
      MemFrame m (publishFields m a words idxs) (CellBytes a cls) := by
    intro idxs
    induction idxs with
    | nil => intro m _; exact MemFrame.refl m (CellBytes a cls)
    | cons i rest ih =>
      intro m hi
      have hlt : i < count := hi i List.mem_cons_self
      have hfa : (fieldAddress a i).toNat = a.toNat + 8 * (i + 1) :=
        fieldAddress_nat (by omega) hlt
      have h1 : MemFrame m (m.write .w64 (fieldAddress a i) (words i)) (CellBytes a cls) := by
        refine (MemFrame.write m .w64 (fieldAddress a i) (words i) (by simp only [X86.Width.bytes]; rw [hfa]; omega)).mono ?_
        intro y hy; unfold Span at hy; rw [hfa] at hy; simp [X86.Width.bytes] at hy
        exact ⟨by omega, by omega⟩
      exact h1.trans (ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj)))
  exact hgen (List.range count) mem (fun i hi => List.mem_range.mp hi)

private theorem arrayAllocator_frame_cell {mem mem' : X86.Memory} {context base bump limit a : Lir.Word}
    {lists : Nat → List Lir.Word} {cls : Nat}
    (ha : ArrayAllocator mem context base bump limit lists)
    (hfr : MemFrame mem mem' (CellBytes a cls))
    (halloc : Allocated base bump lists a (classBytes cls)) :
    ArrayAllocator mem' context base bump limit lists :=
  ha.frame hfr (fun k hk => Allocated.not_allocBytes ha halloc k hk.1 hk.2)

private theorem arr_freeChain_write64_frame {mem : X86.Memory} {wa val : Lir.Word} {chain : List Lir.Word}
    (hchain : FreeChain mem chain) (hwa : wa.toNat + 8 ≤ 2 ^ 64)
    (hfit : ∀ a ∈ chain, a.toNat + 8 ≤ 2 ^ 64)
    (hsep : ∀ a ∈ chain, a.toNat + 8 ≤ wa.toNat ∨ wa.toNat + 8 ≤ a.toNat) :
    FreeChain (mem.write .w64 wa val) chain := by
  induction chain with
  | nil => trivial
  | cons a tail ih =>
    obtain ⟨hw, ht⟩ := hchain
    exact ⟨wordAt_write64_disjoint hw hwa (hfit a (by simp)) (hsep a (by simp)),
      ih ht (fun b hb => hfit b (by simp [hb])) (fun b hb => hsep b (by simp [hb]))⟩

private theorem arr_pop_free_head_ge1 {mem : X86.Memory} {context base bump limit : Lir.Word}
    {freeLists : Nat → List Lir.Word}
    (h : ArrayAllocator mem context base bump limit freeLists)
    {cls : Nat} {addr : Lir.Word} {tail : List Lir.Word}
    (hlo : 1 ≤ cls) (hhi : cls ≤ maxClass) (hlist : freeLists cls = addr :: tail) :
    let headAddr := freeHeadAddress context (UInt64.ofNat cls)
    let mem1 := mem.write .w64 headAddr (tail.headD 0)
    ArrayAllocator mem1 context base bump limit (Rt.Rc.Gen.popFree freeLists cls) := by
  intro headAddr mem1
  have hcl := h.context_lower
  have hcf := h.context_fit
  have hcb := h.context_before
  have hlim := h.limit_fit
  have hbn := h.bump_toNat
  have hln := h.limit_toNat
  have hhn : headAddr.toNat = context.toNat + 8 * cls := h.freeHead_toNat hhi
  have hmem_old : ∀ c a, a ∈ Rt.Rc.Gen.popFree freeLists cls c → a ∈ freeLists c := by
    intro c a ha
    by_cases hce : c = cls
    · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Rt.Rc.Gen.popFree, hlist] using ha)
    · simpa [Rt.Rc.Gen.popFree, hce] using ha
  refine ⟨h.context_lower, h.context_fit, h.context_before, h.base_le_bump, h.bump_le_limit,
    h.limit_fit, h.bump_aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wordAt_write64_disjoint h.bump_word (by omega) (by rw [hbn]; omega) (Or.inl (by rw [hbn]; omega))
  · exact wordAt_write64_disjoint h.limit_word (by omega) (by rw [hln]; omega) (Or.inl (by rw [hln]; omega))
  · intro j hj; simpa [mem1, X86.Memory.write] using h.bump_writable j hj
  · intro a ha1 ha2; simpa [mem1, X86.Memory.write] using h.arena_access a ha1 ha2
  · intro c hc1 hc2
    by_cases hce : c = cls
    · subst hce
      simpa [Rt.Rc.Gen.popFree, hlist, mem1] using wordAt_write64 (v := tail.headD 0) (h.free_heads c hc1 hc2).readable
    · have hhn_c := h.freeHead_toNat hc2
      have hsep : (freeHeadAddress context (UInt64.ofNat c)).toNat + 8 ≤ headAddr.toNat ∨
          headAddr.toNat + 8 ≤ (freeHeadAddress context (UInt64.ofNat c)).toNat := by omega
      simpa [Rt.Rc.Gen.popFree, hce] using wordAt_write64_disjoint (h.free_heads c hc1 hc2) (by omega) (by omega) hsep
  · intro c hc1 hc2 j hj; simpa [mem1, X86.Memory.write] using h.head_writable c hc1 hc2 j hj
  · intro c
    have hch_old : FreeChain mem (Rt.Rc.Gen.popFree freeLists cls c) := by
      by_cases hce : c = cls
      · subst hce; have hc := h.free_chains c; rw [hlist] at hc; simpa [Rt.Rc.Gen.popFree, hlist] using hc.2
      · simpa [Rt.Rc.Gen.popFree, hce] using h.free_chains c
    exact arr_freeChain_write64_frame hch_old (by omega)
      (fun a ha => by
        have hpos := h.free_cls_pos c a (hmem_old c a ha)
        have h8 : 8 ≤ classBytes c := by have := classWords_pos hpos.1; unfold classBytes; omega
        have hin := h.free_in_arena c a (hmem_old c a ha)
        have hbl := h.bump_le_limit
        omega)
      (fun a ha => Or.inr (by have := h.free_in_arena c a (hmem_old c a ha); omega))
  · intro c
    by_cases hce : c = cls
    · subst hce; have hnd := h.free_distinct c; rw [hlist, List.nodup_cons] at hnd
      simpa [Rt.Rc.Gen.popFree, hlist] using hnd.2
    · simpa [Rt.Rc.Gen.popFree, hce] using h.free_distinct c
  · intro c a ha; exact h.free_cls_pos c a (hmem_old c a ha)
  · intro c a ha; exact h.free_in_arena c a (hmem_old c a ha)
  · intro c₁ c₂ a₁ a₂ ha₁ ha₂; exact h.free_disjoint c₁ c₂ a₁ a₂ (hmem_old c₁ a₁ ha₁) (hmem_old c₂ a₂ ha₂)

/-- Execute a non-fieldless constructor allocation wrapper (`allocationWrapper`) on
`UnifiedAllocatorReady` via `Gen.alloc_free` / `Gen.alloc_bump` / `Gen.alloc_short` +
`UnifiedAllocatorReady.install_fresh_cell`. -/
theorem arr_alloc_ctor_wrapper_step
    {lp : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env}
    {H : Heap} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {ctor : Fir.CtorInfo} {fields : List RVal} {words : Nat → Lir.Word}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hHok : HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem (fun k => external k + refsIn k fields)
      context base bump limit slots lists)
    (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields) (htag : ctor.tag ≤ Rt.maxTag)
    (hneArr : ctor.key ≠ .arr) (hlen : fields.length = ctor.arity)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[wrapper]? = some (allocationWrapper procedure ctor.arity))
    (hproc : lp.funcs[procedure]? = some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)))
    (henv : ∀ i < ctor.arity, env[i]? = some (words i))
    (hvals : ∀ j v, fields[j]? = some v → valueWord addresses v = some (words j))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdest : caller.dsts = [destination]) :
    (∃ address bump' mem' slots' lists',
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
        mem' (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields }).1])
        context base bump' limit slots' lists' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert destination address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  let cls := Rt.Rc.Gen.fieldsClass ctor.arity
  let L := CellLayout.ofFields ctor.arity ctor.tag
  let body : Body := { ctor, fields }
  have hLok : L.ok = true := (Rt.Rc.Gen.ofFields_layout hpos hsmall htag).1
  have hLcls : L.cls? = some cls := (Rt.Rc.Gen.ofFields_layout (tag := ctor.tag) hpos hsmall htag).2
  obtain ⟨hcls2, hclsMax, hcb16, hcbMax, hwordsLe⟩ := Rt.Rc.Gen.layout_class hLok hLcls
  have hcls1 : 1 ≤ cls := by omega
  have hclassOf : Rt.Rc.Gen.classOf ctor = cls := by
    rw [Rt.Rc.Gen.classOf_fields hnsc (by omega), hnobj]
  have h8le : 8 * (ctor.arity + 1) ≤ classBytes cls := by
    have h1 : 8 * (1 + ctor.arity) ≤ classBytes cls := by
      simpa [L, CellLayout.ofFields, CellLayout.words] using hwordsLe
    omega
  have hbalFields : Balance H external fields := by
    intro k
    have hb := hready.idle.balance k
    simp only [unifiedCursorTokens, List.map_nil, List.flatten_nil, List.append_nil,
      Option.toList_none, refsIn, Nat.add_zero] at hb
    omega
  have hfieldsLive : ∀ child, .loc child ∈ body.fields → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) := by
    intro child hmem
    have hposR : 0 < refsIn child fields := Own.Rc.refsIn_pos hmem
    have hbk := hbalFields child
    have hdy : 0 < dynCount H child := by omega
    cases hc : H.cell? child with
    | none => simp [dynCount, hc] at hdy
    | some c =>
      cases c with
      | dead => simp [dynCount, hc] at hdy
      | live cr m cb =>
        cases m with
        | static => simp [dynCount, hc] at hdy
        | dyn => exact ⟨cr, cb, rfl⟩
  have hfieldsBnd : ∀ v ∈ fields, Own.Plain.Bounded H.size v := by
    intro v hv
    cases v with
    | lit _ | ctor0 _ | erased => trivial
    | loc ch =>
      obtain ⟨_, _, hch⟩ := hfieldsLive ch hv
      exact Own.Proof.cell?_some hch
  have hbalAlloc : Balance (H.alloc .rc body).2
      (fun k => external k + refsIn k [(H.alloc .rc body).1]) [] := by
    have ha := Own.Rc.balance_alloc (b := body) hbalFields
    intro k; have := ha k; simp only [refsIn, Nat.add_zero] at this ⊢; omega
  have hcb := hready.idle.context_before
  have hcl := hready.idle.context_lower
  have hcf := hready.idle.context_fit
  have hbounds := hready.idle.bounds
  have hheadEq : Rt.Rc.Gen.headAddress context cls = freeHeadAddress context (UInt64.ofNat cls) :=
    Rt.Rc.Gen.headAddress_eq context cls
  have hheadNat : (Rt.Rc.Gen.headAddress context cls).toNat = context.toNat + 8 * cls := by
    rw [hheadEq]; exact Rt.Rc.Gen.freeHead_toNat hcf hclsMax
  have hwh := hready.idle.free_heads cls hcls1 hclsMax
  cases hlist : lists cls with
  | cons a tail =>
    obtain ⟨s, hsMem, haEq, hclsEq, hsFree⟩ := hready.idle.free_placed cls a (by rw [hlist]; exact List.mem_cons_self)
    subst haEq
    have hclsS : s.cls = cls := hclsEq
    have hsv := hready.idle.slot_valid s hsMem
    rw [hclsS] at hsv
    have hfc := hready.idle.free_chains cls
    rw [hlist] at hfc hwh
    obtain ⟨hlinkWord, hlinkTail⟩ := hfc
    have hnz : s.address ≠ 0 := hsv.2.2.2.1
    have hheadLoad : Lir.loadWord mem .w64 .zero (Rt.Rc.Gen.headAddress context cls) = some s.address := by
      rw [hheadEq]; simp [Lir.loadWord, hwh.read64]
    have hlinkLoad : Lir.loadWord mem .w64 .zero s.address = some (tail.headD 0) := by
      simp [Lir.loadWord, hlinkWord.read64]
    have hwHead : ∀ j < 8, mem.writable (Rt.Rc.Gen.headAddress context cls + UInt64.ofNat j) = true := by
      intro j hj; rw [hheadEq]; exact hready.idle.head_writable cls hcls1 hclsMax j hj
    have hsAcc : ∀ j < classBytes cls,
        mem.readable (s.address + UInt64.ofNat j) = true ∧
        mem.writable (s.address + UInt64.ofNat j) = true := by
      intro j hj
      have hjNat : (s.address + UInt64.ofNat j).toNat = s.address.toNat + j := addr_toNat (by omega)
      exact hready.arena_access (s.address + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
    have hwHdr : ∀ j < 8, mem.writable (s.address + UInt64.ofNat j) = true :=
      fun j hj => (hsAcc j (by omega)).2
    have hwPay : ∀ i < ctor.arity, ∀ j < 8,
        mem.writable (fieldAddress s.address i + UInt64.ofNat j) = true := by
      intro i hi j hj
      rw [fieldAddress_byte]
      exact (hsAcc (8 * (i + 1) + j) (by omega)).2
    have hstar := allocation_free_wrapper hpos hsmall htag hnz hheadLoad hlinkLoad hwHead hwHdr
      hwrap hproc henv hwPay caller callers hdest
    let resMem := Rt.Rc.Gen.reserveFree mem context s.address (tail.headD 0) L cls
    let mem' := publishFields resMem s.address words (List.range ctor.arity)
    have hfr1 : MemFrame mem (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0))
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write mem .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)
        (by simp only [X86.Width.bytes]; rw [hheadNat]; omega)).mono ?_
      intro y hy; left; unfold Span at hy; rw [hheadNat] at hy; simp [X86.Width.bytes] at hy
      unfold AllocBytes; left; exact ⟨by omega, by omega⟩
    have hfr2 : MemFrame (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)) resMem
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) := by
      refine (MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono ?_
      intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
      unfold CellBytes; exact ⟨by omega, by omega⟩
    have hfr3 : MemFrame resMem mem'
        (fun y => AllocBytes context lists y ∨ CellBytes s.address cls y) :=
      (publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
    have hfrAll := hfr1.trans (hfr2.trans hfr3)
    have halPop : ArrayAllocator (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0))
        context base bump limit (Rt.Rc.Gen.popFree lists cls) := by
      rw [hheadEq]
      exact arr_pop_free_head_ge1 hready.toArrayAllocator hcls1 hclsMax hlist
    have hfrCell : MemFrame (mem.write .w64 (Rt.Rc.Gen.headAddress context cls) (tail.headD 0)) mem'
        (CellBytes s.address cls) :=
      ((MemFrame.write _ .w64 s.address _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
        unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
        (publishFields_memFrame (by omega) h8le)
    have hAllocFree : Allocated base bump (Rt.Rc.Gen.popFree lists cls) s.address (classBytes cls) := by
      refine ⟨hsv.2.2.2.2.1, hsv.2.2.2.2.2, fun c a ha => ?_⟩
      have hOld : a ∈ lists c := by
        by_cases hce : c = cls
        · subst hce; rw [hlist]; exact List.mem_cons_of_mem _ (by simpa [Rt.Rc.Gen.popFree, hlist] using ha)
        · simpa [Rt.Rc.Gen.popFree, hce] using ha
      have hne : c ≠ cls ∨ a ≠ s.address := by
        by_cases hce : c = cls
        · subst hce
          have hnd := hready.toArrayAllocator.free_distinct cls
          rw [hlist, List.nodup_cons] at hnd
          have haTail : a ∈ tail := by simpa [Rt.Rc.Gen.popFree, hlist] using ha
          exact Or.inr (fun heq => hnd.1 (heq ▸ haTail))
        · exact Or.inl hce
      rcases hready.toArrayAllocator.free_disjoint c cls a s.address hOld (by rw [hlist]; exact List.mem_cons_self) with
        ⟨rfl, rfl⟩ | h1 | h2
      · exfalso; rcases hne with hne1 | hne2
        · exact hne1 rfl
        · exact hne2 rfl
      · exact Or.inl h1
      · exact Or.inr h2
    have hal' := arrayAllocator_frame_cell halPop hfrCell hAllocFree
    have hdrWord : WordAt resMem s.address (dynamicHeader ctor.arity cls ctor.tag 1) :=
      wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hsAcc j (by omega)).1)
    obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag hdrWord
    have hresCell : ReservedCell resMem s.address body := {
      fields_positive := by rw [hlen]; exact hpos
      fields_small := by rw [hlen]; exact hsmall
      tag := htag
      nobj := by rw [hlen]; exact hnobj
      nscalar := hnsc
      shared := by rw [hlen]; exact hshared
      nonzero := hnz
      aligned := hsv.2.2.1
      fit := by rw [hlen]; show s.address.toNat + classBytes cls < 2 ^ 63; omega
      readable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveFree, X86.Memory.write] using (hsAcc j hj).1
      writable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveFree, X86.Memory.write] using (hsAcc j hj).2
      header := by rw [hlen]; exact hhdr
      count := hcnt
    }
    have hliveCtor : Gen.LiveCell (placeAddr addresses H.size s.address) mem' s.address 1 body := by
      have hp := hresCell.publish (placeAddr addresses H.size s.address) words (fun j v hj => by
        have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
        have hval := hvals j v hj
        cases v with
        | lit l => cases l <;> exact hval
        | ctor0 _ | erased => exact hval
        | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
      simpa only [mem', body, hlen] using hp
    have hstep : AllocStep bump lists cls s.address bump (Rt.Rc.Gen.popFree lists cls) :=
      Or.inl ⟨by simp [Rt.Rc.Gen.popFree, hlist], fun c hc => by simp [Rt.Rc.Gen.popFree, hc], rfl⟩
    obtain ⟨slots', hready'⟩ := hready.install_fresh_cell hHok hstep hcls1 hclsMax hal'
      (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
    exact .inl ⟨s.address, bump, mem', slots', Rt.Rc.Gen.popFree lists cls, hready', hstar⟩
  | nil =>
    have hheadLoad : Lir.loadWord mem .w64 .zero (Rt.Rc.Gen.headAddress context cls) = some 0 := by
      rw [hheadEq]; rw [hlist] at hwh; simp [Lir.loadWord, hwh.read64]
    have hbumpLoad : Lir.loadWord mem .w64 .zero (bumpAddress context) = some bump := by
      simp [Lir.loadWord, hready.bump_word.read64]
    have hlimLoad : Lir.loadWord mem .w64 .zero (limitAddress context) = some limit := by
      simp [Lir.loadWord, hready.limit_word.read64]
    have hnextNat : (bump + UInt64.ofNat (classBytes cls)).toNat = bump.toNat + classBytes cls :=
      addr_toNat (by omega)
    have hcarry : ¬ bump + UInt64.ofNat (classBytes cls) < bump := by
      rw [UInt64.lt_iff_toNat_lt, hnextNat]; omega
    by_cases hspace : bump.toNat + classBytes cls ≤ limit.toNat
    · have hfitCond : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = true := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_true_eq, UInt64.le_iff_toNat_le, hnextNat]
        exact hspace
      have hbAcc : ∀ j < classBytes cls,
          mem.readable (bump + UInt64.ofNat j) = true ∧ mem.writable (bump + UInt64.ofNat j) = true := by
        intro j hj
        have hjNat : (bump + UInt64.ofNat j).toNat = bump.toNat + j := addr_toNat (by omega)
        exact hready.arena_access (bump + UInt64.ofNat j) (by rw [hjNat]; omega) (by rw [hjNat]; omega)
      have hevalBump := Rt.Rc.Gen.alloc_bump mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitCond hready.bump_writable
        (fun j hj => (hbAcc j (by omega)).2)
      let next := bump + UInt64.ofNat (classBytes cls)
      let resMem := Rt.Rc.Gen.reserveBump mem context bump next L cls
      let mem' := publishFields resMem bump words (List.range ctor.arity)
      have hwPay : ∀ i < ctor.arity, ∀ j < 8,
          resMem.writable (fieldAddress bump i + UInt64.ofNat j) = true := by
        intro i hi j hj
        rw [fieldAddress_byte]
        simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc (8 * (i + 1) + j) (by omega)).2
      have hstar := allocation_wrapper_success hpos hsmall htag hevalBump hwrap hproc henv hwPay
        caller callers hdest
      have ha0 := hready.toArrayAllocator
      have hbmNat : (bumpAddress context).toNat = context.toNat - 40 := by
        simpa [bumpAddress] using ha0.bump_toNat
      have hfr1 : MemFrame mem (mem.write .w64 (bumpAddress context) next)
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write mem .w64 (bumpAddress context) next
          (by simp only [X86.Width.bytes]; rw [hbmNat]; omega)).mono ?_
        intro y hy; left; unfold Span at hy; rw [hbmNat] at hy; simp [X86.Width.bytes] at hy
        unfold AllocBytes; left; exact ⟨by omega, by omega⟩
      have hfr2 : MemFrame (mem.write .w64 (bumpAddress context) next) resMem
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) := by
        refine (MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono ?_
        intro y hy; right; unfold Span at hy; simp [X86.Width.bytes] at hy
        unfold CellBytes; exact ⟨by omega, by omega⟩
      have hfr3 : MemFrame resMem mem'
          (fun y => AllocBytes context lists y ∨ CellBytes bump cls y) :=
        (publishFields_memFrame (by omega) h8le).mono (fun _ hy => Or.inr hy)
      have hfrAll := hfr1.trans (hfr2.trans hfr3)
      have halBump : ArrayAllocator (mem.write .w64 (bumpAddress context) next)
          context base next limit lists :=
        (ha0.advance_bump hspace).2.1
      have hfrCell : MemFrame (mem.write .w64 (bumpAddress context) next) mem' (CellBytes bump cls) :=
        ((MemFrame.write _ .w64 bump _ (by simp only [X86.Width.bytes]; omega)).mono (fun y hy => by
          unfold Span at hy; simp [X86.Width.bytes] at hy; exact ⟨by omega, by omega⟩)).trans
          (publishFields_memFrame (by omega) h8le)
      have hAllocBump : Allocated base next lists bump (classBytes cls) :=
        ⟨hbounds.1, by rw [hnextNat]; omega, fun c a ha => Or.inl (hready.toArrayAllocator.free_in_arena c a ha).2.1⟩
      have hal' := arrayAllocator_frame_cell halBump hfrCell hAllocBump
      have hdrWord : WordAt resMem bump (dynamicHeader ctor.arity cls ctor.tag 1) :=
        wordAt_write64 (fun j hj => by simpa [X86.Memory.write] using (hbAcc j (by omega)).1)
      obtain ⟨hhdr, hcnt⟩ := unique_header_reads hsmall htag hdrWord
      have hbnz : bump ≠ 0 := fun hz => by
        rw [hz] at hbounds; simp only [UInt64.toNat_zero] at hbounds; unfold maxClass at hcb; omega
      have hresCell : ReservedCell resMem bump body := {
        fields_positive := by rw [hlen]; exact hpos
        fields_small := by rw [hlen]; exact hsmall
        tag := htag
        nobj := by rw [hlen]; exact hnobj
        nscalar := hnsc
        shared := by rw [hlen]; exact hshared
        nonzero := hbnz
        aligned := hready.bump_aligned
        fit := by rw [hlen]; show bump.toNat + classBytes cls < 2 ^ 63; omega
        readable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc j hj).1
        writable := fun j hj => by rw [hlen] at hj; simpa [resMem, Rt.Rc.Gen.reserveBump, X86.Memory.write] using (hbAcc j hj).2
        header := by rw [hlen]; exact hhdr
        count := hcnt
      }
      have hliveCtor : Gen.LiveCell (placeAddr addresses H.size bump) mem' bump 1 body := by
        have hp := hresCell.publish (placeAddr addresses H.size bump) words (fun j v hj => by
          have hbv := hfieldsBnd v (List.mem_of_getElem? hj)
          have hval := hvals j v hj
          cases v with
          | lit l => cases l <;> exact hval
          | ctor0 _ | erased => exact hval
          | loc l => simpa [valueWord, placeAddr, Nat.ne_of_lt hbv] using hval)
        simpa only [mem', body, hlen] using hp
      have hstep : AllocStep bump lists cls bump next lists := Or.inr ⟨hlist, rfl, rfl, rfl⟩
      obtain ⟨slots', hready'⟩ := hready.install_fresh_cell hHok hstep hcls1 hclsMax hal'
        (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
      exact .inl ⟨bump, next, mem', slots', lists, hready', hstar⟩
    · have hfitFalse : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, hnextNat]
        omega
      have hshort := Rt.Rc.Gen.alloc_short mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitFalse
      exact .inr (allocation_wrapper_failure hpos hsmall htag hshort hwrap hproc (caller :: callers))

private theorem arr_alloc_takeArgs_noPriv {Γ Γ₁ : Ctx} {ρo : Own.Env} {priv : Nat → Prop}
    (hpriv : ∀ l, priv l → ∀ x, Γ.avail x = true → ρo.get? x ≠ some (.loc l))
    {args : List Fir.Arg} {vs : List RVal}
    (hev : Own.evalArgs ρo args = some vs) (ht : Γ.takeArgs args = .ok Γ₁) :
    ∀ l, priv l → refsIn l vs = 0 := by
  intro l hl
  by_cases hnz : refsIn l vs = 0
  · exact hnz
  · exfalso
    have hmem : RVal.loc l ∈ vs := Own.Plain.mem_of_refsIn_pos (by omega)
    have hfind : ∀ (as' : List Fir.Arg) (vs' : List RVal) (Γa Γb : Ctx),
        Own.evalArgs ρo as' = some vs' → Γa.takeArgs as' = .ok Γb → Own.Plain.Ctx.Weaker Γa Γ →
        RVal.loc l ∈ vs' → False := by
      intro as'
      induction as' with
      | nil => intro vs' _ _ hev' _ _ hm'; simp [Own.evalArgs] at hev'; subst hev'; cases hm'
      | cons a as'' ih =>
        intro vs' Γa Γb hev' hta' hwa hm'
        cases ha : Own.evalArg ρo a with
        | none => simp [Own.evalArgs, ha] at hev'
        | some v0 =>
          cases has : Own.evalArgs ρo as'' with
          | none => simp [Own.evalArgs, ha, has] at hev'
          | some vs'' =>
            have : v0 :: vs'' = vs' := by simpa [Own.evalArgs, ha, has] using hev'
            subst this
            simp only [Own.Plain.Ctx.takeArgs] at hta'
            cases hta0 : Γa.takeArg a with
            | error _ => rw [hta0] at hta'; cases hta'
            | ok Γm =>
              rw [hta0] at hta'
              rcases List.mem_cons.mp hm' with hEq | hm''
              · subst hEq
                cases a with
                | lit _ | erased => simp [Own.evalArg] at ha
                | var y =>
                  have havy : Γa.avail y = true := by
                    rcases Own.Plain.Ctx.take_ok hta0 with ⟨hi', _⟩ | ⟨_, n, hn, _⟩
                    · simp [Own.Plain.Ctx.avail_eq, hi']
                    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
                  exact hpriv l hl y (hwa.avail havy) ha
              · exact ih vs'' Γm Γb has hta' ((Own.Plain.Ctx.takeArg_weaker hta0).trans hwa) hm''
    exact hfind args vs Γ Γ₁ hev ht (Own.Plain.Ctx.Weaker.refl Γ) hmem

section AllocStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.bind x (.ctor ctor args) k`** with `0 < ctor.arity` on the certified RC array route. -/
theorem arr_allocation_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, rhsScope, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
  have nonzero : (ctor.arity == 0) = false := by simp; omega
  simp only [Own.Plain.bindCtx, nonzero, Bool.false_eq_true, ↓reduceIte] at hbind
  obtain ⟨Γ₁, taken, hΓ⟩ := Own.Plain.except_bind_ok hbind
  have hΓ := Own.Plain.except_pure_ok hΓ
  subst hΓ
  obtain ⟨fields, logical, owned₁, ownArgs, sourceArgs, den, inv₁, refs, weaker⟩ :=
    Own.Plain.takeArgs_sem before.owned.takeInv taken
  have arity : fields.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans argsArity
  have logicalArity : logical.length = ctor.arity := den.length.symm.trans arity
  rw [Fir.eval_bind_ctor, Fir.evalRhs_ctor, sourceArgs]
  simp only [Sem.Result.ofOption, Sem.Result.bind_ok, ite_eq_left logicalArity]
  have refsAll : Own.Plain.SameRefs (roots ++ slotVals) (fields ++ (owned₁ ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append] at h1 ⊢; omega
  have frameArgs : Own.evalArgs source.env args = some fields :=
    Cfg.Proof.evalArgs_sub before.lexical.1 ownArgs
  obtain ⟨tail, bindingHead, _⟩ := bind_layout before.layout .erased
  have head : source.rest = .bind x (.alloc ctor args .shared) :: tail := bindingHead
  have real := checked_binding_real admission.scopedProgram before.layout sourceLookup
    (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  obtain ⟨actual, _, hcons, _, _⟩ := before.frame.cursor.next head
  obtain ⟨_, hflen, hall, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
  have hflF : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hshape⟩
  · rw [hflF] at hflT; cases hflT
  rw [hshape] at hcons
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned₁ ++ slotVals) l + refsIn l fields)
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have := refsAll l; simp only [holdRoots, refsIn_append] at this ⊢; omega
  -- Extract constructor entry in `(layoutOf P).ctors[idx]?`
  obtain ⟨lamC, hlamC, hlamTag, hlamAr, hshared⟩ := ctorIndex_binding hof positive hci
  have hnobj : ctor.nobj = ctor.arity := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]; rfl
  have hnsc : ctor.nscalar = 0 := by
    unfold Fir.CtorInfo.ofKey at hof
    cases hf : P.base.ctors.find? (·.key == ctor.key) with
    | none => simp [hf] at hof
    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hof; rw [← hof]
  let lp := arrSourceStage P (arrRawSource config P pairs) main ll
  rcases before.frame.cursor.call head hcons memory context callers with success | failure
  · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
    obtain ⟨argWords, hevalArgs, hrelWords, _⟩ :=
      fused_operands_words before.frame.words hop hliveArgs frameArgs
    have hlenWords : argWords.length = ctor.arity := hrelWords.length_eq.symm.trans arity
    have hlenSpan := arr_source_stage_len P (arrRawSource config P pairs)
    have hwrap : lp.funcs[(layoutOf P).allocWrapper idx]? =
        some (allocationWrapper ((layoutOf P).allocProc idx) ctor.arity) := by
      simpa [lp, arrSourceStage, hlamAr] using arrRaw_alloc_wrapper hlenSpan main idx hlamC ll
    have hproc : lp.funcs[(layoutOf P).allocProc idx]? =
        some (Rt.Rc.Gen.alloc (CellLayout.ofFields ctor.arity ctor.tag)) := by
      simpa [lp, arrSourceStage, hlamAr, hlamTag] using arrRaw_alloc_proc hlenSpan main idx hlamC ll
    obtain ⟨wEnv, hbindW, henvW⟩ := arr_bindParams_range ctor.arity argWords hlenWords
    have henterW : Lir.enter lp ((layoutOf P).allocWrapper idx) argWords =
        some { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } := by
      simp [Lir.enter, hwrap, allocationWrapper, hbindW]
    have hcall1 : Lir.step lp { mem := memory, ctx := context, stack := target :: callers } =
        .next
          { mem := memory, ctx := context,
            stack := { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } ::
              { target with pos := target.pos + 1, dsts := [x] } :: callers }
          true := by
      have hst := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfn hblk hpos hstmt hevalArgs henterW
      have hrun := before.running
      have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
        cases target; simp_all
      simpa [hteq] using hst
    let wordsFn : Nat → Lir.Word := fun i => argWords.getD i 0
    have henvFn : ∀ i < ctor.arity, wEnv[i]? = some (wordsFn i) := fun i hi => by
      have hgi := henvW i hi
      simp only [wordsFn, List.getD_eq_getElem?_getD]
      have hlt : i < argWords.length := by omega
      simp [List.getElem?_eq_getElem hlt, hgi]
    have hvalsFn : ∀ j v, fields[j]? = some v → valueWord addresses v = some (wordsFn j) := by
      intro j v hj
      obtain ⟨w, hgetW, hvw⟩ := hrelWords.get hj
      simp only [wordsFn, List.getD_eq_getElem?_getD, hgetW, Option.getD_some]
      exact hvw
    rcases arr_alloc_ctor_wrapper_step heap.ordered hreadySplit positive hsmall htag hneArr arity
        hnobj hnsc hshared hwrap hproc henvFn hvalsFn
        { target with pos := target.pos + 1, dsts := [x] } callers rfl with
        ⟨address, bump', mem', slots', lists', hready', hwrapStar⟩ | hfail
    · let allocated := H.alloc .rc { ctor, fields }
      obtain ⟨actualTail, actualHead, actualLayout⟩ := bind_layout before.layout allocated.1
      have tailEq : actualTail = tail := (List.cons.inj (actualHead.symm.trans bindingHead)).2
      subst actualTail
      have htrans := frame_allocation_transport (H := H) (body := { ctor, fields }) rfl
        before.frame.words before.frame.bounded real address
      have hpfEq : Native.placeFresh addresses H.size address = placeAddr addresses H.size address := by
        funext l; simp [Native.placeFresh, placeAddr]
      have hwords' : FusedWords (placeAddr addresses H.size address)
          (Rt.Proof.Fused (arrTablesOf P pairs) function) (funcFirst bodies source.fn sourceFunction)
          (source.env.insert x allocated.1) (target.env.insert x address) := by
        rw [← hpfEq]; exact htrans.1
      have hbound' : Own.Plain.EnvBounded allocated.2.size (source.env.insert x allocated.1) :=
        htrans.2
      have hframe' : ArrFrameState P pairs lp (placeAddr addresses H.size address) allocated.2.size
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] } :=
        ⟨before.frame.lookup,
          cont.withEnvs (source.env.insert x allocated.1) (target.env.insert x address) [],
          hwords', hbound', before.frame.compatible.bind x trivial⟩
      have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
        (source.env.insert x allocated.1)
      have hreach := Own.Plain.ReachablePreserved.alloc H external { ctor, fields }
      have hle : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
        have := refs l; rw [refsIn_append] at this; omega
      have pre₁ := before.owned.pre.weaker weaker inv₁.roots hle
      have hpriv_vs := arr_alloc_takeArgs_noPriv before.owned.privNoVar ownArgs taken
      have hloc_vs : ∀ l, pre₁.localPriv l → refsIn l fields = 0 := by
        intro l hl
        rcases hl with hpr | ⟨s, cls, u, hrs, hsl⟩ | ⟨z, huz, hiz, hz⟩
        · exact hpriv_vs l hpr
        · obtain ⟨sv, hsv, hrc⟩ := pre₁.rsetOk s cls u hrs
          have : sv = .loc l := Option.some.inj (hsv.symm.trans hsl); subst this
          rcases hrc with ⟨hc0, _⟩ | ⟨l', _, hEq', _, _, _, _, _, hrefs⟩
          · cases hc0
          · cases hEq'
            have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
              obtain ⟨sv', hsv', hrc'⟩ := before.owned.rsetOk s cls u (by rw [← weaker.rset]; exact hrs)
              have : sv' = .loc l := Option.some.inj (hsv'.symm.trans hsl); subst this
              rcases hrc' with ⟨hc0, _⟩ | ⟨l'', _, hEq'', _, _, _, _, _, hr0⟩
              · cases hc0
              · cases hEq''; exact hr0
            rw [refsIn_append, refs l, refsIn_append] at hrefs0; rw [refsIn_append] at hrefs; omega
        · obtain ⟨_, u', hu', hvu⟩ := pre₁.uniqOk z huz
          have : u' = .loc l := Option.some.inj (hu'.symm.trans hz); subst this
          obtain ⟨_, _, _, _, hrefs⟩ := hvu
          have hrefs0 : refsIn l (roots ++ slotVals) = 1 := by
            obtain ⟨_, u'', hu'', hvu0⟩ := before.owned.uniqOk z (weaker.isUniq z huz)
            have : u'' = .loc l := Option.some.inj (hu''.symm.trans hz); subst this
            obtain ⟨_, _, _, _, hr0⟩ := hvu0; exact hr0
          rw [refsIn_append, refs l, refsIn_append] at hrefs0; rw [refsIn_append] at hrefs; omega
      have hprivLoc : Own.Plain.PrivPreserved H allocated.2 pre₁.localPriv :=
        Own.Plain.PrivPreserved.alloc (fun l hl => (pre₁.localPriv_facts hl).1)
          (fun l hl => (pre₁.localPriv_facts hl).2) hloc_vs
      have hpresDen : ∀ v w, Own.Proof.Den H v w → Own.Proof.Den allocated.2 v w :=
        fun _ _ hd => hd.ext (Own.Proof.Ext.alloc .rc H { ctor, fields })
      have pre₂ := pre₁.transport hpresDen (fun v hv => hv.alloc _) hreach
        (fun _ _ _ _ _ _ hac => Own.Plain.asCtor_alloc hac) hprivLoc
      have hbal' : Balance allocated.2 external ((allocated.1 :: owned₁) ++ slotVals) := by
        have hba := Own.Rc.balance_alloc (b := { ctor, fields })
          (Own.Rc.balance_hold.mp (refsAll.balance before.owned.counts))
        have hr' := Own.Plain.balance_resume hba
        refine Own.Plain.SameRefs.balance ?_ hr'
        intro l; dsimp only [allocated]; simp only [List.cons_append, refsIn_append, refsIn]; omega
      have hfresh0 := before.owned.counts H.size
      rw [Own.Rc.dynCount_fresh, refsIn_append] at hfresh0
      have hcell' : allocated.2.cell? H.size = some (.live 1 .dyn { ctor, fields }) := by
        simpa [allocated, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H { ctor, fields }
      have hedge' : Own.Rc.edgeCount allocated.2 H.size = 0 := by
        dsimp only [allocated]
        rw [Own.Rc.edgeCount_alloc]
        show Own.Rc.edgeCount H H.size + refsIn H.size fields = 0
        have hfe : Own.Rc.edgeCount H H.size = 0 := by omega
        have hfr : refsIn H.size fields = 0 := by
          have := refsAll H.size; simp only [refsIn_append] at this; omega
        omega
      have hown0 : refsIn H.size (owned₁ ++ slotVals) = 0 := by
        have := refsAll H.size; simp only [refsIn_append] at this ⊢; omega
      have hdenNew : Own.Proof.Den allocated.2 allocated.1 (.ctor ctor logical) :=
        Own.Proof.den_alloc .rc H ctor den
      have huniqNew : Own.Plain.UniqVal F.ctors allocated.2 external ((allocated.1 :: owned₁) ++ slotVals) allocated.1 := by
        rw [Own.Proof.alloc_fst]
        exact ⟨{ ctor, fields }, hcell', by omega, hedge', by simp [refsIn, hown0]⟩
      have hnoPrivNew : ∀ l, pre₂.localPriv l → allocated.1 ≠ .loc l := fun l hl hEq => by
        rw [Own.Proof.alloc_fst] at hEq; cases hEq
        have := (pre₁.localPriv_facts hl).1; omega
      have state : Own.Plain.OwnedState (Own.Plain.signatures F) allocated.2 external (live ++ [x])
          (Γ₁.addUniqOwn x) (sourceEnv.insert x (.ctor ctor logical))
          (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex Δ sourceJoins ownedJoins
          borrows uniqs retUniq F.ctors F.known priv rslots slotVals :=
        pre₂.bindUniqOwned fresh hdenNew hbal' huniqNew hnoPrivNew
      have hfieldsOk : ∀ v ∈ fields, ArrValueCtorOk (arrTablesOf P pairs) v :=
        before.frame.compatible.args hliveArgs frameArgs
      have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
        simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
      have hbodyOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields } :=
        ⟨Or.inl ⟨⟨hof, hnotNat, htag⟩, hflF⟩, hfieldsOk⟩
      have hready'' : UnifiedAllocatorReady allocated.2 (placeAddr addresses H.size address)
          mem' (holdRoots external ((allocated.1 :: owned₁) ++ slotVals))
          context base bump' limit slots' lists' := by
        refine hready'.congr_external ?_
        funext l; dsimp only [allocated]; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
      have hbodyOrd : Own.Rc.BodyOk H.size { ctor, fields } :=
        ⟨arity, positive, fun loc hmem => arr_evalArgs_bounded before.frame.bounded frameArgs (.loc loc) hmem⟩
      have heap' : ArrHeapState P pairs allocated.2 (placeAddr addresses H.size address) mem'
          external ((allocated.1 :: owned₁) ++ slotVals) context base bump' limit regionBytes
          slots' lists' :=
        ⟨hready'', Own.Rc.heapOk_alloc heap.ordered hbodyOrd,
          heap.compatible.alloc hbodyOk, heap.extent⟩
      have activation : ArrActivation F P pairs lp allocated.2 (placeAddr addresses H.size address)
          external (live ++ [x]) (Γ₁.addUniqOwn x) Δ
          (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1)
          (allocated.1 :: owned₁) lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
          borrows uniqs retUniq priv rslots slotVals :=
        ⟨state, typed, actualLayout, hframe', bodyScope, rfl, hfused',
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
      have htrace := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
      have hhist : HeapHistory H.size addresses allocated.2.size (placeAddr addresses H.size address) :=
        ⟨by rw [Own.Proof.alloc_size]; omega, fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]⟩
      exact ArrResultAt.prefix htrace hreach (hprivLoc.mono (fun _ h => Or.inl h)) hhist (by omega)
        (next allocated.2 (placeAddr addresses H.size address) external retUniq priv rslots slotVals
          (live ++ [x]) (Γ₁.addUniqOwn x) Δ (sourceEnv.insert x (.ctor ctor logical))
          (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex ownedJoins sourceFunction
          function { source with rest := tail, env := source.env.insert x allocated.1 }
          { target with pos := target.pos + 1, env := target.env.insert x address, dsts := [] }
          mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
          activation heap')
    · exact ArrResultAt.of_fails (reaches_resource_fails
        (Sem.Reaches.star (Sem.Star.single (Lir.semStep_next.mpr hcall1)) hfail))
  · exact ArrResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)

end AllocStep

/-! ## Section 5: Projection (`.proj y key i`) on `UnifiedAllocatorReady` -/

/-- Projection over `UnifiedAllocatorReady`: either `Nat.succ` subtraction or a field load from a
`UnifiedLiveCell.ctor` (guaranteed non-array because `Rt.Lower.proj` looks up `key` in `T.ctors`). -/
theorem arr_projection_step
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    (hnoArr : !P.base.ctors.any (·.key == .arr) = true)
    (hnoZ : P.base.known.natZero ≠ some .arr) (hnoS : P.base.known.natSucc ≠ some .arr)
    {addresses : AddressMap} {bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    {H : Own.Heap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) (hcompat : ArrHeapCtorOk (arrTablesOf P pairs) H)
    (before : ArrFrameState P pairs lp addresses H.size bound fd source target)
    {x y : Nat} {key : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y key i) :: tail)
    (real : x < bound) {value : RVal}
    (effect : Own.evalRhs .rc P.base.tables source.env H (.proj y key i) = .ok (value, H))
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ after, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } 0
        { mem, ctx := context, stack := after :: callers } ∧
      ArrFrameState P pairs lp addresses H.size bound fd
        { source with rest := tail, env := source.env.insert x value } after ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) fd block
          { source with rest := tail, env := source.env.insert x value } := by
  obtain ⟨actual, rest, hcons, hrem, position⟩ := before.cursor.next head
  rw [arrConsume_proj] at hcons; cases hcons
  obtain ⟨fd', block, fnObj, starts, off, C, st, stF, hfd, hblk, hF, hlay, hstart, hH, hlow, hC,
    hl, ho, hsup, ⟨pre, hbody⟩, hfn, hlbl, hpos⟩ := position
  rw [before.lookup] at hfd; cases hfd
  have hnotLast : (fusable (arrTablesOf P pairs) (useCounts fd) block).isSome = true → rest ≠ [] := by
    intro hfs hempty
    subst hempty
    cases hfeq : fusable (arrTablesOf P pairs) (useCounts fd) block with
    | none => simp [hfeq] at hfs
    | some row =>
      obtain ⟨y', op', _, _, himp, _⟩ := fused_last hfeq hbody
      simp only [Cfg.Instr.bind.injEq] at himp
      cases himp.2
  obtain ⟨b1, st', hrun, hrestCase⟩ := rest_cons hlow hnotLast
  have hprojRun : (Rt.Lower.proj source.fn (arrTablesOf P pairs) x y key i).run st = .ok ((), st') ∧
      b1 = true ∧ (restAct source.fn (arrTablesOf P pairs) (useCounts fd) source.blk block rest).run st' = .ok ((), stF) := by
    have hrun' : (do Rt.Lower.proj source.fn (arrTablesOf P pairs) x y key i; pure true).run st = .ok (b1, st') := by
      simpa [Rt.Lower.instr] using hrun
    obtain ⟨u, st1, hp1, hp2⟩ := run_bind hrun'
    cases u
    simp only [StateT.run, pure] at hp2
    obtain ⟨rfl, rfl⟩ := hp2
    rcases hrestCase with ⟨_, hrestOk⟩ | ⟨hbF, _⟩
    · exact ⟨hp1, rfl, hrestOk⟩
    · cases hbF
  obtain ⟨hprojRun, hb1, hrestLow⟩ := hprojRun
  subst hb1
  obtain ⟨hgProj, hl', ho'⟩ := instr_mono hrun hl ho
  have hExtNext : Ext C st' := (rest_grows hrestLow hl' ho').ext hC
  have hhy : ¬ Rt.Proof.Fused (arrTablesOf P pairs) fd y :=
    Rt.Proof.instr_live hblk hbody y (by simp [Cfg.Check.rhsVars])
  obtain ⟨_, u, fs, hu, hac, hv⟩ := Rt.Proof.evalRhs_proj (by simpa [Own.evalRhs] using effect)
  obtain ⟨w, hvw, hreg⟩ := before.words.word hu hhy
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hrunSim : ∃ w', valueWord addresses value = some w' ∧
      ArrValueCtorOk (arrTablesOf P pairs) value ∧ Own.Plain.Bounded H.size value ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem context source.fn (off + st.cur) st.acc.length target.env callers) 0
        (Lir.atState mem context source.fn (off + st'.cur) st'.acc.length (target.env.insert x w') callers) := by
    rcases Rt.Proof.proj_run hprojRun with ⟨hs, rfl, rfl⟩ | ⟨hs, hz, info, hk, hi, rfl⟩
    · -- `Nat.succ` projection: `u = .lit (.nat (n + 1))`, `value = .lit (.nat n)`
      have hval : ∃ n, u = .lit (.nat (n + 1)) ∧ value = .lit (.nat n) := by
        cases u with
        | lit l =>
          cases l with
          | nat n =>
            cases n with
            | zero =>
              simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
              obtain ⟨_, -, -, rfl⟩ := hac; simp at hv
            | succ n =>
              simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
              obtain ⟨_, -, -, rfl⟩ := hac
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
              exact ⟨n, rfl, hv.symm⟩
          | str _ => simp [valueWord] at hvw
        | ctor0 c' =>
          simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨-, rfl⟩ := hac; simp at hv
        | erased => simp [Own.RVal.asCtor] at hac
        | loc ℓ =>
          simp only [Own.RVal.asCtor] at hac
          cases hcl : H.cell? ℓ with
          | none => simp [hcl] at hac
          | some c =>
            cases c with
            | dead => simp [hcl] at hac
            | live rc m bd =>
              simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hac
              obtain ⟨rfl, _⟩ := hac
              rcases (hcompat ℓ rc m bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩
              · have hnn := hcok.notNat
                simp [Rt.Lower.isNatKey, arrTablesOf_known] at hnn
                rw [arrTablesOf_known] at hs
                simp [hs] at hnn
              · rw [harrBd] at hs; rw [arrTablesOf_known] at hs; exact absurd hs hnoS
      obtain ⟨n, rfl, rfl⟩ := hval
      have hpred := Rt.Proof.natPred_word hvw
      have hw1 : w ≠ 1 := by
        intro e; subst e; have := (Rt.Proof.natWord_iff.1 hvw).2; simp at this
      simp only [Nat.add_sub_cancel, hw1, ↓reduceIte] at hpred
      refine ⟨w - 2, hpred, trivial, trivial,
        straight_star hF hH hExtNext ho (by simp [Lir.Stmt.isCall])
          (by simp only [lir_eval, hreg])⟩
    · -- Dynamic heap constructor cell projection (`info` is in `P.base.ctors`, so `key ≠ .arr`!)
      have hkeyNeArr : key ≠ .arr := by
        intro heq; subst heq
        rw [arrTablesOf_ctors] at hk
        unfold Fir.CtorInfo.ofKey at hk
        cases hf : P.base.ctors.find? (·.key == .arr) with
        | none => simp [hf] at hk
        | some c' =>
          have hany : P.base.ctors.any (·.key == .arr) = true :=
            List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
              List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
          simp [hany] at hnoArr
      have hcell : ∃ ℓ rc m b, u = .loc ℓ ∧ H.cell? ℓ = some (.live rc m b) ∧ b.ctor.key = key ∧ fs = b.fields := by
        cases u with
        | lit l =>
          cases l with
          | nat n =>
            cases n with
            | zero =>
              simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
              obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hz
            | succ n =>
              simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hac
              obtain ⟨_, h, rfl, -⟩ := hac; exact absurd h hs
          | str _ => simp [valueWord] at hvw
        | ctor0 c' =>
          simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hac
          obtain ⟨-, rfl⟩ := hac; simp at hv
        | erased => simp [Own.RVal.asCtor] at hac
        | loc ℓ =>
          simp only [Own.RVal.asCtor] at hac
          cases hcl : H.cell? ℓ with
          | none => simp [hcl] at hac
          | some c =>
            cases c with
            | dead => simp [hcl] at hac
            | live rc m bd =>
              simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hac
              exact ⟨ℓ, rc, m, bd, rfl, hcl, hac.1, hac.2.symm⟩
      obtain ⟨ℓ, rc, m, bd, rfl, hcl, hkeyBd, rfl⟩ := hcell
      obtain ⟨rfl, _⟩ := ready.idle.placed ℓ rc m bd hcl
      obtain ⟨_, slot, _, _, ha, hlc⟩ := ready.idle.live_slot hcl
      have heqW : w = slot.address := Option.some.inj (hvw.symm.trans ha)
      subst heqW
      cases hlc with
      | arr hctorArr _ _ _ _ _ =>
        exfalso; apply hkeyNeArr; rw [← hkeyBd, hctorArr]; rfl
      | ctor _ _ hliveCtor =>
        have hsc : i < bd.ctor.nobj := by
          have := hliveCtor.arity
          have := (List.getElem?_eq_some_iff.mp hv).1
          have hsc0 : bd.ctor.nscalar = 0 := by
            rcases (hcompat ℓ rc .dyn bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩
            · have hofBd := hcok.table
              rw [arrTablesOf_ctors] at hofBd
              unfold Fir.CtorInfo.ofKey at hofBd
              cases hf : P.base.ctors.find? (·.key == bd.ctor.key) with
              | none => simp [hf] at hofBd
              | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hofBd; rw [← hofBd]
            · exact absurd (by rw [← hkeyBd, harrBd]; rfl) hkeyNeArr
          omega
        obtain ⟨w', hrep', hbytes⟩ := hliveCtor.scanned hv hsc
        have hload : Lir.Rhs.eval target.env mem context (.load .w64 .zero (Rt.Lower.mem y (Rt.fieldOffset i))) = some w' := by
          rw [Rt.Proof.fieldOffset_nat]
          have haddr := Rt.Proof.eval_mem (ctx := context) hreg (8 + 8 * i)
          simp only [Lir.Rhs.eval, haddr, Option.bind_eq_bind, Option.bind_some, Lir.loadWord, hbytes.read64]
        have hvalBnd : Own.Plain.Bounded H.size value := by
          have hlt := Own.Proof.cell?_some hcl
          cases value with
          | lit _ | ctor0 _ | erased => trivial
          | loc ch =>
            have := (hHok ℓ rc .dyn bd hcl).2.2.2.2 ch (List.mem_of_getElem? hv)
            show ch < H.size; omega
        refine ⟨w', hrep', (hcompat ℓ rc .dyn bd hcl).2 value (List.mem_of_getElem? hv), hvalBnd,
          straight_star hF hH hExtNext ho (by simp [Lir.Stmt.isCall])
            (by simp only [Lir.execList, Lir.Stmt.exec, hload, Option.bind_eq_bind, Option.bind_some])⟩
  obtain ⟨w', hrep', hvalOk', hvalBnd', hstar⟩ := hrunSim
  let after : Lir.Frame :=
    { fn := source.fn, label := off + st'.cur, pos := st'.acc.length,
      env := target.env.insert x w', dsts := [] }
  have hcur' : Cursor (arrTablesOf P pairs) (consumed P pairs) lp
      { source with rest := rest, env := source.env.insert x value } after :=
    ⟨fd, block, fnObj, starts, off, C, st', stF, before.lookup, hblk, hF, hlay, hstart, hH,
      hrestLow, hC, hl', ho', Nat.le_trans hsup hgProj.fresh,
      ⟨pre ++ [.bind x (.proj y key i)], by simpa [List.append_assoc] using hbody⟩,
      rfl, rfl, rfl⟩
  have hwords' : FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) fd) bound
      (source.env.insert x value) (target.env.insert x w') :=
    before.words.bind real hrep'
  have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
    intro z v hz
    by_cases hzx : z = x
    · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd'
    · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.bounded z v hz
  refine ⟨after, rfl, by simpa [hinit, hfn, hlbl, hpos, after, Lir.atState] using hstar,
    ⟨before.lookup, ⟨rest, hrem, hcur'⟩, hwords', hbound', before.compatible.bind x hvalOk'⟩, ?_⟩
  intro block' hblk' init cond a b hf hempty
  rw [hblk] at hblk'; cases hblk'
  have ht : tail = [] := hempty
  rw [ht] at hrem
  have hr : rest = [] := by
    simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using hrem.symm
  rw [hr] at hbody
  obtain ⟨y', op', _, _, himp, _⟩ := fused_last hf hbody
  simp only [Cfg.Instr.bind.injEq] at himp
  cases himp.2

private theorem arr_proj_asCtor_field_immUniq {ctors : List Lam.CtorInfo} {H : Own.Heap} {K : Lam.Known}
    {parent v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal}
    (himm : Own.Plain.ImmVal parent) (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    Own.Plain.ImmUniq ctors v := by
  cases parent with
  | loc l => exact absurd rfl (himm l)
  | erased => simp [Own.RVal.asCtor] at hc
  | ctor0 c =>
    have he : c.key = key ∧ [] = fields := by simpa [Own.RVal.asCtor] using hc
    rw [← he.2] at hm; simp at hm
  | lit lit =>
    cases lit with
    | str _ => simp [Own.RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc
        have : v = .lit (.nat n) := by simpa using hm
        subst this; exact ⟨(fun _ h => by cases h), trivial⟩

private theorem arr_proj_asCtor_field_noPriv {H : Own.Heap} {K : Lam.Known} {priv : Nat → Prop}
    (he : ∀ l, priv l → Own.Rc.edgeCount H l = 0) {parent v : Own.RVal} {key : Key.CtorKey}
    {fields : List Own.RVal} (hc : parent.asCtor K H = some (key, fields)) (hm : v ∈ fields) :
    ∀ l, priv l → v ≠ .loc l := by
  intro l hl hEq; subst hEq
  cases parent with
  | loc k =>
    cases hk : H.cell? k with
    | none => simp [Own.RVal.asCtor, hk] at hc
    | some cell =>
      cases cell with
      | dead => simp [Own.RVal.asCtor, hk] at hc
      | live rc m b =>
        have hbf : b.fields = fields :=
          (Prod.mk.inj (Option.some.inj (by simpa [Own.RVal.asCtor, hk] using hc))).2
        rw [← hbf] at hm
        exact Own.Rc.fields_avoid (he l hl) hk hm
  | lit lit =>
    cases lit with
    | str _ => simp [Own.RVal.asCtor] at hc
    | nat n =>
      cases n with
      | zero =>
        cases hk : K.natZero <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
      | succ n =>
        cases hk : K.natSucc <;> simp [Own.RVal.asCtor, hk] at hc
        obtain ⟨rfl, rfl⟩ := hc; simp at hm
  | ctor0 c =>
    have hbf : [] = fields := (Prod.mk.inj (Option.some.inj (by simpa [Own.RVal.asCtor] using hc))).2
    rw [← hbf] at hm; simp at hm
  | erased => simp [Own.RVal.asCtor] at hc

section ProjStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

/-- **`.bind x (.proj y key i) k`** on the certified RC array route. -/
theorem arr_projection_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.proj y key i) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_proj]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.proj y key i) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  · rw [evaluation, Sem.Result.bind_ok]
    have scope : x ∉ live ∧ y ∈ live ∧
        Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
          (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
      simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
        and_assoc] using before.scope
    obtain ⟨fresh, hyLive, bodyScope⟩ := scope
    have hyx : y ≠ x := fun h => fresh (h ▸ hyLive)
    obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bind before.typed
    obtain ⟨u, hneed, hΓ⟩ := Own.Plain.except_bind_ok hbind
    have hΓ := Own.Plain.except_pure_ok hΓ
    subst hΓ
    have available : Γ.avail y = true := Own.Plain.Ctx.need_avail hneed
    obtain ⟨vy, wy, hvy, hwy, hdy⟩ := before.owned.den y available
    have evF := evaluation
    simp only [Fir.evalRhs, hwy] at evF
    cases hcw : wy.asCtor F.known with
    | none => rw [hcw] at evF; cases evF
    | some p =>
      obtain ⟨key', ffields⟩ := p
      rw [hcw] at evF
      by_cases hk : key' = key
      · subst hk
        simp only [↓reduceIte] at evF
        have hi : ffields[i]? = some logical := Own.Plain.Result.ofOption_ok evF
        obtain ⟨vs, hview, hfields⟩ := (Own.Plain.Values.asCtor_den F.known hdy).1 key' ffields hcw
        obtain ⟨value, hget, den⟩ := hfields.get' hi
        have hm : value ∈ vs := List.mem_of_getElem? hget
        have sourceEffect : Own.evalRhs .rc ({ ctors := F.ctors, known := F.known } : Own.Tables)
            ownedEnv H (.proj y key' i) = .ok (value, H) := by
          simp [Own.evalRhs, hvy, hview, hget, Sem.Result.ofOption, Sem.Result.map]
        have fullEffect : Own.evalRhs .rc P.base.tables source.env H (.proj y key' i) = .ok (value, H) := by
          rw [generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2]
          exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 sourceEffect
        obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
        have real := checked_bind_real admission.scopedProgram before.layout sourceLookup (by rfl) (by rfl)
        have hxlive : x ∈ live ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
        have hylive' : y ∈ live ++ [x] := List.mem_append_left _ hyLive
        have hvy' : (ownedEnv.insert x value).get? y = some vy := by
          rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hvy
        have hvx' : (ownedEnv.insert x value).get? x = some value := Src.NatMap.get?_insert_self ..
        let Γnext : Ctx :=
          (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).setProj x y key' i
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x]) Γnext
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals := by
          dsimp only [Γnext]
          cases immediateY : Γ.isImm y with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨parent, parentLookup, parentImmediate⟩ := before.owned.immOk y immediateY
            have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
            exact (before.owned.pre.bindImmUniq fresh den
              (arr_proj_asCtor_field_immUniq parentImmediate hview hm) before.owned.counts).setProj
              hxlive hylive' hvy' hview hget hvx'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases pbrwY : Γ.isPbrw y with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨parent, parentLookup, hreach⟩ := before.owned.pbrwOk y pbrwY
              have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
              exact (before.owned.pre.bindPbrw fresh den (hreach.asCtor_field hview hm)
                before.owned.counts (arr_proj_asCtor_field_noPriv before.owned.privNoEdge hview hm)).setProj
                hxlive hylive' hvy' hview hget hvx'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (before.owned.pre.bindBorrow fresh den (Own.Plain.BorrowVal.asCtor_field hview hm)
                before.owned.counts).setProj hxlive hylive' hvy' hview hget hvx'
        obtain ⟨after, afterRun, trace, frame', fused'⟩ :=
          arr_projection_step admission.noArrCtor admission.noArrNatZero admission.noArrNatSucc
            heap.ready heap.ordered heap.compatible before.frame head real fullEffect
            before.running callers
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrRawSource config P pairs) main ll) H addresses external
            (live ++ [x]) Γnext Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) roots
            lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            borrows uniqs retUniq priv rslots slotVals :=
          ⟨state, typed, continuation value, frame', bodyScope, afterRun, fused',
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList⟩
        exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl before.owned.privNoEdge)
          (HeapHistory.refl _ _) (by omega)
          (next H addresses external retUniq priv rslots slotVals (live ++ [x]) Γnext Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert x value }
            after memory context base bump limit regionBytes slots lists callers sourceLookup
            activation heap)
      · simp [hk] at evF

end ProjStep

/-! ## Section 6: Certified Array Primitives (`.bind x (.prim (.arr op) args) k`) -/

section ArrPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}

private theorem arr_reaches_trap_star_aux {lp : Lir.Program} {s : Lir.State} {fuel : Nat}
    {out : Sem.Result (List Lir.Word × X86.Memory)} (hr : Sem.Reaches (Lir.semStep lp) s fuel out)
    (ho : out = .trap) :
    ∃ cost final, Sem.Star (Lir.semStep lp) s cost final ∧ Lir.step lp final = .trap := by
  induction hr with
  | final h =>
    subst ho
    refine ⟨0, _, .refl _, ?_⟩
    cases hs : Lir.step lp _ <;> simp [Lir.semStep, hs] at h ⊢ <;> cases h
  | timeout _ => cases ho
  | free hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨0 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩
  | charge hs _ ih =>
    obtain ⟨cost, final, hstar, htrap⟩ := ih ho
    exact ⟨1 + cost, final, (Sem.Star.single hs).trans hstar, htrap⟩

private theorem arr_reaches_trap_star {lp : Lir.Program} {s : Lir.State} {fuel : Nat}
    (hr : Sem.Reaches (Lir.semStep lp) s fuel .trap) :
    ∃ cost final, Sem.Star (Lir.semStep lp) s cost final ∧ Lir.step lp final = .trap :=
  arr_reaches_trap_star_aux hr rfl

/-- **`.bind x (.prim (.arr op) args) k`** for all 12/12 `Src.ArrOp`s (including boxed `ofList`
and `toList`) on the certified RC array route: connects `Own.Plain.arr_step` directly to
`arr_wrapper_spec`! -/
theorem arr_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Src.ArrOp) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs ll := by
  intro H addresses external retUniq priv rslots slotVals live Γ Δ sourceEnv ownedEnv roots lex
    ownedJoins sourceFunction function source target memory context base bump limit regionBytes
    slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim (.arr op) args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.arr op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hkTL : F.hasToList = false → (Own.Plain.eraseCode k).hasToList = false :=
    fun hno => (code_hasToList_bind (before.noToList hno)).2
  have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  let lc := Fir.listCtors F.ctors F.known
  have hlcEq : Fir.listCtors P.base.ctors P.base.known = lc := by rw [hctorsEq, hknownEq]
  have hlcMatch : ListCtorsMatch ll lc := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', hmat', _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact hmat' nilC consC rfl
  have hlcCtorOk : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', _, hnilOk, hconsOk⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact ⟨hnilOk, hconsOk⟩
  have htoListPin : op = .toList → lc.isSome = true := by
    intro hopEq; subst hopEq
    have hhasTL : F.hasToList = true := by
      cases htl : F.hasToList with
      | true => rfl
      | false =>
        exact absurd rfl (rhs_isToListPrim_ne (code_hasToList_bind (before.noToList htl)).1)
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hhasTL, Bool.not_true, Bool.false_and, Bool.false_or] at hlm
      exact hlm
    obtain ⟨nilC, consC, hlc', _, _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq] at hlc'; simp [hlc']
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  change Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.arr op) args.length) x args = .ok Γ' at hbind
  obtain ⟨Γ₁, hneed, htake, _, _⟩ := Own.Plain.primStep_ok hbind
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  obtain ⟨owned₁, _, hs₁, _⟩ := Own.Plain.takeConsumed_vals before.owned.takeInv hvs htake
  -- Consume & lower the array primitive call to its tagged-ABI wrapper `arrOpWrapperId`
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  obtain ⟨actual, _, hcons, _, _⟩ := before.frame.cursor.next head
  obtain ⟨idx, hidx, hsup, harity, hshape⟩ := arrConsume_prim_arr hcons
  rw [hshape] at hcons
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hframeArgs : Own.evalArgs source.env args = some vs :=
    Cfg.Proof.evalArgs_sub before.lexical.1 hvs
  have hreal : x < funcFirst bodies source.fn sourceFunction :=
    checked_binding_real admission.scopedProgram before.layout sourceLookup
      (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  -- Establish all preconditions of `arr_wrapper_spec`
  let lp := arrSourceStage P (arrRawSource config P pairs) main ll
  have hlen := arr_source_stage_len P (arrRawSource config P pairs)
  have hwrapOk := arrRaw_wrapperOk hlen main ll
  have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro v hv c hvc hck
    have hok := before.frame.compatible.args hliveArgs hframeArgs v hv
    rw [hvc] at hok
    rcases hok with ⟨hof, _⟩ | hEq
    · exfalso
      have htab := hof.table
      rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab
      rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := admission.noArrCtor
        simp [hany] at hna
    · exact hEq
  have hconsBound : ∀ k, refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      holdRoots external (roots ++ slotVals) k := fun k => by
    have := hs₁ k
    rw [show (Own.Plain.primSig F.ctors (.arr op) args.length).args = (Own.Plain.arrSig op).args from rfl] at this
    simp only [holdRoots, refsIn_append] at this ⊢; omega
  have hdup : ∀ v ∈ vs, CanDup H v := by
    intro v hv
    have hmemDen : ∀ {as : List RVal} {bs : List Fir.Val},
        Sem.Forall2 (Own.Proof.Den H) as bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H u w := by
      intro as bs h
      induction h with
      | nil => intro _ hu; cases hu
      | cons hd _ ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨_, hd⟩
        · exact ih u hu'
    obtain ⟨w, hden⟩ := hmemDen hds v hv
    exact canDup_of_den_unified heap.ready hden
  have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
    arr_evalArgs_bounded before.frame.bounded hframeArgs
  -- Step the source & owned semantics via `Own.Plain.arr_step`
  rcases Own.Plain.arr_step before.owned fresh hbind with
    hstuck | ⟨hfirTrap, hownTrap⟩ | ⟨logical, res, H', owned', hfirOk, hownOk, st', hreach, hpriv⟩
  · rw [hstuck]; trivial
  · -- Out-of-bounds trap (`get` or `set`)
    rw [hfirTrap]; simp only [Sem.Result.bind]
    have hevalTrap : Own.Plain.evalArr H op vs lc = .trap := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownTrap
    rcases before.frame.cursor.call head hcons memory context callers with success | failure
    · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, _⟩ := success
      obtain ⟨argWords, hevalArgs, hrelWords, _⟩ :=
        fused_operands_words before.frame.words hop hliveArgs hframeArgs
      obtain ⟨wFn, wObj, hwid, _, hfnW, _, htrapSpec⟩ :=
        arr_wrapper_spec hwrapOk admission.listLayoutOk hlcMatch hsup htoListPin
          heap.ready heap.ordered hc0 hconsBound hdup hbnd hrelWords
      have hfnIdEq : wFn = ArrayNative.arrOpWrapperId (layoutOf P) idx := by
        simp [hidx] at hwid; exact hwid.symm
      subst hfnIdEq
      obtain ⟨entryEnv, hbindE, htrapOut⟩ := htrapSpec hevalTrap
      have henter : Lir.enter lp (ArrayNative.arrOpWrapperId (layoutOf P) idx) argWords =
          some { fn := ArrayNative.arrOpWrapperId (layoutOf P) idx, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, lp, arrSourceStage, hfnW, hbindE]
      have hcall1 : Lir.step lp { mem := memory, ctx := context, stack := target :: callers } =
          .next
            { mem := memory, ctx := context,
              stack := { fn := ArrayNative.arrOpWrapperId (layoutOf P) idx, label := 0, pos := 0, env := entryEnv } ::
                { target with pos := target.pos + 1, dsts := [x] } :: callers }
            true := by
        have hst := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfn hblk hpos hstmt hevalArgs henter
        have hrun := before.running
        have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
          cases target; simp_all
        simpa [lp, hteq] using hst
      obtain ⟨cTrap, hreachTrap⟩ :=
        htrapOut ({ target with pos := target.pos + 1, dsts := [x] } :: callers)
      obtain ⟨costTrap, finalS, hstarTrap, hstepTrap⟩ := arr_reaches_trap_star (hreachTrap 0)
      exact .inl ⟨1 + costTrap, finalS,
        (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hstarTrap, hstepTrap⟩
    · exact ArrResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)
  · -- Successful array operation
    rw [hfirOk, Sem.Result.bind_ok]
    have hevalOk : Own.Plain.evalArr H op vs lc = .ok (res, H') := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownOk
    rcases before.frame.cursor.call head hcons memory context callers with success | failure
    · obtain ⟨operands, fnObj, block, hop, hfn, hblk, hpos, hstmt, cont⟩ := success
      obtain ⟨argWords, hevalArgs, hrelWords, _⟩ :=
        fused_operands_words before.frame.words hop hliveArgs hframeArgs
      obtain ⟨wFn, wObj, hwid, _, hfnW, hokSpec, _⟩ :=
        arr_wrapper_spec hwrapOk admission.listLayoutOk hlcMatch hsup htoListPin
          heap.ready heap.ordered hc0 hconsBound hdup hbnd hrelWords
      have hfnIdEq : wFn = ArrayNative.arrOpWrapperId (layoutOf P) idx := by
        simp [hidx] at hwid; exact hwid.symm
      subst hfnIdEq
      obtain ⟨entryEnv, hbindE, hout⟩ := hokSpec hevalOk
      have henter : Lir.enter lp (ArrayNative.arrOpWrapperId (layoutOf P) idx) argWords =
          some { fn := ArrayNative.arrOpWrapperId (layoutOf P) idx, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, lp, arrSourceStage, hfnW, hbindE]
      have hcall1 : Lir.step lp { mem := memory, ctx := context, stack := target :: callers } =
          .next
            { mem := memory, ctx := context,
              stack := { fn := ArrayNative.arrOpWrapperId (layoutOf P) idx, label := 0, pos := 0, env := entryEnv } ::
                { target with pos := target.pos + 1, dsts := [x] } :: callers }
            true := by
        have hst := Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfn hblk hpos hstmt hevalArgs henter
        have hrun := before.running
        have hteq : Lir.Frame.mk target.fn target.label target.pos target.env [] = target := by
          cases target; simp_all
        simpa [lp, hteq] using hst
      rcases hout with ⟨resW, mem', bump', addrs', slots', lists', charges,
          hret1, hready', hvw', holdAddr, _, _⟩ | hresFail
      · -- Wrapper returned `resW` into caller register `x`
        have hretStar := hret1 { target with pos := target.pos + 1, dsts := [x] } callers x rfl
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (1 + charges)
            { mem := mem', ctx := context,
              stack := { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } :: callers } :=
          (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
        -- Match `arrNextExternal` to `holdRoots external (owned' ++ slotVals)` via `Balance` uniqueness!
        have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
          intro k; have := st'.counts k; simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
        have hextEq : arrNextExternal (holdRoots external (roots ++ slotVals)) op vs res =
            holdRoots external (owned' ++ slotVals) :=
          arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
        have hready'' := hready'.congr_external hextEq
        -- Preserve `ArrHeapCtorOk`, `ArrValueCtorOk`, `HeapOk`, `Bounded`, and `FusedWords`
        have hvsOk : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v :=
          before.frame.compatible.args hliveArgs hframeArgs
        obtain ⟨hheapOkCtor', hresOkCtor⟩ := heap.compatible.evalArr hlcCtorOk hvsOk hevalOk
        obtain ⟨hHok', hgrow, hresBnd⟩ :=
          Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.ordered hbnd hevalOk
        have hhist : HeapHistory H.size addresses H'.size addrs' := ⟨hgrow, holdAddr⟩
        have hwords' : FusedWords addrs' (Rt.Proof.Fused (arrTablesOf P pairs) function)
            (funcFirst bodies source.fn sourceFunction)
            (source.env.insert x res) (target.env.insert x resW) := by
          have holdW : FusedWords addrs' (Rt.Proof.Fused (arrTablesOf P pairs) function)
              (funcFirst bodies source.fn sourceFunction) source.env target.env :=
            hhist.words before.frame.words before.frame.bounded
          exact holdW.bind hreal hvw'
        have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x res) := by
          intro y v hy
          by_cases hyx : y = x
          · subst hyx; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
            exact (before.frame.bounded y v hy).mono hgrow
        have hframe' : ArrFrameState P pairs lp addrs' H'.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x res }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] } :=
          ⟨before.frame.lookup,
            cont.withEnvs (source.env.insert x res) (target.env.insert x resW) [],
            hwords', hbound', before.frame.compatible.bind x hresOkCtor⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert x res)
        have heap' : ArrHeapState P pairs H' addrs' mem' external (owned' ++ slotVals)
            context base bump' limit regionBytes slots' lists' :=
          ⟨hready'', hHok', hheapOkCtor', heap.extent⟩
        have activation : ArrActivation F P pairs lp H' addrs' external (live ++ [x]) Γ' Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex sourceJoins ownedJoins
            k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x res }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] }
            borrows uniqs retUniq priv rslots slotVals :=
          ⟨st', typed, continuation res, hframe', bodyScope, rfl, hfused',
            hkTL, before.joinsNoToList⟩
        exact ArrResultAt.prefix htrace hreach hpriv hhist (by omega)
          (next H' addrs' external retUniq priv rslots slotVals (live ++ [x]) Γ' Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex ownedJoins
            sourceFunction function
            { source with rest := tail, env := source.env.insert x res }
            { target with pos := target.pos + 1, env := target.env.insert x resW, dsts := [] }
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · -- Out-of-memory / refcount-saturation `.resource .heap` failure
        obtain ⟨cFail, hfail⟩ := hresFail ({ target with pos := target.pos + 1, dsts := [x] } :: callers)
        exact ArrResultAt.of_fails (reaches_resource_fails
          (Sem.Reaches.star (Sem.Star.single (Lir.semStep_next.mpr hcall1)) (hfail 0)))
    · exact ArrResultAt.of_fails (by rw [arr_state_eq before.running]; exact failure)

end ArrPrimStep

end IxCC.Cfg.Rc.Proof.Array
