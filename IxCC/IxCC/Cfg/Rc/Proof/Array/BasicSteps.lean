import IxCC.Cfg.Rc.Proof.Array.RawControl
import IxCC.Cfg.Rc.Proof.Array.UniqOps
import IxCC.Cfg.Rc.Proof.Physical.AllocWrapper
import IxCC.Cfg.Rc.Proof.Physical.AllocationFailure
import IxCC.Cfg.Rc.Proof.Physical.ReservedHeader
import IxCC.Cfg.Rc.Proof.Physical.NativeMarkers
import IxCC.Cfg.Rc.Proof.Physical.CheckedPrefix
import IxCC.Cfg.Rc.Proof.Physical.PrefixHeap
import IxCC.Cfg.Rc.Proof.Physical.BindLayout
import IxCC.Cfg.Rc.Proof.Physical.FrameTransport
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarAdmission
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Owned.Admission
import IxCC.Cfg.Rc.Proof.Ordinary
import IxCC.Cfg.Rc.Proof.Native.CtorBinding
import IxCC.Cfg.Rc.Proof.Physical.CallResume
import IxCC.Own.Plain.Proof.Arrays
import IxCC.Own.Plain.Proof.Owned.Actions
import IxCC.Own.Plain.Proof.Owned.Array
import IxCC.Own.Plain.Proof.Owned.Binds
import IxCC.Own.Plain.Proof.Owned.EnsureUnique
import IxCC.Own.Plain.Proof.Owned.Inversion
import IxCC.Own.Plain.Proof.Owned.Rhs
import IxCC.Own.Plain.Proof.Owned.Reset
import IxCC.Own.Plain.Proof.Scalars
import IxCC.Own.Plain.Proof.NonCall
import IxCC.Fir.Proof.Unfold
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Physical.Placement
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers
import IxCC.Rt.Rc.Gen.Proof.IncrementCaller

/-! # Certified RC Array Physical Step Lemmas (Actions, Bindings, Allocation, Projection, Array Ops)

Proves the physical simulation steps for all non-control-flow `Own.Plain.Code` constructors on the
certified RC array route (`ArrActivation` / `ArrHeapState` / `ArrShapeState` / `ArrResultAt`) over
width-indexed raw scalars (`Rt.LowerRaw` / `CursorRaw`) and static-kind arrays (`ArrLayout`):
* `inc`, `dec`, and `dropSlot`: tagged registers run `incrementWrapper`/`decrementWrapper` over
  `UnifiedAllocatorReady` (preserving `ArrKindsPreserved` + `LiveBack`), while raw scalar registers
  elide the RC marker to a zero-cost literal binding;
* `reset` / `reuse`: ruled out by `arrConsume_not_reuse`;
* scalar bindings (`arg`, fieldless `ctor`, non-array `prim`): direct `CursorRaw.step_arg` /
  `step_alloc` / `step_word_any` / `step_prim_nonWord`;
* non-fieldless constructor allocations (`ctor.arity > 0`): `CursorRaw.step_call` +
  `allocation_wrapper_success`/`failure` + `UnifiedAllocatorReady.install_fresh_cell`;
* projections (`.proj y key i`): direct `CursorRaw.step_proj`;
* all 12/12 `Src.ArrOp`s at static `ElemKind`: `CursorRaw.step_call_nat64` +
  `Own.Plain.arr_step` + `arr_wrapper_spec` + `ArrShapeState` preservation. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Section 1: Consumed-Cursor, Bound, Heap, and Static-Shape Helpers -/

theorem arrConsumed_call_live
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (consuming : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets =
      .ok (.bind x (.fir (.call callee args))))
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
  exact fused_call_live (tables := arrTablesOf P pairs) (x := x) (callee := callee) blockLookup
    (by rw [← body]; simp)

theorem arrConsumed_call_done {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (accepted : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets =
      .ok (.bind x (.fir (.call callee args))))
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

theorem arrConsumed_nonCmp_done {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x : Nat} {rhs : Own.Rhs}
    (accepted : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets =
      .ok (.bind x rhs))
    (hnotCmp : ∀ op args, rhs = .fir (.prim op args) → compareOf op = none)
    (env : Own.Env) :
    ∀ block, fd.blocks[source.blk]? = some block →
      Rt.Proof.FusedDone (arrTablesOf P pairs) fd block { source with rest := tail, env } := by
  obtain ⟨actual, rest, accepted', remaining, position⟩ := cursor.next head
  rw [accepted] at accepted'
  cases accepted'
  obtain ⟨fd', block, _, _, _, _, _, _, lookup', blockLookup,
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
  obtain ⟨y, op, _, _, heq, _, hcmp, _⟩ := fused_last fused body
  simp only [Cfg.Instr.bind.injEq] at heq
  have hnone := hnotCmp op [a, b] heq.2
  rw [hnone] at hcmp
  cases hcmp

theorem arrChecked_consumed_sup {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {f : Nat} {source : Fir.Fun} {original actual : Cfg.Fun}
    (range : f < F.size) (sourceLookup : F.fun? f = some source)
    (originalLookup : P.base.fun? f = some original)
    (receipt : ArrayNative.consumeFunction P (layoutOf P) (arrLayoutOf F) f original uniqSets = .ok actual) :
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

theorem arrChecked_sup_of_lookup {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {pairs : List (Nat × Cfg.Fun)}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    {f : Nat} {sourceFd : Fir.Fun} {actualFd : Cfg.Fun}
    (range : f < F.size) (sourceLookup : F.fun? f = some sourceFd)
    (actualLookup : (consumed P pairs).fun? f = some actualFd) :
    funcFirst bodies f sourceFd ≤ Rt.Proof.supOf actualFd := by
  have size := generate_size (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have rangeP : f < P.base.size := by rw [size]; exact range
  obtain ⟨original, actual, lookup', consume, actualLookup'⟩ := arrConsumeAll_entry consuming rangeP
  have eqActual : actual = actualFd := Option.some.inj (actualLookup'.symm.trans actualLookup)
  subst actual
  exact arrChecked_consumed_sup checked range sourceLookup lookup' consume

theorem arrChecked_binding_bounds {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {pairs : List (Nat × Cfg.Fun)}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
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
  refine ⟨arrChecked_sup_of_lookup checked consuming range sourceLookup actualLookup, ?_⟩
  obtain ⟨term, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block (checked_source_bounds checked range sourceLookup lookup) blockLookup
  have member : Cfg.Instr.bind x (Own.immRhs rhs) ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.bind x rhs cont) F.ctors slotBase) := by
    simp [skeleton, Cfg.Proof.spine]
  have binding := List.all_eq_true.mp bound.2.1 _ member
  have ordinary := Scalar.pure_unreserved P.base.size x pureRhs
  have nonReuse := Scalar.pure_nonReuse P.base.size x pureRhs
  have nonEnsureUniq : isEnsureUniqOp P.base.size (.bind x (Own.immRhs rhs)) = false := by
    cases rhs with
    | call _ _ => cases pureRhs
    | _ => simp [Own.immRhs, isEnsureUniqOp]
  simp only [instrBound, ordinary, nonReuse, nonEnsureUniq, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at binding
  exact binding.1

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
  | [], init => Nat.le_refl init
  | a :: xs, init => Nat.le_trans (Nat.le_max_left init a) (foldl_max_ge_init xs (max init a))

private theorem foldl_max_mem : ∀ {xs : List Nat} {x : Nat} (init : Nat),
    x ∈ xs → x ≤ xs.foldl max init
  | [], _, _, h => nomatch h
  | a :: xs, x, init, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init xs (max init x))
    · exact foldl_max_mem (max init a) hm

theorem cursorRaw_bind_lt_supOf {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    {x : Nat} {rhs : Own.Rhs} {rest : List Cfg.Instr}
    (cursor : CursorRaw R P lp { source with rest := .bind x rhs :: rest } target) :
    x < Rt.Proof.supOf fd := by
  obtain ⟨fd', block, _, _, _, _, _, _, hfd, hblk, _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := cursor
  rw [lookup] at hfd; cases hfd
  have hmemBlk : block ∈ fd.blocks := List.mem_of_getElem? hblk
  have hmemInstr : Cfg.Instr.bind x rhs ∈ block.body := by rw [← hbody]; simp
  have hmemDef : x ∈ Cfg.Check.blockDefs block := by
    simp only [Cfg.Check.blockDefs, List.mem_append]
    right
    exact List.mem_map.mpr ⟨.bind x rhs, hmemInstr, rfl⟩
  have hmemFlat : x ∈ fd.blocks.flatMap Cfg.Check.blockDefs :=
    List.mem_flatMap.mpr ⟨block, hmemBlk, hmemDef⟩
  have hle : x ≤ Rt.Lower.maxVar fd := foldl_max_mem 0 hmemFlat
  unfold Rt.Proof.supOf
  omega

theorem canDup_of_den_unified {nc : Bool} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {v : Own.RVal} {w : Fir.Val} (hd : Own.Proof.Den H v w) : CanDup H v := by
  cases v with
  | lit _ | ctor0 _ | erased => trivial
  | loc l =>
    unfold Own.Proof.Den Own.Heap.value? at hd
    cases hcl : H.cell? l with
    | none => cases nc <;> simp [Own.toFir, hcl] at hd
    | some c =>
      cases c with
      | dead => cases nc <;> simp [Own.toFir, hcl] at hd
      | live rc m bd =>
        obtain ⟨rfl, _⟩ := ready.idle.placed l rc m bd hcl
        obtain ⟨_, _, _, _, _, hlc⟩ := ready.idle.live_slot hcl
        show 0 < Own.Rc.dynCount H l
        simp only [Own.Rc.dynCount, hcl]
        exact hlc.positive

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

theorem arr_bindParams_range (n : Nat) (ws : List Lir.Word) (hlen : ws.length = n) :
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

theorem arr_balance_ext_eq {H : Own.Heap nc} {e₁ e₂ : Nat → Nat}
    (h1 : Balance H e₁ []) (h2 : Balance H e₂ []) : e₁ = e₂ := by
  funext k
  have b1 := h1 k
  have b2 := h2 k
  simp only [refsIn, Nat.add_zero] at b1 b2
  omega

theorem arr_evalArgs_bounded {H : Own.Heap nc} {ρ : Own.Env} {args : List Fir.Arg} {vs : List RVal}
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

theorem arr_source_stage_len (P : Program) (source : Nat → Lir.Func) :
    ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
  simp [layoutOf]

/-! ### Shape, `flowOkRep`, `ValRepOk`, and Static-ABI Helpers -/

theorem flowOkRep_of_allBoxed (tbl : Array Bool) :
    ∀ {σ τ : Shape.Shape},
      Fir.ShapeInfer.shapeAllBoxed tbl σ = true →
      Fir.ShapeInfer.shapeAllBoxed tbl τ = true →
      Fir.ShapeInfer.flowOkRep tbl σ τ = true
  | .arr e n, .arr e' n', h1, h2 => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true, beq_iff_eq] at h1 h2
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq]
    exact ⟨h1.1.trans h2.1.symm, flowOkRep_of_allBoxed tbl h1.2 h2.2⟩
  | .data d, .data d', h1, h2 => by
    simp only [Fir.ShapeInfer.shapeAllBoxed] at h1 h2
    simp [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepData, h1, h2]
  | .inter a b, τ, h1, h2 => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h1
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true]
    exact .inl (flowOkRep_of_allBoxed tbl h1.1 h2)
  | .any, .inter c d, h1, h2 | .irr, .inter c d, h1, h2 | .nat, .inter c d, h1, h2
  | .natLt _, .inter c d, h1, h2 | .word _, .inter c d, h1, h2 | .enum _, .inter c d, h1, h2
  | .fn _ _, .inter c d, h1, h2 | .data _, .inter c d, h1, h2 | .arr _ _, .inter c d, h1, h2 => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h2
    rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true]
    exact ⟨flowOkRep_of_allBoxed tbl h1 h2.1, flowOkRep_of_allBoxed tbl h1 h2.2⟩
  | .any, .any, h1, h2 | .any, .irr, h1, h2 | .any, .nat, h1, h2 | .any, .natLt _, h1, h2
  | .any, .word _, h1, h2 | .any, .enum _, h1, h2 | .any, .data _, h1, h2 | .any, .fn _ _, h1, h2
  | .any, .arr _ _, h1, h2
  | .irr, .any, h1, h2 | .irr, .irr, h1, h2 | .irr, .nat, h1, h2 | .irr, .natLt _, h1, h2
  | .irr, .word _, h1, h2 | .irr, .enum _, h1, h2 | .irr, .data _, h1, h2 | .irr, .fn _ _, h1, h2
  | .irr, .arr _ _, h1, h2
  | .nat, .any, h1, h2 | .nat, .irr, h1, h2 | .nat, .nat, h1, h2 | .nat, .natLt _, h1, h2
  | .nat, .word _, h1, h2 | .nat, .enum _, h1, h2 | .nat, .data _, h1, h2 | .nat, .fn _ _, h1, h2
  | .nat, .arr _ _, h1, h2
  | .natLt _, .any, h1, h2 | .natLt _, .irr, h1, h2 | .natLt _, .nat, h1, h2
  | .natLt _, .natLt _, h1, h2 | .natLt _, .word _, h1, h2 | .natLt _, .enum _, h1, h2
  | .natLt _, .data _, h1, h2 | .natLt _, .fn _ _, h1, h2 | .natLt _, .arr _ _, h1, h2
  | .word _, .any, h1, h2 | .word _, .irr, h1, h2 | .word _, .nat, h1, h2
  | .word _, .natLt _, h1, h2 | .word _, .word _, h1, h2 | .word _, .enum _, h1, h2
  | .word _, .data _, h1, h2 | .word _, .fn _ _, h1, h2 | .word _, .arr _ _, h1, h2
  | .enum _, .any, h1, h2 | .enum _, .irr, h1, h2 | .enum _, .nat, h1, h2
  | .enum _, .natLt _, h1, h2 | .enum _, .word _, h1, h2 | .enum _, .enum _, h1, h2
  | .enum _, .data _, h1, h2 | .enum _, .fn _ _, h1, h2 | .enum _, .arr _ _, h1, h2
  | .fn _ _, .any, h1, h2 | .fn _ _, .irr, h1, h2 | .fn _ _, .nat, h1, h2
  | .fn _ _, .natLt _, h1, h2 | .fn _ _, .word _, h1, h2 | .fn _ _, .enum _, h1, h2
  | .fn _ _, .data _, h1, h2 | .fn _ _, .fn _ _, h1, h2 | .fn _ _, .arr _ _, h1, h2
  | .data _, .any, h1, h2 | .data _, .irr, h1, h2 | .data _, .nat, h1, h2
  | .data _, .natLt _, h1, h2 | .data _, .word _, h1, h2 | .data _, .enum _, h1, h2
  | .data _, .fn _ _, h1, h2 | .data _, .arr _ _, h1, h2
  | .arr _ _, .any, h1, h2 | .arr _ _, .irr, h1, h2 | .arr _ _, .nat, h1, h2
  | .arr _ _, .natLt _, h1, h2 | .arr _ _, .word _, h1, h2 | .arr _ _, .enum _, h1, h2
  | .arr _ _, .data _, h1, h2 | .arr _ _, .fn _ _, h1, h2 => by
    simp_all [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Fir.ShapeInfer.shapeAllBoxed]
termination_by σ τ => sizeOf σ + sizeOf τ

theorem valRepOk_allBoxed_of_flow {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {σ τ : Shape.Shape} {v : α},
      Fir.ShapeInfer.flowOkRep tbl σ τ = true →
      Fir.ShapeInfer.shapeAllBoxed tbl τ = true →
      ValRepOk cert rep σ v → AllBoxed rep v
  | .inter a b, τ, v, hflow, hbox, .inter ha hb => by
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · exact valRepOk_allBoxed_of_flow htbl hfa hbox ha
    · exact valRepOk_allBoxed_of_flow htbl hfb hbox hb
  | .any, _, _, _, _, .any hb => hb
  | .irr, _, _, _, _, .irr hb => hb
  | .nat, _, _, _, _, .nat hb => hb
  | .natLt _, _, _, _, _, .natLt hb => hb
  | .word _, _, _, _, _, .word hb => hb
  | .enum _, _, _, _, _, .enum hb => hb
  | .fn _ _, _, _, _, _, .fn hb => hb
  | .arr e n, .arr e' n', v, hflow, hbox, .arr hArr hk hElems => by
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true, beq_iff_eq] at hbox
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hflow
    exact .arr hArr (fun k' h => (hk k' h).trans (hflow.1.trans hbox.1)) fun x hx =>
      valRepOk_allBoxed_of_flow htbl hflow.2 hbox.2 (hElems x hx)
  | .arr e n, .inter c d, v, hflow, hbox, hrep => by
    rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at hflow
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at hbox
    exact valRepOk_allBoxed_of_flow htbl hflow.1 hbox.1 hrep
  | .arr e n, .any, v, hflow, _, hrep | .arr e n, .irr, v, hflow, _, hrep
  | .arr e n, .nat, v, hflow, _, hrep | .arr e n, .natLt _, v, hflow, _, hrep
  | .arr e n, .word _, v, hflow, _, hrep | .arr e n, .enum _, v, hflow, _, hrep
  | .arr e n, .data _, v, hflow, _, hrep | .arr e n, .fn _ _, v, hflow, _, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hflow
    exact valRepOk_allBoxed htbl hrep hflow.1
  | .data d, .data d', v, hflow, hbox, hrep => by
    simp only [Fir.ShapeInfer.shapeAllBoxed] at hbox
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepData, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hflow
    rcases hflow with rfl | ⟨h1, _⟩
    · exact valRepOk_allBoxed htbl hrep hbox
    · exact valRepOk_allBoxed htbl hrep h1
  | .data d, .inter c d', v, hflow, hbox, hrep => by
    rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at hflow
    simp only [Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at hbox
    exact valRepOk_allBoxed_of_flow htbl hflow.1 hbox.1 hrep
  | .data d, .any, v, hflow, _, hrep | .data d, .irr, v, hflow, _, hrep
  | .data d, .nat, v, hflow, _, hrep | .data d, .natLt _, v, hflow, _, hrep
  | .data d, .word _, v, hflow, _, hrep | .data d, .enum _, v, hflow, _, hrep
  | .data d, .fn _ _, v, hflow, _, hrep | .data d, .arr _ _, v, hflow, _, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepData, Bool.and_eq_true] at hflow
    exact valRepOk_allBoxed htbl hrep hflow.1
termination_by σ τ => sizeOf σ + sizeOf τ

/-- Representation-level shape ordering: relaxes `Shape.le` only on bounded naturals / words
(all of which share the identical `AllBoxed` representation invariant in `ValRepOk`), making
the ordering 100% transitive across chains of `RhsOk.weaken`. -/
def ShapeLeRep : Shape.Shape → Shape.Shape → Prop
  | _, .any => True
  | .natLt _, .natLt _ => True
  | .natLt _, .nat => True
  | .natLt _, .word _ => True
  | .word _, .natLt _ => True
  | .word _, .nat => True
  | .word _, .word _ => True
  | .arr e _, .arr e' _ => ShapeLeRep e e'
  | σ, τ => σ = τ

theorem ShapeLeRep.to_any : ∀ (a : Shape.Shape), ShapeLeRep a .any
  | .any | .irr | .nat | .natLt _ | .word _ | .enum _ | .data _ | .fn _ _ | .arr _ _ | .inter _ _ => trivial

theorem ShapeLeRep.refl : ∀ (a : Shape.Shape), ShapeLeRep a a
  | .any | .natLt _ | .word _ => trivial
  | .irr | .nat | .enum _ | .data _ | .fn _ _ | .inter _ _ => rfl
  | .arr e _ => ShapeLeRep.refl e

theorem ShapeLeRep.of_le : ∀ {a b : Shape.Shape}, a.le b = true → ShapeLeRep a b
  | a, .any, _ => ShapeLeRep.to_any a
  | .natLt _, .natLt _, _ => trivial
  | .natLt _, .nat, _ => trivial
  | .natLt _, .word _, _ => trivial
  | .word _, .natLt _, _ => trivial
  | .word _, .nat, _ => trivial
  | .word _, .word _, _ => trivial
  | .arr e n, .arr e' n', h => by
    simp only [Shape.Shape.le, Bool.and_eq_true] at h
    exact ShapeLeRep.of_le (a := e) (b := e') h.1
  | .any, .irr, h | .any, .nat, h | .any, .natLt _, h | .any, .word _, h
  | .any, .enum _, h | .any, .data _, h | .any, .fn _ _, h | .any, .arr _ _, h | .any, .inter _ _, h
  | .irr, .irr, h | .irr, .nat, h | .irr, .natLt _, h | .irr, .word _, h
  | .irr, .enum _, h | .irr, .data _, h | .irr, .fn _ _, h | .irr, .arr _ _, h | .irr, .inter _ _, h
  | .nat, .irr, h | .nat, .nat, h | .nat, .natLt _, h | .nat, .word _, h
  | .nat, .enum _, h | .nat, .data _, h | .nat, .fn _ _, h | .nat, .arr _ _, h | .nat, .inter _ _, h
  | .natLt _, .irr, h | .natLt _, .enum _, h | .natLt _, .data _, h | .natLt _, .fn _ _, h
  | .natLt _, .arr _ _, h | .natLt _, .inter _ _, h
  | .word _, .irr, h | .word _, .enum _, h | .word _, .data _, h | .word _, .fn _ _, h
  | .word _, .arr _ _, h | .word _, .inter _ _, h
  | .enum _, .irr, h | .enum _, .nat, h | .enum _, .natLt _, h | .enum _, .word _, h
  | .enum _, .enum _, h | .enum _, .data _, h | .enum _, .fn _ _, h | .enum _, .arr _ _, h | .enum _, .inter _ _, h
  | .data _, .irr, h | .data _, .nat, h | .data _, .natLt _, h | .data _, .word _, h
  | .data _, .enum _, h | .data _, .data _, h | .data _, .fn _ _, h | .data _, .arr _ _, h | .data _, .inter _ _, h
  | .fn _ _, .irr, h | .fn _ _, .nat, h | .fn _ _, .natLt _, h | .fn _ _, .word _, h
  | .fn _ _, .enum _, h | .fn _ _, .data _, h | .fn _ _, .fn _ _, h | .fn _ _, .arr _ _, h | .fn _ _, .inter _ _, h
  | .arr _ _, .irr, h | .arr _ _, .nat, h | .arr _ _, .natLt _, h | .arr _ _, .word _, h
  | .arr _ _, .enum _, h | .arr _ _, .data _, h | .arr _ _, .fn _ _, h | .arr _ _, .inter _ _, h
  | .inter _ _, .irr, h | .inter _ _, .nat, h | .inter _ _, .natLt _, h | .inter _ _, .word _, h
  | .inter _ _, .enum _, h | .inter _ _, .data _, h | .inter _ _, .fn _ _, h | .inter _ _, .arr _ _, h
  | .inter _ _, .inter _ _, h => by
    simp [ShapeLeRep, Shape.Shape.le] at h ⊢; try exact h

theorem ShapeLeRep.trans : ∀ {a b c : Shape.Shape},
    ShapeLeRep a b → ShapeLeRep b c → ShapeLeRep a c
  | a, _, .any, _, _ => ShapeLeRep.to_any a
  | .arr e _, .arr e' _, .arr e'' _, h1, h2 => ShapeLeRep.trans (a := e) (b := e') (c := e'') h1 h2
  | a, b, c, h1, h2 => by
    cases a <;> cases b <;> cases c <;> simp_all [ShapeLeRep]
    case arr.arr.arr e1 _ e2 _ e3 _ => exact ShapeLeRep.trans (a := e1) (b := e2) (c := e3) h1 h2
termination_by a => sizeOf a

theorem flowOkRep_sound_rep {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {σ τ : Shape.Shape} {v : α},
      ShapeLeRep σ τ →
      Fir.ShapeInfer.flowOkRep tbl σ τ = true →
      ValRepOk cert rep σ v → ValRepOk cert rep τ v
  | .word _, .word _, _, _, _, .word hb => .word hb
  | .arr e n, .arr e' n', _, hle, hflow, .arr hArr hk hElems => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hflow
    exact .arr hArr (fun k' h => (hk k' h).trans hflow.1) fun x hx =>
      flowOkRep_sound_rep htbl hle hflow.2 (hElems x hx)
  | .arr _ _, .any, _, _, hflow, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_true] at hflow
    exact .any (valRepOk_allBoxed htbl hrep hflow)
  | .data _, .any, _, _, hflow, hrep => by
    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.shapeAllBoxed, Bool.and_true] at hflow
    exact .any (valRepOk_allBoxed htbl hrep hflow)
  | .inter a b, .any, _, _, hflow, .inter ha hb => by
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · exact flowOkRep_sound_rep htbl (ShapeLeRep.to_any a) hfa ha
    · exact flowOkRep_sound_rep htbl (ShapeLeRep.to_any b) hfb hb
  | .inter _ _, .inter _ _, _, hle, _, hrep => by cases hle; exact hrep
  | .any, .any, _, _, _, h => h
  | .irr, .any, _, _, _, .irr hb => .any hb
  | .irr, .irr, _, _, _, h => h
  | .nat, .any, _, _, _, .nat hb => .any hb
  | .nat, .nat, _, _, _, h => h
  | .natLt _, .any, _, _, _, .natLt hb => .any hb
  | .natLt _, .nat, _, _, _, .natLt hb => .nat hb
  | .natLt _, .natLt _, _, _, _, .natLt hb => .natLt hb
  | .natLt _, .word _, _, _, _, .natLt hb => .word hb
  | .word _, .any, _, _, _, .word hb => .any hb
  | .word _, .nat, _, _, _, .word hb => .nat hb
  | .word _, .natLt _, _, _, _, .word hb => .natLt hb
  | .enum _, .any, _, _, _, .enum hb => .any hb
  | .enum _, .enum _, _, hle, _, .enum hb => by cases hle; exact .enum hb
  | .fn _ _, .any, _, _, _, .fn hb => .any hb
  | .fn _ _, .fn _ _, _, hle, _, .fn hb => by cases hle; exact .fn hb
  | .data _, .data _, _, hle, _, h => by cases hle; exact h
  | .any, .irr, _, hle, _, _ | .any, .nat, _, hle, _, _ | .any, .natLt _, _, hle, _, _
  | .any, .word _, _, hle, _, _ | .any, .enum _, _, hle, _, _ | .any, .data _, _, hle, _, _
  | .any, .fn _ _, _, hle, _, _ | .any, .arr _ _, _, hle, _, _ | .any, .inter _ _, _, hle, _, _
  | .irr, .nat, _, hle, _, _ | .irr, .natLt _, _, hle, _, _ | .irr, .word _, _, hle, _, _
  | .irr, .enum _, _, hle, _, _ | .irr, .data _, _, hle, _, _ | .irr, .fn _ _, _, hle, _, _
  | .irr, .arr _ _, _, hle, _, _ | .irr, .inter _ _, _, hle, _, _
  | .nat, .irr, _, hle, _, _ | .nat, .natLt _, _, hle, _, _ | .nat, .word _, _, hle, _, _
  | .nat, .enum _, _, hle, _, _ | .nat, .data _, _, hle, _, _ | .nat, .fn _ _, _, hle, _, _
  | .nat, .arr _ _, _, hle, _, _ | .nat, .inter _ _, _, hle, _, _
  | .natLt _, .irr, _, hle, _, _ | .natLt _, .enum _, _, hle, _, _ | .natLt _, .data _, _, hle, _, _
  | .natLt _, .fn _ _, _, hle, _, _ | .natLt _, .arr _ _, _, hle, _, _ | .natLt _, .inter _ _, _, hle, _, _
  | .word _, .irr, _, hle, _, _ | .word _, .enum _, _, hle, _, _ | .word _, .data _, _, hle, _, _
  | .word _, .fn _ _, _, hle, _, _ | .word _, .arr _ _, _, hle, _, _ | .word _, .inter _ _, _, hle, _, _
  | .enum _, .irr, _, hle, _, _ | .enum _, .nat, _, hle, _, _ | .enum _, .natLt _, _, hle, _, _
  | .enum _, .word _, _, hle, _, _ | .enum _, .data _, _, hle, _, _ | .enum _, .fn _ _, _, hle, _, _
  | .enum _, .arr _ _, _, hle, _, _ | .enum _, .inter _ _, _, hle, _, _
  | .fn _ _, .irr, _, hle, _, _ | .fn _ _, .nat, _, hle, _, _ | .fn _ _, .natLt _, _, hle, _, _
  | .fn _ _, .word _, _, hle, _, _ | .fn _ _, .enum _, _, hle, _, _ | .fn _ _, .data _, _, hle, _, _
  | .fn _ _, .arr _ _, _, hle, _, _ | .fn _ _, .inter _ _, _, hle, _, _
  | .data _, .irr, _, hle, _, _ | .data _, .nat, _, hle, _, _ | .data _, .natLt _, _, hle, _, _
  | .data _, .word _, _, hle, _, _ | .data _, .enum _, _, hle, _, _ | .data _, .fn _ _, _, hle, _, _
  | .data _, .arr _ _, _, hle, _, _ | .data _, .inter _ _, _, hle, _, _
  | .arr _ _, .irr, _, hle, _, _ | .arr _ _, .nat, _, hle, _, _ | .arr _ _, .natLt _, _, hle, _, _
  | .arr _ _, .word _, _, hle, _, _ | .arr _ _, .enum _, _, hle, _, _ | .arr _ _, .data _, _, hle, _, _
  | .arr _ _, .fn _ _, _, hle, _, _ | .arr _ _, .inter _ _, _, hle, _, _
  | .inter _ _, .irr, _, hle, _, _ | .inter _ _, .nat, _, hle, _, _ | .inter _ _, .natLt _, _, hle, _, _
  | .inter _ _, .word _, _, hle, _, _ | .inter _ _, .enum _, _, hle, _, _ | .inter _ _, .data _, _, hle, _, _
  | .inter _ _, .fn _ _, _, hle, _, _ | .inter _ _, .arr _ _, _, hle, _, _ => by
    simp [ShapeLeRep] at hle

theorem valRepOk_flow2 {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {σ ρ τ : Shape.Shape} {v : α},
      ShapeLeRep σ τ →
      Fir.ShapeInfer.flowOkRep tbl σ ρ = true →
      Fir.ShapeInfer.flowOkRep tbl ρ τ = true →
      ValRepOk cert rep σ v → ValRepOk cert rep τ v
  | .inter a b, ρ, τ, v, hle, h1, h2, .inter ha hb => by
    cases τ with
    | any =>
      simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at h1
      rcases h1 with h1a | h1b
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any a) h1a h2 ha
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any b) h1b h2 hb
    | inter c d =>
      cases hle; exact .inter ha hb
    | _ => simp [ShapeLeRep] at hle
  | .any, .inter a b, τ, v, hle, h1, h2, hrep
  | .irr, .inter a b, τ, v, hle, h1, h2, hrep
  | .nat, .inter a b, τ, v, hle, h1, h2, hrep
  | .natLt _, .inter a b, τ, v, hle, h1, h2, hrep
  | .word _, .inter a b, τ, v, hle, h1, h2, hrep
  | .enum _, .inter a b, τ, v, hle, h1, h2, hrep
  | .data _, .inter a b, τ, v, hle, h1, h2, hrep
  | .fn _ _, .inter a b, τ, v, hle, h1, h2, hrep
  | .arr _ _, .inter a b, τ, v, hle, h1, h2, hrep => by
    rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at h1
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at h2
    rcases h2 with h2a | h2b
    · exact valRepOk_flow2 htbl hle h1.1 h2a hrep
    · exact valRepOk_flow2 htbl hle h1.2 h2b hrep
  | .any, _, .any, _, _, _, _, h => h
  | .irr, _, .any, _, _, _, _, .irr hb => .any hb
  | .irr, _, .irr, _, _, _, _, h => h
  | .nat, _, .any, _, _, _, _, .nat hb => .any hb
  | .nat, _, .nat, _, _, _, _, h => h
  | .natLt _, _, .any, _, _, _, _, .natLt hb => .any hb
  | .natLt _, _, .nat, _, _, _, _, .natLt hb => .nat hb
  | .natLt _, _, .natLt _, _, _, _, _, .natLt hb => .natLt hb
  | .natLt _, _, .word _, _, _, _, _, .natLt hb => .word hb
  | .word _, _, .any, _, _, _, _, .word hb => .any hb
  | .word _, _, .nat, _, _, _, _, .word hb => .nat hb
  | .word _, _, .natLt _, _, _, _, _, .word hb => .natLt hb
  | .word _, _, .word _, _, _, _, _, .word hb => .word hb
  | .enum _, _, .any, _, _, _, _, .enum hb => .any hb
  | .enum _, _, .enum _, _, hle, _, _, .enum hb => by cases hle; exact .enum hb
  | .fn _ _, _, .any, _, _, _, _, .fn hb => .any hb
  | .fn _ _, _, .fn _ _, _, hle, _, _, .fn hb => by cases hle; exact .fn hb
  | .data _, _, .data _, _, hle, _, _, h => by cases hle; exact h
  | .data d, ρ, .any, v, _, h1, h2, hrep => by
    cases ρ with
    | inter a b =>
      rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at h1
      simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at h2
      rcases h2 with h2a | h2b
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any (.data d)) h1.1 h2a hrep
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any (.data d)) h1.2 h2b hrep
    | any | irr | nat | natLt _ | word _ | enum _ | fn _ _ =>
      exact .any (valRepOk_allBoxed_of_flow htbl h1 rfl hrep)
    | data _ | arr _ _ =>
      exact .any (valRepOk_allBoxed_of_flow htbl h1
        (by simpa [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Fir.ShapeInfer.shapeAllBoxed] using h2) hrep)
  | .arr e n, ρ, .any, v, _, h1, h2, hrep => by
    cases ρ with
    | inter a b =>
      rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at h1
      simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at h2
      rcases h2 with h2a | h2b
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any (.arr e n)) h1.1 h2a hrep
      · exact valRepOk_flow2 htbl (ShapeLeRep.to_any (.arr e n)) h1.2 h2b hrep
    | any | irr | nat | natLt _ | word _ | enum _ | fn _ _ =>
      exact .any (valRepOk_allBoxed_of_flow htbl h1 rfl hrep)
    | data _ | arr _ _ =>
      exact .any (valRepOk_allBoxed_of_flow htbl h1
        (by simpa [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Fir.ShapeInfer.shapeAllBoxed] using h2) hrep)
  | .arr e n, ρ, .arr e' n', v, hle, h1, h2, .arr hArr hk hElems => by
    cases ρ with
    | inter a b =>
      rw [flowOkRep_inter_right _ _ _ _ (by intro _ _ h; cases h), Bool.and_eq_true] at h1
      simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at h2
      rcases h2 with h2a | h2b
      · exact valRepOk_flow2 htbl hle h1.1 h2a (.arr hArr hk hElems)
      · exact valRepOk_flow2 htbl hle h1.2 h2b (.arr hArr hk hElems)
    | arr e2 n2 =>
      simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at h1 h2
      exact .arr hArr (fun k' h => (hk k' h).trans (h1.1.trans h2.1)) fun x hx =>
        valRepOk_flow2 htbl hle h1.2 h2.2 (hElems x hx)
    | any | irr | nat | natLt _ | word _ | enum _ | data _ | fn _ _ =>
      simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.flowOkRepData, Fir.ShapeInfer.flowOkRepOther, Bool.and_eq_true] at h1 h2
      have hfl := flowOkRep_of_allBoxed tbl h1.1 h2.2
      exact flowOkRep_sound_rep htbl hle hfl (.arr hArr hk hElems)
  | .any, _, .irr, _, hle, _, _, _ | .any, _, .nat, _, hle, _, _, _ | .any, _, .natLt _, _, hle, _, _, _
  | .any, _, .word _, _, hle, _, _, _ | .any, _, .enum _, _, hle, _, _, _ | .any, _, .data _, _, hle, _, _, _
  | .any, _, .fn _ _, _, hle, _, _, _ | .any, _, .arr _ _, _, hle, _, _, _ | .any, _, .inter _ _, _, hle, _, _, _
  | .irr, _, .nat, _, hle, _, _, _ | .irr, _, .natLt _, _, hle, _, _, _ | .irr, _, .word _, _, hle, _, _, _
  | .irr, _, .enum _, _, hle, _, _, _ | .irr, _, .data _, _, hle, _, _, _ | .irr, _, .fn _ _, _, hle, _, _, _
  | .irr, _, .arr _ _, _, hle, _, _, _ | .irr, _, .inter _ _, _, hle, _, _, _
  | .nat, _, .irr, _, hle, _, _, _ | .nat, _, .natLt _, _, hle, _, _, _ | .nat, _, .word _, _, hle, _, _, _
  | .nat, _, .enum _, _, hle, _, _, _ | .nat, _, .data _, _, hle, _, _, _ | .nat, _, .fn _ _, _, hle, _, _, _
  | .nat, _, .arr _ _, _, hle, _, _, _ | .nat, _, .inter _ _, _, hle, _, _, _
  | .natLt _, _, .irr, _, hle, _, _, _ | .natLt _, _, .enum _, _, hle, _, _, _ | .natLt _, _, .data _, _, hle, _, _, _
  | .natLt _, _, .fn _ _, _, hle, _, _, _ | .natLt _, _, .arr _ _, _, hle, _, _, _ | .natLt _, _, .inter _ _, _, hle, _, _, _
  | .word _, _, .irr, _, hle, _, _, _ | .word _, _, .enum _, _, hle, _, _, _ | .word _, _, .data _, _, hle, _, _, _
  | .word _, _, .fn _ _, _, hle, _, _, _ | .word _, _, .arr _ _, _, hle, _, _, _ | .word _, _, .inter _ _, _, hle, _, _, _
  | .enum _, _, .irr, _, hle, _, _, _ | .enum _, _, .nat, _, hle, _, _, _ | .enum _, _, .natLt _, _, hle, _, _, _
  | .enum _, _, .word _, _, hle, _, _, _ | .enum _, _, .data _, _, hle, _, _, _ | .enum _, _, .fn _ _, _, hle, _, _, _
  | .enum _, _, .arr _ _, _, hle, _, _, _ | .enum _, _, .inter _ _, _, hle, _, _, _
  | .fn _ _, _, .irr, _, hle, _, _, _ | .fn _ _, _, .nat, _, hle, _, _, _ | .fn _ _, _, .natLt _, _, hle, _, _, _
  | .fn _ _, _, .word _, _, hle, _, _, _ | .fn _ _, _, .enum _, _, hle, _, _, _ | .fn _ _, _, .data _, _, hle, _, _, _
  | .fn _ _, _, .arr _ _, _, hle, _, _, _ | .fn _ _, _, .inter _ _, _, hle, _, _, _
  | .data _, _, .irr, _, hle, _, _, _ | .data _, _, .nat, _, hle, _, _, _ | .data _, _, .natLt _, _, hle, _, _, _
  | .data _, _, .word _, _, hle, _, _, _ | .data _, _, .enum _, _, hle, _, _, _ | .data _, _, .fn _ _, _, hle, _, _, _
  | .data _, _, .arr _ _, _, hle, _, _, _ | .data _, _, .inter _ _, _, hle, _, _, _
  | .arr _ _, _, .irr, _, hle, _, _, _ | .arr _ _, _, .nat, _, hle, _, _, _ | .arr _ _, _, .natLt _, _, hle, _, _, _
  | .arr _ _, _, .word _, _, hle, _, _, _ | .arr _ _, _, .enum _, _, hle, _, _, _ | .arr _ _, _, .data _, _, hle, _, _, _
  | .arr _ _, _, .fn _ _, _, hle, _, _, _ | .arr _ _, _, .inter _ _, _, hle, _, _, _ => by
    simp [ShapeLeRep] at hle
termination_by σ ρ τ => sizeOf σ + sizeOf ρ + sizeOf τ

theorem valRepOk_of_lit_valOk {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape} {l : Lam.Lit}
    (h : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ (.lit l)) :
    RawW.ValRepOk cert (arrRepModel H addresses mem) σ (.lit l) := by
  have hatom : RawW.AllBoxed (arrRepModel H addresses mem) (.lit l) := .atom rfl rfl
  induction σ with
  | any => exact .any hatom
  | irr => cases h
  | nat => exact .nat hatom
  | natLt _ => exact .natLt hatom
  | word _ => exact .word hatom
  | enum _ => cases h
  | data _ => cases h
  | fn _ _ => cases h
  | arr _ _ => cases h with | arr ha _ _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at ha
  | inter _ _ iha ihb => cases h with | inter ha hb => exact .inter (iha ha) (ihb hb)

theorem valRepOk_of_erased_valOk {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape}
    (h : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ .erased) :
    RawW.ValRepOk cert (arrRepModel H addresses mem) σ .erased := by
  have hatom : RawW.AllBoxed (arrRepModel H addresses mem) .erased := .atom rfl rfl
  induction σ with
  | any => exact .any hatom
  | irr => exact .irr hatom
  | nat | natLt _ | word _ | enum _ | data _ | fn _ _ => cases h
  | arr _ _ => cases h with | arr ha _ _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at ha
  | inter _ _ iha ihb => cases h with | inter ha hb => exact .inter (iha ha) (ihb hb)

theorem valRepOk_of_nonArr_ctor0_valOk {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape} {c : Fir.CtorInfo}
    (hne : c.key ≠ .arr)
    (h : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ (.ctor c [])) :
    RawW.ValRepOk cert (arrRepModel H addresses mem) σ (.ctor0 c) := by
  have hne0 : c ≠ Fir.arrInfo 0 := fun heq => hne (by rw [heq]; rfl)
  have hnoArr : (arrRepModel H addresses mem).asArr (.ctor0 c) = none := by
    simp [arrRepModel, hne0]
  have hctor : (arrRepModel H addresses mem).asCtor (.ctor0 c) = some (c.key, []) := by
    simp [arrRepModel, hne0]
  have hbox : RawW.AllBoxed (arrRepModel H addresses mem) (.ctor0 c) :=
    .ctor hnoArr hctor (fun _ hm => nomatch hm)
  induction σ with
  | any => exact .any hbox
  | irr | nat | natLt _ | word _ => cases h
  | enum _ => exact .enum hbox
  | fn _ _ => exact .fn hbox
  | data d =>
    cases h with
    | data hD hmem hfs =>
      cases hfs
      exact .data hD hmem hnoArr hctor .nil
  | arr _ _ =>
    cases h with
    | arr ha _ _ =>
      simp only [Fir.Shape.arrEnc, Fir.Val.asArr] at ha
      split at ha
      · exact absurd (by assumption) hne
      · cases ha
  | inter _ _ iha ihb => cases h with | inter ha hb => exact .inter (iha ha) (ihb hb)

theorem arrShape_wantFit_var {F : Fir.Program} {f : Nat} {fd : Fir.Fun} {H : Own.Heap}
    (hparts : ArrLayoutOkParts F (arrLayoutOf F)) (hfd : F.fun? f = some fd)
    {x : Fir.Var} {v : Own.RVal} {w : Fir.Val}
    (hden : Own.Proof.Den H v w)
    (hv : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (((arrLayoutOf F).cert.fn f).var x) w) :
    WantFit ((arrLayoutOf F).varWidth f x) v := by
  cases hvw : (arrLayoutOf F).varWidth f x with
  | none => trivial
  | some sw =>
    have hle := (hparts.varsOk hfd hvw).2
    exact WantFit_of_den_natFit hden hv hle

theorem arrShape_arg_valRepOk {F : Fir.Program} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code}
    (hshape : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code)
    {a : Fir.Arg} {v : Own.RVal}
    (hev : Own.evalArg ownedEnv a = some v)
    (havail : ∀ y, a = .var y → Γ.avail y = true) :
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem)
      (Fir.Shape.argShape ((arrLayoutOf F).cert.fn f) a) v := by
  cases a with
  | var y =>
    exact hshape.envRepOk y v (havail y rfl) hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .natLt (.atom rfl rfl)
    | str s =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .any (.atom rfl rfl)
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
    exact .irr (.atom rfl rfl)

theorem FsRefines.flowOkRep_sound_rep {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} {fs fs0 : Fir.Shape.FunShapes} (href : FsRefines fs fs0)
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {a : Fir.Arg} {τ : Shape.Shape} {v : α}
    (hle : ShapeLeRep (Fir.Shape.argShape fs a) τ)
    (hfl : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs0 a) τ = true)
    (hv : ValRepOk cert rep (Fir.Shape.argShape fs0 a) v) :
    ValRepOk cert rep τ v := by
  rcases href.argShape_eq_or_natLt a with heq | ⟨k, hk, hle0⟩
  · rw [heq] at hle
    exact Array.flowOkRep_sound_rep htbl hle hfl hv
  · rw [hk] at hle
    have hbox : AllBoxed rep v := by
      cases hσ : Fir.Shape.argShape fs0 a with
      | any => rw [hσ] at hv; cases hv with | any hb => exact hb
      | nat => rw [hσ] at hv; cases hv with | nat hb => exact hb
      | natLt _ => rw [hσ] at hv; cases hv with | natLt hb => exact hb
      | word _ => rw [hσ] at hv; cases hv with | word hb => exact hb
      | _ => rw [hσ] at hle0; simp [Shape.Shape.le] at hle0
    cases τ with
    | any => exact .any hbox
    | nat => exact .nat hbox
    | natLt _ => exact .natLt hbox
    | word _ => exact .word hbox
    | _ => simp [ShapeLeRep] at hle

theorem FsRefines.valRepOk_flow2 {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RepModel α}
    {tbl : Array Bool} {fs fs0 : Fir.Shape.FunShapes} (href : FsRefines fs fs0)
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true)
    {a : Fir.Arg} {ρ τ : Shape.Shape} {v : α}
    (hle : ShapeLeRep (Fir.Shape.argShape fs a) τ)
    (h1 : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs0 a) ρ = true)
    (h2 : Fir.ShapeInfer.flowOkRep tbl ρ τ = true)
    (hv : ValRepOk cert rep (Fir.Shape.argShape fs0 a) v) :
    ValRepOk cert rep τ v := by
  rcases href.argShape_eq_or_natLt a with heq | ⟨k, hk, hle0⟩
  · rw [heq] at hle
    exact Array.valRepOk_flow2 htbl hle h1 h2 hv
  · rw [hk] at hle
    have hbox : AllBoxed rep v := by
      cases hσ : Fir.Shape.argShape fs0 a with
      | any => rw [hσ] at hv; cases hv with | any hb => exact hb
      | nat => rw [hσ] at hv; cases hv with | nat hb => exact hb
      | natLt _ => rw [hσ] at hv; cases hv with | natLt hb => exact hb
      | word _ => rw [hσ] at hv; cases hv with | word hb => exact hb
      | _ => rw [hσ] at hle0; simp [Shape.Shape.le] at hle0
    cases τ with
    | any => exact .any hbox
    | nat => exact .nat hbox
    | natLt _ => exact .natLt hbox
    | word _ => exact .word hbox
    | _ => simp [ShapeLeRep] at hle

theorem codeOk_bind_arr_inv {F : Fir.Program} {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes}
    {x : Fir.Var} {op : Src.ArrOp} {args : List Fir.Arg} {k : Fir.Code}
    (h : Fir.Shape.CodeOk F cert fs (.bind x (.prim (.arr op) args) k)) :
    Fir.Shape.RhsOk F cert fs (.prim (.arr op) args) (fs.var x) ∧ Fir.Shape.CodeOk F cert fs k := by
  generalize hc : Fir.Code.bind x (.prim (.arr op) args) k = c at h
  cases h with
  | bind hrhs hk => cases hc; exact ⟨hrhs, hk⟩
  | caseNatBound hfact _ _ _ => cases hc; simp [Fir.Shape.natBoundOfPrim] at hfact
  | _ => cases hc

theorem FsRefines.var_arr_iff {fs fs0 : Fir.Shape.FunShapes} (href : FsRefines fs fs0)
    (z : Fir.Var) (e : Shape.Shape) (len : Option Nat) :
    fs.var z = .arr e len ↔ fs0.var z = .arr e len := by
  rcases href.varEqOrNatLt z with heq | ⟨k, hk, hle⟩
  · rw [heq]
  · rw [hk]; constructor
    · intro h; cases h
    · intro h; rw [h] at hle; simp [Shape.Shape.le] at hle

theorem FsRefines.argShape_arr_iff {fs fs0 : Fir.Shape.FunShapes} (href : FsRefines fs fs0)
    (a : Fir.Arg) (e : Shape.Shape) (len : Option Nat) :
    Fir.Shape.argShape fs a = .arr e len ↔ Fir.Shape.argShape fs0 a = .arr e len := by
  rcases href.argShape_eq_or_natLt a with heq | ⟨k, hk, hle⟩
  · rw [heq]
  · rw [hk]; constructor
    · intro h; cases h
    · intro h; rw [h] at hle; simp [Shape.Shape.le] at hle

theorem FsRefines.argShape_data_iff {fs fs0 : Fir.Shape.FunShapes} (href : FsRefines fs fs0)
    (a : Fir.Arg) (d : Nat) :
    Fir.Shape.argShape fs a = .data d ↔ Fir.Shape.argShape fs0 a = .data d := by
  rcases href.argShape_eq_or_natLt a with heq | ⟨k, hk, hle⟩
  · rw [heq]
  · rw [hk]; constructor
    · intro h; cases h
    · intro h; rw [h] at hle; simp [Shape.Shape.le] at hle

theorem arrShape_bind_update {F : Fir.Program} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code} {logical : Fir.Val} {value : Own.RVal}
    (before : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x rhs k))
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H')
    (hbnd : Own.Plain.EnvBounded H.size ownedEnv)
    (hnextCode : ∃ fs : Fir.Shape.FunShapes,
      FsRefines fs ((arrLayoutOf F).cert.fn f) ∧
      ArrCodeOk F fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical))
    (hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      (((arrLayoutOf F).cert.fn f).var x) logical)
    (hrepOk : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H' addresses' mem')
      (((arrLayoutOf F).cert.fn f).var x) value)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true)
    (hden' : ∀ z v, z ≠ x → Γ'.avail z = true → ownedEnv.get? z = some v → ∃ w, Own.Proof.Den H' v w) :
    ArrShapeState F H' addresses' mem' f Γ' (sourceEnv.insert x logical) (ownedEnv.insert x value)
      sourceJoins ownedJoins k := by
  have hflows := before.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.arrCode
  have harrCk : Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f)
      (Own.Plain.eraseCode k) = true := by
    cases rhs with
    | prim op args =>
      cases op with
      | arr a =>
        simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
        exact harrC.2
      | _ => simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ =>
      simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
  have hnswK : ∀ z, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode k) .leaf).contains z = true →
      (arrLayoutOf F).varWidth f z = none := fun z hz =>
    before.noSwitchRaw z (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode k) _ z hz)
  refine {
    codeOk := hnextCode
    codeFlows := hflows.2
    arrCode := harrCk
    noSwitchRaw := hnswK
    envOk := Fir.Proof.Shape.envOk_insert before.envOk hvalOk
    envRepOk := fun z v ha hz => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · rename_i hne
        exact ValRepOk_preserve hready hHok hak hlb.2
          (before.envRepOk z v (havailSub z hne ha) hz) (hden' z v hne ha hz) (hbnd z v hz)
    immEnvRepOk := fun z v hz himm => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · exact ValRepOk_imm_irrel himm (before.immEnvRepOk z v hz himm)
    joinsOk := before.joinsOk
    joinsImmRepOk := fun je hje z v hz himm =>
      ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje z v hz himm) }

theorem arrShape_bind_update_sameHeap {F : Fir.Program} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {rhs : Fir.Rhs} {k : Own.Plain.Code} {logical : Fir.Val} {value : Own.RVal}
    (before : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x rhs k))
    (hnextCode : ∃ fs : Fir.Shape.FunShapes,
      FsRefines fs ((arrLayoutOf F).cert.fn f) ∧
      ArrCodeOk F fs (sourceEnv.insert x logical) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs (sourceEnv.insert x logical))
    (hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
      (((arrLayoutOf F).cert.fn f).var x) logical)
    (hrepOk : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses mem)
      (((arrLayoutOf F).cert.fn f).var x) value)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true) :
    ArrShapeState F H addresses mem f Γ' (sourceEnv.insert x logical) (ownedEnv.insert x value)
      sourceJoins ownedJoins k := by
  have hflows := before.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.arrCode
  have harrCk : Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f)
      (Own.Plain.eraseCode k) = true := by
    cases rhs with
    | prim op args =>
      cases op with
      | arr a =>
        simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
        exact harrC.2
      | _ => simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
    | arg _ | ctor _ _ | proj _ _ _ | call _ _ =>
      simpa [Own.Plain.eraseCode, Raw.arrCodeConsistent] using harrC
  have hnswK : ∀ z, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode k) .leaf).contains z = true →
      (arrLayoutOf F).varWidth f z = none := fun z hz =>
    before.noSwitchRaw z (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode k) _ z hz)
  refine {
    codeOk := hnextCode
    codeFlows := hflows.2
    arrCode := harrCk
    noSwitchRaw := hnswK
    envOk := Fir.Proof.Shape.envOk_insert before.envOk hvalOk
    envRepOk := fun z v ha hz => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · rename_i hne; exact before.envRepOk z v (havailSub z hne ha) hz
    immEnvRepOk := fun z v hz himm => by
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; cases hz; exact hrepOk
      · exact before.immEnvRepOk z v hz himm
    joinsOk := before.joinsOk
    joinsImmRepOk := before.joinsImmRepOk }

theorem arrRawTablesOf_inc_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrRawTablesOf F P pairs).paramWidths P.base.size 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth P.base.size = none := by
  have hge : P.base.size ≤ P.base.size := Nat.le_refl _
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have hlt : P.base.size < ArrayNative.arrBase (layoutOf P) + 67 := by
    simp [ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  have hlt2 : P.base.size < ArrayUniq.setUniqBase (layoutOf P) + 1 := by
    simp only [ArrayUniq.setUniqBase, Layout.init, Layout.incProc, layoutOf, Lir.FunId]
    omega
  simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
    Nat.not_le_of_lt hlt, Nat.not_le_of_lt hlt2]
  all_goals omega

theorem arrRawTablesOf_dec_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrRawTablesOf F P pairs).paramWidths (P.base.size + 1) 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth (P.base.size + 1) = none := by
  have hge : P.base.size ≤ P.base.size + 1 := by omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have hlt : P.base.size + 1 < ArrayNative.arrBase (layoutOf P) + 67 := by
    simp [ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  have hlt2 : P.base.size + 1 < ArrayUniq.setUniqBase (layoutOf P) + 1 := by
    simp only [ArrayUniq.setUniqBase, Layout.init, Layout.incProc, layoutOf, Lir.FunId]
    omega
  simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
    Nat.not_le_of_lt hlt, Nat.not_le_of_lt hlt2]
  all_goals omega

theorem arrRawTablesOf_alloc_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    {idx : Nat} (hidx : idx < (layoutOf P).ctors.length) :
    (arrRawTablesOf F P pairs).paramWidths ((layoutOf P).allocWrapper idx) 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth ((layoutOf P).allocWrapper idx) = none := by
  have hge : P.base.size ≤ (layoutOf P).allocWrapper idx := by
    simp [Layout.allocWrapper, layoutOf]; omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have hlt : (layoutOf P).allocWrapper idx < ArrayNative.arrBase (layoutOf P) + 67 := by
    simp [Layout.allocWrapper, ArrayNative.arrBase, Layout.init, Layout.incProc]
    omega
  have hlt2 : (layoutOf P).allocWrapper idx < ArrayUniq.setUniqBase (layoutOf P) + 1 := by
    simp only [Layout.allocWrapper, ArrayUniq.setUniqBase, Layout.init, Layout.incProc, Lir.FunId]
    omega
  simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
    Nat.not_le_of_lt hlt, Nat.not_le_of_lt hlt2]
  all_goals omega

theorem arrOp_abi_match (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    {k : ElemKind} {op : Src.ArrOp} {callee : Nat}
    (hcid : ArrayNative.arrStaticOpId (layoutOf P) k op = some callee) :
    (match k with
     | .boxed => (arrRawTablesOf F P pairs).paramWidths callee 0 = []
     | .packed _ =>
       match op with
       | .empty | .size | .toLimbs | .ofLimbs => (arrRawTablesOf F P pairs).paramWidths callee 0 = []
       | _ => (arrRawTablesOf F P pairs).paramWidths callee 0 =
         (arrOpParamWidths k op).map (Option.map ArrayNative.x86ToSrcWidth)) ∧
    (arrRawTablesOf F P pairs).retWidth callee =
      (arrOpRetWidth k op).map ArrayNative.x86ToSrcWidth := by
  have hbase : P.base.size ≤ ArrayNative.arrBase (layoutOf P) := by
    simp [ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  cases k with
  | boxed =>
    have hge : P.base.size ≤ callee := by
      cases op <;> simp only [ArrayNative.arrStaticOpId, arrOpIndex, ArrayNative.arrOpWrapperId,
        Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hcid <;> omega
    have hlt : ¬ (ArrayNative.arrBase (layoutOf P) + 67 ≤ callee) := by
      cases op <;> simp only [ArrayNative.arrStaticOpId, arrOpIndex, ArrayNative.arrOpWrapperId,
        Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hcid <;> omega
    have hlt2 : ¬ (ArrayUniq.setUniqBase (layoutOf P) + 1 ≤ callee) := by
      cases op <;> simp only [ArrayNative.arrStaticOpId, arrOpIndex, ArrayNative.arrOpWrapperId,
        ArrayUniq.setUniqBase, ArrayNative.arrBase, Lir.FunId, Option.map_some, Option.map_none,
        reduceCtorEq, Option.some.injEq] at hcid ⊢ <;> omega
    rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
    simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
      arrOpRetWidth, hlt, hlt2]
    all_goals omega
  | packed pw =>
    cases op with
    | ofLimbs => simp [ArrayNative.arrStaticOpId] at hcid
    | toLimbs =>
      cases pw <;> simp [ArrayNative.arrStaticOpId, ArrayNative.toLimbsId] at hcid
      subst callee
      have hge : P.base.size ≤ ArrayNative.arrBase (layoutOf P) + 126 := by omega
      rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
      have hb : ArrayNative.arrBase (layoutOf P) = (layoutOf P).init + 3 := rfl
      have h3 : ¬ (ArrayUniq.setUniqBase (layoutOf P) + 1 ≤ ArrayNative.arrBase (layoutOf P) + 126 ∧
          ArrayNative.arrBase (layoutOf P) + 126 < ArrayUniq.setUniqBase (layoutOf P) + 5) := by
        simp only [ArrayUniq.setUniqBase, Lir.FunId]; omega
      dsimp only
      refine ⟨?_, ?_⟩
      · simp only [ArrayNative.runtimeParamWidths]
        split
        · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, Lir.FunId] at hc; omega
        · split
          · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, Lir.FunId] at hc; omega
          · simp only [ArrayUniq.uniqRuntimeParamWidths]
            split
            · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h3 hc
            · rfl
      · simp only [ArrayNative.runtimeRetWidth]
        split
        · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq, Lir.FunId] at hc; omega
        · rfl
    | empty =>
      simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst callee
      have hge : P.base.size ≤ ArrayNative.arrOpWrapperId (layoutOf P) 0 := by
        simp [ArrayNative.arrOpWrapperId]; omega
      rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
      simp [ArrayNative.arrOpWrapperId, ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth,
        ArrayUniq.uniqRuntimeParamWidths, ArrayUniq.setUniqBase, ArrayNative.arrBase, arrOpRetWidth]
      all_goals
        split
        · omega
        · split
          · omega
          · rfl
    | size =>
      simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hcid; subst callee
      have hge : P.base.size ≤ ArrayNative.arrOpWrapperId (layoutOf P) 2 := by
        simp [ArrayNative.arrOpWrapperId]; omega
      rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
      simp [ArrayNative.arrOpWrapperId, ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth,
        ArrayUniq.uniqRuntimeParamWidths, ArrayUniq.setUniqBase, ArrayNative.arrBase, arrOpRetWidth]
      all_goals
        split
        · omega
        · split
          · omega
          · rfl
    | replicate | get | set | push | pop | append | extract | copySlice | ofList | toList =>
      all_goals
        cases pw <;>
          simp [ArrayNative.arrStaticOpId, packedOpIndex, ArrayNative.arrPackedWrapperId,
            ArrayNative.arrPackedWrapperBase, ArrayNative.packedKindIndex] at hcid <;>
          (have hge : P.base.size ≤ callee := by omega) <;>
          rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge] <;>
          subst callee <;>
          simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth,
            ArrayNative.arrBase, arrOpParamWidths, arrOpRetWidth, ArrayNative.x86ToSrcWidth] <;>
          (try omega)

theorem arrSetUniq_abi_match (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (k : ElemKind) :
    (match k with
     | .boxed => (arrRawTablesOf F P pairs).paramWidths (ArrayUniq.setUniqId (layoutOf P) k) 0 = []
     | .packed _ => (arrRawTablesOf F P pairs).paramWidths (ArrayUniq.setUniqId (layoutOf P) k) 0 =
         (arrOpParamWidths k .set).map (Option.map ArrayNative.x86ToSrcWidth)) ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayUniq.setUniqId (layoutOf P) k) =
      (arrOpRetWidth k .set).map ArrayNative.x86ToSrcWidth := by
  have hge : P.base.size ≤ ArrayUniq.setUniqId (layoutOf P) k := by
    cases k with
    | boxed => simp [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc, layoutOf]; omega
    | packed pw => cases pw <;> simp [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex, Layout.init, Layout.incProc, layoutOf] <;> omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  cases k with
  | boxed =>
    simp [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase,
      ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
      arrOpRetWidth]
  | packed pw =>
    cases pw <;>
      simp [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase,
        ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
        arrOpParamWidths, arrOpRetWidth, ArrayNative.x86ToSrcWidth]

theorem arrEnsureUniq_abi_match (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (k : ElemKind) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayUniq.ensureUniqId (layoutOf P) k) 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayUniq.ensureUniqId (layoutOf P) k) = none := by
  have hge : P.base.size ≤ ArrayUniq.ensureUniqId (layoutOf P) k := by
    cases k with
    | boxed => simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, Layout.init, Layout.incProc, layoutOf, Lir.FunId]; omega
    | packed pw => cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, Layout.init, Layout.incProc, layoutOf, Lir.FunId] <;> omega
  have hgt1 : ¬ (ArrayUniq.ensureUniqId (layoutOf P) k < ArrayNative.arrBase (layoutOf P) + 107) := by
    cases k with
    | boxed => simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase, Lir.FunId]; omega
    | packed pw => cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase, Lir.FunId] <;> omega
  have hgt2 : ¬ (ArrayUniq.ensureUniqId (layoutOf P) k < ArrayUniq.setUniqBase (layoutOf P) + 5) := by
    cases k with
    | boxed => simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex, Lir.FunId]; omega
    | packed pw => cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex, Lir.FunId] <;> omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have hgt3 : ArrayUniq.ensureUniqId (layoutOf P) k < ArrayNative.arrBase (layoutOf P) + 122 := by
    cases k with
    | boxed => simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase, Lir.FunId]; omega
    | packed pw => cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex, ArrayNative.arrBase, Lir.FunId] <;> omega
  simp [ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths,
    hgt1, hgt2, Nat.not_le_of_lt hgt3]

theorem slotValW_of_arrResRel {addresses : AddressMap} {ow : Option X86.Width} {v : Own.RVal}
    {w : Lir.Word} (h : ArrResRel addresses ow v w) :
    SlotValW addresses (ow.map ArrayNative.x86ToSrcWidth) v w := by
  cases ow with
  | none => exact h
  | some pw =>
    cases pw <;>
      · obtain ⟨n, rfl, hlt, hw⟩ := h
        exact ⟨hlt, hw⟩

theorem arrResRel_of_slotValW {addresses : AddressMap} {ow : Option X86.Width} {v : Own.RVal}
    {w : Lir.Word} (h : SlotValW addresses (ow.map ArrayNative.x86ToSrcWidth) v w) :
    ArrResRel addresses ow v w := by
  cases ow with
  | none => exact h
  | some pw =>
    cases pw <;>
      · obtain ⟨n, rfl, hlt, hw⟩ := RawValW.lit h
        exact ⟨n, rfl, hlt, hw⟩

theorem arrArgsRel_of_slotsRelW_mapped {addresses : AddressMap} :
    ∀ {ows : List (Option X86.Width)} {vs : List Own.RVal} {ws : List Lir.Word},
      vs.length = ows.length →
      SlotsRelW addresses (ows.map (Option.map ArrayNative.x86ToSrcWidth)) vs ws →
      ArrArgsRel addresses ows vs ws
  | [], [], _, _, hsl => by cases hsl; exact .nil
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | ow :: ows, v :: vs, _, hlen, hsl => by
    cases hsl with
    | cons h1 hrest =>
      simp only [List.map_cons, List.headD_cons, List.tail_cons] at h1 hrest
      exact .cons (arrResRel_of_slotValW h1)
        (arrArgsRel_of_slotsRelW_mapped (by simpa using hlen) hrest)

theorem arrArgsRel_of_slotsRelW_nil {addresses : AddressMap} :
    ∀ {ows : List (Option X86.Width)} {vs : List Own.RVal} {ws : List Lir.Word},
      (∀ ow ∈ ows, ow = none) → vs.length = ows.length →
      SlotsRelW addresses [] vs ws →
      ArrArgsRel addresses ows vs ws
  | [], [], _, _, _, hsl => by cases hsl; exact .nil
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | ow :: ows, v :: vs, _, hall, hlen, hsl => by
    have hnone : ow = none := hall ow List.mem_cons_self
    subst hnone
    cases hsl with
    | cons h1 hrest =>
      exact .cons h1 (arrArgsRel_of_slotsRelW_nil (fun o ho => hall o (List.mem_cons_of_mem _ ho))
        (by simpa using hlen) hrest)

/-! ## Section 2: Unified `inc`, `dec`, `dropSlot`, and Rejected `reset` / `reuse` -/

/-- Execute `marker _ dummy (.inc x 1)` under `LowerRaw`:
* when `(arrLayoutOf F).varWidth source.fn x = none`, runs `incrementWrapper` → `Procs.inc`;
* when `(arrLayoutOf F).varWidth source.fn x = some sw`, runs the elided `.bind dummy (.fir (.arg (.lit (.nat 0))))`
  in 0 clock steps with zero heap or memory change! -/
theorem arr_inc_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.inc x 1) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value) (permission : CanDup H value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' cost after,
      after.dsts = [] ∧
      Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (fun k => external k + refsIn k [value])
        context base bump limit slots lists ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  by_cases helide : ((arrLayoutOf F).varWidth source.fn x).isSome = true ∨
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = true
  · -- Raw scalar or guaranteed-immediate register: `inc` marker elided to `.bind dummy (.lit 0)`!
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases helide with hsome | himm
      · obtain ⟨sw, hwx⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨_, _, hraw⟩ := raws.word frameLookup hwx
        obtain ⟨n, rfl, _, _⟩ := RawValW.lit hraw
        intro l h; cases h
      · exact himmNoLoc himm
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.inc x 1)) uniqSets = .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
      arrConsume_inc_elided P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true helide
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg (.lit (.nat 0)))) = .ok (.lit (.nat 0), H) := rfl
    rcases CursorRaw.step_arg
        (source := { source with rest := .bind dummy (.fir (.arg (.lit (.nat 0)))) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt heff hfit0
        mem context callers with
      ⟨_, ⟨after, hafterRun, hstar, hcurAfter, hWafter, hRafter⟩ | hfail⟩
    · have hWres : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          bound source.env after.env :=
        ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
      have hincEq : Own.Rc.inc H value 1 = some H := by
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => rfl
      have hextEq : (fun k => external k + refsIn k [value]) = external := by
        funext k
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      refine .inl ⟨H, mem, 0, after, hafterRun, hincEq, ready.congr_external hextEq.symm,
        ArrKindsPreserved.refl H addresses mem, LiveBack.refl H,
        by rw [hinit, arr_state_eq (mem := mem) (context := context) (callers := callers) hafterRun]; exact hstar,
        ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
        hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
        arrConsumed_nonCmp_done sourceLookup cursor head hcons (fun _ _ h => by cases h) source.env⟩
    · exact .inr (by rw [hinit]; exact hfail)
  · have hwx : (arrLayoutOf F).varWidth source.fn x = none := by
      cases h : (arrLayoutOf F).varWidth source.fn x with
      | none => rfl
      | some w => exact absurd (.inl (by simp [h])) helide
    have hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert
        (((arrLayoutOf F).cert.fn source.fn).var x) = false := by
      cases h : ArrayNative.isImmShape P (arrLayoutOf F).cert
          (((arrLayoutOf F).cert.fn source.fn).var x) with
      | false => rfl
      | true => exact absurd (.inr h) helide
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.inc x 1)) uniqSets =
        .ok (.bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)]))) :=
      arrConsume_inc_tagged P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hwx hnotImm
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have habi := arrRawTablesOf_inc_abi F P pairs
    have hvs : Own.evalArgs source.env [.var x, .lit (.nat 1)] = some [value, .lit (.nat 1)] := by
      simp [Own.evalArgs, Own.evalArg, frameLookup]
    have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths P.base.size 0)
        [value, .lit (.nat 1)] := by
      rw [habi.1]; exact .cons trivial (.cons trivial (.nil []))
    rcases CursorRaw.step_call
        (source := { source with rest := .bind dummy (.fir (.call P.base.size [.var x, .lit (.nat 1)])) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
        mem context callers with
      ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | hfail
    · cases hslots with
      | cons hslot0 hslots1 =>
        cases hslots1 with
        | cons hslot1 hslots2 =>
          cases hslots2
          rename_i word w1
          have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
          have hlen := arr_source_stage_len P sourceFn
          have hwrap : lp.funcs[(layoutOf P).incWrapper]? = some (incrementWrapper (layoutOf P).incProc) :=
            arrRaw_inc_wrapper hlen main ll
          have hproc : lp.funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc :=
            arrRaw_inc_proc hlen main ll
          have hwrapId : (layoutOf P).incWrapper = P.base.size := rfl
          rw [hwrapId] at hwrap
          let wEnv : Lir.Env := (({} : Lir.Env).insert 0 word).insert 1 w1
          have henterWrap : Lir.enter lp P.base.size [word, w1] =
              some { fn := P.base.size, label := 0, pos := 0, env := wEnv } := by
            simp [Lir.enter, hwrap, incrementWrapper, Lir.bindParams, wEnv]
          have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
              .next
                { mem, ctx := context,
                  stack := { fn := P.base.size, label := 0, pos := 0, env := wEnv } ::
                    { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
                true :=
            Lir.step_call (mem := mem) (ctx := context) (rest := callers)
              hfnObj hblk hppos hstmt hevalArgs henterWrap
          have henterProc : Lir.enter lp (layoutOf P).incProc [word] =
              some { fn := (layoutOf P).incProc, label := 0, pos := 0, env := Rt.Rc.Procs.incEnv word } := by
            simp [Lir.enter, hproc, Rt.Rc.Procs.inc, Lir.bindParams, Rt.Rc.Procs.incEnv]
          have hw0 : wEnv[0]? = some word := by
            show ((({} : Lir.Env).insert 0 word).insert 1 w1)[0]? = some word
            rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_self]
          have hcall2 := increment_wrapper_call (p := lp) (mem := mem) (ctx := context)
            (rest := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
            hwrap hw0 henterProc
          rcases ready.inc_or_fails hproc hvw permission with
            ⟨H', mem', hincH, hincStep, hready', _, hret0⟩ | hfailInc
          · have hprocStar := hret0 { fn := P.base.size, label := 0, pos := 1, env := wEnv, dsts := [] }
              ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers) rfl
            have hretWrap := marker_return (p := lp) (g := P.base.size) (callee := (layoutOf P).incProc)
              (dummy := dst) (env := wEnv)
              (caller := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] })
              (rest := callers) (mem := mem') (ctx := context) hwrap rfl rfl
            have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth P.base.size)
                (.lit (.nat 0)) 1 := by
              rw [habi.2]; rfl
            have hW1 : FusedWords addresses
                (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                (Rt.Proof.supOf function) source.env ρl₁ :=
              hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
            have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
              raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
            rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
                hslotRet hfit0 hW1 hR1 with
              ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
            · have hstar : Sem.Star (Lir.semStep lp)
                  { mem, ctx := context, stack := target :: callers } (0 + (1 + 1 + (0 + 0)) + 0)
                  { mem := mem', ctx := context, stack := after :: callers } := by
                rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
                have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
                  (Sem.Star.single (Lir.semStep_next.mpr hcall2))
                have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
                exact (hpreStar.trans (h12.trans h34)).trans hpostStar
              have htag : LiveTagPreserved H' addresses mem mem' :=
                ready.incAll_liveTagPreserved (vs := [value]) (ys := [word])
                  (.cons hvw .nil) (by intro u hu; simp at hu; subst hu; exact permission)
                  (.cons hincStep (.nil mem')) hHok (by simp [Own.Plain.incList, hincH])
              have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
                TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
              have hWres : FusedWords addresses
                  (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
                  bound source.env after.env :=
                ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
              refine .inl ⟨H', mem', _, after, hafterRun, hincH, hready', hak,
                LiveBack.of_inc hincH, hstar,
                ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
                hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
                arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
            · refine .inr ?_
              rw [hinit]
              have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
                (Sem.Star.single (Lir.semStep_next.mpr hcall2))
              have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
              exact fails_prefix (hpreStar.trans (h12.trans h34)) hfailPost
          · refine .inr ?_
            rw [hinit]
            have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
              (Sem.Star.single (Lir.semStep_next.mpr hcall2))
            exact reaches_resource_fails (Sem.Reaches.star (hpreStar.trans h12) (hfailInc _ 0))
    · exact .inr (by rw [hinit]; exact hfail)

/-- Execute `marker _ dummy (.dec x)` under `LowerRaw`:
* when `(arrLayoutOf F).varWidth source.fn x = none` and not `isImmShape`, runs `decrementWrapper` → `Gen.decArr`;
* otherwise, runs the elided `.bind dummy (.fir (.arg (.lit (.nat 0))))`
  in 0 clock steps with zero heap or memory change! -/
theorem arr_dec_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    (hkeep : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false →
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = false)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  by_cases helide : ((arrLayoutOf F).varWidth source.fn x).isSome = true ∨
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = true
  · -- Raw scalar or guaranteed-immediate register: `dec` marker elided to `.bind dummy (.lit 0)`!
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases helide with hsome | himm
      · obtain ⟨sw, hwx⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨_, _, hraw⟩ := raws.word frameLookup hwx
        obtain ⟨n, rfl, _, _⟩ := RawValW.lit hraw
        intro l h; cases h
      · exact himmNoLoc himm
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.dec x)) uniqSets = .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
      arrConsume_dec_elided P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true helide
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg (.lit (.nat 0)))) = .ok (.lit (.nat 0), H) := rfl
    rcases CursorRaw.step_arg
        (source := { source with rest := .bind dummy (.fir (.arg (.lit (.nat 0)))) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt heff hfit0
        mem context callers with
      ⟨_, ⟨after, hafterRun, hstar, hcurAfter, hWafter, hRafter⟩ | hfail⟩
    · have hWres : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          bound source.env after.env :=
        ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
      have hdropEq : Own.Rc.dropAll H [value] = some H := by
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [Own.Rc.dropAll, Own.Rc.releaseOne]
      have hextEq : (fun k => external k + refsIn k [value]) = external := by
        funext k
        cases hv : value with
        | loc l => exact absurd hv (hnoLoc l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      refine .inl ⟨H, mem, slots, lists, 0, after, hafterRun,
        hdropEq, ready.congr_external hextEq,
        ArrKindsPreserved.refl H addresses mem, LiveBack.refl H,
        by rw [hinit, arr_state_eq (mem := mem) (context := context) (callers := callers) hafterRun]; exact hstar,
        ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
        hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
        arrConsumed_nonCmp_done sourceLookup cursor head hcons (fun _ _ h => by cases h) source.env⟩
    · exact .inr (by rw [hinit]; exact hfail)
  · have hwx : (arrLayoutOf F).varWidth source.fn x = none := by
      cases h : (arrLayoutOf F).varWidth source.fn x with
      | none => rfl
      | some w => exact absurd (.inl (by simp [h])) helide
    have hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert
        (((arrLayoutOf F).cert.fn source.fn).var x) = false := by
      cases h : ArrayNative.isImmShape P (arrLayoutOf F).cert
          (((arrLayoutOf F).cert.fn source.fn).var x) with
      | false => rfl
      | true => exact absurd (.inr h) helide
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (marker P.base.size dummy (.dec x)) uniqSets =
        .ok (.bind dummy (.fir (.call (P.base.size + 1) [.var x]))) :=
      arrConsume_dec_tagged P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hwx hnotImm
        (hkeep hwx hnotImm)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
    rw [hcons] at hcons'; cases hcons'
    have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
    have hwordsSup : FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        (Rt.Proof.supOf function) source.env target.env :=
      ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
    have habi := arrRawTablesOf_dec_abi F P pairs
    have hvs : Own.evalArgs source.env [.var x] = some [value] := by
      simp [Own.evalArgs, Own.evalArg, frameLookup]
    have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths (P.base.size + 1) 0) [value] := by
      rw [habi.1]; exact .cons trivial (.nil [])
    rcases CursorRaw.step_call
        (source := { source with rest := .bind dummy (.fir (.call (P.base.size + 1) [.var x])) :: rest })
        sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
        mem context callers with
      ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | hfail
    · cases hslots with
      | cons hslot0 hslots1 =>
        cases hslots1
        rename_i word
        have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
        have hlen := arr_source_stage_len P sourceFn
        have hwrap : lp.funcs[(layoutOf P).decWrapper]? = some (decrementWrapper (layoutOf P).decProc) :=
          arrRaw_dec_wrapper hlen main ll
        have hproc : lp.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr :=
          arrRaw_dec_proc hlen main ll
        have hwrapId : (layoutOf P).decWrapper = P.base.size + 1 := rfl
        rw [hwrapId] at hwrap
        let wEnv : Lir.Env := ({} : Lir.Env).insert 0 word
        have henterWrap : Lir.enter lp (P.base.size + 1) [word] =
            some { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } := by
          simp [Lir.enter, hwrap, decrementWrapper, Lir.bindParams, wEnv]
        have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
            .next
              { mem, ctx := context,
                stack := { fn := P.base.size + 1, label := 0, pos := 0, env := wEnv } ::
                  { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
              true :=
          Lir.step_call (mem := mem) (ctx := context) (rest := callers)
            hfnObj hblk hppos hstmt hevalArgs henterWrap
        have henterProc : Lir.enter lp (layoutOf P).decProc [word] =
            some { fn := (layoutOf P).decProc, label := 0, pos := 0, env := decArrEnv word } := by
          simp [Lir.enter, hproc, Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
        have hw0 : wEnv[0]? = some word := by simp [wEnv]
        have hcall2 := decrement_wrapper_call (p := lp) (mem := mem) (ctx := context)
          (rest := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
          hwrap hw0 henterProc
        obtain ⟨H', mem', slots', lists', charges, hdrop, hready', _, htag, hret0⟩ :=
          decArr_release_unified_tags hproc ready hvw
        have hprocStar := hret0 { fn := P.base.size + 1, label := 0, pos := 1, env := wEnv, dsts := [] }
          ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers) rfl
        have hretWrap := marker_return (p := lp) (g := P.base.size + 1) (callee := (layoutOf P).decProc)
          (dummy := dst) (env := wEnv)
          (caller := { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] })
          (rest := callers) (mem := mem') (ctx := context) hwrap rfl rfl
        have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth (P.base.size + 1))
            (.lit (.nat 0)) 1 := by
          rw [habi.2]; rfl
        have hW1 : FusedWords addresses
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            (Rt.Proof.supOf function) source.env ρl₁ :=
          hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
        have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
          raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
        rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
            hslotRet hfit0 hW1 hR1 with
          ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
        · have hstar : Sem.Star (Lir.semStep lp)
              { mem, ctx := context, stack := target :: callers } (0 + (1 + 1 + (charges + 0)) + 0)
              { mem := mem', ctx := context, stack := after :: callers } := by
            rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
            have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
              (Sem.Star.single (Lir.semStep_next.mpr hcall2))
            have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
            exact (hpreStar.trans (h12.trans h34)).trans hpostStar
          have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
            TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
          have hWres : FusedWords addresses
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              bound source.env after.env :=
            ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
          refine .inl ⟨H', mem', slots', lists', _, after, hafterRun, hdrop, hready', hak,
            LiveBack.of_dropAll H [value] hdrop, hstar,
            ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
            hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
            arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
        · refine .inr ?_
          rw [hinit]
          have h12 := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans
            (Sem.Star.single (Lir.semStep_next.mpr hcall2))
          have h34 := hprocStar.trans (Sem.Star.single (Lir.semStep_next.mpr hretWrap))
          exact fails_prefix (hpreStar.trans (h12.trans h34)) hfailPost
    · exact .inr (by rw [hinit]; exact hfail)

/-! ### The static drop (lane D)

A release that `ArrayNative.staticDrop` classifies is lowered to a call of `Rt.Rc.Gen.freeLeaf`
(`arrConsume_dec_free`). `arr_free_marker_step` is the counterpart of `arr_dec_marker_step`'s tagged
case for that call, with the same conclusion; its extra hypothesis `hleaf` (the value is an
immediate or the only reference to a cell without references) is what the classification and the
value's packed array shape give (`arr_physical_dec`), or the reset slot's invariant
(`arr_physical_dropSlot`). -/

theorem arrRawTablesOf_freeLeaf_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayNative.freeLeafId (layoutOf P)) 0 = [] ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayNative.freeLeafId (layoutOf P)) = none := by
  have hge : P.base.size ≤ ArrayNative.freeLeafId (layoutOf P) := by
    simp [ArrayNative.freeLeafId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  simp [ArrayNative.freeLeafId, ArrayUniq.setUniqBase, ArrayNative.arrBase,
    ArrayNative.runtimeParamWidths, ArrayNative.runtimeRetWidth, ArrayUniq.uniqRuntimeParamWidths]
  simp only [show ¬ ((layoutOf P).init + 3 + 117 < (layoutOf P).init + 3 + 67 + 40) by omega,
    show ¬ ((layoutOf P).init + 3 + 117 < (layoutOf P).init + 110 + 5) by omega,
    decide_false, Bool.false_eq_true, ↓reduceIte]

/-- A live cell bound to a value of packed array shape holds no reference: its elements are raw
words (lane D; from the shape's representation invariant and the cell's header kind). -/
theorem ValRepOk_packed_noRefs {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    {e : Shape.Shape} {len : Option Nat} {v : Own.RVal}
    (hrep : ValRepOk cert (arrRepModel H addresses mem) (.arr e len) v)
    (hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false) :
    ∀ l r b, v = .loc l → H.cell? l = some (.live r .dyn b) → ∀ k, refsIn k b.fields = 0 := by
  intro l r b hv hc
  have hK := ValRepOk_liveArrKind hready hHok hrep l hv
  subst hv
  obtain ⟨_, _, hasArr, _, _⟩ := RawW.valRepOk_arr_elemKind hrep
  simp only [arrRepModel] at hasArr
  simp only [hc] at hasArr
  split at hasArr
  · rename_i hctor
    have hctorEq : b.ctor = Fir.arrInfo b.fields.length := by simpa using hctor
    have hkey : b.ctor.key = .arr := by rw [hctorEq]; rfl
    obtain ⟨_, slot, _, _, ha, _, _, k', cap, xs, _, hac, hwords⟩ := hready.idle.live_arr hc hctorEq
    have hk' : k' = Raw.shapeElemKindToRt e.elemKind := LiveArrKind.eq_of_arrCell ha hac hK
    cases hkk : Raw.shapeElemKindToRt e.elemKind with
    | boxed => rw [hkk] at hpk; cases hpk
    | packed pw =>
      rw [hkk] at hk'; subst hk'
      exact arrElemRel_packed_refsIn hwords
  · cases hasArr

/-- **A static drop's marker step** (lane D): the classified release `dec x`, lowered to a call of
`Rt.Rc.Gen.freeLeaf`, performs `dropAll H [value]` with the same conclusion as
`arr_dec_marker_step`. -/
theorem arr_free_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    (hnone : (arrLayoutOf F).varWidth source.fn x = none)
    (hnotImm : ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false)
    (hdrop : ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (hleaf : ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, refsIn k body.fields = 0)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  let lp := arrSourceStage P sourceFn main ll
  have hinit := arr_state_eq (mem := mem) (context := context) (callers := callers) running
  have hsubAbs : ∀ v, EnvSub source.env (source.env.insert dummy v) := fun v y u hy => by
    have hne : y ≠ dummy := fun heq => by rw [heq, absent] at hy; cases hy
    rw [Src.NatMap.get?_insert_ne _ _ hne]; exact hy
  have hfit0 : WantFit ((arrLayoutOf F).varWidth source.fn dummy) (.lit (.nat 0)) := by
    cases h : (arrLayoutOf F).varWidth source.fn dummy with
    | none => trivial
    | some sw => exact ⟨0, rfl, fun _ => sw.size_pos⟩
  have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
      (marker P.base.size dummy (.dec x)) uniqSets =
      .ok (.bind dummy (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x]))) :=
    arrConsume_dec_free P (layoutOf P) (arrLayoutOf F) source.fn dummy x uniqSets true hnone hnotImm hdrop
  obtain ⟨actual, rest, hcons', hrem, pos⟩ := cursor.next head
  rw [hcons] at hcons'; cases hcons'
  have hdummyLt : dummy < Rt.Proof.supOf function := cursorRaw_bind_lt_supOf sourceLookup pos
  have hwordsSup : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      (Rt.Proof.supOf function) source.env target.env :=
    ⟨fun h => Nat.lt_of_lt_of_le (registers.dom h) supply, fun h => registers.word h⟩
  have habi := arrRawTablesOf_freeLeaf_abi F P pairs
  have hvs : Own.evalArgs source.env [.var x] = some [value] := by
    simp [Own.evalArgs, Own.evalArg, frameLookup]
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths
      (ArrayNative.freeLeafId (layoutOf P)) 0) [value] := by
    rw [habi.1]; exact .cons trivial (.nil [])
  rcases CursorRaw.step_call
      (source := { source with
        rest := .bind dummy (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x])) :: rest })
      sourceLookup pos hwordsSup raws (Nat.le_refl _) rfl hdummyLt hvs hfits
      mem context callers with
    ⟨lbl, ppos, dst, las, ws', ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | hfail
  · cases hslots with
    | cons hslot0 hslots1 =>
      cases hslots1
      rename_i word
      have hvw : valueWord addresses value = some word := by simpa [habi.1, SlotValW] using hslot0
      have hlen := arr_source_stage_len P sourceFn
      have hproc : lp.funcs[ArrayNative.freeLeafId (layoutOf P)]? = some Rt.Rc.Gen.freeLeaf :=
        arrRaw_freeLeaf hlen main ll
      have henter : Lir.enter lp (ArrayNative.freeLeafId (layoutOf P)) [word] =
          some { fn := ArrayNative.freeLeafId (layoutOf P), label := 0, pos := 0,
                 env := decArrEnv word } := by
        simp [Lir.enter, hproc, Rt.Rc.Gen.freeLeaf, Lir.bindParams, decArrEnv]
      have hcall1 : Lir.step lp (Lir.atState mem context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem, ctx := context,
              stack := { fn := ArrayNative.freeLeafId (layoutOf P), label := 0, pos := 0,
                         env := decArrEnv word } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := mem) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      obtain ⟨H', mem', slots', lists', hdrop', hready', _, htag, hret⟩ :=
        freeLeaf_release_unified hproc ready hvw hleaf
      have hprocStar := hret
        { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } callers dst rfl
      have hslotRet : SlotValW addresses ((arrRawTablesOf F P pairs).retWidth
          (ArrayNative.freeLeafId (layoutOf P))) (.lit (.nat 0)) 1 := by
        rw [habi.2]; rfl
      have hW1 : FusedWords addresses
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (Rt.Proof.supOf function) source.env ρl₁ :=
        hwordsSup.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        raws.agree fun hy _ => hkeep1 _ (hwordsSup.dom hy)
      rcases hresume (addresses' := addresses) (mem' := mem') (callers' := callers)
          hslotRet hfit0 hW1 hR1 with
        ⟨after, hafterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hstar : Sem.Star (Lir.semStep lp)
            { mem, ctx := context, stack := target :: callers } (0 + (1 + 0) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hafterRun]
          have h1 := Sem.Star.single (Lir.semStep_next.mpr hcall1)
          exact (hpreStar.trans (h1.trans hprocStar)).trans hpostStar
        have hak : ArrKindsPreserved H H' addresses addresses mem mem' :=
          TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag
        have hWres : FusedWords addresses
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            bound source.env after.env :=
          ⟨registers.dom, fun hy hnd => hWafter.word (hsubAbs (.lit (.nat 0)) _ _ hy) hnd⟩
        refine .inl ⟨H', mem', slots', lists', _, after, hafterRun, hdrop', hready', hak,
          LiveBack.of_dropAll H [value] hdrop', hstar,
          ⟨rest, hrem, hcurAfter.withEnvs source.env after.env []⟩,
          hWres, hRafter.restrict (hsubAbs (.lit (.nat 0))),
          arrConsumed_call_done sourceLookup cursor head hcons source.env⟩
      · refine .inr ?_
        rw [hinit]
        have h1 := Sem.Star.single (Lir.semStep_next.mpr hcall1)
        exact fails_prefix (hpreStar.trans (h1.trans hprocStar)) hfailPost
  · exact .inr (by rw [hinit]; exact hfail)

/-- **A release marker's step, counted or static** (lane D): `arr_dec_marker_step` when the
lowering kept the release, `arr_free_marker_step` when it is a static drop, which needs `hleafIf`. -/
theorem arr_release_marker_step
    {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (sourceFn : Nat → Lir.Func) (main : Nat) {ll : ListLayout}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) source target uniqSets)
    {dummy x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = marker P.base.size dummy (.dec x) :: tail)
    {function : Cfg.Fun} (sourceLookup : (consumed P pairs).fun? source.fn = some function)
    {H : Heap} {external : Nat → Nat} {value : RVal}
    (frameLookup : source.env.get? x = some value)
    (himmNoLoc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l)
    (hleafIf : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0)
    {addresses : AddressMap} {mem : X86.Memory} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem
      (fun k => external k + refsIn k [value]) context base bump limit slots lists)
    {bound : Nat} (supply : bound ≤ Rt.Proof.supOf function)
    (registers : FusedWords addresses
      (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound source.env target.env)
    (raws : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env)
    (absent : source.env.get? dummy = none) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' slots' lists' cost after,
      after.dsts = [] ∧
      Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' external context base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep (arrSourceStage P sourceFn main ll))
        { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      ArrConsumedCursor F P pairs (arrSourceStage P sourceFn main ll) { source with rest := tail } after uniqSets ∧
      FusedWords addresses
        (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
        bound source.env after.env ∧
      RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env after.env ∧
      ∀ block, function.blocks[source.blk]? = some block →
        Rt.Proof.FusedDone (arrTablesOf P pairs) function block { source with rest := tail }) ∨
    Sem.Fails (Lir.semStep (arrSourceStage P sourceFn main ll))
      { mem, ctx := context, stack := target :: callers } := by
  by_cases hdropC : (arrLayoutOf F).varWidth source.fn x = none ∧
      ArrayNative.isImmShape P (arrLayoutOf F).cert (((arrLayoutOf F).cert.fn source.fn).var x) = false ∧
      ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x = true
  · exact arr_free_marker_step sourceFn main cursor head hdropC.1 hdropC.2.1 hdropC.2.2
      sourceLookup frameLookup (hleafIf hdropC.1 hdropC.2.2) ready supply registers raws absent
      running callers
  · refine arr_dec_marker_step sourceFn main cursor head (fun hn hni => ?_) sourceLookup frameLookup
      himmNoLoc ready supply registers raws absent running callers
    cases h : ArrayNative.staticDrop (arrLayoutOf F) uniqSets source.fn x with
    | false => rfl
    | true => exact absurd ⟨hn, hni, h⟩ hdropC

private theorem refsIn_replicate_erased (k n : Nat) : refsIn k (List.replicate n RVal.erased) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, refsIn, ih]

section Actions
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

private theorem arrShape_withCode {F : Fir.Program} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {c₁ c₂ : Own.Plain.Code}
    (s : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins c₁)
    (h : Own.Plain.eraseCode c₁ = Own.Plain.eraseCode c₂) :
    ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins c₂ :=
  { codeOk := h ▸ s.codeOk
    codeFlows := h ▸ s.codeFlows
    arrCode := h ▸ s.arrCode
    noSwitchRaw := h ▸ s.noSwitchRaw
    envOk := s.envOk
    envRepOk := s.envRepOk
    immEnvRepOk := s.immEnvRepOk
    joinsOk := s.joinsOk
    joinsImmRepOk := s.joinsImmRepOk }

private theorem ctx_release_avail_sub {Γ : Ctx}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    {z : Fir.Var} (hz : Γ.release.avail z = true) :
    Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.release, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw, Bool.or_eq_true] at hz ⊢
  rcases hz with ((h1 | h2) | h3) | h4
  · exact .inl (.inl (.inl h1))
  · exact .inl (.inl (.inr h2))
  · exfalso
    have hge := hepoch z (Γ.epoch + 1) (by simpa using h3)
    omega
  · exact .inr h4

theorem ctx_setImm_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImm x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImm, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.getD, Src.NatMap.get?_insert,
    Src.NatMap.get?_erase, hne, ↓reduceIte] at hz ⊢
  exact hz

private theorem ctx_setImmUniq_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImmUniq x).avail z = true) : Γ.avail z = true :=
  ctx_setImm_avail_ne hne hz

private theorem ctx_addOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} {n : Nat} (hne : z ≠ x)
    (hz : (Γ.addOwn x n).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

private theorem ctx_addUniqOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.addUniqOwn x).avail z = true) : Γ.avail z = true :=
  ctx_addOwn_avail_ne hne hz

private theorem ctx_setBorrow_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setBorrow x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

private theorem ctx_setPbrw_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setPbrw x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setPbrw, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

private theorem ctx_take_avail {Γ Γ' : Ctx} {x : Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ.avail x = true := by
  rcases Own.Plain.Ctx.take_ok h with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
  · simp [Own.Plain.Ctx.avail_eq, hi]
  · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens, Src.NatMap.getD, hn]

private theorem arr_inc_avail_sub {Γ Γ' : Ctx} {x : Fir.Var} {n : Nat}
    (hinc : Γ.inc x n = .ok Γ') : ∀ z, Γ'.avail z = true → Γ.avail z = true := by
  intro z hz
  unfold Own.Plain.Ctx.inc at hinc
  split at hinc
  · cases hinc
  · split at hinc
    · cases hinc; exact hz
    · split at hinc
      · rename_i hpos; cases hinc
        by_cases hzx : z = x
        · subst hzx; simp [Own.Plain.Ctx.avail_eq, hpos]
        · exact ctx_addOwn_avail_ne hzx hz
      · split at hinc
        · rename_i hp; cases hinc
          by_cases hzx : z = x
          · subst hzx; simp [Own.Plain.Ctx.avail_eq, hp]
          · exact ctx_addOwn_avail_ne hzx hz
        · split at hinc
          · rename_i hb; cases hinc
            by_cases hzx : z = x
            · subst hzx; simp [Own.Plain.Ctx.avail_eq, hb]
            · have hz1 := ctx_addOwn_avail_ne hzx hz
              simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.isImm, Own.Plain.Ctx.tokens,
                Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw, Src.NatMap.get?_erase, hzx,
                ↓reduceIte] at hz1 ⊢
              exact hz1
          · split at hinc <;> cases hinc

private theorem arr_dec_avail_sub {Γ Γ' : Ctx} {x : Fir.Var}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (hdec : Γ.dec x = .ok Γ') : ∀ z, Γ'.avail z = true → Γ.avail z = true := by
  intro z hz
  unfold Own.Plain.Ctx.dec at hdec
  cases ht : Γ.take x with
  | error e => simp [ht] at hdec
  | ok Γ₁ =>
    simp only [ht, Except.ok.injEq] at hdec; subst hdec
    have hw := Own.Plain.Ctx.take_weaker ht
    have he1 : ∀ y e, Γ₁.brw.get? y = some e → e ≤ Γ₁.epoch := by
      rw [hw.brw, hw.epoch]; exact hepoch
    exact hw.avail (ctx_release_avail_sub he1 hz)

/-- `Own.Plain.checkCode_bind` at any deep-uniqueness signatures: away from calls the binding
step does not read them. -/
theorem arr_checkCode_bind {Δ : JCtx} {Γ : Ctx} {x : Fir.Var} {r : Fir.Rhs} {k : Own.Plain.Code}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {known : Lam.Known} {jUniqs : Own.Plain.JUniq}
    {allowUniqReset : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (h : checkCode Δ Γ (.bind x r k) borrows uniqs retUniq ctors known jUniqs allowUniqReset false
      duns retDun jDuns = .ok ())
    (hr : r.isArrPrim = false := by rfl)
    (hc : ∀ f args, r ≠ .call f args := by intro _ _ h; cases h) :
    ∃ Γ', Own.Plain.bindCtx Γ x r borrows uniqs ctors = .ok Γ' ∧
      checkCode Δ Γ' k borrows uniqs retUniq ctors known jUniqs allowUniqReset false
        duns retDun jDuns = .ok () := by
  obtain ⟨Γ', hb, hk⟩ := Own.Plain.checkCode_bindStep h
  rw [Own.Plain.bindStepN_false, Own.Plain.bindStep_duns_of_not_call hc,
    Own.Plain.bindStep_eq_bindCtx _ _ _ _ _ _ hr] at hb
  exact ⟨Γ', hb, hk⟩

/-- **`.act (.inc x n) k`** on the certified RC array route. -/
theorem arr_physical_inc
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {n : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.inc x n) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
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
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  have himmInc : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l := by
    intro himm
    have hav : Γ.avail x = true := by
      unfold Own.Plain.Ctx.inc at hinc
      split at hinc
      · cases hinc
      · split at hinc
        · rename_i hi; simp [Own.Plain.Ctx.avail_eq, hi]
        · split at hinc
          · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
          · split at hinc
            · rename_i hp; simp [Own.Plain.Ctx.avail_eq, hp]
            · split at hinc
              · rename_i hb; simp [Own.Plain.Ctx.avail_eq, hb]
              · split at hinc <;> cases hinc
    obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x hav
    have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
    subst hveq
    exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.compatible
  rcases arr_inc_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup permission himmInc heap.ready heap.ordered supply
      before.frame.words before.frame.raws (absent first (Nat.le_refl _)) before.running callers with
    stepped | failed
  · obtain ⟨H₂, mem', cost, afterF, hafterRun, hincH, ready', hak, hlb, trace, cursor',
      words', raws', hfused'⟩ := stepped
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
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          (arr_inc_avail_sub hinc)
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail } afterF borrows uniqs retUniq priv rslots slotVals
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        before.uok.inc hinc, before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk, before.joinsDecsOk,
        before.projNotIn.of_inc hinc,
        before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by rw [rset_inc hinc] at hs; exact hs)⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns (uniqVars.erase x) live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function { source with rest := tail }
        afterF mem' context base bump limit regionBytes slots lists callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.act (.dec x) k`** on the certified RC array route (via unified `Gen.decArr` or raw elision). -/
theorem arr_physical_dec
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.act (.dec x) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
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
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  -- Lane D: at a static drop, the released value is an immediate or the only reference to a cell
  -- of packed array shape (the classification, `UOk`, `uniqOk`, and the value's shape).
  have hleafIf : (arrLayoutOf F).varWidth source.fn x = none →
      ArrayNative.staticDrop (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0 := by
    intro _ hsd l hl
    have hsd' := hsd
    simp only [ArrayNative.staticDrop, Bool.and_eq_true, Bool.not_eq_true'] at hsd'
    obtain ⟨⟨huniqDec, harr⟩, hnb⟩ := hsd'
    have hcls := DropUniq.isUniqDec_get? huniqDec
    rcases DropUniq.UniqDecsOkSome.classified before.uniqDecsOk before.uok hcls with himm | huniq
    · obtain ⟨v', hv', himmV⟩ := before.owned.immOk x himm
      have hvv : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
      rw [hvv] at himmV
      exact absurd hl (himmV l)
    · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk x huniq
      have hvv : v' = .loc l := Option.some.inj (hv'.symm.trans (ownLookup.trans (congrArg some hl)))
      rw [hvv] at hvu
      obtain ⟨b, hcb, _, _, _⟩ := hvu
      refine ⟨b, hcb, ?_⟩
      obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
      have hrep := before.shape.envRepOk x value (ctx_take_avail ht) ownLookup
      rw [hl] at hrep
      cases hs : ((arrLayoutOf F).cert.fn source.fn).var x with
      | arr e len =>
        rw [hs] at hrep
        have hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false := by
          simpa [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hs] using hnb
        exact ValRepOk_packed_noRefs heap.ready heap.ordered hrep hpk l 1 b rfl hcb
      | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at harr
  have himmDec : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var x) = true → ∀ l, value ≠ .loc l := by
    intro himm
    obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
    obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x (ctx_take_avail ht)
    have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
    subst hveq
    exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.compatible
  rcases arr_release_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head'
      before.frame.lookup frameLookup himmDec hleafIf hreadySplit supply before.frame.words before.frame.raws
      (absent first (Nat.le_refl _)) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', cost, afterF, hafterRun, hdrop, ready', hak, hlb, trace,
      cursor', words', raws', hfused'⟩ := stepped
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
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          (arr_dec_avail_sub before.owned.pre.epochs hdec)
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail } afterF borrows uniqs retUniq priv rslots slotVals
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, after,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hsize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        before.uok.dec hdec,
        before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk.dec, before.joinsDecsOk,
        before.projNotIn.of_dec hdec,
        before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by rw [rset_dec hdec] at hs; exact hs)⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns (uniqVars.erase x) live Γ' Δ
        sourceEnv ownedEnv owned' lex ownedJoins sourceFunction function { source with rest := tail }
        afterF mem' context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact ArrResultAt.of_fails failed

/-- **`.dropSlot s k`** releases slot `s` via unified `Gen.decArr`. -/
theorem arr_physical_dropSlot
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {s : Nat} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.dropSlot s k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s ∧
      (∀ z, Γ'.avail z = true → Γ.avail z = true) ∧ ArrayUniq.UOk Γ' uniqVars ∧
      ProjNotIn Γ' uniqVars := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false =>
      simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop
      exact ⟨rfl, rfl, fun z hz => ctx_release_avail_sub before.owned.pre.epochs hz, before.uok,
        before.projNotIn⟩
  obtain ⟨hscont, hΓ'rset, hΓ'avail, huok', hpnu'⟩ := hdropInv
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
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  -- Lane D: whatever the lowering did with this release, a reset slot's value is erased or the only
  -- reference to a cell whose fields are erased (`rsetOk`), so a free of it is also sound.
  have hleafIf : (arrLayoutOf F).varWidth source.fn (slotBase + s) = none →
      ArrayNative.staticDrop (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) source.fn
        (slotBase + s) = true →
      ∀ l, sv = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ k, refsIn k body.fields = 0 := by
    intro _ _ l hl
    obtain ⟨cls, u, hget⟩ : ∃ cls u, Γ.rset.get? s = some (cls, u) := by
      cases h : Γ.rset.get? s with
      | none => simp [Src.NatMap.contains, h] at hscont
      | some p => exact ⟨p.1, p.2, rfl⟩
    obtain ⟨sv', hsv', hcases⟩ := before.owned.rsetOk s cls u hget
    have hsvEq : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
    rw [hsvEq, hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨l', b, hll, hcb, _, hfields, _, _, _⟩
    · cases hbad
    · cases hll
      exact ⟨b, hcb, fun k => by rw [hfields]; exact refsIn_replicate_erased k _⟩
  have himmSlot : ArrayNative.isImmShape P (arrLayoutOf F).cert
      (((arrLayoutOf F).cert.fn source.fn).var (slotBase + s)) = true → ∀ l, sv ≠ .loc l := by
    intro himm
    have hslotGe : sourceFunction.vars ≤ slotBase := loSlot.2.1 sourceFunction sourceLookup
    have hany : (((arrLayoutOf F).cert.fn source.fn).var (slotBase + s)) = .any :=
      (arrLayoutOk_parts admission.arrLayoutOk).shapeVarsOk sourceLookup (by omega)
    rw [hany] at himm
    cases himm
  rcases arr_release_marker_step (arrPtrEqSource config F P borrows pairs) main before.frame.cursor head
      before.frame.lookup frameLookup himmSlot hleafIf hreadySplit supply before.frame.words before.frame.raws
      (before.frame.words.reserved_absent markerBound) before.running callers with stepped | failed
  · obtain ⟨H₂, mem', slots', lists', cost, afterF, hafterRun, hdrop2, ready', hak, hlb, trace,
      cursor', words', raws', hfused'⟩ := stepped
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
    have afterLayout : At F P { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        ownedEnv ownedJoins k (rslots.erase s) :=
      ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc,
        nextB, first + 1, lo, slotBase, lookup, range, impl_after_dropSlot layout, rfl,
        sub, below, loSlot, slotSub.erase s, scopedNames, vb, rc, joins⟩
    have hshape' : ArrShapeState F H' addresses mem' source.fn Γ' sourceEnv ownedEnv
        sourceJoins ownedJoins k :=
      arrShape_withCode
        (before.shape.preserve heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
          hΓ'avail
          (fun z v ha hz => by
            obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
            have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
            exact ⟨w', hdw⟩)) rfl
    have activation : ArrActivation F P pairs
        (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H' addresses mem' external
        live Γ' Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        afterF borrows uniqs retUniq priv (rslots.erase s) slotVals'
        jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
        (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
      ⟨state, typed, afterLayout,
        ⟨before.frame.lookup, cursor', words', raws', by rw [hdropSize]; exact before.frame.bounded,
          before.frame.compatible⟩,
        hshape', before.scope, hafterRun, hfused', before.noToList, before.joinsNoToList,
        huok', before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk.dropSlot, before.joinsDecsOk, hpnu',
        before.slotsNonArr.of_erase before.owned hlb (fun s' hne hs' => by
          rw [hΓ'rset, Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hne] at hs'; exact hs')⟩
    exact ArrResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb ⟨mem', rfl, hak⟩ (by omega)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns uniqVars live Γ' Δ
        sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := Cfg.Proof.spine (skeleton P.base.size (first + 1) k F.ctors slotBase) }
        afterF mem' context base bump limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact ArrResultAt.of_fails failed

end Actions

/-! ## Section 3: Scalar Bindings (`arg`, fieldless `ctor`, non-array `prim`) via `CursorRaw` -/

section ScalarSteps
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

private theorem bindCtx_arg_avail {Γ Γ' : Ctx} {x : Fir.Var} {a : Fir.Arg}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (hb : Own.Plain.bindCtx Γ x (.arg a) borrows uniqs ctors = .ok Γ') :
    (∀ y, a = .var y → Γ.avail y = true) ∧
    (∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true) := by
  cases a with
  | lit _ | erased =>
    simp only [Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb
    exact ⟨fun _ h => (by cases h), fun z hne hz => ctx_setImmUniq_avail_ne hne hz⟩
  | var y =>
    simp only [Own.Plain.bindCtx] at hb
    split at hb
    · rename_i himm
      simp only [Except.ok.injEq] at hb; subst hb
      refine ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, himm]), fun z hne hz => ?_⟩
      split at hz
      · exact ctx_setImmUniq_avail_ne hne hz
      · exact ctx_setImm_avail_ne hne hz
    · split at hb
      · rename_i hp
        simp only [Except.ok.injEq] at hb; subst hb
        simp only [Bool.and_eq_true] at hp
        exact ⟨fun _ h => (by cases h; simp [Own.Plain.Ctx.avail_eq, hp.2]),
          fun z hne hz => ctx_setPbrw_avail_ne hne hz⟩
      · obtain ⟨Γ₁, htake, hret⟩ := Own.Plain.except_bind_ok hb
        have hΓ' := Own.Plain.except_pure_ok hret; subst hΓ'
        have hyAvail : Γ.avail y = true := ctx_take_avail htake
        refine ⟨fun _ h => (by cases h; exact hyAvail), fun z hne hz => ?_⟩
        have hz1 : Γ₁.avail z = true := by
          split at hz
          · exact ctx_addUniqOwn_avail_ne hne hz
          · exact ctx_addOwn_avail_ne hne hz
        exact (Own.Plain.Ctx.take_weaker htake).avail hz1

private theorem immArgs_avail_sub {Γ : Ctx} :
    ∀ {imm : List Bool} {args : List Fir.Arg},
      (∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true) →
      ∀ z, (Ctx.immArgs Γ imm args).avail z = true → Γ.avail z = true
  | [], _, _, z, hz => hz
  | _ :: _, [], _, z, hz => by simpa [Own.Plain.Ctx.immArgs] using hz
  | b :: bs, a :: as, hav, z, hz => by
    cases b with
    | false =>
      exact immArgs_avail_sub (fun y hy => hav y (List.mem_cons_of_mem _ hy)) z hz
    | true =>
      cases a with
      | lit _ | erased =>
        exact immArgs_avail_sub (fun y hy => hav y (List.mem_cons_of_mem _ hy)) z hz
      | var y =>
        simp only [Own.Plain.Ctx.immArgs] at hz
        have hz1 : (Γ.setImmUniq y).avail z = true :=
          immArgs_avail_sub (fun u hu => by
            have hu0 := hav u (List.mem_cons_of_mem _ hu)
            by_cases huy : u = y
            · subst huy
              simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
                Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
            · simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
                Own.Plain.Ctx.isImm, Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
                Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.getD, Src.NatMap.get?_insert,
                Src.NatMap.get?_erase, huy, ↓reduceIte] at hu0 ⊢
              exact hu0) z hz
        by_cases hzy : z = y
        · subst hzy; exact hav z List.mem_cons_self
        · exact ctx_setImmUniq_avail_ne hzy hz1

/-- **`.bind x (.arg arg) k`** on the certified RC array route (via `CursorRaw.step_arg`). -/
theorem arr_argument_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (arg : Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.arg arg) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.arg arg) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    obtain ⟨hargAvail, havailSub⟩ := bindCtx_arg_avail hbind
    have sourceArg : arg.eval sourceEnv = some logical :=
      Own.Plain.Result.ofOption_ok (by simpa only [Fir.evalRhs] using evaluation)
    obtain ⟨value, owned', lexicalArg, state, refs⟩ :=
      Own.Plain.arg_step_refs before.owned fresh hbind sourceArg
    have fullArg : Own.evalArg source.env arg = some value :=
      Cfg.Proof.evalArg_sub before.lexical.1 lexicalArg
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    -- Shape & representation soundness for `logical` and `value`
    have hparts := admission.arrLayoutParts
    obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
    have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
    cases hcodeOk with | bind hrhsOk hkOk =>
    have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
    have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
        (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
    have hdenRes : Own.Proof.Den H value logical := by
      cases arg with
      | var y =>
        obtain ⟨v', w', hv', hw', hd⟩ := before.owned.den y (hargAvail y rfl)
        have : v' = value := Option.some.inj (hv'.symm.trans lexicalArg)
        have : w' = logical := Option.some.inj (hw'.symm.trans sourceArg)
        subst_vars; exact hd
      | lit l =>
        simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
        simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
        exact Own.Proof.den_lit H l
      | erased =>
        simp only [Own.evalArg, Option.some.injEq] at lexicalArg; subst lexicalArg
        simp only [Fir.Arg.eval, Option.some.injEq] at sourceArg; subst sourceArg
        exact Own.Proof.den_erased H
    have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
    have hflows := before.shape.codeFlows
    simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
      Bool.and_eq_true] at hflows
    have hargLe : ShapeLeRep (Fir.Shape.argShape fs arg)
        (((arrLayoutOf F).cert.fn source.fn).var x) := by
      have rec_le : ∀ {r τ}, Fir.Shape.RhsOk F (arrLayoutOf F).cert fs
          r τ → r = .arg arg → ShapeLeRep (Fir.Shape.argShape fs arg) τ := by
        intro r τ hr hEq
        induction hr with
        | arg ha =>
          cases hEq
          exact ShapeLeRep.of_le (by cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h)
        | weaken _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
        | _ => cases hEq
      exact ShapeLeRep.trans (rec_le hrhsOk rfl) (ShapeLeRep.of_le (href.var_le x))
    have hargRep := arrShape_arg_valRepOk before.shape lexicalArg hargAvail
    have hresRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
        (((arrLayoutOf F).cert.fn source.fn).var x) value :=
      href.flowOkRep_sound_rep hparts.allBoxedOk hargLe hflows.1 hargRep
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (.bind x (.fir (.arg arg))) (arrUniqSetsOf F bodies borrows uniqs) =
        .ok (.bind x (.fir (.arg arg))) :=
      arrConsume_arg P (layoutOf P) (arrLayoutOf F) source.fn x arg (arrUniqSetsOf F bodies borrows uniqs)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have heff : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.arg arg)) = .ok (value, H) := by
      simp [Own.evalRhs, fullArg]
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    rcases CursorRaw.step_arg (source := { source with rest := .bind x (.fir (.arg arg)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply rfl real
        heff hfitRes memory context callers with
      ⟨_, ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
    · have hvalBnd : Own.Plain.Bounded H.size value := by
        cases arg with
        | var y => exact before.frame.bounded y value fullArg
        | lit _ | erased => cases fullArg; trivial
      have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
        intro z v hz
        by_cases hzx : z = x
        · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
        · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
      have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value := by
        cases arg with
        | var y =>
          have hlive : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function y := by
            obtain ⟨fd', blk', _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
            rw [before.frame.lookup] at hfd'; cases hfd'
            exact Rt.Proof.instr_live hblk' hbody y (by simp [Cfg.Check.rhsVars, Cfg.Check.argVars])
          exact before.frame.compatible y value fullArg hlive
        | lit _ | erased => cases fullArg; trivial
      have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
          addresses H.size (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          (arrUniqSetsOf F bodies borrows uniqs) :=
        ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
          before.frame.compatible.bind x hvalCtor⟩
      have hshape' := arrShape_bind_update_sameHeap before.shape
        ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
      have hfused := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head hcons
        (fun _ _ h => by cases h) (source.env.insert x value)
      have huok' : ArrayUniq.UOk Γ'
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors) :=
        before.uok.bindStep hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
      have activation : ArrActivation F P pairs
          (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
          external (live ++ [x]) Γ' Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) owned'
          lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
          { source with rest := tail, env := source.env.insert x value } after
          borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors)
          (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
        ⟨state, typed, continuation value, frame, hshape', bodyScope, afterRun, hfused,
          fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
          huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
          before.projNotIn.of_bindStep (r := .arg arg) (nc := false)
            (projOf_none_of_fresh before.owned fresh).1 hbind,
          before.slotsNonArr.of_rset_sub (fun s hs => by
            rw [rset_bindStep (r := .arg arg) (nc := false) hbind] at hs; exact hs)⟩
      have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (roots ++ slotVals) :=
        Own.Plain.SameRefs.append refs (Own.Plain.SameRefs.refl slotVals)
      have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
          context base bump limit regionBytes slots lists :=
        ⟨by rw [holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
          heap.extent⟩
      exact ArrResultAt.prefix
        (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
        (Own.Plain.ReachablePreserved.refl H external)
        (Own.Plain.PrivPreserved.refl)
        (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
        (by omega)
        (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
          (ArrayUniq.stepUniqBind uniqVars x (.arg arg) uniqs F.ctors) (live ++ [x]) Γ' Δ
          (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
          sourceFunction function { source with rest := tail, env := source.env.insert x value }
          after memory context base bump limit regionBytes slots lists callers sourceLookup
          activation heap')
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)

/-- **`.bind x (.ctor ctor args) k`** with `ctor.arity = 0` on the certified RC array route
(via `CursorRaw.step_alloc`). -/
theorem arr_fieldless_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (ctor : Fir.CtorInfo) (args : List Fir.Arg) (zero : ctor.arity = 0)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    have hΓ : (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) = Γ' := by
      simpa [Own.Plain.bindCtx, zero] using hbind
    subst hΓ
    have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x])
        (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
        (sourceEnv.insert x (.ctor ctor [])) (ownedEnv.insert x (.ctor0 ctor)) roots lex Δ
        sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
        jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
      cases hcv : Own.Plain.ctor0Valid F.ctors ctor with
      | true =>
        simp only [↓reduceIte]
        exact before.owned.pre.bindImmUniq fresh (Own.Proof.den_ctor0 H ctor)
          ⟨(fun _ h => by cases h), fun _ => Own.Plain.ctor0Valid_ok hcv⟩ before.owned.counts
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact before.owned.pre.bindImm fresh (Own.Proof.den_ctor0 H ctor)
          (fun _ h => by cases h) before.owned.counts
    have fieldless : ctor.fieldless = true := by simp [Fir.CtorInfo.fieldless, zero]
    obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
    have pureRhs : Scalar.PureRhs (Own.immRhs (.ctor ctor [])) := fieldless
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout pureRhs
    obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
    obtain ⟨_, _, _, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
    rcases hcase with ⟨_, hactEq⟩ | ⟨hflF, _⟩
    · subst hactEq
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var x) (.ctor ctor []) :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor ctor []) :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
      have hxTagged : (arrLayoutOf F).varWidth source.fn x = none := by
        cases hvw : (arrLayoutOf F).varWidth source.fn x with
        | none => rfl
        | some sw =>
          exfalso
          obtain ⟨_, hc, _⟩ := ValOk_of_den_natFit (Own.Proof.den_ctor0 H ctor) hvalOk
            (hparts.varsOk sourceLookup hvw).2
          cases hc
      have hresRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor0 ctor) :=
        valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk
      have effect : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
          (.alloc ctor [] .shared) = .ok (.ctor0 ctor, H) := by
        simp [Own.evalRhs, Own.evalArgs, zero, fieldless]
      have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
      rcases CursorRaw.step_alloc (source := { source with rest := .bind x (.alloc ctor [] .shared) :: rest })
          before.frame.lookup pos before.frame.words before.frame.raws supply rfl
          fieldless hxTagged real effect memory context callers with
        ⟨_, _, ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
      · have hnotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) ctor.key = false := by
          simp [Rt.Lower.isNatKey, arrTablesOf_known, beq_false_of_ne hnz, beq_false_of_ne hns]
        have hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) (.ctor0 ctor) :=
          .inl ⟨⟨hof, hnotNat, htag⟩, fieldless⟩
        have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x (.ctor0 ctor)) := by
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; trivial
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
        have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
            addresses H.size (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind x hvalCtor⟩
        have havailSub : ∀ z, z ≠ x →
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x).avail z = true →
            Γ.avail z = true := fun z hne hz => by
          split at hz
          · exact ctx_setImmUniq_avail_ne hne hz
          · exact ctx_setImm_avail_ne hne hz
        have hshape' := arrShape_bind_update_sameHeap before.shape
          ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
        have hfused := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head hcons
          (fun _ _ h => by cases h) (source.env.insert x (.ctor0 ctor))
        have huok' : ArrayUniq.UOk
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) :=
          before.uok.bindStep (borrows := borrows) hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
            external (live ++ [x])
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
            (sourceEnv.insert x (.ctor ctor []))
            (ownedEnv.insert x (.ctor0 ctor)) roots lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction)
            function { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, continuation (.ctor0 ctor), frame, hshape', bodyScope, afterRun, hfused,
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (r := .ctor ctor []) (borrows := borrows) (uniqs := uniqs) (nc := false)
              (projOf_none_of_fresh before.owned fresh).1 hbind,
            before.slotsNonArr.of_rset_sub (fun s hs => by
              rw [rset_bindStep (r := .ctor ctor []) (borrows := borrows) (uniqs := uniqs) (nc := false) hbind] at hs; exact hs)⟩
        exact ArrResultAt.prefix
          (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
          (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl)
          (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
          (by omega)
          (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor []) uniqs F.ctors) (live ++ [x])
            (if Own.Plain.ctor0Valid F.ctors ctor then Γ.setImmUniq x else Γ.setImm x) Δ
            (sourceEnv.insert x (.ctor ctor []))
            (ownedEnv.insert x (.ctor0 ctor)) roots lex ownedJoins sourceFunction function
            { source with rest := tail, env := source.env.insert x (.ctor0 ctor) } after memory context
            base bump limit regionBytes slots lists callers sourceLookup activation heap)
      · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)
    · rw [fieldless] at hflF; cases hflF

private theorem coerceArgs_length_eq {f : Fir.FunId} {R : LowerRaw.RawTables} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {st st' : St} {las : List Lir.Arg},
      (LowerRaw.coerceArgs f R ws as).run st = .ok (some las, st') → las.length = as.length
  | _, [], _, _, _, h => by
    simp only [LowerRaw.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]; rfl
  | ws, a :: as, st, st', las, h => by
    simp only [LowerRaw.coerceArgs] at h
    obtain ⟨oa, st₁, _, h1⟩ := run_bind h
    cases oa with
    | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h1
    | some la =>
      obtain ⟨oas, st₂, h2, h3⟩ := run_bind h1
      cases oas with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h3
      | some restLas =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h3
        rw [← h3.1]; simp [coerceArgs_length_eq h2]

private theorem cursorRaw_cmp_bools_or_fails
    {R : LowerRaw.RawTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CursorRaw R P lp source target)
    {addresses : AddressMap} {bound : Nat}
    (words : FusedWords addresses (OmitW (R.varWidth source.fn) (Fused R.base fd)) bound
      source.env target.env)
    (raws : RawWordsW (R.varWidth source.fn) source.env target.env)
    (supply : bound ≤ Rt.Proof.supOf fd)
    {x : Nat} {op : Lam.Prim} {a b : Fir.Arg} {c : Lir.Cond} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op [a, b])) :: tail)
    (hc : compareOf op = some c)
    (hnf : ¬ Fused R.base fd x)
    {p q : Nat}
    (hvs : Own.evalArgs source.env [a, b] = some [.lit (.nat p), .lit (.nat q)])
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ t e, R.base.bools = some (t, e)) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  cases hbl : R.base.bools with
  | some te => exact .inl ⟨te.1, te.2, rfl⟩
  | none =>
    right
    obtain ⟨fd', block, function, starts, off, chunk, state, final,
      lookup', blockLookup, targetLookup, layout, start, held, lowering, extension,
      labeled, opened, fresh, ⟨pre, body⟩, fn, label, pos⟩ := cursor
    rw [lookup] at lookup'; cases lookup'
    rw [head] at lowering body
    have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
    have hlive : ∀ arg ∈ [a, b], LiveArg (Fused R.base fd) arg :=
      fused_args_live (fun y hy =>
        fused_instruction_live blockLookup (x := x) (rhs := .fir (.prim op [a, b]))
          (by rw [← body]; simp) y (by simpa [Cfg.Check.rhsVars] using hy))
    have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
      intro hsome hempty
      subst hempty
      cases hf : fusable R.base (useCounts fd) block with
      | none => simp [hf] at hsome
      | some fdata =>
        obtain ⟨init, cond, a', b'⟩ := fdata
        obtain ⟨x', op', alts', d', hbodyF, htermF⟩ := fusable_some hf
        rw [← body] at hbodyF
        have hlast : (pre ++ [Cfg.Instr.bind x (.fir (.prim op [a, b]))]).getLast? =
            (init ++ [Cfg.Instr.bind x' (.fir (.prim op' [a', b']))]).getLast? := congrArg List.getLast? hbodyF
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.some.injEq, Cfg.Instr.bind.injEq] at hlast
        obtain ⟨rfl, _⟩ := hlast
        exact hnf ⟨source.blk, block, init, cond, a', b', alts', d', blockLookup, hf, htermF.2.1⟩
    obtain ⟨continues, next, lowered, ⟨rfl, _⟩ | ⟨rfl, rfl⟩⟩ := restRaw_cons lowering unfused
    · exfalso
      have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
          if LowerRaw.hasRawVar R source.fn [a, b] then
            LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
              | [la, lb] => do
                let some (t, e) := R.base.bools | throw (.noBool source.fn)
                assign x (.select c .w64 la lb (.imm t) (.imm e))
              | _ => pure ()
          else
            LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
        cases op <;> simp [compareOf] at hc
        all_goals subst hc; rfl
      rw [hstep] at lowered
      split at lowered
      · rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
        · have hlen := coerceArgs_length_eq hco
          rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
          simp [hbl, throw, throwThe, MonadExceptOf.throw, StateT.run, StateT.lift,
            Except.map, Functor.map] at hk
        · cases hf
      · rcases withCoercedArgs_run lowered with ⟨las, st₁, hco, _, hk⟩ | ⟨_, _, hf, _⟩
        · have hlen := coerceArgs_length_eq hco
          rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
          cases op <;> simp [compareOf] at hc
          all_goals simp [primitive, hbl, throw, throwThe, MonadExceptOf.throw, StateT.run,
            StateT.lift, Except.map, Functor.map] at hk
        · cases hf
    · rw [fn, label, pos]
      by_cases hraw : LowerRaw.hasRawVar R source.fn [a, b] = true
      · have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
            LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
              | [la, lb] => do
                let some (t, e) := R.base.bools | throw (.noBool source.fn)
                assign x (.select c .w64 la lb (.imm t) (.imm e))
              | _ => pure () := by
          have hstep0 : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
              if LowerRaw.hasRawVar R source.fn [a, b] then
                LowerRaw.withCoercedArgs source.fn R [some .w64, some .w64] [a, b] fun
                  | [la, lb] => do
                    let some (t, e) := R.base.bools | throw (.noBool source.fn)
                    assign x (.select c .w64 la lb (.imm t) (.imm e))
                  | _ => pure ()
              else
                LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
            cases op <;> simp [compareOf] at hc
            all_goals subst hc; rfl
          rw [hstep0, hraw]; rfl
        rw [hstep] at lowered
        rcases withCoercedArgs_run lowered with ⟨_, _, _, hf, _⟩ | ⟨st₁, hco, _, rfl⟩
        · cases hf
        · exact coerceArgs_none_fails targetLookup held hco extension labeled opened hsup
            words raws hlive hvs ⟨⟨p, rfl⟩, ⟨q, rfl⟩, trivial⟩
      · have hnr : LowerRaw.hasRawVar R source.fn [a, b] = false := by
          cases h : LowerRaw.hasRawVar R source.fn [a, b] <;> simp_all
        have hstep : LowerRaw.instrRaw source.fn R (.bind x (.fir (.prim op [a, b]))) =
            LowerRaw.withCoercedArgs source.fn R [none, none] [a, b] (primitive source.fn R.base x op) := by
          cases op <;> simp [compareOf] at hc
          all_goals simp [LowerRaw.instrRaw, compareOf, hnr]
        rw [hstep] at lowered
        exact withCoercedArgs_fails targetLookup held lowered extension labeled opened hsup
          words raws hlive hvs (WantsFit.of_tagged fun w hw => by simp at hw; rcases hw with rfl | rfl <;> rfl)

/-- **`.bind x (.prim op args) k`** for any non-array primitive (`op.isArr = false`) on the
certified RC array route (via `CursorRaw.step_word_any` / `CursorRaw.step_prim_nonWord`). -/
theorem arr_scalar_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Lam.Prim) (notArr : op.isArr = false) (args : List Fir.Arg)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim op args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim op args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed notArr
    have hbindS : Own.Plain.bindStep Γ x (.prim op args) borrows uniqs F.ctors = .ok Γ' :=
      (Own.Plain.bindStep_eq_bindCtx Γ x (.prim op args) borrows uniqs F.ctors notArr).trans hbind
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
    have immediate' : Own.Plain.ImmUniq F.ctors value (!Own.Plain.mapHasEnsureUnique bodies) :=
      ⟨immediate.1, by cases value <;> first | trivial | exact fun _ => immediate.2 rfl⟩
    have state := pre'.bindImmUniq fresh den immediate' (refsAll.balance before.owned.counts)
    have lexicalEffect : Own.evalRhs .rc ({ ctors := F.ctors, known := F.known } : Own.Tables)
        ownedEnv H (.fir (.prim op args)) = .ok (value, H) := by
      simp [Own.evalRhs, arguments, result, Sem.Result.map]
    have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
    have fullEffect : Own.evalRhs .rc (ownTables (arrRawTablesOf F P pairs).base) source.env H
        (.fir (.prim op args)) = .ok (value, H) := by
      rw [arrRawTablesOf_base, arrTablesOf_ownTables, htables]
      exact Cfg.Proof.evalRhs_sub_ok before.lexical.1 lexicalEffect
    obtain ⟨supply, real⟩ := arrChecked_binding_bounds admission.scopedProgram admission.consuming
      sourceLookup before.frame.lookup before.layout trivial
    -- Shape & representation soundness for `logical` and `value`
    have hparts := admission.arrLayoutParts
    obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
    obtain ⟨hrhsOk, hkNext⟩ := hco0.step_prim evaluation
    have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc (fs.var x) logical :=
      Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
    have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
        (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
    have hfitRes := arrShape_wantFit_var hparts sourceLookup den hvalOk
    have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
        (.bind x (.fir (.prim op args))) (arrUniqSetsOf F bodies borrows uniqs) =
        .ok (.bind x (.fir (.prim op args))) :=
      arrConsume_prim_nonArr P (layoutOf P) (arrLayoutOf F) source.fn x
        (fun a h => by rw [h] at notArr; cases notArr) args (arrUniqSetsOf F bodies borrows uniqs)
    obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
    simp only [Own.immRhs] at hcons'
    rw [hcons] at hcons'; cases hcons'
    have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
    have hvalCtorAndRep :
        ((¬ Rt.Proof.Fused (arrTablesOf P pairs) function x → ArrValueCtorOk (arrTablesOf P pairs) value) ∧
          Own.Plain.Bounded H.size value ∧
          RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
            (((arrLayoutOf F).cert.fn source.fn).var x) value) ∨
        Sem.Fails (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
          { mem := memory, ctx := context, stack := target :: callers } := by
      have hresP := result
      unfold Own.primResult at hresP
      cases hna : Own.natArgs values with
      | none => simp [hna] at hresP
      | some ns =>
        simp only [hna] at hresP
        cases hsem : op.sem ns with
        | none => simp [hsem] at hresP
        | some pv =>
          simp only [hsem] at hresP
          cases pv with
          | nat n =>
            simp only [Sem.Result.ok.injEq] at hresP; subst hresP
            have hlogEq : logical = .lit (.nat n) :=
              (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.lit (.nat n) = logical).symm
            subst hlogEq
            exact .inl ⟨fun _ => trivial, trivial, valRepOk_of_lit_valOk hvalOk⟩
          | bool b =>
            cases hk : (if b then F.known.boolTrue else F.known.boolFalse) with
            | none => simp [hk] at hresP
            | some kkey =>
              simp only [hk] at hresP
              unfold Own.ctor0Of at hresP
              cases hof : Fir.CtorInfo.ofKey F.ctors kkey with
              | none => simp [hof, Sem.Result.ofOption] at hresP
              | some ci =>
                simp only [hof] at hresP
                split at hresP
                · rename_i hfl
                  simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hresP; subst hresP
                  have hlogEq : logical = .ctor ci [] :=
                    (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.ctor ci [] = logical).symm
                  subst hlogEq
                  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
                  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
                  have hneArr : ci.key ≠ .arr := by
                    intro hkeyArr
                    unfold Fir.CtorInfo.ofKey at hof
                    cases hf : F.ctors.find? (·.key == kkey) with
                    | none => simp [hf] at hof
                    | some c' =>
                      simp only [hf, Option.map_some, Option.some.injEq] at hof
                      have hkEq : ci.key = kkey := by rw [← hof]
                      have hmem := List.mem_of_find?_eq_some hf
                      have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == kkey) hf
                      rw [← hkEq, hkeyArr] at hbeq
                      have hany : P.base.ctors.any (·.key == .arr) = true :=
                        List.any_eq_true.mpr ⟨c', hctorsEq ▸ hmem, hbeq⟩
                      have hna' := admission.noArrCtor; simp [hany] at hna'
                  -- Since `op.sem ns = some (.bool b)`, `op` is a comparison (`natBeq`/`natBle`/`natBlt`) on 2 args!
                  have hcmpOp : ∃ c a0 a1 p q, compareOf op = some c ∧ args = [a0, a1] ∧
                      Own.evalArgs source.env [a0, a1] = some [.lit (.nat p), .lit (.nat q)] := by
                    have hframeArgs : Own.evalArgs source.env args = some values :=
                      Cfg.Proof.evalArgs_sub before.lexical.1 arguments
                    cases hopC : op with
                    | word w wop =>
                      rw [hopC] at hsem
                      exact absurd hsem (Lam.wordSem_ne_bool w wop ns b)
                    | arr _ => rw [hopC] at notArr; cases notArr
                    | natBeq | natBle | natBlt =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;> simp [Lam.Prim.sem] at hsem
                      have hnaLen : ∀ {vs : List RVal} {ks : List Nat},
                          Own.natArgs vs = some ks → vs.length = ks.length := by
                        intro vs
                        induction vs with
                        | nil => intro ks h; simp [Own.natArgs] at h; subst h; rfl
                        | cons v vs' ih =>
                          intro ks h
                          cases v with
                          | lit l =>
                            cases l with
                            | nat m =>
                              simp only [Own.natArgs] at h
                              cases hrest : Own.natArgs vs' with
                              | none => simp [hrest] at h
                              | some ks' => simp only [hrest, Option.map_some, Option.some.injEq] at h; subst h; simp [ih hrest]
                            | str _ => simp [Own.natArgs] at h
                          | _ => simp [Own.natArgs] at h
                      have hlv := hnaLen hna
                      rcases values with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩
                      · simp at hlv
                      · simp at hlv
                      · cases v0 with
                        | lit l0 =>
                          cases l0 with
                          | nat n0 =>
                            cases v1 with
                            | lit l1 =>
                              cases l1 with
                              | nat n1 =>
                                simp only [Own.natArgs, Option.map_some, Option.some.injEq, List.cons.injEq,
                                  and_true] at hna
                                obtain ⟨rfl, rfl⟩ := hna
                                have hlenA := Own.evalArgs_length source.env hframeArgs
                                rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩
                                · simp at hlenA
                                · simp at hlenA
                                · exact ⟨_, a0, a1, n0, n1, rfl, rfl, hframeArgs⟩
                                · simp at hlenA
                              | str _ => simp [Own.natArgs] at hna
                            | _ => simp [Own.natArgs] at hna
                          | str _ => simp [Own.natArgs] at hna
                        | _ => simp [Own.natArgs] at hna
                      · simp at hlv
                    | natPred =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp [Lam.Prim.sem, Src.PrimOp.eval2] at hsem
                    | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd
                    | natLand | natLor | natXor | natShl | natShr =>
                      rw [hopC] at hsem
                      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;>
                        simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
                  obtain ⟨c, a0, a1, p, q, hc, hargsEq, hvs2⟩ := hcmpOp
                  subst hargsEq
                  by_cases hnf : Rt.Proof.Fused (arrTablesOf P pairs) function x
                  · exact .inl ⟨fun h => absurd hnf h, trivial, valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk⟩
                  · rcases cursorRaw_cmp_bools_or_fails (source := { source with rest := .bind x (.fir (.prim op [a0, a1])) :: rest })
                        before.frame.lookup pos before.frame.words before.frame.raws supply rfl hc hnf hvs2
                        memory context callers with ⟨t, e, hbools⟩ | hfail
                    · have hbools' : (Rt.Lower.tables (consumed P pairs)).bools = some (t, e) := hbools
                      have heffBool : (match (if b then (consumed P pairs).known.boolTrue else (consumed P pairs).known.boolFalse) with
                          | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables (Rt.Lower.tables (consumed P pairs))) c)
                          | none => .stuck) = .ok (.ctor0 ci) := by
                        have hkCons : (consumed P pairs).known = F.known := hknownEq
                        have hctCons : (consumed P pairs).ctors = F.ctors := hctorsEq
                        rw [hkCons, hk]
                        simp [ownTables, Rt.Lower.tables, hctCons, Own.ctor0Of, hof, hfl, Sem.Result.ofOption]
                      have hcok0 : ValueCtorOk (Rt.Lower.tables (consumed P pairs)) (.ctor0 ci) :=
                        bool_ctor_compatible hbools' heffBool
                      have hcok : ValueCtorOk (arrTablesOf P pairs) (.ctor0 ci) :=
                        ⟨⟨by simpa [arrTablesOf_ctors, Rt.Lower.tables, consumed] using hcok0.1.table,
                          by simpa [Rt.Lower.isNatKey, arrTablesOf_known, Rt.Lower.tables, consumed] using hcok0.1.notNat,
                          hcok0.1.tag⟩, hcok0.2⟩
                      exact .inl ⟨fun _ => .inl hcok, trivial, valRepOk_of_nonArr_ctor0_valOk hneArr hvalOk⟩
                    · exact .inr (by rw [hinit]; exact hfail)
                · simp [Sem.Result.ofOption] at hresP
    rcases hvalCtorAndRep with ⟨hvalCtor, hvalBnd, hresRep⟩ | failed
    · have hstepRes :
          (∃ charge after, after.dsts = [] ∧
            Sem.Star (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
              { mem := memory, ctx := context, stack := target :: callers } charge
              { mem := memory, ctx := context, stack := after :: callers } ∧
            CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs)
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
              { source with rest := rest, env := source.env.insert x value } after ∧
            FusedWords addresses
              (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
              (funcFirst bodies source.fn sourceFunction) (source.env.insert x value) after.env ∧
            RawWordsW ((arrLayoutOf F).varWidth source.fn) (source.env.insert x value) after.env ∧
            ∀ block, function.blocks[source.blk]? = some block →
              Rt.Proof.FusedDone (arrTablesOf P pairs) function block
                { source with rest := tail, env := source.env.insert x value }) ∨
          Sem.Fails (Lir.semStep (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll))
            { mem := memory, ctx := context, stack := target :: callers } := by
        by_cases hword : ∃ w wop, op = .word w wop
        · obtain ⟨w, wop, rfl⟩ := hword
          rcases CursorRaw.step_word_any (source := { source with rest := .bind x (.fir (.prim (.word w wop) args)) :: rest })
              before.frame.lookup pos before.frame.words before.frame.raws supply
              rfl real fullEffect hfitRes memory context callers with
            ⟨_, ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed⟩
          · exact .inl ⟨charge, after, afterRun,
              by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace,
              hcurAfter, hWafter, hRafter,
              arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head (by simpa [Own.immRhs] using hcons)
                (fun op' _ h => by cases h; rfl) (source.env.insert x value)⟩
          · exact .inr (by rw [hinit]; exact failed)
        · have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
          have hpow : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[(arrTablesOf P pairs).natPow]? =
              some Rt.Procs.natPow := arrRaw_natPow hlen main ll
          have hgcd : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[(arrTablesOf P pairs).natGcd]? =
              some Rt.Procs.natGcd := arrRaw_natGcd hlen main ll
          have hcmpTagged : ∀ c, compareOf op = some c → (arrLayoutOf F).varWidth source.fn x = none := by
            intro c hc
            have hbool : Fir.Shape.isBoolPrim op = true := by
              cases op <;> simp [compareOf, Fir.Shape.isBoolPrim] at hc ⊢
            cases hvw : (arrLayoutOf F).varWidth source.fn x with
            | none => rfl
            | some sw =>
              exfalso
              obtain ⟨n, hvalNat, _⟩ := ValOk_of_den_natFit den hvalOk (hparts.varsOk sourceLookup hvw).2
              have hresP := result
              unfold Own.primResult at hresP
              cases hna : Own.natArgs values with
              | none => simp [hna] at hresP
              | some ns =>
                simp only [hna] at hresP
                cases hsem : op.sem ns with
                | none => simp [hsem] at hresP
                | some r =>
                  obtain ⟨b, rfl⟩ := Fir.Proof.Shape.boolPrim_sem_bool hbool hsem
                  simp only [hsem] at hresP
                  cases hk : (if b then F.known.boolTrue else F.known.boolFalse) with
                  | none => simp [hk] at hresP
                  | some kk =>
                    simp only [hk] at hresP
                    unfold Own.ctor0Of at hresP
                    cases hof : Fir.CtorInfo.ofKey F.ctors kk with
                    | none => simp [hof, Sem.Result.ofOption] at hresP
                    | some ci =>
                      simp only [hof] at hresP
                      split at hresP
                      · simp only [Sem.Result.ofOption, Sem.Result.ok.injEq] at hresP
                        rw [hvalNat] at hresP; cases hresP
                      · simp [Sem.Result.ofOption] at hresP
          have hnotW : ∀ w o, op ≠ .word w o := fun w o h => hword ⟨w, o, h⟩
          have hnotA : ∀ o, op ≠ .arr o := fun o h => by rw [h] at notArr; cases notArr
          rcases CursorRaw.step_prim_nonWord (source := { source with rest := .bind x (.fir (.prim op args)) :: rest })
              (arrTablesOf_boolsOk P pairs) hpow hgcd before.frame.lookup pos
              before.frame.words before.frame.raws supply rfl hnotW hnotA hcmpTagged real fullEffect
              hfitRes (fun hc sw n hvw hv => by
                obtain ⟨n', hn', hlt⟩ := ValOk_of_den_natLt den hvalOk
                  (ArrLayout.checkedVar_false (L := arrLayoutOf F) hc hvw)
                rw [hv] at hn'; cases hn'; exact hlt) memory context callers with
            ⟨_, ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter, hdone⟩ | failed⟩
          · refine .inl ⟨charge, after, afterRun,
              by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace,
              hcurAfter, hWafter, hRafter, fun block hblk init cond a b hf hempty => ?_⟩
            have ht : tail = [] := hempty
            rw [ht] at hrem
            have hr : rest = [] := by
              simpa only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] using hrem.symm
            exact hdone block hblk init cond a b hf hr
          · exact .inr (by rw [hinit]; exact failed)
      rcases hstepRes with ⟨charge, after, afterRun, trace, hcurAfter, hWafter, hRafter, hfused⟩ | failed
      · have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
          intro z v hz
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
        have hcompat' : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
            (source.env.insert x value) := by
          intro z v hz hnf
          by_cases hzx : z = x
          · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalCtor hnf
          · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.compatible z v hz hnf
        have frame : ArrFrameState F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
            addresses H.size (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound', hcompat'⟩
        have havailSub : ∀ z, z ≠ x →
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x).avail z = true →
            Γ.avail z = true := fun z hne hz =>
          immArgs_avail_sub havail z (ctx_setImmUniq_avail_ne hne hz)
        have hshape' := arrShape_bind_update_sameHeap before.shape
          ⟨fs, href, hkNext, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
        have huok' : ArrayUniq.UOk
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x)
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors) :=
          before.uok.bindStep hbindS (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs
            (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory
            external (live ++ [x])
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x value } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, continuation value, frame, hshape', bodyScope, afterRun, hfused,
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
              hbindS,
            before.slotsNonArr.of_rset_sub (fun s hs => by rw [rset_bindStep hbindS] at hs; exact hs)⟩
        have heap' : ArrHeapState P pairs H addresses memory external (owned' ++ slotVals)
            context base bump limit regionBytes slots lists :=
          ⟨by rw [← holdRoots_sameRefs refsAll]; exact heap.ready, heap.ordered, heap.compatible,
            heap.extent⟩
        exact ArrResultAt.prefix trace (Own.Plain.ReachablePreserved.refl H external)
          (Own.Plain.PrivPreserved.refl)
          (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
          (by omega)
          (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (ArrayUniq.stepUniqBind uniqVars x (.prim op args) uniqs F.ctors) (live ++ [x])
            ((Ctx.immArgs Γ (Own.Plain.primImmArgs op args.length) args).setImmUniq x) Δ
            (sourceEnv.insert x logical) (ownedEnv.insert x value) owned' lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert x value }
            after memory context base bump limit regionBytes slots lists callers sourceLookup
            activation heap')
      · exact ArrResultAt.of_fails failed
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
`UnifiedAllocatorReady`, in either heap mode, also preserving `ArrKindsPreserved` across all prior
live cells `< H.size`. The allocation step taken, the bytes it writes (the allocator's own and the
fresh cell's) and the reserved slots it keeps are exposed for invariants of the untouched memory. -/
theorem arr_alloc_ctor_wrapper_step'
    {lp : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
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
    (∃ address bump' mem' slots' lists' cls,
      AllocStep bump lists cls address bump' lists' ∧
      MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes address cls y) ∧
      ReservedKept slots slots' ∧
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
        mem' (fun k => external k + refsIn k [(H.alloc .rc { ctor, fields }).1])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses (placeAddr addresses H.size address)
        mem mem' ∧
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
  have hliveBack : ∀ l r m b, l < H.size → (H.alloc .rc body).2.cell? l = some (.live r m b) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0) := fun l r m b hl hc' =>
    let ⟨r0, h0⟩ := (LiveBack.of_alloc H .rc body).2 l r m b hl hc'
    ⟨r0, m, b, h0⟩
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
    obtain ⟨slots', hkept, hready'⟩ := hready.install_fresh_cell_kept hHok hstep hcls1 hclsMax hal'
      (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
    have hak := hready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
    exact .inl ⟨s.address, bump, mem', slots', Rt.Rc.Gen.popFree lists cls, cls, hstep, hfrAll,
      hkept, hready', hak, hstar⟩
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
      obtain ⟨slots', hkept, hready'⟩ := hready.install_fresh_cell_kept hHok hstep hcls1 hclsMax
        hal' (.ctor hneArr hclassOf.symm hliveCtor) hfrAll hfieldsLive hbalAlloc
      have hak := hready.allocStep_arrKindsPreserved hstep hfrAll hliveBack
      exact .inl ⟨bump, next, mem', slots', lists, cls, hstep, hfrAll, hkept, hready', hak, hstar⟩
    · have hfitFalse : Lir.Cond.holds .ule .w64 (bump + UInt64.ofNat (classBytes cls)) limit = false := by
        simp only [Lir.Cond.holds, truncate_w64, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, hnextNat]
        omega
      have hshort := Rt.Rc.Gen.alloc_short mem context bump limit L cls 0 hLok hLcls
        hheadLoad hbumpLoad hlimLoad hcarry hfitFalse
      exact .inr (allocation_wrapper_failure hpos hsmall htag hshort hwrap hproc (caller :: callers))

/-- Execute a non-fieldless constructor allocation wrapper (`allocationWrapper`) on
`UnifiedAllocatorReady`, also preserving `ArrKindsPreserved` across all prior live cells `< H.size`. -/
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
      ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses (placeAddr addresses H.size address)
        mem mem' ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert destination address, dsts := [] } :: callers }) ∨
    Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  rcases arr_alloc_ctor_wrapper_step' hHok hready hpos hsmall htag hneArr hlen hnobj hnsc hshared
      hwrap hproc henv hvals caller callers hdest with
    ⟨address, bump', mem', slots', lists', _, _, _, _, hready', hak, hstar⟩ | hfail
  · exact .inl ⟨address, bump', mem', slots', lists', hready', hak, hstar⟩
  · exact .inr hfail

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

private theorem takeArgs_avail {Γ Γ₁ : Ctx} :
    ∀ {args : List Fir.Arg}, Γ.takeArgs args = .ok Γ₁ →
      ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true
  | [], _, _, hm => nomatch hm
  | a :: as, ht, y, hm => by
    simp only [Own.Plain.Ctx.takeArgs] at ht
    cases hta : Γ.takeArg a with
    | error _ => rw [hta] at ht; cases ht
    | ok Γm =>
      rw [hta] at ht
      rcases List.mem_cons.mp hm with hEq | hm'
      · subst hEq
        rcases Own.Plain.Ctx.take_ok hta with ⟨hi', _⟩ | ⟨_, n, hn, _⟩
        · simp [Own.Plain.Ctx.avail_eq, hi']
        · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
      · exact (Own.Plain.Ctx.takeArg_weaker hta).avail (takeArgs_avail ht y hm')

private theorem args_valRepOk_of_flow {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs fs0 : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (href : FsRefines fs fs0)
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {σs : List Shape.Shape} {vs : List Own.RVal},
      Fir.Shape.ArgsOk fs as σs →
      Fir.ShapeInfer.argsFlowData tbl fs0 as σs = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs0 a) v) →
      ValsRepOk cert rep σs vs
  | [], [], [], .nil, _, _, _ => .nil
  | [], [], _ :: _, .nil, _, hev, _ => by simp [Own.evalArgs] at hev
  | a :: as, σ :: σs, vs, .cons ha hrest, hflow, hev, hrep => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [Fir.ShapeInfer.argsFlowData, Bool.and_eq_true] at hflow
        have hle : (Fir.Shape.argShape fs a).le σ = true := by
          cases ha with | var h => exact h | nat h => exact h | str => rfl | erased h => exact h
        exact .cons
          (href.flowOkRep_sound_rep htbl (ShapeLeRep.of_le hle) hflow.1 (hrep a v0 List.mem_cons_self hav))
          (args_valRepOk_of_flow href htbl hrest hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu))

private theorem args_allBoxed_of_flow_any {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal}
    {fs : Fir.Shape.FunShapes} {ρ : Own.Env} {tbl : Array Bool}
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal},
      Fir.ShapeInfer.argsFlowData tbl fs as (List.replicate as.length .any) = true →
      Own.evalArgs ρ as = some vs →
      (∀ a v, a ∈ as → Own.evalArg ρ a = some v → ValRepOk cert rep (Fir.Shape.argShape fs a) v) →
      ∀ v ∈ vs, AllBoxed rep v
  | [], [], _, _, _, _, hm => nomatch hm
  | [], _ :: _, _, hev, _, _, _ => by simp [Own.evalArgs] at hev
  | a :: as, vs, hflow, hev, hrep, v, hv => by
    simp only [Own.evalArgs] at hev
    cases hav : Own.evalArg ρ a with
    | none => simp [hav] at hev
    | some v0 =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hav, hvas] at hev
      | some vs' =>
        simp only [hav, hvas, Option.some.injEq] at hev; subst hev
        simp only [List.length_cons, List.replicate_succ, Fir.ShapeInfer.argsFlowData,
          Bool.and_eq_true] at hflow
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact valRepOk_allBoxed_of_flow htbl hflow.1 rfl (hrep a v List.mem_cons_self hav)
        · exact args_allBoxed_of_flow_any htbl hflow.2 hvas
            (fun b u hb hu => hrep b u (List.mem_cons_of_mem _ hb) hu) v hv'

section AllocStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.bind x (.ctor ctor args) k`** with `0 < ctor.arity` on the certified RC array route
(via `CursorRaw.step_call` + `arr_alloc_ctor_wrapper_step`). -/
theorem arr_allocation_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} {ctor : Fir.CtorInfo} {args : List Fir.Arg} (positive : 0 < ctor.arity)
    {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.ctor ctor args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.ctor ctor args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] at scopeFacts
  obtain ⟨freshBool, rhsScope, bodyScope⟩ := scopeFacts
  have fresh : x ∉ live := by simpa using freshBool
  have argsArity : args.length = ctor.arity := by
    simp only [Own.Plain.rhsIn, Bool.and_eq_true, decide_eq_true_eq] at rhsScope
    exact rhsScope.1.1.1.1
  obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
  have hbindOrig : Own.Plain.bindStep Γ x (.ctor ctor args) borrows uniqs F.ctors = .ok Γ' := hbind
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
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨_, hflen, hall, _, hof, hneArr, htag, hnz, hns, hcase⟩ := arrConsume_alloc hcons
  have hflF : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  rcases hcase with ⟨hflT, _⟩ | ⟨_, _, hsmall, idx, hci, hshapeEq⟩
  · rw [hflF] at hflT; cases hflT
  subst hshapeEq
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (owned₁ ++ slotVals) l + refsIn l fields)
      context base bump limit slots lists := by
    refine heap.ready.congr_external ?_
    funext l; have := refsAll l; simp only [holdRoots, refsIn_append] at this ⊢; omega
  obtain ⟨lamC, hlamC, hlamTag, hlamAr, hshared⟩ := ctorIndex_binding hof positive hci
  have hidxLt : idx < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hlamC).1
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
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have habi := arrRawTablesOf_alloc_abi F P pairs hidxLt
  have hfits : WantsFit ((arrRawTablesOf F P pairs).paramWidths ((layoutOf P).allocWrapper idx) 0) fields := by
    rw [habi.1]; exact WantsFit.of_tagged (fun _ h => nomatch h)
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  rcases CursorRaw.step_call
      (source := { source with rest := .bind x (.fir (.call ((layoutOf P).allocWrapper idx) args)) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply rfl real
      frameArgs hfits memory context callers with
    ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · have hrelWords : ListRel (fun v w => valueWord addresses v = some w) fields argWords :=
      SlotsRelW.to_tagged (by rw [habi.1]; intro _ h; cases h) hslots
    have hlenWords : argWords.length = ctor.arity := hrelWords.length_eq.symm.trans arity
    have hlenSpan := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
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
    have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
        .next
          { mem := memory, ctx := context,
            stack := { fn := (layoutOf P).allocWrapper idx, label := 0, pos := 0, env := wEnv } ::
              { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
          true :=
      Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfnObj hblk hppos hstmt hevalArgs henterW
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
        { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } callers rfl with
      ⟨address, bump', mem', slots', lists', hready', hak, hwrapStar⟩ | hfail
    · let allocated := H.alloc .rc { ctor, fields }
      obtain ⟨actualTail, actualHead, actualLayout⟩ := bind_layout before.layout allocated.1
      have tailEq : actualTail = tail := (List.cons.inj (actualHead.symm.trans bindingHead)).2
      subst actualTail
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var x) (.ctor ctor logical) :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk
          (by rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, logicalArity])
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var x) (.ctor ctor logical) :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
      have hdenNew : Own.Proof.Den allocated.2 allocated.1 (.ctor ctor logical) :=
        Own.Proof.den_alloc .rc H ctor den
      have hxTagged : (arrLayoutOf F).varWidth source.fn x = none := by
        cases hvw : (arrLayoutOf F).varWidth source.fn x with
        | none => rfl
        | some sw =>
          exfalso
          obtain ⟨_, hlit, _⟩ := ValOk_of_den_natFit hdenNew hvalOk (hparts.varsOk sourceLookup hvw).2
          rw [Own.Proof.alloc_fst] at hlit; cases hlit
      have hfitRes : WantFit ((arrLayoutOf F).varWidth source.fn x) allocated.1 := by
        rw [hxTagged]; trivial
      have hslotRet : SlotValW (placeAddr addresses H.size address)
          ((arrRawTablesOf F P pairs).retWidth ((layoutOf P).allocWrapper idx)) allocated.1 address := by
        rw [habi.2]
        show valueWord (placeAddr addresses H.size address) (.loc H.size) = some address
        simp [valueWord, placeAddr]
      have hW1 : FusedWords (placeAddr addresses H.size address)
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)).placeFresh
          before.frame.bounded address
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
      rcases hresume (addresses' := placeAddr addresses H.size address) (mem' := mem') (callers' := callers)
          hslotRet hfitRes hW1 hR1 with
        ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hbound' : Own.Plain.EnvBounded allocated.2.size (source.env.insert x allocated.1) := by
          intro y v hy
          rw [Src.NatMap.get?_insert] at hy
          split at hy
          · cases hy; show H.size < allocated.2.size; rw [Own.Proof.alloc_size]; omega
          · exact (before.frame.bounded y v hy).mono (by rw [Own.Proof.alloc_size]; omega)
        have hframe' : ArrFrameState F P pairs lp (placeAddr addresses H.size address) allocated.2.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind x trivial⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert x allocated.1)
        have hreach := Own.Plain.ReachablePreserved.alloc H external { ctor, fields }
        have hle : ∀ l, refsIn l owned₁ ≤ refsIn l roots := fun l => by
          have := refs l; rw [refsIn_append] at this; omega
        have pre₁ := before.owned.pre.weaker weaker inv₁.roots hle
        have hpriv_vs := arr_alloc_takeArgs_noPriv before.owned.privNoVar ownArgs taken
        have hloc_vs : ∀ l, pre₁.localPriv l → refsIn l fields = 0 :=
          Own.Plain.taken_avoids_localPriv before.owned weaker inv₁.roots refs hpriv_vs
        have hprivLoc : Own.Plain.PrivPreserved H allocated.2 pre₁.localPriv :=
          Own.Plain.PrivPreserved.alloc pre₁.localPriv_closed hloc_vs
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
        have huniqNew : Own.Plain.UniqVal F.ctors allocated.2 external ((allocated.1 :: owned₁) ++ slotVals)
            allocated.1 (!Own.Plain.mapHasEnsureUnique bodies) := by
          rw [Own.Proof.alloc_fst]
          exact ⟨{ ctor, fields }, hcell', by omega, hedge', by simp [refsIn, hown0]⟩
        have hnoPrivNew : ∀ l, pre₂.localPriv l → allocated.1 ≠ .loc l := fun l hl hEq => by
          rw [Own.Proof.alloc_fst] at hEq; cases hEq
          have := (pre₁.localPriv_closed.1 _ (pre₁.localPrivK_of_privPreserved pre₂ hprivLoc hl)); omega
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) allocated.2 external (live ++ [x])
            ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals
            jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          (pre₂.bindUniqOwned fresh hdenNew hbal' huniqNew hnoPrivNew).markDun (fun hd =>
            ⟨by simp [Own.Plain.Ctx.isUniq_addUniqOwn], _, Src.NatMap.get?_insert_self ..,
              Own.Plain.DunVal.of_alloc_fields hbal' huniqNew
                (before.owned.pre.allDun_fields ownArgs hd)⟩)
        -- Build `ValRepOk` for the freshly allocated constructor cell
        have hlb := LiveBack.of_alloc H .rc { ctor, fields }
        have hliveFwd : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
            ∃ r, allocated.2.cell? l' = some (.live r m b) := fun l' r0 m b hl' hc0 =>
          ⟨r0, by rw [(Own.Proof.Ext.alloc .rc H { ctor, fields }).2 l' hl']; exact hc0⟩
        have hargRep' : ∀ a v, a ∈ args → Own.evalArg ownedEnv a = some v →
            ValRepOk (arrLayoutOf F).cert
              (arrRepModel allocated.2 (placeAddr addresses H.size address) mem')
              (Fir.Shape.argShape ((arrLayoutOf F).cert.fn source.fn) a) v := fun a v ha hv => by
          have h0 := arrShape_arg_valRepOk before.shape hv (fun y hy => by
            subst hy; exact takeArgs_avail taken y ha)
          have hbv : Own.Plain.Bounded H.size v := by
            cases a with
            | var y => exact before.lexical.2.2.2.1 y v hv
            | lit _ | erased => cases hv; trivial
          exact ValRepOk_preserve_live heap.ready heap.ordered hak hliveFwd hlb.2 h0 hbv
        have hnoArrNew : (arrRepModel allocated.2 (placeAddr addresses H.size address) mem').asArr
            allocated.1 = none := by
          have hne : ctor ≠ Fir.arrInfo fields.length := fun heq => hneArr (by rw [heq]; rfl)
          simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
        have hctorNew : (arrRepModel allocated.2 (placeAddr addresses H.size address) mem').asCtor
            allocated.1 = some (ctor.key, fields) := by
          have hne : ctor ≠ Fir.arrInfo fields.length := fun heq => hneArr (by rw [heq]; rfl)
          simp [allocated, Own.Proof.alloc_fst, arrRepModel, hcell', hne]
        have hflows := before.shape.codeFlows
        simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
          Bool.and_eq_true] at hflows
        have hresRep : ValRepOk (arrLayoutOf F).cert
            (arrRepModel allocated.2 (placeAddr addresses H.size address) mem')
            (((arrLayoutOf F).cert.fn source.fn).var x) allocated.1 := by
          -- Case split on the target shape `((arrLayoutOf F).cert.fn source.fn).var x`
          have hflRhs := hflows.1
          -- Extract what `RhsOk` tells us about `.ctor ctor args`
          have hctorShape : ∀ {r τ},
              Fir.Shape.RhsOk F (arrLayoutOf F).cert fs r τ →
              r = .ctor ctor args →
              τ = .any ∨
              (∃ d D fl, τ = .data d ∧ (arrLayoutOf F).cert.data? d = some D ∧
                (ctor.key, fl) ∈ D.ctors ∧
                Fir.Shape.ArgsOk fs args fl) ∨
              (∃ σ₁ σ₂, τ = .fn σ₁ σ₂) := by
            intro r τ hr hEq
            induction hr with
            | ctorData hD hmem hargs => cases hEq; exact .inr (.inl ⟨_, _, _, rfl, hD, hmem, hargs⟩)
            | ctorEnum _ _ => cases hEq; simp at argsArity; omega
            | ctorFn _ => cases hEq; exact .inr (.inr ⟨_, _, rfl⟩)
            | ctorAny => cases hEq; exact .inl rfl
            | @weaken _ _ τ' _ hle ih =>
              rcases ih hEq with rfl | ⟨d, D, fl, rfl, hD, hmem, hargs⟩ | ⟨σ₁, σ₂, rfl⟩
              · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · cases τ' with
                | any => exact .inl rfl
                | data d' =>
                  have : d = d' := by simpa [Shape.Shape.le] using hle
                  subst this; exact .inr (.inl ⟨d, D, fl, rfl, hD, hmem, hargs⟩)
                | _ => simp [Shape.Shape.le] at hle
              · cases τ' with
                | any => exact .inl rfl
                | fn a b => exact .inr (.inr ⟨a, b, rfl⟩)
                | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          rcases hctorShape hrhsOk rfl with hAny | ⟨d, D, fl, hData, hD, hmem, hargsOk⟩ | ⟨σ₁, σ₂, hFn⟩
          · have hAny0 : ((arrLayoutOf F).cert.fn source.fn).var x = .any :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
            rw [hAny0] at hflRhs ⊢
            exact .any (.ctor hnoArrNew hctorNew
              (args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
          · have hData0 : ((arrLayoutOf F).cert.fn source.fn).var x = .data d :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hData] at h; cases h)).symm.trans hData
            rw [hData0] at hflRhs ⊢
            have hcf : Fir.Shape.ctorFields D ctor.key = some fl := by
              unfold Fir.Shape.ctorFields
              cases hf : D.ctors.find? (·.1 == ctor.key) with
              | none =>
                exfalso
                have hnone := List.find?_eq_none.mp hf (ctor.key, fl) hmem
                simp at hnone
              | some pair =>
                have hm2 := List.mem_of_find?_eq_some hf
                have hk2 : pair.1 = ctor.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == ctor.key) hf)
                have heqFl : pair.2 = fl := hparts.checked.wf d D hD ctor.key pair.2 fl (hk2 ▸ hm2) hmem
                simp [heqFl]
            simp only [hD, Option.bind_some, hcf] at hflRhs
            exact .data hD hmem hnoArrNew hctorNew
              (args_valRepOk_of_flow href hparts.allBoxedOk hargsOk hflRhs ownArgs hargRep')
          · have hFn0 : ((arrLayoutOf F).cert.fn source.fn).var x = .fn σ₁ σ₂ :=
              (href.var_eq_of_not_natLt x (fun _ h => by rw [hFn] at h; cases h)).symm.trans hFn
            rw [hFn0] at hflRhs ⊢
            exact .fn (.ctor hnoArrNew hctorNew
              (args_allBoxed_of_flow_any hparts.allBoxedOk hflRhs ownArgs hargRep'))
        have havailSub : ∀ z, z ≠ x → (Γ₁.addUniqOwn x).avail z = true → Γ.avail z = true :=
          fun z hne hz => weaker.avail (ctx_addUniqOwn_avail_ne hne hz)
        have hshape' : ArrShapeState F allocated.2 (placeAddr addresses H.size address) mem'
            source.fn ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) sourceJoins ownedJoins k :=
          arrShape_bind_update before.shape heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
            hvalOk hresRep havailSub (fun z v hne ha hz => by
              obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
              rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
              exact ⟨w', hdw⟩)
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
        have huok' : ArrayUniq.UOk ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args))
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors) :=
          before.uok.bindStep hbindOrig (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
        have activation : ArrActivation F P pairs lp allocated.2 (placeAddr addresses H.size address)
            mem' external (live ++ [x]) ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) Δ
            (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x allocated.1)
            (allocated.1 :: owned₁) lex sourceJoins ownedJoins k
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert x allocated.1 } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors)
            (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨state, typed, actualLayout, hframe', hshape', bodyScope, afterRun, hfused',
            fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
            huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
            before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
              hbindOrig,
            before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
              rw [rset_bindStep hbindOrig] at hs; exact hs)⟩
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + 1) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
          exact (hpreStar.trans hmid).trans hpostStar
        have hhist : HeapHistory H.size addresses allocated.2.size (placeAddr addresses H.size address) :=
          ⟨by rw [Own.Proof.alloc_size]; omega, fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]⟩
        exact ArrResultAt.prefix htrace hreach (hprivLoc.mono (fun _ h => Or.inl h)) hhist hlb
          ⟨mem', rfl, hak⟩ (by omega)
          (next allocated.2 (placeAddr addresses H.size address) external retUniq priv rslots slotVals
            jUniqs retDun jDuns (ArrayUniq.stepUniqBind uniqVars x (.ctor ctor args) uniqs F.ctors)
            (live ++ [x]) ((Γ₁.addUniqOwn x).markDun x (Γ.allDun args)) Δ (sourceEnv.insert x (.ctor ctor logical))
            (ownedEnv.insert x allocated.1) (allocated.1 :: owned₁) lex ownedJoins sourceFunction
            function { source with rest := tail, env := source.env.insert x allocated.1 } after
            mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · refine ArrResultAt.of_fails ?_
        rw [hinit]
        have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hwrapStar
        exact fails_prefix (hpreStar.trans hmid) hfailPost
    · exact ArrResultAt.of_fails (by
        rw [hinit]
        exact reaches_resource_fails
          (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) hfail))
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

end AllocStep

/-! ## Section 5: Projection (`.proj y key i`) via `CursorRaw.step_proj` -/

private theorem arr_proj_asCtor_field_immUniq {ctors : List Lam.CtorInfo} {H : Own.Heap nc} {K : Lam.Known}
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

theorem valsRepOk_get {cert : Fir.Shape.ShapeCert} {rep : RepModel Own.RVal} :
    ∀ {fl : List Shape.Shape} {fs : List Own.RVal},
      ValsRepOk cert rep fl fs →
      ∀ {i : Nat} {σ : Shape.Shape} {v : Own.RVal},
        fl[i]? = some σ → fs[i]? = some v → ValRepOk cert rep σ v
  | [], _, .nil, _, _, _, hσ, _ => by simp at hσ
  | _ :: _, _ :: _, .cons h1 hrest, 0, _, _, hσ, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hσ hv
    subst hσ; subst hv; exact h1
  | _ :: _, _ :: _, .cons _ hrest, i + 1, _, _, hσ, hv =>
    valsRepOk_get hrest hσ hv

section ProjStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

/-- **`.bind x (.proj y key i) k`** on the certified RC array route (via `CursorRaw.step_proj`). -/
theorem arr_projection_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (y : Fir.Var) (key : Key.CtorKey) (i : Nat) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.proj y key i) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.proj y key i) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
    obtain ⟨Γ', hbind, typed⟩ := arr_checkCode_bind before.typed
    have hbindOrig : Own.Plain.bindStep Γ x (.proj y key i) borrows uniqs F.ctors = .ok Γ' := hbind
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
        have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
        have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
        have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
        obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
        have real := checked_bind_real admission.scopedProgram before.layout sourceLookup (by rfl) (by rfl)
        obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
        have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
          sourceLookup before.frame.lookup
        have hxlive : x ∈ live ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
        have hylive' : y ∈ live ++ [x] := List.mem_append_left _ hyLive
        have hvy' : (ownedEnv.insert x value).get? y = some vy := by
          rw [Src.NatMap.get?_insert_ne _ _ hyx]; exact hvy
        have hvx' : (ownedEnv.insert x value).get? x = some value := Src.NatMap.get?_insert_self ..
        let Γnext : Ctx :=
          (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).setProj x y key' i
        have state : Own.Plain.OwnedState (Own.Plain.signatures F) H external (live ++ [x]) Γnext
            (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex Δ sourceJoins ownedJoins
            borrows uniqs retUniq F.ctors F.known priv rslots slotVals
            jUniqs (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
          dsimp only [Γnext]
          cases immediateY : Γ.isImm y with
          | true =>
            simp only [↓reduceIte]
            obtain ⟨parent, parentLookup, parentImmediate⟩ := before.owned.immOk y immediateY
            have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
            have hprojIU : Own.Plain.ImmUniq F.ctors value (!Own.Plain.mapHasEnsureUnique bodies) :=
              have h0 := arr_proj_asCtor_field_immUniq (ctors := F.ctors) parentImmediate hview hm
              ⟨h0.1, by cases value <;> first | trivial | exact fun _ => h0.2 rfl⟩
            exact (before.owned.pre.bindImmUniq fresh den hprojIU before.owned.counts).setProj
              hxlive hylive' hvy' hview hget hvx'
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases pbrwY : Γ.isPbrw y with
            | true =>
              simp only [↓reduceIte]
              obtain ⟨parent, parentLookup, hreach⟩ := before.owned.pbrwOk y pbrwY
              have : parent = vy := Option.some.inj (parentLookup.symm.trans hvy); subst this
              exact (before.owned.pre.bindPbrw fresh den (hreach.asCtor_field hview hm)
                before.owned.counts (Own.Plain.asCtor_field_noPriv before.owned.privClosed hview hm
                  (fun l hl h => before.owned.privNoVar l hl y available (h ▸ hvy)))).setProj
                hxlive hylive' hvy' hview hget hvx'
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact (before.owned.pre.bindBorrow fresh den (Own.Plain.BorrowVal.asCtor_field hview hm)
                (Own.Plain.asCtor_field_noPriv before.owned.privClosed hview hm
                  (fun l hl h => before.owned.privNoVar l hl y available (h ▸ hvy)))
                before.owned.counts).setProj hxlive hylive' hvy' hview hget hvx'
        -- Prove `hfitRes`, `hvalOk`, `hresRep`, and the two-branch `hproj` for `CursorRaw.step_proj`!
        have hparts := admission.arrLayoutParts
        obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
        have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
        cases hcodeOk with | bind hrhsOk hkOk =>
        have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (fs.var x) logical :=
          Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk evaluation
        have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
          Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
        have hfitRes := arrShape_wantFit_var hparts sourceLookup den hvalOk
        have hcons : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn
            (.bind x (.proj y key' i)) (arrUniqSetsOf F bodies borrows uniqs) =
            .ok (.bind x (.proj y key' i)) :=
          arrConsume_proj P (layoutOf P) (arrLayoutOf F) source.fn x y i key'
            (arrUniqSetsOf F bodies borrows uniqs)
        obtain ⟨actual, rest, hcons', hrem, pos⟩ := before.frame.cursor.next head
        simp only [Own.immRhs] at hcons'
        rw [hcons] at hcons'; cases hcons'
        have hyNotFused : ¬ Rt.Proof.Fused (arrTablesOf P pairs) function y := by
          obtain ⟨fd', blk', _, _, _, _, _, _, hfd', hblk', _, _, _, _, _, _, _, _, _, ⟨pre, hbody⟩, _, _, _⟩ := pos
          rw [before.frame.lookup] at hfd'; cases hfd'
          exact Rt.Proof.instr_live hblk' hbody y (by simp [Cfg.Check.rhsVars])
        have hvySrc : source.env.get? y = some vy := before.lexical.1 y vy hvy
        -- Build `hproj`, `hvalCtor`, `hvalBnd`, and `hresRep`
        have hprojAndProps :
            (((arrRawTablesOf F P pairs).base.known.natSucc = some key' ∧ i = 0 ∧
                ∃ n, source.env.get? y = some (.lit (.nat (n + 1))) ∧ value = .lit (.nat n)) ∨
              ((arrRawTablesOf F P pairs).base.known.natSucc ≠ some key' ∧
                ∃ addr fieldW, target.env[y]? = some addr ∧
                  Lir.loadWord memory .w64 .zero (addr + UInt64.ofNat (8 + 8 * i)) = some fieldW ∧
                  valueWord addresses value = some fieldW)) ∧
            ArrValueCtorOk (arrTablesOf P pairs) value ∧
            Own.Plain.Bounded H.size value ∧
            RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
              (((arrLayoutOf F).cert.fn source.fn).var x) value := by
          by_cases hns : F.known.natSucc = some key'
          · have hvyNat : ∃ n, vy = .lit (.nat (n + 1)) ∧ value = .lit (.nat n) ∧ i = 0 := by
              cases vy with
              | lit l =>
                cases l with
                | nat n =>
                  cases n with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                  | succ n =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview
                    cases i with
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                      exact ⟨n, rfl, hget.symm, rfl⟩
                    | succ j => simp at hget
                | str _ => simp [Own.RVal.asCtor] at hview
              | ctor0 _ =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hview
                obtain ⟨-, rfl⟩ := hview; simp at hget
              | erased => simp [Own.RVal.asCtor] at hview
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hview
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hview
                | some c =>
                  cases c with
                  | dead => simp [hcl] at hview
                  | live rc m bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hview
                    obtain ⟨rfl, _⟩ := hview
                    rcases (heap.compatible ℓ rc m bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
                    · have hnn := hcok.notNat
                      simp [Rt.Lower.isNatKey, arrTablesOf_known, hknownEq, hns] at hnn
                    · rw [harrBd] at hns
                      exact absurd ((congrArg Lam.Known.natSucc hknownEq).trans hns) admission.noArrNatSucc
                    · rw [hnatBd] at hns
                      exact absurd ((congrArg Lam.Known.natSucc hknownEq).trans hns) admission.noArrNatSucc
            obtain ⟨n, rfl, rfl, rfl⟩ := hvyNat
            have hlogNat : logical = .lit (.nat n) :=
              (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using den : Fir.Val.lit (.nat n) = logical).symm
            subst hlogNat
            refine ⟨.inl ⟨by rw [arrRawTablesOf_base, arrTablesOf_known, hknownEq]; exact hns, rfl,
              n, hvySrc, rfl⟩, trivial, trivial, valRepOk_of_lit_valOk hvalOk⟩
          · -- Dynamic heap constructor cell projection (`vy = .loc ℓ`, `bd.ctor.key = key' ≠ .arr`)
            have hyTagged : (arrLayoutOf F).varWidth source.fn y = none := by
              cases hvw : (arrLayoutOf F).varWidth source.fn y with
              | none => rfl
              | some sw =>
                exfalso
                obtain ⟨n, rfl, _⟩ := ValOk_of_den_natFit hdy (before.shape.envOk y wy hwy)
                  (hparts.varsOk sourceLookup hvw).2
                cases n with
                | zero =>
                  simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                  obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                | succ n =>
                  simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                  obtain ⟨_, hns', rfl, _⟩ := hview
                  exact hns hns'
            have hyNotOm : ¬ OmitW ((arrLayoutOf F).varWidth source.fn)
                (Rt.Proof.Fused (arrTablesOf P pairs) function) y := by
              rintro (hf | hr)
              · exact hyNotFused hf
              · simp [hyTagged] at hr
            obtain ⟨wyW, hvwY, hρy⟩ := before.frame.words.word hvySrc hyNotOm
            have hkeyNeArr : key' ≠ .arr := by
              intro heq; subst heq
              -- Wait: `Lower.proj` checks `ofKey T.ctors .arr`, which is `none` by `admission.noArrCtor`;
              -- extract `vy = .loc ℓ` first and check `LowerRaw.instrRaw`!
              obtain ⟨fd', blk', _, _, _, _, state', _, hfd', hblk', _, _, _, _, hlow', _, _, _, _, ⟨pre', hbody'⟩, _, _, _⟩ := pos
              rw [before.frame.lookup] at hfd'; cases hfd'
              have hnotFusedLast : (fusable (arrRawTablesOf F P pairs).base (useCounts function) blk').isSome = true → rest ≠ [] := by
                intro hfs hempty; subst hempty
                obtain ⟨⟨_, _, _, _⟩, hf'⟩ := Option.isSome_iff_exists.1 hfs
                obtain ⟨_, _, _, _, himp, _⟩ := fused_last hf' hbody'
                simp only [Cfg.Instr.bind.injEq] at himp; cases himp.2
              obtain ⟨_, _, hinst, _⟩ := restRaw_cons hlow' hnotFusedLast
              dsimp only [LowerRaw.instrRaw] at hinst
              have hnotRawSucc : ((arrRawTablesOf F P pairs).base.known.natSucc == some Key.CtorKey.arr &&
                  ((arrRawTablesOf F P pairs).varWidth source.fn y).isSome) = false := by
                have hno : (arrRawTablesOf F P pairs).base.known.natSucc ≠ some Key.CtorKey.arr := by
                  rw [arrRawTablesOf_base, arrTablesOf_known]; exact admission.noArrNatSucc
                cases hb : (arrRawTablesOf F P pairs).base.known.natSucc == some Key.CtorKey.arr with
                | false => rfl
                | true => exact absurd (beq_iff_eq.mp hb) hno
              rw [hnotRawSucc] at hinst
              simp only [Bool.false_eq_true, ↓reduceIte] at hinst
              have hprojOk : ∃ rDst stA stB, (Rt.Lower.proj source.fn (arrTablesOf P pairs)
                  rDst y .arr i).run stA = .ok ((), stB) := by
                split at hinst
                · obtain ⟨r, stA, hrA, h1⟩ := run_bind hinst
                  obtain ⟨⟨⟩, stB, hpB, _⟩ := run_bind h1
                  rw [arrRawTablesOf_base] at hpB
                  exact ⟨r, stA, stB, hpB⟩
                · obtain ⟨⟨⟩, stB, hpB, _⟩ := run_bind hinst
                  rw [arrRawTablesOf_base] at hpB
                  exact ⟨x, state', stB, hpB⟩
              obtain ⟨_, _, _, hpRun⟩ := hprojOk
              rcases Rt.Proof.proj_run hpRun with ⟨hs', _, _⟩ | ⟨_, _, _, hk', _, _⟩
              · rw [arrTablesOf_known, hknownEq] at hs'; exact hns hs'
              · rw [arrTablesOf_ctors] at hk'
                unfold Fir.CtorInfo.ofKey at hk'
                cases hf : P.base.ctors.find? (·.key == .arr) with
                | none => simp [hf] at hk'
                | some c' =>
                  have hany : P.base.ctors.any (·.key == .arr) = true :=
                    List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
                      List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
                  have hna := admission.noArrCtor; simp [hany] at hna
            have hcell : ∃ ℓ rc m b, vy = .loc ℓ ∧ H.cell? ℓ = some (.live rc m b) ∧
                b.ctor.key = key' ∧ vs = b.fields := by
              cases vy with
              | lit l =>
                cases l with
                | nat n =>
                  cases n with
                  | zero =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, -, -, rfl⟩ := hview; simp at hget
                  | succ n =>
                    simp only [Own.RVal.asCtor, Option.map_eq_some_iff, Prod.mk.injEq] at hview
                    obtain ⟨_, hs', rfl, _⟩ := hview; exact absurd hs' hns
                | str _ => simp [Own.RVal.asCtor] at hview
              | ctor0 _ =>
                simp only [Own.RVal.asCtor, Option.some.injEq, Prod.mk.injEq] at hview
                obtain ⟨-, rfl⟩ := hview; simp at hget
              | erased => simp [Own.RVal.asCtor] at hview
              | loc ℓ =>
                simp only [Own.RVal.asCtor] at hview
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at hview
                | some c =>
                  cases c with
                  | dead => simp [hcl] at hview
                  | live rc m bd =>
                    simp only [hcl, Option.some.injEq, Prod.mk.injEq] at hview
                    exact ⟨ℓ, rc, m, bd, rfl, hcl, hview.1, hview.2.symm⟩
            obtain ⟨ℓ, rc, m, bd, rfl, hcl, hkeyBd, rfl⟩ := hcell
            obtain ⟨rfl, _⟩ := heap.ready.idle.placed ℓ rc m bd hcl
            obtain ⟨_, slot, _, _, ha, hlc⟩ := heap.ready.idle.live_slot hcl
            have heqW : wyW = slot.address := Option.some.inj (hvwY.symm.trans ha)
            subst heqW
            cases hlc with
            | nat _ _ _ _ _ hnc => cases hnc
            | arr hctorArr _ _ _ _ _ =>
              exfalso; apply hkeyNeArr; rw [← hkeyBd, hctorArr]; rfl
            | ctor _ _ hliveCtor =>
              have hsc : i < bd.ctor.nobj := by
                have := hliveCtor.arity
                have := (List.getElem?_eq_some_iff.mp hget).1
                have hsc0 : bd.ctor.nscalar = 0 := by
                  rcases (heap.compatible ℓ rc .dyn bd hcl).1 with ⟨hcok, _⟩ | ⟨harrBd, _⟩ | ⟨nb, hnatBd, _⟩
                  · have hofBd := hcok.table
                    rw [arrTablesOf_ctors] at hofBd
                    unfold Fir.CtorInfo.ofKey at hofBd
                    cases hf : P.base.ctors.find? (·.key == bd.ctor.key) with
                    | none => simp [hf] at hofBd
                    | some c' => simp only [hf, Option.map_some, Option.some.injEq] at hofBd; rw [← hofBd]
                  · exact absurd (by rw [← hkeyBd, harrBd]; rfl) hkeyNeArr
                  · exact absurd (by rw [← hkeyBd, hnatBd]; rfl) hkeyNeArr
                omega
              obtain ⟨w', hrep', hbytes⟩ := hliveCtor.scanned hget hsc
              have hload : Lir.loadWord memory .w64 .zero (slot.address + UInt64.ofNat (8 + 8 * i)) = some w' := by
                simp only [Lir.loadWord, hbytes.read64]
              have hvalBnd : Own.Plain.Bounded H.size value := by
                have hlt := Own.Proof.cell?_some hcl
                cases value with
                | lit _ | ctor0 _ | erased => trivial
                | loc ch =>
                  have := (heap.ordered ℓ rc .dyn bd hcl).2.2.2.2 ch (List.mem_of_getElem? hget)
                  show ch < H.size; omega
              -- Build `ValRepOk` for the projected field `value`!
              have hvyRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
                  (((arrLayoutOf F).cert.fn source.fn).var y) (.loc ℓ) :=
                before.shape.envRepOk y (.loc ℓ) available hvy
              have hneArrBd : bd.ctor ≠ Fir.arrInfo bd.fields.length := fun heq =>
                hkeyNeArr (by rw [← hkeyBd, heq]; rfl)
              have hctorLoc : (arrRepModel H addresses memory).asCtor (.loc ℓ) = some (key', bd.fields) := by
                simp [arrRepModel, hcl, hneArrBd, hkeyBd]
              have hnoArrLoc : (arrRepModel H addresses memory).asArr (.loc ℓ) = none := by
                simp [arrRepModel, hcl, hneArrBd]
              have hflows := before.shape.codeFlows
              simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
                Bool.and_eq_true] at hflows
              have hflRhs := hflows.1
              have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
                  (((arrLayoutOf F).cert.fn source.fn).var x) value := by
                -- Extract `projData` / `projAny` from `hrhsOk`
                have hprojRule : ∀ {r τ},
                    Fir.Shape.RhsOk F (arrLayoutOf F).cert fs r τ →
                    r = .proj y key' i →
                    τ = .any ∨
                    (∃ d D fl σ, fs.var y = .data d ∧
                      (arrLayoutOf F).cert.data? d = some D ∧ (key', fl) ∈ D.ctors ∧
                      fl[i]? = some σ ∧ ShapeLeRep σ τ) := by
                  intro r τ hr hEq
                  induction hr with
                  | projData hyD hD hmem hi' =>
                    cases hEq; exact .inr ⟨_, _, _, _, hyD, hD, hmem, hi', ShapeLeRep.refl _⟩
                  | projNatLt hs' _ => cases hEq; exact absurd hs' hns
                  | projNat hs' _ => cases hEq; exact absurd hs' hns
                  | projAny => cases hEq; exact .inl rfl
                  | @weaken _ _ τ' _ hle ih =>
                    rcases ih hEq with rfl | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle'⟩
                    · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                    · exact .inr ⟨d, D, fl, σ, hyD, hD, hmem, hi', ShapeLeRep.trans hle' (ShapeLeRep.of_le hle)⟩
                  | _ => cases hEq
                rcases hprojRule hrhsOk rfl with hAny | ⟨d, D, fl, σ, hyD, hD, hmem, hi', hle⟩
                · -- `fs.var x = .any`: either `projShape = some σ` (via data `d`) or `projShape = none` (allBoxed)!
                  have hAny0 : ((arrLayoutOf F).cert.fn source.fn).var x = .any :=
                    (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                  rw [hAny0] at hflRhs ⊢
                  cases hps : Fir.Shape.projShape F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn source.fn) y key' i with
                  | none =>
                    rw [hps] at hflRhs
                    simp only [Bool.and_eq_true] at hflRhs
                    have hboxY := valRepOk_allBoxed hparts.allBoxedOk hvyRep hflRhs.1
                    cases hboxY with
                    | arr hA _ _ => rw [hnoArrLoc] at hA; cases hA
                    | atom _ hC => rw [hctorLoc] at hC; cases hC
                    | ctor _ hC hfsBox =>
                      rw [hctorLoc] at hC; cases hC
                      exact .any (hfsBox value (List.mem_of_getElem? hget))
                  | some σ =>
                    rw [hps] at hflRhs
                    -- Since `F.known.natSucc ≠ some key'`, `projShape = some σ` MUST come from `.data d`!
                    unfold Fir.Shape.projShape at hps
                    cases hvyS : ((arrLayoutOf F).cert.fn source.fn).var y with
                    | data d =>
                      rw [hvyS] at hps hvyRep
                      cases hD' : (arrLayoutOf F).cert.data? d with
                      | none => simp [hD'] at hps
                      | some D' =>
                        dsimp only at hps
                        rw [hD'] at hps
                        dsimp only at hps
                        cases hcf : Fir.Shape.ctorFields D' key' with
                        | none => simp [hcf] at hps
                        | some fl' =>
                          rw [hcf] at hps
                          cases hvyRep with
                          | data hD2 hmem2 _ hC2 hfs2 =>
                            rw [hD'] at hD2; cases hD2
                            rw [hctorLoc] at hC2; cases hC2
                            unfold Fir.Shape.ctorFields at hcf
                            cases hf : D'.ctors.find? (·.1 == key') with
                            | none => simp [hf] at hcf
                            | some pr =>
                              simp only [hf, Option.map_some, Option.some.injEq] at hcf; subst hcf
                              have hmPr := List.mem_of_find?_eq_some hf
                              have hkPr : pr.1 = key' := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == key') hf)
                              have hflEq := hparts.checked.wf d D' hD' key' pr.2 _ (hkPr ▸ hmPr) hmem2
                              subst hflEq
                              exact flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.to_any σ) hflRhs
                                (valsRepOk_get hfs2 hps hget)
                    | natLt _ | word _ => simp [hvyS, beq_false_of_ne hns] at hps
                    | any | irr | nat | enum _ | fn _ _ | arr _ _ | inter _ _ =>
                      simp [hvyS, beq_false_of_ne hns] at hps
                · -- `projData`: `fs.var y = .data d`, `projShape = some σ`!
                  have hyD0 : ((arrLayoutOf F).cert.fn source.fn).var y = .data d :=
                    (href.var_eq_of_not_natLt y (fun _ h => by rw [hyD] at h; cases h)).symm.trans hyD
                  have hcf : Fir.Shape.ctorFields D key' = some fl := by
                    unfold Fir.Shape.ctorFields
                    cases hf : D.ctors.find? (·.1 == key') with
                    | none =>
                      exfalso; have := List.find?_eq_none.mp hf (key', fl) hmem; simp at this
                    | some pr =>
                      have hmPr := List.mem_of_find?_eq_some hf
                      have hkPr : pr.1 = key' := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == key') hf)
                      have hEq := hparts.checked.wf d D hD key' pr.2 fl (hkPr ▸ hmPr) hmem
                      simp [hEq]
                  have hps : Fir.Shape.projShape F (arrLayoutOf F).cert
                      ((arrLayoutOf F).cert.fn source.fn) y key' i = some σ := by
                    simp [Fir.Shape.projShape, hyD0, hD, hcf, hi']
                  rw [hps] at hflRhs
                  rw [hyD0] at hvyRep
                  cases hvyRep with
                  | data hD2 hmem2 _ hC2 hfs2 =>
                    rw [hD] at hD2; cases hD2
                    rw [hctorLoc] at hC2; cases hC2
                    have hflEq := hparts.checked.wf d D hD key' _ fl hmem2 hmem
                    subst hflEq
                    exact flowOkRep_sound_rep hparts.allBoxedOk
                      (ShapeLeRep.trans hle (ShapeLeRep.of_le (href.var_le x))) hflRhs
                      (valsRepOk_get hfs2 hi' hget)
              refine ⟨.inr ⟨by rw [arrRawTablesOf_base, arrTablesOf_known, hknownEq]; exact hns,
                slot.address, w', hρy, hload, hrep'⟩,
                (heap.compatible ℓ rc .dyn bd hcl).2 value (List.mem_of_getElem? hget),
                hvalBnd, hresRep⟩
        obtain ⟨hprojBranch, hvalCtor, hvalBnd, hresRep⟩ := hprojAndProps
        have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
        rcases CursorRaw.step_proj (source := { source with rest := .bind x (.proj y key' i) :: rest })
            before.frame.lookup pos before.frame.words before.frame.raws supply rfl
            real hfitRes hprojBranch with
          ⟨after, afterRun, trace, hcurAfter, hWafter, hRafter⟩ | failed
        · have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
            intro z v hz
            by_cases hzx : z = x
            · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
            · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact before.frame.bounded z v hz
          have frame' : ArrFrameState F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) addresses H.size
              (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x value } after
              (arrUniqSetsOf F bodies borrows uniqs) :=
            ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
              before.frame.compatible.bind x hvalCtor⟩
          have havailSub : ∀ z, z ≠ x → Γnext.avail z = true → Γ.avail z = true := fun z hne hz => by
            dsimp only [Γnext] at hz
            have hz1 : (if Γ.isImm y then Γ.setImmUniq x else if Γ.isPbrw y then Γ.setPbrw x else Γ.setBorrow x).avail z = true := by
              simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setProj, Own.Plain.Ctx.isImm,
                Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw] at hz ⊢
              exact hz
            split at hz1
            · exact ctx_setImmUniq_avail_ne hne hz1
            · split at hz1
              · exact ctx_setPbrw_avail_ne hne hz1
              · exact ctx_setBorrow_avail_ne hne hz1
          have hshape' := arrShape_bind_update_sameHeap before.shape
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep havailSub
          have fused' := arrConsumed_nonCmp_done before.frame.lookup before.frame.cursor head
            (by simpa [Own.immRhs] using hcons) (fun _ _ h => by cases h) (source.env.insert x value)
          have huok' : ArrayUniq.UOk Γnext
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors) :=
            before.uok.bindStep hbindOrig (fun z hu hi => (before.owned.uniqOk z hu).1 hi)
          have activation : ArrActivation F P pairs
              (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll) H addresses memory external
              (live ++ [x]) Γnext Δ (sourceEnv.insert x logical) (ownedEnv.insert x value) roots
              lex sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x value } after
              borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
            ⟨state, typed, continuation value, frame', hshape', bodyScope, afterRun, fused',
              fun hno => (code_hasToList_bind (before.noToList hno)).2, before.joinsNoToList,
              huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_bindStep (projOf_none_of_fresh before.owned fresh).1
                hbindOrig,
              before.slotsNonArr.of_rset_sub (fun s hs => by
                rw [rset_bindStep hbindOrig] at hs; exact hs)⟩
          exact ArrResultAt.prefix
            (by rw [hinit, arr_state_eq (mem := memory) (context := context) (callers := callers) afterRun]; exact trace)
            (Own.Plain.ReachablePreserved.refl H external)
            (Own.Plain.PrivPreserved.refl)
            (HeapHistory.refl _ _) (LiveBack.refl H) ⟨memory, rfl, ArrKindsPreserved.refl H addresses memory⟩
            (by omega)
            (next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.proj y key' i) uniqs F.ctors) (live ++ [x]) Γnext Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x value) roots lex ownedJoins
              sourceFunction function { source with rest := tail, env := source.env.insert x value }
              after memory context base bump limit regionBytes slots lists callers sourceLookup
              activation heap)
        · exact ArrResultAt.of_fails (by rw [hinit]; exact failed)
      · simp [hk] at evF

end ProjStep

/-! ## Section 6: Certified Static-Kind Array Primitives (`.bind x (.prim (.arr op) args) k`) -/

section ArrPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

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

private theorem takeConsumed_avail_sub :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' → ∀ z, Γ'.avail z = true → Γ.avail z = true
  | _, _, [], _, h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, _ :: _, [], h, z, hz => by simp [Own.Plain.takeConsumed] at h; subst h; exact hz
  | _, _, .consume :: us, .var y :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    exact (Own.Plain.Ctx.take_weaker ht).avail (takeConsumed_avail_sub hrest z hz)
  | _, _, .consume :: us, .lit _ :: as, h, z, hz
  | _, _, .consume :: us, .erased :: as, h, z, hz
  | _, _, .read :: us, _ :: as, h, z, hz
  | _, _, .imm :: us, _ :: as, h, z, hz => by
    simp only [Own.Plain.takeConsumed] at h
    exact takeConsumed_avail_sub h z hz

private theorem markImm_avail_sub_outer {Γ : Ctx} :
    ∀ {Γ₁ : Ctx} (_ : ∀ z, Γ₁.avail z = true → Γ.avail z = true)
      {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y, Fir.Arg.var y ∈ as → Γ.avail y = true) →
      ∀ z, (Own.Plain.markImm Γ₁ us as).avail z = true → Γ.avail z = true
  | _, htake, [], _, _, z, hz => htake z hz
  | _, htake, _ :: _, [], _, z, hz => by
    simp only [Own.Plain.markImm] at hz; exact htake z hz
  | _, htake, .imm :: us, .var y :: as, hav, z, hz =>
    markImm_avail_sub_outer (Γ₁ := _) (fun u hu => by
      by_cases huy : u = y
      · subst huy; exact hav u List.mem_cons_self
      · exact htake u (ctx_setImmUniq_avail_ne huy hu))
      (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz
  | _, htake, .imm :: us, .lit _ :: as, hav, z, hz
  | _, htake, .imm :: us, .erased :: as, hav, z, hz
  | _, htake, .consume :: us, _ :: as, hav, z, hz
  | _, htake, .read :: us, _ :: as, hav, z, hz => by
    simp only [Own.Plain.markImm] at hz
    exact markImm_avail_sub_outer htake (fun u hu => hav u (List.mem_cons_of_mem _ hu)) z hz

private theorem takeConsumed_epochs :
    ∀ {Γ Γ' : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      Own.Plain.takeConsumed Γ us as = .ok Γ' →
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, Γ'.brw.get? y = some e → e ≤ Γ'.epoch
  | _, _, [], _, h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, _ :: _, [], h, he => by simp [Own.Plain.takeConsumed] at h; subst h; exact he
  | _, _, .consume :: us, .var y :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    obtain ⟨Γ₁, ht, hrest⟩ := Own.Plain.except_bind_ok h
    have hw := Own.Plain.Ctx.take_weaker ht
    exact takeConsumed_epochs hrest (by rw [hw.brw, hw.epoch]; exact he)
  | _, _, .consume :: us, .lit _ :: as, h, he
  | _, _, .consume :: us, .erased :: as, h, he
  | _, _, .read :: us, _ :: as, h, he
  | _, _, .imm :: us, _ :: as, h, he => by
    simp only [Own.Plain.takeConsumed] at h
    exact takeConsumed_epochs h he

private theorem markImm_epochs :
    ∀ {Γ : Ctx} {us : List Own.Plain.ArgUse} {as : List Fir.Arg},
      (∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch) →
      ∀ y e, (Own.Plain.markImm Γ us as).brw.get? y = some e → e ≤ (Own.Plain.markImm Γ us as).epoch
  | _, [], _, he => he
  | _, _ :: _, [], he => by simpa [Own.Plain.markImm] using he
  | Γ, .imm :: us, .var x :: as, he =>
    markImm_epochs (Γ := Γ.setImmUniq x) fun y e hy => by
      simp only [Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm, Src.NatMap.get?_erase] at hy ⊢
      split at hy
      · cases hy
      · exact he y e hy
  | _, .imm :: us, .lit _ :: as, he
  | _, .imm :: us, .erased :: as, he
  | _, .consume :: us, _ :: as, he
  | _, .read :: us, _ :: as, he => by
    simp only [Own.Plain.markImm]
    exact markImm_epochs he

private theorem primStep_avail_sub {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := by
  intro z hne hz
  unfold Own.Plain.primStep at h
  obtain ⟨_, hneed, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨Γ₁, htake, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, hread, h3⟩ := Own.Plain.except_bind_ok h2
  have hav := Own.Plain.Ctx.needArgs_avail hneed
  let Γ₂ := Own.Plain.markImm Γ₁ sig.args args
  let Γ₃ := if sig.release then Γ₂.release else Γ₂
  have hz3 : Γ₃.avail z = true := by
    cases hs : sig.result with
    | imm =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      exact ctx_setImmUniq_avail_ne hne hz
    | fresh b =>
      cases b with
      | true =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact ctx_addUniqOwn_avail_ne hne hz
      | false =>
        simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
        exact ctx_addOwn_avail_ne hne hz
    | borrowed _ =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      exact ctx_setBorrow_avail_ne hne hz
  have hz2 : Γ₂.avail z = true := by
    dsimp only [Γ₃] at hz3
    split at hz3
    · exact ctx_release_avail_sub (markImm_epochs (takeConsumed_epochs htake hepoch)) hz3
    · exact hz3
  exact markImm_avail_sub_outer (takeConsumed_avail_sub htake) hav z hz2

private theorem primStep_avail_self {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {args : List Fir.Arg} (h : Own.Plain.primStep Γ sig x args = .ok Γ') :
    Γ'.avail x = true := by
  unfold Own.Plain.primStep at h
  obtain ⟨_, _, h1⟩ := Own.Plain.except_bind_ok h
  obtain ⟨_, _, h2⟩ := Own.Plain.except_bind_ok h1
  obtain ⟨_, _, h3⟩ := Own.Plain.except_bind_ok h2
  cases hs : sig.result with
  | imm =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
      Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert]
  | fresh b =>
    cases b with
    | true =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
        Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert]
    | false =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
      simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.tokens, Src.NatMap.getD,
        Src.NatMap.get?_insert]
  | borrowed _ =>
    simp only [hs, pure, Except.pure, Except.ok.injEq] at h3; subst h3
    simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.borrowed,
      Src.NatMap.get?_insert]

private theorem listDataElem?_parts {F : Fir.Program} {cert : Fir.Shape.ShapeCert} {d : Nat}
    {e : Shape.Shape} (h : Fir.Shape.listDataElem? F cert d = some e) :
    ∃ nilC consC D,
      Fir.listCtors F.ctors F.known = some (nilC, consC) ∧
      cert.data? d = some D ∧
      (nilC.key, []) ∈ D.ctors ∧
      (consC.key, [e, .data d]) ∈ D.ctors := by
  unfold Fir.Shape.listDataElem? at h
  cases hlc : Fir.listCtors F.ctors F.known with
  | none => simp [hlc] at h
  | some nc =>
    obtain ⟨nilC, consC⟩ := nc
    cases hD : cert.data? d with
    | none => simp [hlc, hD] at h
    | some D =>
      simp only [hlc, hD] at h
      cases hnil : Fir.Shape.ctorFields D nilC.key with
      | none => simp [hnil] at h
      | some flN =>
        cases flN with
        | cons _ _ => simp [hnil] at h
        | nil =>
          cases hcons : Fir.Shape.ctorFields D consC.key with
          | none => simp [hnil, hcons] at h
          | some flC =>
            rcases flC with _ | ⟨e0, _ | ⟨s1, _ | ⟨_, _⟩⟩⟩
            all_goals try simp [hnil, hcons] at h
            cases s1 with
            | data d' =>
              simp only at h
              split at h
              · rename_i hdEq
                subst hdEq; cases h
                have hmemN : (nilC.key, []) ∈ D.ctors := by
                  unfold Fir.Shape.ctorFields at hnil
                  cases hf : D.ctors.find? (·.1 == nilC.key) with
                  | none => simp [hf] at hnil
                  | some pr =>
                    simp only [hf, Option.map_some, Option.some.injEq] at hnil
                    have hk : pr.1 = nilC.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == nilC.key) hf)
                    have hm := List.mem_of_find?_eq_some hf
                    rw [← hk, ← hnil]; exact hm
                have hmemC : (consC.key, [e, .data d']) ∈ D.ctors := by
                  unfold Fir.Shape.ctorFields at hcons
                  cases hf : D.ctors.find? (·.1 == consC.key) with
                  | none => simp [hf] at hcons
                  | some pr =>
                    simp only [hf, Option.map_some, Option.some.injEq] at hcons
                    have hk : pr.1 = consC.key := beq_iff_eq.mp (List.find?_some (p := fun (x : Key.CtorKey × List Shape.Shape) => x.1 == consC.key) hf)
                    have hm := List.mem_of_find?_eq_some hf
                    rw [← hk, ← hcons]; exact hm
                exact ⟨nilC, consC, D, rfl, rfl, hmemN, hmemC⟩
              · cases h
            | _ => simp at h

private theorem list_elems_valRepOk {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {nilC consC : Fir.CtorInfo}
    {d : Nat} {D : Shape.DataDecl Key.CtorKey} {e : Shape.Shape}
    (hwf : cert.WF) (hD : cert.data? d = some D) (hconsM : (consC.key, [e, .data d]) ∈ D.ctors)
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ (fuel : Nat) (vL : Own.RVal) (fs : List Own.RVal),
      Own.RVal.asListAux nilC consC H fuel vL = some fs →
      ValRepOk cert (arrRepModel H addresses mem) (.data d) vL →
      ∀ u ∈ fs, ValRepOk cert (arrRepModel H addresses mem) e u
  | fuel, .ctor0 c, fs, hasL, _, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    split at hasL
    · cases hasL; cases hu
    · cases hasL
  | 0, .loc _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .lit _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .erased, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | fuel + 1, .loc ℓ, fs, hasL, hrep, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    cases hcl : H.cell? ℓ with
    | none => simp [hcl] at hasL
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hasL
      | live rc m bd =>
        simp only [hcl] at hasL
        split at hasL
        · cases hasL; cases hu
        · split at hasL
          · rename_i hbc
            have hbcEq : bd.ctor = consC := by simpa using hbc
            rcases hfields : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
            all_goals try (rw [hfields] at hasL; simp at hasL)
            obtain ⟨rest, htl, rfl⟩ := hasL
            have hneArr2 : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
            have hctorLoc : (arrRepModel H addresses mem).asCtor (.loc ℓ) = some (consC.key, [hd, tl]) := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            cases hrep with
            | data hD2 hmem2 _ hC2 hfs2 =>
              rw [hD] at hD2; cases hD2
              rw [hctorLoc] at hC2; cases hC2
              have hflEq := hwf d D hD consC.key _ [e, .data d] hmem2 hconsM
              subst hflEq
              cases hfs2 with
              | cons hhd htlR =>
                cases htlR with
                | cons htlRep hnilR =>
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact hhd
                  · exact list_elems_valRepOk hwf hD hconsM hconsNeArr fuel tl rest htl htlRep u hu'
          · cases hasL

private theorem list_elems_allBoxed {H : Own.Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {nilC consC : Fir.CtorInfo} (hconsNeArr : consC.key ≠ .arr) :
    ∀ (fuel : Nat) (vL : Own.RVal) (fs : List Own.RVal),
      Own.RVal.asListAux nilC consC H fuel vL = some fs →
      AllBoxed (arrRepModel H addresses mem) vL →
      ∀ u ∈ fs, AllBoxed (arrRepModel H addresses mem) u
  | _, .ctor0 _, fs, hasL, _, _, hu => by
    simp only [Own.RVal.asListAux] at hasL; split at hasL <;> cases hasL; cases hu
  | 0, .loc _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .lit _, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | _, .erased, _, hasL, _, _, _ => by simp [Own.RVal.asListAux] at hasL
  | fuel + 1, .loc ℓ, fs, hasL, hbox, u, hu => by
    simp only [Own.RVal.asListAux] at hasL
    cases hcl : H.cell? ℓ with
    | none => simp [hcl] at hasL
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hasL
      | live rc m bd =>
        simp only [hcl] at hasL
        split at hasL
        · cases hasL; cases hu
        · split at hasL
          · rename_i hbc
            have hbcEq : bd.ctor = consC := by simpa using hbc
            rcases hfields : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
            all_goals try (rw [hfields] at hasL; simp at hasL)
            obtain ⟨rest, htl, rfl⟩ := hasL
            have hneArr2 : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
            have hnoArrLoc : (arrRepModel H addresses mem).asArr (.loc ℓ) = none := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            have hctorLoc : (arrRepModel H addresses mem).asCtor (.loc ℓ) = some (consC.key, [hd, tl]) := by
              simp [arrRepModel, hcl, hneArr2, hbcEq, hfields]
            cases hbox with
            | arr hA _ _ => rw [hnoArrLoc] at hA; cases hA
            | atom _ hC => rw [hctorLoc] at hC; cases hC
            | ctor _ hC hfsBox =>
              rw [hctorLoc] at hC; cases hC
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hfsBox u (by simp)
              · exact list_elems_allBoxed hconsNeArr fuel tl rest htl (hfsBox tl (by simp)) u hu'
          · cases hasL

private theorem allocListStep_cells_intact {consC : Fir.CtorInfo} :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      H.size ≤ H'.size ∧
      (∀ l r m b, l < H.size → H.cell? l = some (.live r m b) →
        ∃ r', H'.cell? l = some (.live r' m b))
  | [], H, H', acc, res, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun _ r _ _ _ hc => ⟨r, hc⟩⟩
  | x :: xs, H, H', acc, res, h => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      have hsz1 : H₁.size = H.size := (Own.Rc.changeCount_sameBodies hi).1.symm
      obtain ⟨hsz2, hlive2⟩ := allocListStep_cells_intact h
      have hszA : (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.size = H₁.size + 1 :=
        Own.Proof.alloc_size .rc H₁ _
      refine ⟨by omega, fun l r m b hl hc => ?_⟩
      -- `inc` preserves live cell with same mode & body
      have hlive1 : ∃ r1, H₁.cell? l = some (.live r1 m b) := by
        cases x with
        | lit _ | ctor0 _ | erased =>
          simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at hi; subst hi; exact ⟨r, hc⟩
        | loc lx =>
          unfold Own.Rc.inc Own.Rc.changeCount at hi
          cases hcx : H.cell? lx with
          | none => simp [hcx] at hi
          | some cx =>
            cases cx with
            | dead => simp [hcx] at hi
            | live rx mx bx =>
              simp only [hcx] at hi
              cases mx with
              | static => simp only [Option.some.injEq] at hi; subst hi; exact ⟨r, hc⟩
              | dyn =>
                cases rx with
                | zero => simp at hi
                | succ rx' =>
                  simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, bind, Option.bind,
                    Option.some.injEq] at hi
                  subst hi
                  rw [Own.Rc.setCell_cell H lx _ (Own.Proof.cell?_some hcx) l]
                  by_cases hll : lx = l
                  · subst hll; rw [hcx] at hc; cases hc; exact ⟨rx'.succ + 1, by simp⟩
                  · simp [hll, hc]
      obtain ⟨r1, hc1⟩ := hlive1
      have hcA : (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).2.cell? l = some (.live r1 m b) := by
        rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega)]; exact hc1
      exact hlive2 l r1 m b (by omega) hcA

private theorem allocListStep_valRepOk_data {cert : Fir.Shape.ShapeCert}
    {consC : Fir.CtorInfo} {addresses' : AddressMap} {mem' : X86.Memory}
    {d : Nat} {D : Shape.DataDecl Key.CtorKey} {e : Shape.Shape}
    (hD : cert.data? d = some D) (hconsM : (consC.key, [e, .data d]) ∈ D.ctors)
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      ValRepOk cert (arrRepModel H' addresses' mem') (.data d) acc →
      (∀ u ∈ xs, ValRepOk cert (arrRepModel H' addresses' mem') e u) →
      ValRepOk cert (arrRepModel H' addresses' mem') (.data d) res
  | [], H, H', acc, res, h, hacc, _ => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hacc
  | x :: xs, H, H', acc, res, h, hacc, hxs => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      let alloc1 := H₁.alloc .rc { ctor := consC, fields := [x, acc] }
      have hcell1 : alloc1.2.cell? H₁.size = some (.live 1 .dyn { ctor := consC, fields := [x, acc] }) := by
        simpa [alloc1, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ { ctor := consC, fields := [x, acc] }
      have hlt1 : H₁.size < alloc1.2.size := by rw [Own.Proof.alloc_size]; omega
      obtain ⟨_, hlive⟩ := allocListStep_cells_intact h
      obtain ⟨r', hcell'⟩ := hlive H₁.size 1 .dyn { ctor := consC, fields := [x, acc] } hlt1 hcell1
      have hneArr : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
      have hnoArr : (arrRepModel H' addresses' mem').asArr alloc1.1 = none := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hctor : (arrRepModel H' addresses' mem').asCtor alloc1.1 = some (consC.key, [x, acc]) := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hacc1 : ValRepOk cert (arrRepModel H' addresses' mem') (.data d) alloc1.1 :=
        .data hD hconsM hnoArr hctor (.cons (hxs x List.mem_cons_self) (.cons hacc .nil))
      exact allocListStep_valRepOk_data hD hconsM hconsNeArr h hacc1
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu))

private theorem allocListStep_allBoxed {consC : Fir.CtorInfo} {addresses' : AddressMap} {mem' : X86.Memory}
    (hconsNeArr : consC.key ≠ .arr) :
    ∀ {xs : List Own.RVal} {H H' : Own.Heap nc} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') →
      AllBoxed (arrRepModel H' addresses' mem') acc →
      (∀ u ∈ xs, AllBoxed (arrRepModel H' addresses' mem') u) →
      AllBoxed (arrRepModel H' addresses' mem') res
  | [], H, H', acc, res, h, hacc, _ => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hacc
  | x :: xs, H, H', acc, res, h, hacc, hxs => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      let alloc1 := H₁.alloc .rc { ctor := consC, fields := [x, acc] }
      have hcell1 : alloc1.2.cell? H₁.size = some (.live 1 .dyn { ctor := consC, fields := [x, acc] }) := by
        simpa [alloc1, Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ { ctor := consC, fields := [x, acc] }
      have hlt1 : H₁.size < alloc1.2.size := by rw [Own.Proof.alloc_size]; omega
      obtain ⟨_, hlive⟩ := allocListStep_cells_intact h
      obtain ⟨r', hcell'⟩ := hlive H₁.size 1 .dyn { ctor := consC, fields := [x, acc] } hlt1 hcell1
      have hneArr : consC ≠ Fir.arrInfo 2 := fun heq => hconsNeArr (by rw [heq]; rfl)
      have hnoArr : (arrRepModel H' addresses' mem').asArr alloc1.1 = none := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hctor : (arrRepModel H' addresses' mem').asCtor alloc1.1 = some (consC.key, [x, acc]) := by
        simp [alloc1, Own.Proof.alloc_fst, arrRepModel, hcell', hneArr]
      have hacc1 : AllBoxed (arrRepModel H' addresses' mem') alloc1.1 :=
        .ctor hnoArr hctor (fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hxs u List.mem_cons_self
          · exact hacc)
      exact allocListStep_allBoxed hconsNeArr h hacc1
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu))

private theorem elemKind_packed_le {e : Shape.Shape} {w : Src.Width}
    (h : e.elemKind = .packed w) : e.le (.natLt w.size) = true := by
  cases e with
  | word w' =>
    simp only [Shape.Shape.elemKind, Shape.ElemKind.packed.injEq] at h; subst h
    simp [Shape.Shape.le]
  | natLt b =>
    simp only [Shape.Shape.elemKind] at h
    cases hw : Shape.widthOfBound b with
    | none => simp [hw] at h
    | some w' =>
      simp only [hw, Shape.ElemKind.packed.injEq] at h; subst h
      have hle : b ≤ w'.size := by
        unfold Shape.widthOfBound at hw
        split at hw
        · cases hw; exact by assumption
        · split at hw
          · cases hw; exact by assumption
          · split at hw
            · cases hw; exact by assumption
            · split at hw
              · cases hw; exact by assumption
              · cases hw
      simp [Shape.Shape.le, hle]
  | any | irr | nat | enum _ | data _ | fn _ _ | arr _ _ | inter _ _ =>
    simp [Shape.Shape.elemKind] at h

private theorem shapeElemKindToRt_packed_inv {ek : Shape.ElemKind} {pw : X86.Width}
    (h : Raw.shapeElemKindToRt ek = .packed pw) :
    ek = .packed (ArrayNative.x86ToSrcWidth pw) := by
  cases ek with
  | boxed => cases h
  | packed w => cases w <;> cases h <;> rfl

private theorem pmodel_asNat_some {H : Own.Heap} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {n : Nat} (h : (Own.pmodel H lc).asNat (.val v) = some n) :
    v = .lit (.nat n) := by
  cases v with
  | lit l => cases l with
    | nat m => simp [Own.pmodel, Own.PVal.asNat] at h; subst h; rfl
    | str _ => simp [Own.pmodel, Own.PVal.asNat] at h
  | ctor0 _ | loc _ | erased => simp [Own.pmodel, Own.PVal.asNat] at h

private theorem pmodel_asNat_natIn {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {n : Nat} (h : (Own.pmodel H lc).asNat (.val v) = some n) :
    v.natIn H = some n := by
  rw [← Own.PVal.asNat_val]; exact h

theorem rval_asArr_lit {H : Own.Heap nc} {l : Lam.Lit} : (Own.RVal.lit l).asArr H = none := by
  cases nc <;> rfl

theorem rval_asArr_erased {H : Own.Heap nc} : Own.RVal.erased.asArr H = none := by
  cases nc <;> rfl

theorem rval_asArr_ctor0 {H : Own.Heap nc} {c : Fir.CtorInfo} :
    (Own.RVal.ctor0 c).asArr H = if c.key = .arr then some [] else none := by
  cases nc <;> rfl

/-- In the default heap mode a value holding a natural is that natural's literal. -/
theorem natIn_eq_lit_default {H : Own.Heap} {v : Own.RVal} {n : Nat}
    (h : v.natIn H = some n) : v = .lit (.nat n) :=
  pmodel_asNat_some (lc := none)
    (show Own.PVal.asNat H (.val v) = some n by rw [Own.PVal.asNat_val]; exact h)

/-- A value denoting a natural certified below `b` holds that natural (`RVal.natIn`), in either
heap mode. -/
theorem valOk_natLt_natIn {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc}
    {v : Own.RVal} {w : Fir.Val} {σ : Shape.Shape} {b : Nat}
    (hden : Own.Proof.Den H v w) (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ w)
    (hle : σ.le (.natLt b) = true) : ∃ n, v.natIn H = some n ∧ n < b := by
  have hnat : Fir.Shape.ValOk cert Fir.Shape.arrEnc (.natLt b) w :=
    Fir.Proof.Shape.leSound Fir.Shape.arrEnc cert σ (.natLt b) w hle hv
  obtain ⟨n, rfl, hn⟩ := Fir.Proof.Shape.valOk_natLt_inv hnat
  exact ⟨n, by rw [Own.Proof.natIn_den hden]; rfl, hn⟩

private theorem pmodel_asArr_some {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {v : Own.RVal} {ps : List Own.PVal} (h : (Own.pmodel H lc).asArr (.val v) = some ps) :
    ∃ fs, v.asArr H = some fs ∧ ps = fs.map .val := by
  simp only [Own.pmodel, Own.PVal.asArr] at h
  cases ha : v.asArr H with
  | none => simp [ha] at h
  | some fs => simp only [ha, Option.map_some, Option.some.injEq] at h; exact ⟨fs, rfl, h.symm⟩

private theorem pvals_map_val (fs : List Own.RVal) : Own.Plain.pvals (fs.map .val) = some fs := by
  induction fs with
  | nil => rfl
  | cons a rest ih => simp [Own.Plain.pvals, ih]

private theorem arr_eval_nonStuck_asNat {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List Own.RVal}
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    match op, vs with
    | .replicate, [vn, _] => ∃ n, vn.natIn H = some n
    | .get, [va, vi] => (va.asArr H ≠ none) ∧ ∃ i, vi.natIn H = some i
    | .set, [va, vi, _] => (va.asArr H ≠ none) ∧ ∃ i, vi.natIn H = some i
    | .push, [va, _] => va.asArr H ≠ none
    | .pop, [va] => va.asArr H ≠ none
    | .append, [va, vb] => va.asArr H ≠ none ∧ vb.asArr H ≠ none
    | .extract, [va, vs0, vt0] => (va.asArr H ≠ none) ∧ (∃ s, vs0.natIn H = some s) ∧ (∃ t, vt0.natIn H = some t)
    | .copySlice, [va, vs0, vd, vt0, vn] =>
      (va.asArr H ≠ none) ∧ (vd.asArr H ≠ none) ∧
      (∃ s, vs0.natIn H = some s) ∧ (∃ t, vt0.natIn H = some t) ∧ (∃ n, vn.natIn H = some n)
    | .toList, [va] => va.asArr H ≠ none
    | _, _ => True := by
  cases op with
  | empty | size | ofList | toLimbs | ofLimbs => trivial
  | replicate =>
    rcases vs with _ | ⟨vn, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases hn : (Own.pmodel H lc).asNat (.val vn) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, hn]
    | some n => exact ⟨n, pmodel_asNat_natIn hn⟩
  | get =>
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hi : (Own.pmodel H lc).asNat (.val vi) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hi]
      | some i =>
        obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
        exact ⟨by simp [hfs], i, pmodel_asNat_natIn hi⟩
  | set =>
    rcases vs with _ | ⟨va, _ | ⟨vi, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hi : (Own.pmodel H lc).asNat (.val vi) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hi]
      | some i =>
        obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
        exact ⟨by simp [hfs], i, pmodel_asNat_natIn hi⟩
  | push =>
    rcases vs with _ | ⟨va, _ | ⟨vv, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]
  | pop =>
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]
  | append =>
    rcases vs with _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hb : (Own.pmodel H lc).asArr (.val vb) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hb]
      | some _ =>
        obtain ⟨fsa, hfsa, _⟩ := pmodel_asArr_some ha
        obtain ⟨fsb, hfsb, _⟩ := pmodel_asArr_some hb
        exact ⟨by simp [hfsa], by simp [hfsb]⟩
  | extract =>
    rcases vs with _ | ⟨va, _ | ⟨vs0, _ | ⟨vt0, _ | ⟨_, _⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hs : (Own.pmodel H lc).asNat (.val vs0) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs]
      | some s =>
        cases ht : (Own.pmodel H lc).asNat (.val vt0) with
        | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, ht]
        | some t =>
          obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha
          exact ⟨by simp [hfs], ⟨s, pmodel_asNat_natIn hs⟩, ⟨t, pmodel_asNat_natIn ht⟩⟩
  | copySlice =>
    rcases vs with _ | ⟨va, _ | ⟨vs0, _ | ⟨vd, _ | ⟨vt0, _ | ⟨vn, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ =>
      cases hs : (Own.pmodel H lc).asNat (.val vs0) with
      | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs]
      | some s =>
        cases hd : (Own.pmodel H lc).asArr (.val vd) with
        | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd]
        | some _ =>
          cases ht : (Own.pmodel H lc).asNat (.val vt0) with
          | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd, ht]
          | some t =>
            cases hn : (Own.pmodel H lc).asNat (.val vn) with
            | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha, hs, hd, ht, hn]
            | some n =>
              obtain ⟨fsa, hfsa, _⟩ := pmodel_asArr_some ha
              obtain ⟨fsd, hfsd, _⟩ := pmodel_asArr_some hd
              exact ⟨by simp [hfsa], by simp [hfsd], ⟨s, pmodel_asNat_natIn hs⟩,
                ⟨t, pmodel_asNat_natIn ht⟩, ⟨n, pmodel_asNat_natIn hn⟩⟩
  | toList =>
    rcases vs with _ | ⟨va, _ | ⟨_, _⟩⟩
    all_goals try trivial
    cases ha : (Own.pmodel H lc).asArr (.val va) with
    | none => exfalso; apply hne; simp [Src.ArrOp.eval, ha]
    | some _ => obtain ⟨fs, hfs, _⟩ := pmodel_asArr_some ha; simp [hfs]

theorem evalArr_nonStuck_opEval {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {op : Src.ArrOp} {vs : List Own.RVal}
    (h : Own.Plain.evalArr H op vs lc = .trap ∨ ∃ r, Own.Plain.evalArr H op vs lc = .ok r) :
    op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck := by
  intro hst
  unfold Own.Plain.evalArr at h
  rw [hst] at h
  rcases h with h1 | ⟨_, h2⟩
  · cases h1
  · cases h2

theorem arr_evalArgs_nth {ρo : Own.Env} {ρf : Fir.Env} {H : Own.Heap nc}
    {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    {i : Nat} {a : Fir.Arg} {v : Own.RVal}
    (ha : args[i]? = some a) (hv : vs[i]? = some v) :
    Own.evalArg ρo a = some v ∧ ∃ w', ws[i]? = some w' ∧ a.eval ρf = some w' ∧ Own.Proof.Den H v w' := by
  induction args generalizing vs ws i with
  | nil => simp at ha
  | cons a0 as ih =>
    cases ha0 : Own.evalArg ρo a0 with
    | none => simp [Own.evalArgs, ha0] at hvs
    | some v0 =>
      cases hvas : Own.evalArgs ρo as with
      | none => simp [Own.evalArgs, ha0, hvas] at hvs
      | some vs' =>
        simp only [Own.evalArgs, ha0, hvas, Option.some.injEq] at hvs; subst hvs
        cases hw0 : a0.eval ρf with
        | none => simp [Fir.evalArgs, hw0] at hws
        | some w0 =>
          cases hwas : Fir.evalArgs ρf as with
          | none => simp [Fir.evalArgs, hw0, hwas] at hws
          | some ws' =>
            simp only [Fir.evalArgs, hw0, hwas, Option.some.injEq] at hws; subst hws
            cases hds with
            | cons hd0 hds' =>
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv
                subst ha; subst hv
                exact ⟨ha0, w0, rfl, hw0, hd0⟩
              | succ j =>
                simp only [List.getElem?_cons_succ] at ha hv
                exact ih hvas hwas hds' ha hv

theorem arg_eval_valOk_of_envOk {cert : Fir.Shape.ShapeCert} {fs : Fir.Shape.FunShapes}
    {ρf : Fir.Env} (henv : Fir.Shape.EnvOk cert Fir.Shape.arrEnc fs ρf)
    {a : Fir.Arg} {w : Fir.Val} (ha : a.eval ρf = some w) :
    Fir.Shape.ValOk cert Fir.Shape.arrEnc (Fir.Shape.argShape fs a) w := by
  cases a with
  | var y => exact henv y w ha
  | lit l =>
    cases l with
    | nat n =>
      simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
      exact .natLt (Nat.lt_succ_self n)
    | str _ =>
      simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
      exact .any _
  | erased =>
    simp only [Fir.Arg.eval, Option.some.injEq] at ha; subst ha
    exact .irr

def arrExpectedParamWidths (k : ElemKind) (op : Src.ArrOp) : List (Option Src.Width) :=
  match k with
  | .boxed => []
  | .packed _ =>
    match op with
    | .empty | .size | .toLimbs | .ofLimbs => []
    | _ => (arrOpParamWidths k op).map (Option.map ArrayNative.x86ToSrcWidth)

theorem arrOp_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    {k : ElemKind} {op : Src.ArrOp} {callee : Nat}
    (hcid : ArrayNative.arrStaticOpId (layoutOf P) k op = some callee) :
    (arrRawTablesOf F P pairs).paramWidths callee 0 = arrExpectedParamWidths k op ∧
    (arrRawTablesOf F P pairs).retWidth callee =
      (arrOpRetWidth k op).map ArrayNative.x86ToSrcWidth := by
  have h := arrOp_abi_match F P pairs hcid
  cases k with
  | boxed => exact h
  | packed pw => cases op <;> exact h

theorem arrSetUniq_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (k : ElemKind) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayUniq.setUniqId (layoutOf P) k) 0 =
      arrExpectedParamWidths k .set ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayUniq.setUniqId (layoutOf P) k) =
      (arrOpRetWidth k .set).map ArrayNative.x86ToSrcWidth := by
  cases k with
  | boxed => exact arrSetUniq_abi_match F P pairs .boxed
  | packed pw => exact arrSetUniq_abi_match F P pairs (.packed pw)

/-- The count-free push wrapper's raw ABI is the packed `push`'s (lane D, D3). -/
theorem arrPushUniq_abi_expected (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (pw : X86.Width) :
    (arrRawTablesOf F P pairs).paramWidths (ArrayNative.pushUniqWrapId (layoutOf P) pw) 0 =
      arrExpectedParamWidths (.packed pw) .push ∧
    (arrRawTablesOf F P pairs).retWidth (ArrayNative.pushUniqWrapId (layoutOf P) pw) =
      (arrOpRetWidth (.packed pw) .push).map ArrayNative.x86ToSrcWidth := by
  have hge : P.base.size ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw := by
    simp [ArrayNative.pushUniqWrapId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]; omega
  rw [arrRawTablesOf_paramWidths_ge F P pairs hge, arrRawTablesOf_retWidth_ge F P pairs hge]
  have h1 : ¬ (ArrayNative.arrBase (layoutOf P) + 67 ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw ∧
      ArrayNative.pushUniqWrapId (layoutOf P) pw < ArrayNative.arrBase (layoutOf P) + 67 + 40) := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  have h2 : ArrayNative.arrBase (layoutOf P) + 122 ≤ ArrayNative.pushUniqWrapId (layoutOf P) pw ∧
      ArrayNative.pushUniqWrapId (layoutOf P) pw < ArrayNative.arrBase (layoutOf P) + 126 := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; cases pw <;> simp [ArrayNative.packedKindIndex]
  have h3 : ArrayNative.pushUniqWrapId (layoutOf P) pw - (ArrayNative.arrBase (layoutOf P) + 122) =
      ArrayNative.packedKindIndex pw := by
    simp only [ArrayNative.pushUniqWrapId, Lir.FunId]; omega
  constructor
  · simp only [ArrayNative.runtimeParamWidths]
    split
    · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · split
      · rw [h3]; cases pw <;> rfl
      · rename_i hc; exfalso; apply hc; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
  · simp only [ArrayNative.runtimeRetWidth]
    split
    · rename_i hc; exfalso; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact h1 hc
    · rfl

theorem width_size_le_of_ne {sw : Src.Width} (h : sw ≠ .w64) : sw.size ≤ 2 ^ 63 := by
  cases sw with
  | w64 => exact absurd rfl h
  | _ => decide

/-- **The operands at an array wrapper's raw positions**, in either heap mode: an operand at a
raw position of the wrapper's parameter widths `pws` holds a natural, and below a 64-bit
position it is a literal fitting the position's width. -/
theorem arr_prim_fitArgsN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H : Own.Heap nc} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    {ρo : Own.Env} {ρf : Fir.Env} {pws : List (Option Src.Width)}
    (henvOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) ρf)
    (harrPrim : Raw.arrPrimConsistent F L.cert (L.cert.fn f) x op args = true)
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (habi : pws = arrExpectedParamWidths (ArrayNative.arrOpKind L f x op args natCells) op)
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    ∀ i sw v, pws.getD i none = some sw → vs[i]? = some v →
      ∃ n, v.natIn H = some n ∧ (sw ≠ .w64 → v = .lit (.nat n) ∧ n < sw.size) := by
  intro i sw v hsw hv
  have hnonStuck := arr_eval_nonStuck_asNat hne
  have hlen : vs.length = args.length := Own.evalArgs_length ρo hvs
  cases hkk : ArrayNative.arrOpKind L f x op args natCells with
  | boxed =>
    rw [hkk] at habi
    simp only [arrExpectedParamWidths] at habi
    rw [habi] at hsw; simp at hsw
  | packed pw =>
    rw [hkk] at habi
    simp only [arrExpectedParamWidths] at habi
    cases op with
    | empty | size | toLimbs | ofLimbs =>
      rw [habi] at hsw; simp at hsw
    | pop | append | ofList | toList =>
      rw [habi] at hsw
      cases i <;> simp [arrOpParamWidths] at hsw
      all_goals rename_i j; cases j <;> simp at hsw
    | get =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        obtain ⟨_, n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
    | replicate =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      rw [hkx] at harrPrim
      rcases i with _ | _ | i'
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w1, _, hw1, hden1⟩ := arr_evalArgs_nth hvs hws hds (i := 1) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a1).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using harrPrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden1 (arg_eval_valOk_of_envOk henvOk hw1) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | set =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      have hka : Raw.ArrLayout.shapeArrKind (Fir.Shape.argShape (L.cert.fn f) a0) = .packed pw :=
        harrPrim.1.trans hkx
      have hlePrim := harrPrim.2; rw [hka] at hlePrim
      rcases i with _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, n, hn⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w2, _, hw2, hden2⟩ := arr_evalArgs_nth hvs hws hds (i := 2) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a2).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using hlePrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden2 (arg_eval_valOk_of_envOk henvOk hw2) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | push =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
      have hkx : L.arrKind f x = .packed pw := by
        simpa [ArrayNative.arrOpKind] using hkk
      simp only [Raw.ArrLayout.arrKind] at hkx
      have hka : Raw.ArrLayout.shapeArrKind (Fir.Shape.argShape (L.cert.fn f) a0) = .packed pw :=
        harrPrim.1.trans hkx
      have hlePrim := harrPrim.2; rw [hka] at hlePrim
      rcases i with _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, w1, _, hw1, hden1⟩ := arr_evalArgs_nth hvs hws hds (i := 1) rfl rfl
        have hle : (Fir.Shape.argShape (L.cert.fn f) a1).le
            (.natLt (ArrayNative.x86ToSrcWidth pw).size) = true := by
          cases pw <;> simpa [ArrayNative.x86ToSrcWidth] using hlePrim
        obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hden1 (arg_eval_valOk_of_envOk henvOk hw1) hle
        exact ⟨n, hn, fun hne => ⟨natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (width_size_le_of_ne hne)), hlt⟩⟩
      · simp [arrOpParamWidths] at hsw
    | extract =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, ⟨n, hn⟩, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, ⟨n, hn⟩⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
    | copySlice =>
      rw [habi] at hsw
      rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
        simp [Raw.arrPrimConsistent] at harrPrim
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
      rcases i with _ | _ | _ | _ | _ | i'
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, ⟨n, hn⟩, _, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw
      · simp only [arrOpParamWidths, List.map_cons, Option.map_some, ArrayNative.x86ToSrcWidth,
          List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, _, ⟨n, hn⟩, _⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp only [arrOpParamWidths, List.map_cons, List.map_nil, Option.map_some,
          ArrayNative.x86ToSrcWidth, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some, Option.some.injEq] at hsw
        subst hsw
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨_, _, _, _, ⟨n, hn⟩⟩ := hnonStuck
        exact ⟨n, hn, fun h => absurd rfl h⟩
      · simp [arrOpParamWidths] at hsw

private theorem arr_prim_fitArgs {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap} {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    {f x : Nat} {op : Src.ArrOp} {args : List Fir.Arg} {vs : List Own.RVal} {ws : List Fir.Val}
    {ρo : Own.Env} {ρf : Fir.Env} {callee : Nat}
    (henvOk : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc ((arrLayoutOf F).cert.fn f) ρf)
    (harrPrim : Raw.arrPrimConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f) x op args = true)
    (hvs : Own.evalArgs ρo args = some vs) (hws : Fir.evalArgs ρf args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (habi : (arrRawTablesOf F P pairs).paramWidths callee 0 =
      arrExpectedParamWidths (ArrayNative.arrOpKind (arrLayoutOf F) f x op args) op)
    (hne : op.eval (Own.pmodel H lc) (vs.map .val) ≠ .stuck) :
    ∀ i sw v, ((arrRawTablesOf F P pairs).paramWidths callee 0).getD i none = some sw →
      vs[i]? = some v → ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size) := by
  intro i sw v hsw hv
  obtain ⟨n, hn, hsmall⟩ :=
    arr_prim_fitArgsN henvOk harrPrim hvs hws hds habi hne i sw v hsw hv
  exact ⟨n, natIn_eq_lit_default hn, fun h => (hsmall h).2⟩

theorem liveArrKind_of_valRepOk_eq {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L) :
    ∀ {σ τ : Shape.Shape} {v : Own.RVal},
      (τ = .any ∨ ∃ e' len', τ = .arr e' len') →
      ValRepOk L.cert (arrRepModel H addresses mem) σ v →
      Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable L.cert) σ τ = true →
      Raw.ArrLayout.shapeArrKind σ = Raw.ArrLayout.shapeArrKind τ →
      ∀ {l : Nat}, v = .loc l → v.asArr H ≠ none →
      LiveArrKind addresses mem l (Raw.ArrLayout.shapeArrKind σ)
  | .arr e len, _, _, _, hrep, _, _, l, hv, _ =>
    ValRepOk_liveArrKind hready hHok hrep l hv
  | .any, _, _, _, .any hb, _, _, l, hv, hasArr
  | .irr, _, _, _, .irr hb, _, _, l, hv, hasArr
  | .nat, _, _, _, .nat hb, _, _, l, hv, hasArr
  | .natLt _, _, _, _, .natLt hb, _, _, l, hv, hasArr
  | .word _, _, _, _, .word hb, _, _, l, hv, hasArr
  | .enum _, _, _, _, .enum hb, _, _, l, hv, hasArr
  | .fn _ _, _, _, _, .fn hb, _, _, l, hv, hasArr =>
    ValRepOk_allBoxed_liveArrKind hready hHok hb l hv hasArr
  | .data d, _, _, _, .data _ _ hNoArr _ _, _, _, l, hv, hasArr => by
    exfalso; subst hv
    rw [Own.RVal.asArr_loc] at hasArr
    cases hc : H.cell? l with
    | none => simp [hc] at hasArr
    | some cell =>
      cases cell with
      | dead => simp [hc] at hasArr
      | live r m b =>
        simp only [hc] at hasArr
        split at hasArr
        · rename_i hkey
          obtain ⟨_, slot, _, _, _, hlc⟩ := hready.idle.live_slot hc
          cases hlc with
          | ctor hne _ _ => exact absurd hkey.1 hne
          | nat n hb _ _ hlc hnc =>
            subst hb hnc
            have hge := hlc.ge
            simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hkey
          | arr hctorEq _ _ _ _ _ _ _ => simp [arrRepModel, hc, hctorEq] at hNoArr
        · exact hasArr rfl
  | .inter a b, τ, v, hτ, .inter ha hb, hflow, hkEq, l, hv, hasArr => by
    have hkτ : Raw.ArrLayout.shapeArrKind τ = .boxed := hkEq.symm
    have hside : ∀ {s : Shape.Shape},
        ValRepOk L.cert (arrRepModel H addresses mem) s v →
        Fir.ShapeInfer.flowOkRep (Fir.ShapeInfer.allBoxedTable L.cert) s τ = true →
        Raw.ArrLayout.shapeArrKind s = .boxed := by
      intro s _ hfs
      cases s with
      | arr es _ =>
        rcases hτ with rfl | ⟨e', len', rfl⟩
        · simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true,
            beq_iff_eq] at hfs
          simp [Raw.ArrLayout.shapeArrKind, Raw.shapeElemKindToRt, hfs.1]
        · simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfs
          simpa [Raw.ArrLayout.shapeArrKind, hfs.1] using hkτ
      | _ => rfl
    simp only [Raw.ArrLayout.shapeArrKind] at hkEq ⊢
    simp only [Fir.ShapeInfer.flowOkRep, Bool.or_eq_true] at hflow
    rcases hflow with hfa | hfb
    · have hka := hside ha hfa
      rw [← hka]
      exact liveArrKind_of_valRepOk_eq hready hHok hparts hτ ha hfa (hka.trans hkτ.symm) hv hasArr
    · have hkb := hside hb hfb
      rw [← hkb]
      exact liveArrKind_of_valRepOk_eq hready hHok hparts hτ hb hfb (hkb.trans hkτ.symm) hv hasArr

theorem rhsOk_arr_dst_shape {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {op : Src.ArrOp} {args : List Fir.Arg}
    (h1 : op ≠ .size) (h2 : op ≠ .get) (h3 : op ≠ .toList) (h4 : op ≠ .ofLimbs) :
    ∀ {τ}, Fir.Shape.RhsOk F cert fs (.prim (.arr op) args) τ →
      τ = .any ∨ ∃ e len, τ = .arr e len := by
  have rec_s : ∀ {r τ}, Fir.Shape.RhsOk F cert fs r τ → r = .prim (.arr op) args →
      τ = .any ∨ ∃ e len, τ = .arr e len := by
    intro r τ hr hEq
    induction hr with
    | prim _ hprim =>
      cases hEq
      cases hprim with
      | natAny _ => cases op <;> simp [Fir.Shape.natPrimResult]
    | primBool hb _ _ _ _ _ => cases hEq; cases op <;> simp [Fir.Shape.isBoolPrim] at hb
    | primAny => cases hEq; exact .inl rfl
    | arr _ harr =>
      cases hEq
      cases harr with
      | empty | replicate | set | push | pop | append | extract | copySlice | toLimbs
      | arrAny _ _ _ _ =>
        exact .inr ⟨_, _, rfl⟩
      | sizeKnown | size => exact absurd rfl h1
      | get => exact absurd rfl h2
      | ofLimbs => exact absurd rfl h4
      | any => exact .inl rfl
    | arrOfList _ _ _ _ _ => cases hEq; exact .inr ⟨_, _, rfl⟩
    | arrToList _ _ _ _ _ => cases hEq; exact absurd rfl h3
    | @weaken _ _ τ' _ hle ih =>
      rcases ih hEq with rfl | ⟨e, len, rfl⟩
      · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
      · cases τ' with
        | any => exact .inl rfl
        | arr e' len' => exact .inr ⟨e', len', rfl⟩
        | _ => simp [Shape.Shape.le] at hle
    | _ => cases hEq
  intro τ hr; exact rec_s hr rfl

/-- **The shape facts of an array primitive's binding** at a layout `L`, in either heap mode: what
`arr_prim_fitArgsN`, `arr_prim_inputsKindOkN` and `arr_prim_resValRepOkN` read of the activation's
shape state (`ArrShapeState.toPrim` at `arrLayoutOf F`). -/
structure ArrPrimShape (F : Fir.Program) (L : Raw.ArrLayout) (H : Own.Heap nc)
    (addresses : AddressMap) (memory : X86.Memory) (f : Nat) (Γ : Ctx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (code : Own.Plain.Code) : Prop where
  codeOk : ∃ fs : Fir.Shape.FunShapes,
    FsRefines fs (L.cert.fn f) ∧ Fir.Shape.CodeOk F L.cert fs (Own.Plain.eraseCode code)
  codeFlows : Fir.ShapeInfer.codeFlowsData F L.cert
    (Fir.ShapeInfer.allBoxedTable L.cert) (L.cert.fn f) (Own.Plain.eraseCode code) = true
  arrCode : Raw.arrCodeConsistent F L.cert (L.cert.fn f) (Own.Plain.eraseCode code) = true
  envOk : Fir.Shape.EnvOk L.cert Fir.Shape.arrEnc (L.cert.fn f) sourceEnv
  envRepOk : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
    RawW.ValRepOk L.cert (arrRepModel H addresses memory) ((L.cert.fn f).var x) v

theorem ArrShapeState.toPrim {F : Fir.Program} {H : Own.Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {x : Fir.Var} {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    (h : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      (.bind x (.prim (.arr op) args) k)) :
    ArrPrimShape F (arrLayoutOf F) H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k) := by
  obtain ⟨fs, href, hco0, _⟩ := h.codeOk
  exact ⟨⟨fs, href, hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)⟩,
    h.codeFlows, h.arrCode, h.envOk, h.envRepOk⟩

theorem arrPrimShape_arg_valRepOk {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {code : Own.Plain.Code}
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv code)
    {a : Fir.Arg} {v : Own.RVal}
    (hev : Own.evalArg ownedEnv a = some v)
    (havail : ∀ y, a = .var y → Γ.avail y = true) :
    RawW.ValRepOk L.cert (arrRepModel H addresses mem) (Fir.Shape.argShape (L.cert.fn f) a) v := by
  cases a with
  | var y =>
    exact hshape.envRepOk y v (havail y rfl) hev
  | lit l =>
    cases l with
    | nat n =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .natLt (.atom rfl rfl)
    | str s =>
      simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
      exact .any (.atom rfl rfl)
  | erased =>
    simp only [Own.evalArg, Option.some.injEq] at hev; subst hev
    exact .irr (.atom rfl rfl)

/-- **The input arrays of an array primitive have the operation's static kind**, in either heap
mode. In the big-`Nat` mode an `ofList` into a packed 64-bit array reads a list whose certified
element shape is below `2^63` (`hofList`; the packed-store check gives it on the cells route), so
its elements are literals. -/
theorem arr_prim_inputsKindOkN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H : Own.Heap nc}
    {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    {vs : List Own.RVal} {ws : List Fir.Val}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L)
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs)
    (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hne : op.eval (Own.pmodel H (Fir.listCtors F.ctors F.known)) (vs.map .val) ≠ .stuck)
    (hofList : nc = true → ∀ a0, args = [a0] → ∀ d e,
      Fir.Shape.argShape (L.cert.fn f) a0 = .data d →
      Fir.Shape.listDataElem? F L.cert d = some e → L.arrKind f x = .packed .w64 →
      e.le (.natLt (2 ^ 63)) = true) :
    ArrInputsKindOk H (Fir.listCtors F.ctors F.known) addresses mem
      (ArrayNative.arrOpKind L f x op args natCells) op vs := by
  obtain ⟨fsA, href, hcodeOk⟩ := hshape.codeOk
  obtain ⟨hrhsOk, _⟩ := codeOk_bind_arr_inv hcodeOk
  have hdstArrBase : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      ((L.cert.fn f).var x) = .any ∨
        ∃ e n, ((L.cert.fn f).var x) = .arr e n := fun h1 h2 h3 h4 => by
    rcases rhsOk_arr_dst_shape h1 h2 h3 h4 hrhsOk with hAny | ⟨e, n, hArr⟩
    · exact .inl ((href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny)
    · exact .inr ⟨e, n, (href.var_arr_iff x e n).mp hArr⟩
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := hshape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnonStuck := arr_eval_nonStuck_asNat hne
  have hlen : vs.length = args.length := Own.evalArgs_length ownedEnv hvs
  have hargRep : ∀ i a v, args[i]? = some a → vs[i]? = some v →
      ValRepOk L.cert (arrRepModel H addresses mem)
        (Fir.Shape.argShape (L.cert.fn f) a) v := fun i a v ha hv => by
    have hev := (arr_evalArgs_nth hvs hws hds ha hv).1
    exact arrPrimShape_arg_valRepOk hshape hev (fun y hy => by
      subst hy; exact havail y (List.mem_of_getElem? ha))
  cases op with
  | empty | replicate | size | toLimbs | ofLimbs => trivial
  | get =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl0 := hflows.1; dsimp only at hfl0
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.argArrKind]
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | arr e len =>
      rw [hs0] at hr0
      exact ValRepOk_liveArrKind hready hHok hr0 l hv0
    | _ =>
      rw [hs0] at hfl0 hr0
      simp only [Bool.and_eq_true] at hfl0
      exact ValRepOk_allBoxed_liveArrKind hready hHok
        (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) l hv0 hnonStuck.1
  | toList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl0 := hflows.1; dsimp only at hfl0
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.argArrKind]
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | arr e len =>
      rw [hs0] at hr0
      exact ValRepOk_liveArrKind hready hHok hr0 l hv0
    | _ =>
      rw [hs0] at hfl0 hr0
      simp only [Bool.and_eq_true] at hfl0
      exact ValRepOk_allBoxed_liveArrKind hready hHok
        (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) l hv0 hnonStuck
  | set =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc.1]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1.2 hc.1 hv0 hnonStuck.1
  | push =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc.1]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1.2 hc.1 hv0 hnonStuck
  | pop =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1 hc hv0 hnonStuck
  | extract =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    intro l hv0
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    rw [← hc]
    exact liveArrKind_of_valRepOk_eq hready hHok hparts
      (hdstArrBase (by decide) (by decide) (by decide) (by decide)) hr0 hfl.1 hc hv0 hnonStuck.1
  | append =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hr1 := hargRep 1 a1 v1 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    have hdst := hdstArrBase (by decide) (by decide) (by decide) (by decide)
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    exact ⟨fun l hv0 => by
        rw [← hc.1]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr0 hfl.1.1.1 hc.1 hv0 hnonStuck.1,
      fun l hv1 => by
        rw [← hc.2]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr1 hfl.1.1.2 hc.2 hv1 hnonStuck.2⟩
  | copySlice =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    have hr0 := hargRep 0 a0 v0 rfl rfl
    have hr2 := hargRep 2 a2 v2 rfl rfl
    have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
    have hc := harrC.1
    have hdst := hdstArrBase (by decide) (by decide) (by decide) (by decide)
    simp only [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind]
    exact ⟨fun l hv0 => by
        rw [← hc.1]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr0 hfl.1.1.1 hc.1 hv0 hnonStuck.1,
      fun l hv2 => by
        rw [← hc.2]
        exact liveArrKind_of_valRepOk_eq hready hHok hparts hdst hr2 hfl.1.1.2 hc.2 hv2 hnonStuck.2.1⟩
  | ofList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    intro pw hpk fs hasL u hu
    have hc := harrC.1
    have hkx : Raw.ArrLayout.shapeArrKind ((L.cert.fn f).var x) = .packed pw := by
      simpa [ArrayNative.arrOpKind, Raw.ArrLayout.arrKind] using hpk
    rw [hkx] at hc; dsimp only at hc
    cases hs0 : Fir.Shape.argShape (L.cert.fn f) a0 with
    | data d =>
      rw [hs0] at hc; dsimp only at hc
      cases hle' : Fir.Shape.listDataElem? F L.cert d with
      | none => simp [hle'] at hc
      | some e =>
        rw [hle'] at hc; dsimp only at hc
        have hekRt : Raw.shapeElemKindToRt e.elemKind = .packed pw := beq_iff_eq.mp hc
        have hek := shapeElemKindToRt_packed_inv hekRt
        have heLe := elemKind_packed_le hek
        obtain ⟨nilC, consC, D, hlc, hD, _, hconsM⟩ := listDataElem?_parts hle'
        simp only [Own.pmodel, hlc, Own.PVal.asList] at hasL
        cases hal : v0.asList nilC consC H with
        | none => simp [hal] at hasL
        | some fs0 =>
          simp only [hal, Option.map_some, Option.some.injEq] at hasL
          have hfsEq : fs0 = fs := by
            have h1 := congrArg (List.map fun p => match p with | Own.PVal.val r => r | _ => .erased) hasL
            have hcomp : ((fun p => match p with | Own.PVal.val r => r | _ => .erased) ∘ Own.PVal.val) = id := rfl
            simpa [List.map_map, hcomp] using h1
          subst hfsEq
          obtain ⟨_, w0, _, hw0, hden0⟩ := arr_evalArgs_nth hvs hws hds (i := 0) rfl rfl
          have hw0Ok := arg_eval_valOk_of_envOk hshape.envOk hw0
          rw [hs0] at hw0Ok
          -- Extract `Den H u wu` and `ValOk cert arrEnc e wu` from `v0.asList = some fs0` + `ValOk (.data d)`!
          have hlistDenOk : ∀ (fuel : Nat) (vL : Own.RVal) (wL : Fir.Val) (xs : List Own.RVal),
              Own.RVal.asListAux nilC consC H fuel vL = some xs →
              Own.Proof.Den H vL wL →
              Fir.Shape.ValOk L.cert Fir.Shape.arrEnc (.data d) wL →
              ∀ y ∈ xs, ∃ wy, Own.Proof.Den H y wy ∧
                Fir.Shape.ValOk L.cert Fir.Shape.arrEnc e wy := by
            intro fuel
            induction fuel with
            | zero =>
              intro vL wL xs haux _ _ y hy
              cases vL with
              | ctor0 c => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hy
              | lit _ | loc _ | erased => simp [Own.RVal.asListAux] at haux
            | succ fuel ih =>
              intro vL wL xs haux hdL hwL y hy
              cases vL with
              | ctor0 c => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hy
              | lit _ | erased => simp [Own.RVal.asListAux] at haux
              | loc ℓ =>
                simp only [Own.RVal.asListAux] at haux
                cases hcl : H.cell? ℓ with
                | none => simp [hcl] at haux
                | some cell =>
                  cases cell with
                  | dead => simp [hcl] at haux
                  | live rc m bd =>
                    simp only [hcl] at haux
                    split at haux
                    · cases haux; cases hy
                    · split at haux
                      · rename_i hbc
                        have hbcEq : bd.ctor = consC := by simpa using hbc
                        rcases hbf : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
                        all_goals try simp [hbf] at haux
                        obtain ⟨rest, htl, rfl⟩ := haux
                        obtain ⟨r', m', b', hcl', hcase⟩ := Own.Proof.den_locN hdL
                        rw [hcl] at hcl'; cases hcl'
                        rcases hcase with ⟨_, _, rfl⟩ | ⟨_, ws', rfl, htlDen⟩
                        · cases hwL
                        rw [hbf] at htlDen
                        have htlF2 := Own.Proof.dens_of_toFirList (Nat.le_succ _) htlDen
                        cases hwL with
                        | data hD2 hmem2 hfs2 =>
                          rw [hD] at hD2; cases hD2
                          rw [hbcEq] at hmem2
                          have hflEq := hparts.checked.wf d D hD consC.key _ [e, .data d] hmem2 hconsM
                          subst hflEq
                          cases htlF2 with
                          | cons hhdD htlD =>
                            cases htlD with
                            | cons htlD2 hnilD =>
                              cases hnilD
                              cases hfs2 with
                              | cons hhdOk htlOk =>
                                cases htlOk with
                                | cons htlOk2 hnilOk =>
                                  rcases List.mem_cons.mp hy with rfl | hy'
                                  · exact ⟨_, hhdD, hhdOk⟩
                                  · exact ih tl _ rest htl htlD2 htlOk2 y hy'
                      · cases haux
          obtain ⟨wu, hdenU, hokU⟩ := hlistDenOk (H.size + 1) v0 w0 fs0 hal hden0 hw0Ok u hu
          obtain ⟨n, hn, hlt⟩ := valOk_natLt_natIn hdenU hokU heLe
          have hlit : u = .lit (.nat n) := by
            cases nc with
            | false => exact natIn_eq_lit_default hn
            | true =>
              cases pw with
              | w64 =>
                have hle63 := hofList rfl a0 rfl d e hs0 hle'
                  (by simpa [ArrayNative.arrOpKind] using hpk)
                obtain ⟨n', hn', hlt'⟩ := valOk_natLt_natIn hdenU hokU hle63
                rw [hn] at hn'; cases hn'
                exact natIn_lit_of_lt hn hlt'
              | _ =>
                exact natIn_lit_of_lt hn (Nat.lt_of_lt_of_le hlt (by
                  simp [ArrayNative.x86ToSrcWidth, Src.Width.size, Src.Width.bits]))
          subst hlit
          exact ⟨n, rfl, by cases pw <;> simpa [ArrayNative.x86ToSrcWidth, X86.Width.bits, Src.Width.bits, Src.Width.size] using hlt⟩
    | any | irr | nat | natLt _ | word _ | enum _ | fn _ _ | arr _ _ | inter _ _ =>
      simp [hs0] at hc

theorem arr_prim_resValRepOkN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H H' : Own.Heap nc}
    {addresses addrs' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    {vs : List Own.RVal} {ws : List Fir.Val} {res : Own.RVal} {logical : Fir.Val}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L)
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs)
    (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hnoArrCtor : !F.ctors.any (·.key == .arr) = true)
    (heval : Own.Plain.evalArr H op vs (Fir.listCtors F.ctors F.known) = .ok (res, H'))
    (hdenRes : Own.Proof.Den H' res logical)
    (hvalOk : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc
      ((L.cert.fn f).var x) logical)
    (hak : ArrKindsPreserved H H' addresses addrs' mem mem')
    (hlb : LiveBack H H')
    (hresKind : ArrResKindOk op (ArrayNative.arrOpKind L f x op args natCells) addrs' mem' res)
    (hofl : nc = true → op ≠ .ofLimbs) :
    ValRepOk L.cert (arrRepModel H' addrs' mem') ((L.cert.fn f).var x) res := by
  obtain ⟨fsA, href, hcodeOk⟩ := hshape.codeOk
  obtain ⟨hrhsOk, _⟩ := codeOk_bind_arr_inv hcodeOk
  have hdstArrBase : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      ((L.cert.fn f).var x) = .any ∨
        ∃ e n, ((L.cert.fn f).var x) = .arr e n := fun h1 h2 h3 h4 => by
    rcases rhsOk_arr_dst_shape h1 h2 h3 h4 hrhsOk with hAny | ⟨e, n, hArr⟩
    · exact .inl ((href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny)
    · exact .inr ⟨e, n, (href.var_arr_iff x e n).mp hArr⟩
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := hshape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  let cert := L.cert
  let fs := cert.fn f
  let tbl := Fir.ShapeInfer.allBoxedTable cert
  let dst := fs.var x
  let rep0 := arrRepModel H addresses mem
  let rep1 := arrRepModel H' addrs' mem'
  have hlen : vs.length = args.length := Own.evalArgs_length ownedEnv hvs
  have hArgOkLe : ∀ {fs' : Fir.Shape.FunShapes} {a : Fir.Arg} {σ : Shape.Shape}, Fir.Shape.ArgOk fs' a σ →
      (Fir.Shape.argShape fs' a).le σ = true := by
    intro fs' a σ ha
    cases ha with
    | var h | nat h | erased h => exact h
    | str => rfl
  have hCtorFieldsWf : ∀ {d : Nat} {D : Shape.DataDecl Key.CtorKey} {k : Key.CtorKey}
      {fl : List Shape.Shape}, cert.data? d = some D → (k, fl) ∈ D.ctors →
      Fir.Shape.ctorFields D k = some fl := by
    intro d D k fl hD hm
    unfold Fir.Shape.ctorFields
    cases hf : D.ctors.find? (·.1 == k) with
    | none => exfalso; have := List.find?_eq_none.mp hf (k, fl) hm; simp at this
    | some pr =>
      have hmPr := List.mem_of_find?_eq_some hf
      have hkPr : pr.1 = k := beq_iff_eq.mp (List.find?_some (p := fun (z : Key.CtorKey × List Shape.Shape) => z.1 == k) hf)
      have hEq := hparts.checked.wf d D hD k pr.2 fl (hkPr ▸ hmPr) hm
      simp [hEq]
  have hargRep0 : ∀ i a v, args[i]? = some a → vs[i]? = some v →
      ValRepOk cert rep0 (Fir.Shape.argShape fs a) v := fun i a v ha hv =>
    arrPrimShape_arg_valRepOk hshape (arr_evalArgs_nth hvs hws hds ha hv).1
      (fun y hy => by subst hy; exact havail y (List.mem_of_getElem? ha))
  -- Helper: preserve a `ValRepOk` element from `H` into `H'` once it denotes in `H'`
  have hpresElem : ∀ {σ : Shape.Shape} {u : Own.RVal},
      ValRepOk cert rep0 σ u → Own.Plain.Bounded H.size u → (∃ w, Own.Proof.Den H' u w) →
      ValRepOk cert rep1 σ u := fun h0 hb0 hd1 =>
    ValRepOk_preserve hready hHok hak hlb.2 h0 hd1 hb0
  have hpresBox : ∀ {u : Own.RVal},
      AllBoxed rep0 u → Own.Plain.Bounded H.size u → (∃ w, Own.Proof.Den H' u w) →
      AllBoxed rep1 u := fun h0 hb0 hd1 =>
    AllBoxed_preserve hready hHok hak hlb.2 hd1 hb0 h0
  -- Helper: `Bounded H.size` for any element inside an array argument `v ∈ vs`
  have hElemBnd : ∀ {a : Own.RVal} {xs : List Own.RVal},
      Own.Plain.Bounded H.size a → a.asArr H = some xs → ∀ u ∈ xs, Own.Plain.Bounded H.size u := by
    intro a xs hba has u hu
    cases a with
    | lit _ | erased => simp [rval_asArr_lit, rval_asArr_erased] at has
    | ctor0 _ =>
      rw [rval_asArr_ctor0] at has; split at has <;> cases has; cases hu
    | loc ℓ =>
      rw [Own.RVal.asArr_loc] at has
      cases hc : H.cell? ℓ with
      | none => simp [hc] at has
      | some cell =>
        cases cell with
        | dead => simp [hc] at has
        | live rc m bd =>
          simp only [hc] at has; split at has
          · simp only [Option.some.injEq] at has; subst has
            cases u with
            | lit _ | ctor0 _ | erased => trivial
            | loc ch =>
              have hlt := Own.Proof.cell?_some hc
              have := (hHok ℓ rc m bd hc).2.2.2.2 ch hu
              show ch < H.size; omega
          · cases has
  -- Helper: extract live array cell body of `res` when `placeArr H op vs us = .ok (res, H')`
  have hplaceArr : ∀ {us : List Own.RVal},
      Own.Plain.placeArr H op vs us = .ok (res, H') →
      (res = .ctor0 (Fir.arrInfo 0) ∧ us = []) ∨
      (∃ l r m bd, res = .loc l ∧ us ≠ [] ∧ H'.cell? l = some (.live r m bd) ∧
        bd.ctor = Fir.arrInfo bd.fields.length ∧ bd.fields = us ∧
        (∀ u ∈ us, ∃ w, Own.Proof.Den H' u w)) := by
    intro us hp
    cases us with
    | nil =>
      simp only [Own.Plain.placeArr] at hp
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at hp
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
        exact .inl ⟨hp.1.symm, rfl⟩
    | cons u0 us' =>
      have hlocCell : ∀ {l : Nat} {Hmid : Own.Heap nc} {dropVs : List Own.RVal},
          res = .loc l →
          Hmid.cell? l = some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) →
          Own.Rc.dropAll Hmid dropVs = some H' →
          ∃ r m bd, H'.cell? l = some (.live r m bd) ∧
            bd.ctor = Fir.arrInfo bd.fields.length ∧ bd.fields = u0 :: us' ∧
            (∀ u ∈ u0 :: us', ∃ w, Own.Proof.Den H' u w) := by
        intro l Hmid dropVs hresLoc hcellMid hdrop
        subst hresLoc
        obtain ⟨r, m, bd, ws', hc', htl⟩ := den_loc_fields hdenRes
        have hltMid : l < Hmid.size := Own.Proof.cell?_some hcellMid
        obtain ⟨r0, hc0⟩ := (LiveBack.of_dropAll Hmid dropVs hdrop).2 l r m bd hltMid hc'
        rw [hcellMid] at hc0; cases hc0
        have hmemDen : ∀ {as : List Own.RVal} {bs : List Fir.Val},
            Sem.Forall2 (Own.Proof.Den H') as bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H' u w := by
          intro as bs h
          induction h with
          | nil => intro _ hm; cases hm
          | cons hd _ ih =>
            intro u hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨_, hd⟩
            · exact ih u hm'
        exact ⟨r, .dyn, Own.Plain.arrBody (u0 :: us'), hc', rfl, rfl,
          hmemDen (Own.Proof.dens_of_toFirList (Nat.le_succ _) htl)⟩
      simp only [Own.Plain.placeArr] at hp
      cases hin : Own.Plain.inPlace H op vs with
      | some p =>
        simp only [hin, Own.Plain.placeInPlace] at hp
        cases hre : Own.Rc.reuseCell H p.1 (Own.Plain.arrBody (u0 :: us')) with
        | none => simp [hre] at hp
        | some q =>
          simp only [hre] at hp
          cases hd : Own.Rc.dropAll q.2 p.2 with
          | none => simp [hd, Sem.Result.ofOption] at hp
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            unfold Own.Rc.reuseCell at hre
            split at hre
            · cases hre
              have hcellMid : ((Own.Rc.setCell H p.1 .dead).alloc .rc (Own.Plain.arrBody (u0 :: us'))).2.cell?
                  (Own.Rc.setCell H p.1 .dead).size =
                  some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) := by
                simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc (Own.Rc.setCell H p.1 .dead) _
              obtain ⟨r, m, bd, hc', hct, hbf, hdenU⟩ := hlocCell rfl hcellMid hd
              exact .inr ⟨_, r, m, bd, rfl, List.cons_ne_nil _ _, hc', hct, hbf, hdenU⟩
            · cases hre
      | none =>
        simp only [hin, Own.Plain.placeCopy] at hp
        cases hi : Own.Plain.incList H (u0 :: us') with
        | none => simp [hi] at hp
        | some H₁ =>
          simp only [hi] at hp
          cases hd : Own.Rc.dropAll (H₁.alloc .rc (Own.Plain.arrBody (u0 :: us'))).2
              (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
          | none => simp [hd, Sem.Result.ofOption] at hp
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            have hcellMid : (H₁.alloc .rc (Own.Plain.arrBody (u0 :: us'))).2.cell? H₁.size =
                some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) := by
              simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ _
            obtain ⟨r, m, bd, hc', hct, hbf, hdenU⟩ := hlocCell rfl hcellMid hd
            exact .inr ⟨_, r, m, bd, rfl, List.cons_ne_nil _ _, hc', hct, hbf, hdenU⟩
  -- Helper: finish an array-returning op once `placeArr H op vs us = .ok (res, H')` and we know
  -- how every `u ∈ us` satisfies `ValRepOk cert rep1 e u` (if `dst = .arr e len`) or `AllBoxed rep1 u` (if `dst = .any`)!
  have hfinishArr : ∀ {us : List Own.RVal},
      Own.Plain.placeArr H op vs us = .ok (res, H') →
      (∀ l, res = .loc l → LiveArrKind addrs' mem' l (Raw.ArrLayout.shapeArrKind dst)) →
      (∀ e len, dst = .arr e len → ∀ u ∈ us, (∃ w, Own.Proof.Den H' u w) → ValRepOk cert rep1 e u) →
      (dst = .any → ∀ u ∈ us, (∃ w, Own.Proof.Den H' u w) → AllBoxed rep1 u) →
      (dst = .any ∨ ∃ e len, dst = .arr e len) →
      ValRepOk cert rep1 dst res := by
    intro us hp hkind helem hbox hdstShape
    rcases hplaceArr hp with ⟨rfl, rfl⟩ | ⟨l, r, m, bd, rfl, _, hc', hct, hbf, hdenU⟩
    · rcases hdstShape with hAny | ⟨e, len, hArr⟩
      · rw [hAny]
        exact .any (.arr (k := none) (xs := []) (by simp [rep1, arrRepModel])
          (fun _ h => by cases h) (fun _ h => nomatch h))
      · rw [hArr]
        exact .arr (k := none) (xs := []) (by simp [rep1, arrRepModel])
          (fun _ h => by cases h) (fun _ h => nomatch h)
    · have hkL := hkind l rfl
      have hcs := cellShapeElemKind_of_liveArrKind hkL
      have hasArr : rep1.asArr (.loc l) = some (some (cellShapeElemKind addrs' mem' l), bd.fields) := by
        simp [rep1, arrRepModel, hc', hct]
      rcases hdstShape with hAny | ⟨e, len, hArr⟩
      · rw [hAny] at hcs ⊢
        have hboxK : cellShapeElemKind addrs' mem' l = .boxed := by
          simpa [Raw.ArrLayout.shapeArrKind, rtElemKindToShape] using hcs
        exact .any (.arr hasArr (fun k' h => by cases h; exact hboxK)
          fun u hu => hbox hAny u (hbf ▸ hu) (hdenU u (hbf ▸ hu)))
      · rw [hArr] at hcs ⊢
        have heK : cellShapeElemKind addrs' mem' l = e.elemKind := by
          simpa [Raw.ArrLayout.shapeArrKind, rtElemKindToShape_inv] using hcs
        exact .arr hasArr (fun k' h => by cases h; exact heK)
          fun u hu => helem e len hArr u (hbf ▸ hu) (hdenU u (hbf ▸ hu))
  -- Helper: extract `ValRepOk cert rep0 e u` or `AllBoxed rep0 u` for elements of an input array `a`
  have hInArrElems : ∀ {a : Own.RVal} {xs : List Own.RVal} {σ : Shape.Shape},
      a.asArr H = some xs → ValRepOk cert rep0 σ a →
      (∀ e len, σ = .arr e len → ∀ u ∈ xs, ValRepOk cert rep0 e u) ∧
      (AllBoxed rep0 a → ∀ u ∈ xs, AllBoxed rep0 u) := by
    intro a xs σ hasA hrepA
    cases a with
    | lit _ | erased => simp [rval_asArr_lit, rval_asArr_erased] at hasA
    | ctor0 c =>
      rw [rval_asArr_ctor0] at hasA
      split at hasA
      · cases hasA; exact ⟨(fun _ _ _ _ hu => nomatch hu), (fun _ _ hu => nomatch hu)⟩
      · cases hasA
    | loc l =>
      rw [Own.RVal.asArr_loc] at hasA
      cases hc : H.cell? l with
      | none => simp [hc] at hasA
      | some cell =>
        cases cell with
        | dead => simp [hc] at hasA
        | live r m bd =>
          simp only [hc] at hasA; split at hasA
          · rename_i hkey
            simp only [Option.some.injEq] at hasA; subst hasA
            obtain ⟨_, slot, _, _, _, hlc⟩ := hready.idle.live_slot hc
            cases hlc with
            | ctor hne _ _ => exact absurd hkey.1 hne
            | nat n hb _ _ hlc hnc =>
              subst hb hnc
              have hge := hlc.ge
              simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hkey
            | arr hctorEq _ _ _ _ _ _ _ =>
              have hA' : rep0.asArr (.loc l) = some (some (cellShapeElemKind addresses mem l), bd.fields) := by
                simp [rep0, arrRepModel, hc, hctorEq]
              refine ⟨fun e len hσ u hu => ?_, fun hbox u hu => ?_⟩
              · subst hσ
                cases hrepA with
                | arr hA _ hElems => rw [hA'] at hA; cases hA; exact hElems u hu
              · cases hbox with
                | arr hA _ hElems => rw [hA'] at hA; cases hA; exact hElems u hu
                | ctor hNoA _ _ => rw [hA'] at hNoA; cases hNoA
                | atom hNoA _ => rw [hA'] at hNoA; cases hNoA
          · cases hasA
  -- Helper: shape of `dst` from `RhsOk` for any array-producing op (`op ≠ .size, .get, .toList, .ofLimbs`)
  have hdstArrShape : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      dst = .any ∨ ∃ e len, dst = .arr e len := hdstArrBase
  -- Now dispatch cleanly on all 12 `Src.ArrOp`s (the representation primitives have no wrapper)!
  cases op with
  | toLimbs =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some n =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, show (NatRep.limbsOf n).map (fun k => Own.PVal.val (.lit (.nat k))) =
        ((NatRep.limbsOf n).map (fun k => Own.RVal.lit (.nat k))).map .val by simp,
        pvals_map_val] at heval
      have hfl := hflows.1; dsimp only at hfl
      have hlimbRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .toLimbs) [a0] →
          ∀ e len, τ = .arr e len → ShapeLeRep (.natLt (2 ^ 64)) e := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr _ harr =>
          cases hEq
          cases harr with
          | toLimbs => intro e len hEq2; cases hEq2; exact ShapeLeRep.refl _
          | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact ShapeLeRep.to_any _
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e len hEq2; subst hEq2
          cases σ' with
          | arr e0 len0 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            exact ShapeLeRep.trans (ih hEq e0 len0 rfl) (ShapeLeRep.of_le hle.1)
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e len hdst u hu _
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        exact flowOkRep_sound_rep hparts.allBoxedOk
          (hlimbRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst)) hfl (.natLt (.atom rfl rfl))
      · intro _ u hu _
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu
        exact .atom rfl rfl
  | ofLimbs =>
    obtain rfl : nc = false := by
      cases nc with
      | false => rfl
      | true => exact absurd rfl (hofl rfl)
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some xs =>
      cases hl : Src.ArrOp.limbVals (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat xs with
      | none => simp [Src.ArrOp.eval, ha, hl] at heval
      | some ls =>
        simp only [Src.ArrOp.eval, ha, hl] at heval
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .ofLimbs).args [v0]) with
        | none => simp [hd, Own.pmodel, Sem.Result.ofOption] at heval
        | some H₁ =>
          simp only [hd, Option.map_some, Own.Plain.placeVal, Sem.Result.ofOption] at heval
          obtain ⟨rfl, -⟩ := heval
          have hfl := hflows.1; dsimp only at hfl
          have hnatRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ →
              r = .prim (.arr .ofLimbs) [a0] → ShapeLeRep .nat τ := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact ShapeLeRep.to_any _
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; exact ShapeLeRep.to_any _
            | arr _ harr =>
              cases hEq
              cases harr with
              | ofLimbs => exact ShapeLeRep.refl _
              | arrAny _ _ _ h4 => exact absurd rfl h4
              | any => exact ShapeLeRep.to_any _
            | @weaken _ σ' _ _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
            | _ => cases hEq
          have hle0 := hnatRule hrhsOk rfl
          have hnot : ∀ k, fsA.var x ≠ .natLt k := fun k h => by
            rw [h] at hle0; simp [ShapeLeRep] at hle0
          rw [href.var_eq_of_not_natLt x hnot] at hle0
          exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl (.nat (.atom rfl rfl))
  | empty =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some _ =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, Own.Plain.pvals] at heval
      exact hfinishArr heval
        (fun l hl => by
          rcases hplaceArr heval with ⟨h0, _⟩ | ⟨_, _, _, _, _, hne, _⟩
          · rw [h0] at hl; cases hl
          · exact absurd rfl hne)
        (fun _ _ _ _ hm => nomatch hm)
        (fun _ _ hm => nomatch hm) (hdstArrShape (by decide) (by decide) (by decide) (by decide))
  | size =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel] at heval
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .size).args [v0]) with
      | none => simp [hd, Sem.Result.ofOption] at heval
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption,
          Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        have hlogNat : logical = .lit (.nat ps.length) :=
          (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hdenRes : Fir.Val.lit (.nat ps.length) = logical).symm
        subst hlogNat
        exact valRepOk_of_lit_valOk hvalOk
  | get =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hi : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hi] at heval
      | some idx =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, ha, hi] at heval
        cases hget : (fs0.map Own.PVal.val)[idx]? with
        | none => simp [hget] at heval
        | some pv =>
          simp only [hget] at heval
          cases hget0 : fs0[idx]? with
          | none => simp [List.getElem?_map, hget0] at hget
          | some u =>
            simp only [List.getElem?_map, hget0, Option.map_some, Option.some.injEq] at hget; subst hget
            cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .get).args [v0, v1]) with
            | none => simp [hd, Sem.Result.ofOption] at heval
            | some H₁ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption,
                Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have huMem : u ∈ fs0 := List.mem_of_getElem? hget0
              have huBnd : Own.Plain.Bounded H.size u := hElemBnd (hbnd v0 (by simp)) hfs0 u huMem
              have hr0 := hargRep0 0 a0 v0 rfl rfl
              have hfl0 := hflows.1; dsimp only at hfl0
              -- Extract `e.le dst` from `hrhsOk` when `argShape fs a0 = .arr e _` (or `dst = .any` otherwise)
              have hgetRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .get) [a0, a1] →
                  τ = .any ∨ ∃ e len, Fir.Shape.argShape fsA a0 = .arr e len ∧ ShapeLeRep e τ := by
                intro r τ hr hEq
                induction hr with
                | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact .inl rfl
                | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
                | primAny => cases hEq; exact .inl rfl
                | arr hargsOk harr =>
                  cases hEq
                  cases harr with
                  | get =>
                    cases hargsOk with
                    | cons haOk _ =>
                      cases haOk with
                      | nat h | erased h => simp [Shape.Shape.le] at h
                      | @var y _ h =>
                        cases hsha : fsA.var y with
                        | arr e0 len0 =>
                          rw [hsha] at h
                          simp only [Shape.Shape.le, Bool.and_eq_true] at h
                          exact .inr ⟨e0, len0, by simp [Fir.Shape.argShape, hsha], ShapeLeRep.of_le h.1⟩
                        | _ => rw [hsha] at h; simp [Shape.Shape.le] at h
                  | arrAny _ hne _ => exact absurd rfl hne
                  | any => exact .inl rfl
                | @weaken _ _ τ' _ hle ih =>
                  rcases ih hEq with rfl | ⟨e0, len0, hsha, hle0⟩
                  · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                  · exact .inr ⟨e0, len0, hsha, ShapeLeRep.trans hle0 (ShapeLeRep.of_le hle)⟩
                | _ => cases hEq
              cases hs0 : Fir.Shape.argShape fs a0 with
              | arr e len =>
                rw [hs0] at hr0 hfl0
                have huRep0 := (hInArrElems hfs0 hr0).1 e len rfl u huMem
                have huRep1 := hpresElem huRep0 huBnd ⟨logical, hdenRes⟩
                have hle : ShapeLeRep e dst := by
                  rcases hgetRule hrhsOk rfl with hAny | ⟨e0, len0, hsha, hle0⟩
                  · have hAny0 : dst = .any :=
                      (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                    rw [hAny0]; exact ShapeLeRep.to_any e
                  · have hsha0 := (href.argShape_arr_iff a0 e0 len0).mp hsha
                    rw [hs0] at hsha0; cases hsha0
                    exact ShapeLeRep.trans hle0 (ShapeLeRep.of_le (href.var_le x))
                exact flowOkRep_sound_rep hparts.allBoxedOk hle hfl0 huRep1
              | _ =>
                rw [hs0] at hr0 hfl0
                simp only [Bool.and_eq_true] at hfl0
                have hbox0 := (hInArrElems hfs0 hr0).2 (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) u huMem
                have hbox1 := hpresBox hbox0 huBnd ⟨logical, hdenRes⟩
                rcases hgetRule hrhsOk rfl with hAny | ⟨e0, len0, hsha, _⟩
                · have hAny0 : ((L.cert.fn f).var x) = .any :=
                    (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                  rw [hAny0]; exact .any hbox1
                · have hsha0 := (href.argShape_arr_iff a0 e0 len0).mp hsha
                  rw [hs0] at hsha0; cases hsha0
  | replicate =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some n =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, show List.replicate n (Own.PVal.val v1) =
        (List.replicate n v1).map .val by simp, pvals_map_val] at heval
      have hr1 := hargRep0 1 a1 v1 rfl rfl
      have hb1 : Own.Plain.Bounded H.size v1 := hbnd v1 (by simp)
      have hfl := hflows.1; dsimp only at hfl
      have hrepRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .replicate) [a0, a1] →
          ∀ e len, τ = .arr e len → ShapeLeRep (Fir.Shape.argShape fsA a1) e := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | replicate hle =>
            intro e len hEq2; cases hEq2
            cases hargsOk with
            | cons _ hrest =>
              cases hrest with
              | cons ha1 _ =>
                cases ha1 with
                | var h | nat h | erased h => exact ShapeLeRep.trans (ShapeLeRep.of_le h) (ShapeLeRep.of_le hle)
                | str => exact ShapeLeRep.of_le hle
          | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact ShapeLeRep.to_any _
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e len hEq2; subst hEq2
          cases σ' with
          | arr e0 len0 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            exact ShapeLeRep.trans (ih hEq e0 len0 rfl) (ShapeLeRep.of_le hle.1)
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e len hdst u hu hdenU
        have rflU : u = v1 := List.eq_of_mem_replicate hu; subst rflU
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        exact href.flowOkRep_sound_rep hparts.allBoxedOk
          (hrepRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst)) hfl (hpresElem hr1 hb1 hdenU)
      · intro hdst u hu hdenU
        have rflU : u = v1 := List.eq_of_mem_replicate hu; subst rflU
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl; simp only [Bool.and_eq_true] at hfl
        exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.2 rfl (hpresElem hr1 hb1 hdenU)
  | set =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hi : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hi] at heval
      | some idx =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, ha, hi] at heval
        by_cases hlt : idx < (fs0.map Own.PVal.val).length
        · simp only [hlt, ↓reduceIte, Own.pmodel, show (fs0.map Own.PVal.val).set idx (.val v2) =
            (fs0.set idx v2).map .val by simp [List.map_set], pvals_map_val] at heval
          have hr0 := hargRep0 0 a0 v0 rfl rfl
          have hr2 := hargRep0 2 a2 v2 rfl rfl
          have hb0 := hbnd v0 (by simp)
          have hb2 := hbnd v2 (by simp)
          have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
          have hsetRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .set) [a0, a1, a2] →
              ∀ e' len', τ = .arr e' len' →
                e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                  ShapeLeRep e0 e' ∧ ShapeLeRep (Fir.Shape.argShape fsA a2) e') := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; intro _ _ h; cases h
            | arr hargsOk harr =>
              cases hEq
              cases harr with
              | set hleV =>
                intro e' len' hEq2; cases hEq2
                cases hargsOk with
                | cons ha0 h1 =>
                  cases h1 with
                  | cons _ h2 =>
                    cases h2 with
                    | cons ha2 _ =>
                      have h0 := hArgOkLe ha0
                      have h2' := hArgOkLe ha2
                      cases hsa : Fir.Shape.argShape fsA a0 with
                      | arr e0 len0 =>
                        rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                        exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.trans (ShapeLeRep.of_le h2') (ShapeLeRep.of_le hleV)⟩
                      | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
              | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
              | any => intro _ _ h; cases h
            | @weaken _ σ' _ _ hle ih =>
              intro e' len' hEq2; subst hEq2
              cases σ' with
              | arr e1 len1 =>
                simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1, h2⟩
                · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
              | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          refine hfinishArr heval
            (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
            ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
          · intro e' len' hdst u hu hdenU
            have huCase : u ∈ fs0 ∨ u = v2 := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              by_cases hji : j = idx
              · subst hji; right; simp [List.getElem_set_self]
              · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
            rcases hsetRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, hsaA, hle0, hle2⟩
            · -- `e' = .any`: flow from `sa` and `a2` to `.any` gives `AllBoxed`!
              dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hflSa : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs a0) (.arr .any len') = true := hfl.1.2
              have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hflSa (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              rcases huCase with hu0 | rfl
              · exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
              · cases hs0 : Fir.Shape.argShape fs a0 with
                | arr e0 _ =>
                  rw [hs0] at hfl hflSa
                  simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hflSa
                  exact valRepOk_flow2 hparts.allBoxedOk (ShapeLeRep.to_any _) hfl.1.1 hflSa.2 (hpresElem hr2 hb2 hdenU)
                | _ =>
                  rw [hs0] at hfl
                  exact .any (valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr2 hb2 hdenU))
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfl
              rcases huCase with hu0 | rfl
              · have huRep1 := hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
                exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2.2 huRep1
              · exact href.valRepOk_flow2 hparts.allBoxedOk hle2 hfl.1.1 hfl.1.2.2 (hpresElem hr2 hb2 hdenU)
          · intro hdst u hu hdenU
            have huCase : u ∈ fs0 ∨ u = v2 := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              by_cases hji : j = idx
              · subst hji; right; simp [List.getElem_set_self]
              · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.2 rfl hr0
            rcases huCase with hu0 | rfl
            · exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
            · cases hs0 : Fir.Shape.argShape fs a0 with
              | arr e0 _ =>
                rw [hs0] at hfl
                have hboxE0 : Fir.ShapeInfer.shapeAllBoxed tbl e0 = true := by
                  have h1 := hfl.1.2
                  simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h1
                  exact h1.1.2
                exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 hboxE0 (hpresElem hr2 hb2 hdenU)
              | _ =>
                rw [hs0] at hfl
                exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr2 hb2 hdenU)
        · simp only [hlt, ↓reduceIte] at heval; cases heval
  | push =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel, show fs0.map Own.PVal.val ++ [Own.PVal.val v1] =
        (fs0 ++ [v1]).map .val by simp, pvals_map_val] at heval
      have hr0 := hargRep0 0 a0 v0 rfl rfl
      have hr1 := hargRep0 1 a1 v1 rfl rfl
      have hb0 := hbnd v0 (by simp)
      have hb1 := hbnd v1 (by simp)
      have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
      have hpushRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .push) [a0, a1] →
          ∀ e' len', τ = .arr e' len' →
            e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
              ShapeLeRep e0 e' ∧ ShapeLeRep (Fir.Shape.argShape fsA a1) e') := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | push hleV =>
            intro e' len' hEq2; cases hEq2
            cases hargsOk with
            | cons ha0 h1 =>
              cases h1 with
              | cons ha1 _ =>
                have h0 := hArgOkLe ha0
                have h1' := hArgOkLe ha1
                cases hsa : Fir.Shape.argShape fsA a0 with
                | arr e0 len0 =>
                  rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                  exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.trans (ShapeLeRep.of_le h1') (ShapeLeRep.of_le hleV)⟩
                | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
          | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e' len' hEq2; subst hEq2
          cases σ' with
          | arr e1 len1 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1, h2⟩
            · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
            · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e' len' hdst u hu hdenU
        have huCase : u ∈ fs0 ∨ u = v1 := by simpa using hu
        rcases hpushRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
          rfl | ⟨e0, len0, hsaA, hle0, hle1⟩
        · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hflSa : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs a0) (.arr .any len') = true := hfl.1.2
          have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hflSa (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
          rcases huCase with hu0 | rfl
          · exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
          · cases hs0 : Fir.Shape.argShape fs a0 with
            | arr e0 _ =>
              rw [hs0] at hfl hflSa
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hflSa
              exact valRepOk_flow2 hparts.allBoxedOk (ShapeLeRep.to_any _) hfl.1.1 hflSa.2 (hpresElem hr1 hb1 hdenU)
            | _ =>
              rw [hs0] at hfl
              exact .any (valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr1 hb1 hdenU))
        · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
          dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
          simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfl
          rcases huCase with hu0 | rfl
          · have huRep1 := hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
            exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2.2 huRep1
          · exact href.valRepOk_flow2 hparts.allBoxedOk hle1 hfl.1.1 hfl.1.2.2 (hpresElem hr1 hb1 hdenU)
      · intro hdst u hu hdenU
        have huCase : u ∈ fs0 ∨ u = v1 := by simpa using hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.2 rfl hr0
        rcases huCase with hu0 | rfl
        · exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
        · cases hs0 : Fir.Shape.argShape fs a0 with
          | arr e0 _ =>
            rw [hs0] at hfl
            have hboxE0 : Fir.ShapeInfer.shapeAllBoxed tbl e0 = true := by
              have h1 := hfl.1.2
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h1
              exact h1.1.2
            exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 hboxE0 (hpresElem hr1 hb1 hdenU)
          | _ =>
            rw [hs0] at hfl
            exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr1 hb1 hdenU)
  | pop =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel, show (fs0.map Own.PVal.val).dropLast =
        fs0.dropLast.map .val by simp [List.map_dropLast], pvals_map_val] at heval
      have hr0 := hargRep0 0 a0 v0 rfl rfl
      have hb0 := hbnd v0 (by simp)
      have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
      have hpopRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .pop) [a0] →
          ∀ e' len', τ = .arr e' len' →
            e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧ ShapeLeRep e0 e') := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | pop =>
            intro e' len' hEq2; cases hEq2
            cases hargsOk with
            | cons ha0 _ =>
              have h0 := hArgOkLe ha0
              cases hsa : Fir.Shape.argShape fsA a0 with
              | arr e0 len0 =>
                rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1⟩
              | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
          | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e' len' hEq2; subst hEq2
          cases σ' with
          | arr e1 len1 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1⟩
            · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
            · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e' len' hdst u hu hdenU
        have hu0 : u ∈ fs0 := List.dropLast_subset fs0 hu
        rcases hpopRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
          rfl | ⟨e0, len0, hsaA, hle0⟩
        · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
          exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
        · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
          dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
          simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
          exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2
            (hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
      · intro hdst u hu hdenU
        have hu0 : u ∈ fs0 := List.dropLast_subset fs0 hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 rfl hr0
        exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
  | extract =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hs : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hs] at heval
      | some s0 =>
        cases ht : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v2) with
        | none => simp [Src.ArrOp.eval, ha, hs, ht] at heval
        | some t0 =>
          obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
          have hexMap : Src.ArraySpec.extractList (fs0.map Own.PVal.val) s0 t0 =
              (Src.ArraySpec.extractList fs0 s0 t0).map .val := by
            simp [Src.ArraySpec.extractList, List.map_drop, List.map_take]
          simp only [Src.ArrOp.eval, ha, hs, ht] at heval
          simp only [Own.pmodel, hexMap, pvals_map_val] at heval
          have hr0 := hargRep0 0 a0 v0 rfl rfl
          have hb0 := hbnd v0 (by simp)
          have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
          have hexRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .extract) [a0, a1, a2] →
              ∀ e' len', τ = .arr e' len' →
                e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧ ShapeLeRep e0 e') := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; intro _ _ h; cases h
            | arr hargsOk harr =>
              cases hEq
              cases harr with
              | extract =>
                intro e' len' hEq2; cases hEq2
                cases hargsOk with
                | cons ha0 _ =>
                  have h0 := hArgOkLe ha0
                  cases hsa : Fir.Shape.argShape fsA a0 with
                  | arr e0 len0 =>
                    rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                    exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1⟩
                  | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
              | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
              | any => intro _ _ h; cases h
            | @weaken _ σ' _ _ hle ih =>
              intro e' len' hEq2; subst hEq2
              cases σ' with
              | arr e1 len1 =>
                simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1⟩
                · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
              | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          refine hfinishArr heval
            (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
            ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
          · intro e' len' hdst u hu hdenU
            have hu0 : u ∈ fs0 := Fir.Proof.Shape.mem_extractList hu
            rcases hexRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, hsaA, hle0⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2
                (hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
          · intro hdst u hu hdenU
            have hu0 : u ∈ fs0 := Fir.Proof.Shape.mem_extractList hu
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 rfl hr0
            exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
  | append =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some psa =>
      cases hb : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hb] at heval
      | some psb =>
        obtain ⟨fsa, hfsa, rfl⟩ := pmodel_asArr_some ha
        obtain ⟨fsb, hfsb, rfl⟩ := pmodel_asArr_some hb
        simp only [Src.ArrOp.eval, ha, hb] at heval
        simp only [Own.pmodel, show fsa.map Own.PVal.val ++ fsb.map Own.PVal.val =
          (fsa ++ fsb).map .val by simp, pvals_map_val] at heval
        have hr0 := hargRep0 0 a0 v0 rfl rfl
        have hr1 := hargRep0 1 a1 v1 rfl rfl
        have hb0 := hbnd v0 (by simp)
        have hb1 := hbnd v1 (by simp)
        have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
        have happRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .append) [a0, a1] →
            ∀ e' len', τ = .arr e' len' →
              e' = .any ∨ (∃ e0 len0 e1 len1, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                Fir.Shape.argShape fsA a1 = .arr e1 len1 ∧ ShapeLeRep e0 e' ∧ ShapeLeRep e1 e') := by
          intro r τ hr hEq
          induction hr with
          | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
          | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
          | primAny => cases hEq; intro _ _ h; cases h
          | arr hargsOk harr =>
            cases hEq
            cases harr with
            | append =>
              intro e' len' hEq2; cases hEq2
              cases hargsOk with
              | cons ha0 h1 =>
                cases h1 with
                | cons ha1 _ =>
                  have h0 := hArgOkLe ha0
                  have h1' := hArgOkLe ha1
                  cases hsa : Fir.Shape.argShape fsA a0 with
                  | arr e0 len0 =>
                    cases hsb : Fir.Shape.argShape fsA a1 with
                    | arr e1 len1 =>
                      rw [hsa] at h0; rw [hsb] at h1'
                      simp only [Shape.Shape.le, Bool.and_eq_true] at h0 h1'
                      exact .inr ⟨e0, len0, e1, len1, rfl, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.of_le h1'.1⟩
                    | _ => rw [hsb] at h1'; simp [Shape.Shape.le] at h1'
                  | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
            | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
            | any => intro _ _ h; cases h
          | @weaken _ σ' _ _ hle ih =>
            intro e' len' hEq2; subst hEq2
            cases σ' with
            | arr em lenm =>
              simp only [Shape.Shape.le, Bool.and_eq_true] at hle
              rcases ih hEq em lenm rfl with rfl | ⟨e0, len0, e1, len1, hsa, hsb, h0, h1⟩
              · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · exact .inr ⟨e0, len0, e1, len1, hsa, hsb, ShapeLeRep.trans h0 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
            | _ => simp [Shape.Shape.le] at hle
          | _ => cases hEq
        refine hfinishArr heval
          (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
          ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
        · intro e' len' hdst u hu hdenU
          rcases List.mem_append.mp hu with hua | hub
          · rcases happRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, _, _, hsaA, _, hle0, _⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              exact .any (hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU)
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.1.1.2
                (hpresElem ((hInArrElems hfsa hr0).1 e0 len0 hsa u hua) (hElemBnd hb0 hfsa u hua) hdenU)
          · rcases happRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨_, _, e1, len1, _, hsbA, _, hle1⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr1
              exact .any (hpresBox ((hInArrElems hfsb hr1).2 hboxB u hub) (hElemBnd hb1 hfsb u hub) hdenU)
            · have hsb := (href.argShape_arr_iff a1 e1 len1).mp hsbA
              dsimp only [dst, fs, cert] at hdst; rw [hsb, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle1 hfl.1.1.2.2
                (hpresElem ((hInArrElems hfsb hr1).1 e1 len1 hsb u hub) (hElemBnd hb1 hfsb u hub) hdenU)
        · intro hdst u hu hdenU
          dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          rcases List.mem_append.mp hu with hua | hub
          · have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 rfl hr0
            exact hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU
          · have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 rfl hr1
            exact hpresBox ((hInArrElems hfsb hr1).2 hboxB u hub) (hElemBnd hb1 hfsb u hub) hdenU
  | copySlice =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some psa =>
      cases hs : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hs] at heval
      | some s0 =>
        cases hb : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v2) with
        | none => simp [Src.ArrOp.eval, ha, hs, hb] at heval
        | some psb =>
          cases ht : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v3) with
          | none => simp [Src.ArrOp.eval, ha, hs, hb, ht] at heval
          | some t0 =>
            cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v4) with
            | none => simp [Src.ArrOp.eval, ha, hs, hb, ht, hn] at heval
            | some n0 =>
              obtain ⟨fsa, hfsa, rfl⟩ := pmodel_asArr_some ha
              obtain ⟨fsb, hfsb, rfl⟩ := pmodel_asArr_some hb
              have hcsMap : Src.ArraySpec.copySliceList (fsa.map Own.PVal.val) s0 (fsb.map Own.PVal.val) t0 n0 =
                  (Src.ArraySpec.copySliceList fsa s0 fsb t0 n0).map .val := by
                simp [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList,
                  List.map_drop, List.map_take, List.map_append]
              simp only [Src.ArrOp.eval, ha, hs, hb, ht, hn] at heval
              simp only [Own.pmodel, hcsMap, pvals_map_val] at heval
              have hr0 := hargRep0 0 a0 v0 rfl rfl
              have hr2 := hargRep0 2 a2 v2 rfl rfl
              have hb0 := hbnd v0 (by simp)
              have hb2 := hbnd v2 (by simp)
              have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
              have hcsRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .copySlice) [a0, a1, a2, a3, a4] →
                  ∀ e' len', τ = .arr e' len' →
                    e' = .any ∨ (∃ e0 len0 e2 len2, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                      Fir.Shape.argShape fsA a2 = .arr e2 len2 ∧ ShapeLeRep e0 e' ∧ ShapeLeRep e2 e') := by
                intro r τ hr hEq
                induction hr with
                | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
                | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
                | primAny => cases hEq; intro _ _ h; cases h
                | arr hargsOk harr =>
                  cases hEq
                  cases harr with
                  | copySlice =>
                    intro e' len' hEq2; cases hEq2
                    cases hargsOk with
                    | cons ha0 h1 =>
                      cases h1 with
                      | cons _ h2 =>
                        cases h2 with
                        | cons ha2 _ =>
                          have h0 := hArgOkLe ha0
                          have h2' := hArgOkLe ha2
                          cases hsa : Fir.Shape.argShape fsA a0 with
                          | arr e0 len0 =>
                            cases hsb : Fir.Shape.argShape fsA a2 with
                            | arr e2 len2 =>
                              rw [hsa] at h0; rw [hsb] at h2'
                              simp only [Shape.Shape.le, Bool.and_eq_true] at h0 h2'
                              exact .inr ⟨e0, len0, e2, len2, rfl, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.of_le h2'.1⟩
                            | _ => rw [hsb] at h2'; simp [Shape.Shape.le] at h2'
                          | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
                  | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
                  | any => intro _ _ h; cases h
                | @weaken _ σ' _ _ hle ih =>
                  intro e' len' hEq2; subst hEq2
                  cases σ' with
                  | arr em lenm =>
                    simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                    rcases ih hEq em lenm rfl with rfl | ⟨e0, len0, e2, len2, hsa, hsb, h0, h2⟩
                    · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                    · exact .inr ⟨e0, len0, e2, len2, hsa, hsb, ShapeLeRep.trans h0 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
                  | _ => simp [Shape.Shape.le] at hle
                | _ => cases hEq
              refine hfinishArr heval
                (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
                ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
              · intro e' len' hdst u hu hdenU
                rcases Fir.Proof.Shape.mem_copySliceList hu with hua | hub
                · rcases hcsRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
                    rfl | ⟨e0, len0, _, _, hsaA, _, hle0, _⟩
                  · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                    have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
                    exact .any (hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU)
                  · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
                    dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
                    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
                    exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.1.1.2
                      (hpresElem ((hInArrElems hfsa hr0).1 e0 len0 hsa u hua) (hElemBnd hb0 hfsa u hua) hdenU)
                · rcases hcsRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
                    rfl | ⟨_, _, e2, len2, _, hsbA, _, hle2⟩
                  · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                    have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr2
                    exact .any (hpresBox ((hInArrElems hfsb hr2).2 hboxB u hub) (hElemBnd hb2 hfsb u hub) hdenU)
                  · have hsb := (href.argShape_arr_iff a2 e2 len2).mp hsbA
                    dsimp only [dst, fs, cert] at hdst; rw [hsb, hdst] at hfl
                    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
                    exact flowOkRep_sound_rep hparts.allBoxedOk hle2 hfl.1.1.2.2
                      (hpresElem ((hInArrElems hfsb hr2).1 e2 len2 hsb u hub) (hElemBnd hb2 hfsb u hub) hdenU)
              · intro hdst u hu hdenU
                dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                rcases Fir.Proof.Shape.mem_copySliceList hu with hua | hub
                · have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 rfl hr0
                  exact hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU
                · have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 rfl hr2
                  exact hpresBox ((hInArrElems hfsb hr2).2 hboxB u hub) (hElemBnd hb2 hfsb u hub) hdenU
  | ofList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hlc : Fir.listCtors F.ctors F.known with
    | none => simp [Src.ArrOp.eval, Own.pmodel, hlc] at heval
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      simp only [Src.ArrOp.eval, Own.pmodel, hlc, Own.PVal.asList] at heval
      cases hal : v0.asList nilC consC H with
      | none => simp [hal] at heval
      | some fs0 =>
        simp only [hal, Option.map_some, pvals_map_val] at heval
        have hconsNeArr : consC.key ≠ .arr := by
          intro hEq
          have hof := (Fir.listCtors_spec hlc).2.2.2.2.2
          unfold Fir.CtorInfo.ofKey at hof
          cases hf : F.ctors.find? (·.key == consC.key) with
          | none => simp [hf] at hof
          | some c' =>
            have hmem := List.mem_of_find?_eq_some hf
            have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == consC.key) hf
            rw [hEq] at hbeq
            have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
            simp [hany] at hnoArrCtor
        have hListElemBnd : ∀ (fuel : Nat) (vL : Own.RVal) (xs : List Own.RVal),
            Own.RVal.asListAux nilC consC H fuel vL = some xs →
            ∀ u ∈ xs, Own.Plain.Bounded H.size u := by
          intro fuel
          induction fuel with
          | zero =>
            intro vL xs haux u hu
            cases vL with
            | ctor0 _ => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hu
            | lit _ | loc _ | erased => simp [Own.RVal.asListAux] at haux
          | succ fuel ih =>
            intro vL xs haux u hu
            cases vL with
            | lit _ | erased => simp [Own.RVal.asListAux] at haux
            | ctor0 _ => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hu
            | loc ℓ =>
              simp only [Own.RVal.asListAux] at haux
              cases hcl : H.cell? ℓ with
              | none => simp [hcl] at haux
              | some cell =>
                cases cell with
                | dead => simp [hcl] at haux
                | live rc m bd =>
                  simp only [hcl] at haux; split at haux
                  · cases haux; cases hu
                  · split at haux
                    · rcases hbf : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
                      all_goals try (rw [hbf] at haux; simp at haux)
                      obtain ⟨rest, htl, rfl⟩ := haux
                      rcases List.mem_cons.mp hu with rfl | hu'
                      · cases u with
                        | lit _ | ctor0 _ | erased => trivial
                        | loc ch =>
                          have hlt := Own.Proof.cell?_some hcl
                          have := (hHok ℓ rc m bd hcl).2.2.2.2 ch (by simp [hbf])
                          show ch < H.size; omega
                      · exact ih tl rest htl u hu'
                    · cases haux
        have hr0 := hargRep0 0 a0 v0 rfl rfl
        have hfl := hflows.1; dsimp only at hfl
        have hofRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .ofList) [a0] →
            ∀ e len, τ = .arr e len →
              e = .any ∨ (∃ d e', Fir.Shape.argShape fsA a0 = .data d ∧
                Fir.Shape.listDataElem? F cert d = some e' ∧ ShapeLeRep e' e) := by
          intro r τ hr hEq
          induction hr with
          | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
          | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
          | primAny => cases hEq; intro _ _ h; cases h
          | arr _ harr =>
            cases hEq
            cases harr with
            | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact .inl rfl
            | any => intro _ _ h; cases h
          | @arrOfList _ d0 D0 nilC0 consC0 e0 ha0 hlc' hD' hnilM hconsM =>
            cases hEq
            intro e len hEq2; cases hEq2
            have hleA := hArgOkLe ha0
            cases hsa : Fir.Shape.argShape fsA a0 with
            | data d' =>
              rw [hsa] at hleA
              have hdEq : d' = d0 := by simpa [Shape.Shape.le] using hleA
              subst hdEq
              rw [hlc] at hlc'; cases hlc'
              have hnilF := hCtorFieldsWf hD' hnilM
              have hconsF := hCtorFieldsWf hD' hconsM
              have hlde : Fir.Shape.listDataElem? F cert d' = some e0 := by
                simp [Fir.Shape.listDataElem?, hlc, hD', hnilF, hconsF]
              exact .inr ⟨d', e0, rfl, hlde, ShapeLeRep.refl e0⟩
            | _ => rw [hsa] at hleA; simp [Shape.Shape.le] at hleA
          | @weaken _ σ' _ _ hle ih =>
            intro e len hEq2; subst hEq2
            cases σ' with
            | arr em lenm =>
              simp only [Shape.Shape.le, Bool.and_eq_true] at hle
              rcases ih hEq em lenm rfl with rfl | ⟨d, e', hsa, hlde, hle'⟩
              · cases e <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · exact .inr ⟨d, e', hsa, hlde, ShapeLeRep.trans hle' (ShapeLeRep.of_le hle.1)⟩
            | _ => simp [Shape.Shape.le] at hle
          | _ => cases hEq
        refine hfinishArr heval
          (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
          ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
        · intro e len hdst u hu hdenU
          have huBnd := hListElemBnd (H.size + 1) v0 fs0 hal u hu
          rcases hofRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst) with
            rfl | ⟨d, e', hsaA, hlde, hle'⟩
          · -- `e = .any`: `v0` is `AllBoxed` (or typed list whose elements flow to `.any`)!
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            cases hsa : Fir.Shape.argShape fs a0 with
            | data d =>
              rw [hsa] at hr0 hfl; dsimp only at hfl
              cases hlde : Fir.Shape.listDataElem? F L.cert d with
              | none =>
                rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
                have hboxL := valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.2
                exact .any (hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU)
              | some e' =>
                rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
                obtain ⟨nilC', consC', D, hlc', hD, _, hconsM⟩ := listDataElem?_parts hlde
                rw [hlc] at hlc'; cases hlc'
                have hu0 := list_elems_valRepOk hparts.checked.wf hD hconsM hconsNeArr (H.size + 1) v0 fs0 hal hr0 u hu
                exact flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.to_any e') hfl.2 (hpresElem hu0 huBnd hdenU)
            | _ =>
              rw [hsa] at hr0 hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
              have hboxL := valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.2
              exact .any (hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU)
          · have hsa := (href.argShape_data_iff a0 d).mp hsaA
            dsimp only [dst, fs, cert] at hdst hlde; rw [hsa, hdst] at hfl; dsimp only at hfl
            rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
            rw [hsa] at hr0
            obtain ⟨nilC', consC', D, hlc', hD, _, hconsM⟩ := listDataElem?_parts hlde
            rw [hlc] at hlc'; cases hlc'
            have hu0 := list_elems_valRepOk hparts.checked.wf hD hconsM hconsNeArr (H.size + 1) v0 fs0 hal hr0 u hu
            exact flowOkRep_sound_rep hparts.allBoxedOk hle' hfl.2 (hpresElem hu0 huBnd hdenU)
        · intro hdst u hu hdenU
          have huBnd := hListElemBnd (H.size + 1) v0 fs0 hal u hu
          dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hboxL : AllBoxed rep0 v0 := by
            cases hsa : Fir.Shape.argShape fs a0 <;> rw [hsa] at hr0 hfl <;>
              dsimp only at hfl <;> simp only [Bool.and_eq_true] at hfl <;>
              exact valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.1
          exact hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU
  | toList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hlc : Fir.listCtors F.ctors F.known with
    | none =>
      simp only [Src.ArrOp.eval, hlc] at heval
      cases ha : (Own.pmodel H none).asArr (.val v0) with
      | none => simp [ha] at heval
      | some ps =>
        simp only [ha] at heval
        simp only [Own.pmodel] at heval
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .toList).args [v0]) with
        | none => simp [hd, Sem.Result.ofOption] at heval
        | some H₁ =>
          simp only [hd, Option.map_some, Sem.Result.ofOption,
            Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have hlogE : logical = .erased :=
            (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hdenRes : Fir.Val.erased = logical).symm
          subst hlogE
          have hvalErased : ∀ {σ}, Fir.Shape.ValOk L.cert Fir.Shape.arrEnc σ .erased →
              ValRepOk L.cert (arrRepModel H₁ addrs' mem') σ .erased := by
            intro σ hok
            induction σ with
            | any => exact .any (.atom (by simp [arrRepModel]) (by simp [arrRepModel]))
            | irr => exact .irr (.atom (by simp [arrRepModel]) (by simp [arrRepModel]))
            | inter a b iha ihb => cases hok with | inter ha hb => exact .inter (iha ha) (ihb hb)
            | arr _ _ => cases hok with | arr hA _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at hA
            | _ => cases hok
          exact hvalErased hvalOk
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      cases ha : (Own.pmodel H (some (nilC, consC))).asArr (.val v0) with
      | none => simp [Src.ArrOp.eval, hlc, ha] at heval
      | some ps =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, hlc, ha] at heval
        simp only [Own.pmodel, pvals_map_val] at heval
        cases halloc : Own.Plain.allocList nilC consC H fs0 with
        | none => simp [halloc] at heval
        | some pr =>
          simp only [halloc] at heval
          cases hdrop : Own.Rc.dropAll pr.2 (Own.Plain.consumedVals (Own.Plain.arrSig .toList).args [v0]) with
          | none => simp [hdrop, Sem.Result.ofOption] at heval
          | some H₂ =>
            simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            -- `toList` does not consume `v0` (`arrSig .toList = read`), so `H₂ = pr.2`!
            have hdropEq : H₂ = pr.2 := by simpa [Own.Plain.consumedVals, Own.Plain.arrSig, Own.Rc.dropAll] using hdrop.symm
            subst hdropEq
            have hnilNeArr : nilC.key ≠ .arr := by
              intro hEq
              have hof := (Fir.listCtors_spec hlc).2.2.2.2.1
              unfold Fir.CtorInfo.ofKey at hof
              cases hf : F.ctors.find? (·.key == nilC.key) with
              | none => simp [hf] at hof
              | some c' =>
                have hmem := List.mem_of_find?_eq_some hf
                have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == nilC.key) hf
                rw [hEq] at hbeq
                have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
                simp [hany] at hnoArrCtor
            have hconsNeArr : consC.key ≠ .arr := by
              intro hEq
              have hof := (Fir.listCtors_spec hlc).2.2.2.2.2
              unfold Fir.CtorInfo.ofKey at hof
              cases hf : F.ctors.find? (·.key == consC.key) with
              | none => simp [hf] at hof
              | some c' =>
                have hmem := List.mem_of_find?_eq_some hf
                have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == consC.key) hf
                rw [hEq] at hbeq
                have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
                simp [hany] at hnoArrCtor
            have hnilNe0 : nilC ≠ Fir.arrInfo 0 := fun h => hnilNeArr (by rw [h]; rfl)
            have hnoArrNil : rep1.asArr (.ctor0 nilC) = none := by simp [rep1, arrRepModel, hnilNe0]
            have hctorNil : rep1.asCtor (.ctor0 nilC) = some (nilC.key, []) := by simp [rep1, arrRepModel, hnilNe0]
            have hliveFwd : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
                ∃ r', pr.2.cell? l' = some (.live r' m b) :=
              (allocListStep_cells_intact halloc).2
            have hr0 := hargRep0 0 a0 v0 rfl rfl
            have hb0 := hbnd v0 (by simp)
            have hfl := hflows.1; dsimp only at hfl
            have htlRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .toList) [a0] →
                τ = .any ∨ ∃ d e0 len0 e', τ = .data d ∧ Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                  Fir.Shape.listDataElem? F cert d = some e' ∧ ShapeLeRep e0 e' := by
              intro r τ hr hEq
              induction hr with
              | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact .inl rfl
              | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
              | primAny => cases hEq; exact .inl rfl
              | arr _ harr =>
                cases hEq
                cases harr with
                | arrAny _ _ hne => exact absurd rfl hne
                | any => exact .inl rfl
              | @arrToList _ d0 D0 nilC0 consC0 e' n' ha0 hlc' hD' hnilM hconsM =>
                cases hEq
                have hleA := hArgOkLe ha0
                cases hsa : Fir.Shape.argShape fsA a0 with
                | arr e0 len0 =>
                  rw [hsa] at hleA; simp only [Shape.Shape.le, Bool.and_eq_true] at hleA
                  rw [hlc] at hlc'; cases hlc'
                  have hnilF := hCtorFieldsWf hD' hnilM
                  have hconsF := hCtorFieldsWf hD' hconsM
                  have hlde : Fir.Shape.listDataElem? F cert d0 = some e' := by
                    simp [Fir.Shape.listDataElem?, hlc, hD', hnilF, hconsF]
                  exact .inr ⟨d0, e0, len0, e', rfl, rfl, hlde, ShapeLeRep.of_le hleA.1⟩
                | _ => rw [hsa] at hleA; simp [Shape.Shape.le] at hleA
              | @weaken _ _ τ' _ hle ih =>
                rcases ih hEq with rfl | ⟨d, e0, len0, e', rfl, hsa, hlde, hle'⟩
                · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · cases τ' with
                  | any => exact .inl rfl
                  | data d' =>
                    have : d = d' := by simpa [Shape.Shape.le] using hle
                    subst this; exact .inr ⟨d, e0, len0, e', rfl, hsa, hlde, hle'⟩
                  | _ => simp [Shape.Shape.le] at hle
              | _ => cases hEq
            rcases htlRule hrhsOk rfl with hAny | ⟨d, e0, len0, e', hDataA, hsaA, hlde, hle'⟩
            · have hAny0 : ((L.cert.fn f).var x) = .any :=
                (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
              rw [hAny0] at hfl ⊢
              have hboxU : ∀ u ∈ fs0.reverse, AllBoxed rep1 u := fun u hu => by
                have hu0 : u ∈ fs0 := List.mem_reverse.mp hu
                have huBnd := hElemBnd hb0 hfs0 u hu0
                cases hs0 : Fir.Shape.argShape fs a0 with
                | arr e _ =>
                  rw [hs0] at hr0 hfl; simp only [Bool.and_eq_true] at hfl
                  exact AllBoxed_preserve_live hready hHok hak hliveFwd hlb.2 huBnd
                    (valRepOk_allBoxed hparts.allBoxedOk ((hInArrElems hfs0 hr0).1 e _ rfl u hu0) hfl.1)
                | _ =>
                  rw [hs0] at hr0 hfl; simp only [Bool.and_eq_true] at hfl
                  exact AllBoxed_preserve_live hready hHok hak hliveFwd hlb.2 huBnd
                    ((hInArrElems hfs0 hr0).2 (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.1) u hu0)
              exact .any (allocListStep_allBoxed hconsNeArr halloc
                (.ctor hnoArrNil hctorNil (fun _ hm => nomatch hm)) hboxU)
            · have hData : ((L.cert.fn f).var x) = .data d :=
                (href.var_eq_of_not_natLt x (fun _ h => by rw [hDataA] at h; cases h)).symm.trans hDataA
              have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              rw [hData, hsa] at hfl; dsimp only at hfl; dsimp only [cert] at hlde; rw [hlde] at hfl
              rw [hData]
              obtain ⟨nilC', consC', D, hlc', hD, hnilM, hconsM⟩ := listDataElem?_parts hlde
              rw [hlc] at hlc'; cases hlc'
              have huRep : ∀ u ∈ fs0.reverse, ValRepOk cert rep1 e' u := fun u hu => by
                have hu0 : u ∈ fs0 := List.mem_reverse.mp hu
                have huBnd := hElemBnd hb0 hfs0 u hu0
                have h0 := (hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0
                have h1 := ValRepOk_preserve_live hready hHok hak hliveFwd hlb.2 h0 huBnd
                exact flowOkRep_sound_rep hparts.allBoxedOk hle' hfl h1
              exact allocListStep_valRepOk_data hD hconsM hconsNeArr halloc
                (.data hD hnilM hnoArrNil hctorNil .nil) huRep

/-- **`.bind x (.prim (.arr op) args) k`** for all 12/12 `Src.ArrOp`s at static `ElemKind` on the
certified RC array route (via `CursorRaw.step_call_nat64` + `Own.Plain.arr_step` + `arr_wrapper_spec`
/ `arr_wrapSetUniq_spec`). -/
theorem arr_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Src.ArrOp) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim (.arr op) args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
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
  -- Consume & lower the array primitive call to its static-kind wrapper `callee`
  let kKind : ElemKind := ArrayNative.arrOpKind (arrLayoutOf F) source.fn x op args
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨callee, hcid, hsup, harity, hshapeEq⟩ := arrConsume_prim_arr hcons
  subst hshapeEq
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hframeArgs : Own.evalArgs source.env args = some vs :=
    Cfg.Proof.evalArgs_sub before.lexical.1 hvs
  have hreal : x < funcFirst bodies source.fn sourceFunction :=
    checked_binding_real admission.scopedProgram before.layout sourceLookup
      (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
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
  have hconsBound : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      holdRoots external (roots ++ slotVals) k' := fun k' => by
    have := hs₁ k'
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
  have hparts := admission.arrLayoutParts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bind_arr_inv hcodeOk
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have habi :
      (arrRawTablesOf F P pairs).paramWidths callee 0 = arrExpectedParamWidths kKind op ∧
      (arrRawTablesOf F P pairs).retWidth callee =
        (arrOpRetWidth kKind op).map ArrayNative.x86ToSrcWidth := by
    by_cases hu : op == .set && (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x
    · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
      subst hcid
      have hopS : op = .set := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      subst hopS
      exact arrSetUniq_abi_expected F P pairs kKind
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
      by_cases hp : op == .push && ArrayNative.staticPush (arrLayoutOf F)
          (arrUniqSetsOf F bodies borrows uniqs) source.fn x args
      · simp only [hp, ↓reduceIte] at hcid
        have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
        have hsp : ArrayNative.staticPush (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs)
            source.fn x args = true := by
          simp only [Bool.and_eq_true] at hp; exact hp.2
        subst hopP
        obtain ⟨_, _, pw, _, _, hkEq⟩ := ArrayNative.staticPush_packed hsp
        rw [hkEq] at hcid
        simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
        subst hcid
        rw [show kKind = ElemKind.packed pw from hkEq]
        exact arrPushUniq_abi_expected F P pairs pw
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
        exact arrOp_abi_expected F P pairs hcid
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  -- Unified wrapper spec covering both static `@unique` `setUniqId` and general `arrStaticOpId`
  have hdispatchSpec : ∀ {argWords : List Lir.Word},
      ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords →
      ArrInputsKindOk H lc addresses memory kKind op vs →
      ∃ wObj,
        lp.funcs[callee]? = some wObj ∧
        (∀ {res H'}, Own.Plain.evalArr H op vs lc = .ok (res, H') →
          ∃ entryEnv, Lir.bindParams {} wObj.params argWords = some entryEnv ∧
            ArrCallOutcomeK lp callee entryEnv kKind op H H' res addresses memory
              (arrNextExternal (holdRoots external (roots ++ slotVals)) op vs res)
              context base bump limit slots vs) ∧
        (Own.Plain.evalArr H op vs lc = .trap →
          ∃ entryEnv, Lir.bindParams {} wObj.params argWords = some entryEnv ∧
            ArrTrapOutcome lp callee entryEnv memory context) := by
    intro argWords hrelArgs hkIn
    by_cases hu : op == .set && (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x
    · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
      have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      have hisU : (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x = true := by
        simp only [Bool.and_eq_true] at hu; exact hu.2
      subst hopS; subst hcid
      have hfnU : lp.funcs[ArrayUniq.setUniqId (layoutOf P) kKind]? =
          some (ArrayUniq.wrapSetUniqFunc (ArrayNative.staticFns (layoutOf P)).boxed.ops.dec kKind) :=
        arrRaw_wrapSetUniq hlen main kKind ll
      have huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
        intro a rest l hvsEq haEq
        cases args with
        | nil => simp [Own.evalArgs] at hvs; subst hvs; cases hvsEq
        | cons aArg restArgs =>
          cases ha0 : Own.evalArg ownedEnv aArg with
          | none => simp [Own.evalArgs, ha0] at hvs
          | some v0 =>
            cases hvr : Own.evalArgs ownedEnv restArgs with
            | none => simp [Own.evalArgs, ha0, hvr] at hvs
            | some vsr =>
              simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
              rw [← hvs, List.cons.injEq] at hvsEq
              obtain ⟨rfl, rfl⟩ := hvsEq
              cases aArg with
              | lit _ | erased => simp [Own.evalArg] at ha0; rw [← ha0] at haEq; cases haEq
              | var arr =>
                have hgetT : ((arrUniqSetsOf F bodies borrows uniqs).getD source.fn .leaf).get? x = some true := by
                  simpa [ArrayUniq.ProgramUniqSets.isUniqSet, Option.getD] using
                    (by cases hg : ((arrUniqSetsOf F bodies borrows uniqs).getD source.fn .leaf).get? x with
                        | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU
                        | some b => cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU ⊢)
                have hcont := before.uniqSetsOk.1 arr restArgs rfl hgetT
                rcases before.uok arr hcont with himm | huniq
                · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                  have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                  subst this; exact absurd rfl (himmV l)
                · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                  have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                  subst this
                  obtain ⟨b, hcb, _, _, _⟩ := hvu
                  exact ⟨b, hcb⟩
      exact arr_wrapSetUniq_spec hwrapOk hfnU heap.ready heap.ordered hc0 hconsBound hdup hbnd
        hrelArgs (by cases vs <;> exact hkIn) huniqA
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
      by_cases hp : op == .push && ArrayNative.staticPush (arrLayoutOf F)
          (arrUniqSetsOf F bodies borrows uniqs) source.fn x args
      · -- Lane D, D3: the count-free push, on a variable the classification proves unique.
        simp only [hp, ↓reduceIte] at hcid
        have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
        have hsp : ArrayNative.staticPush (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs)
            source.fn x args = true := by
          simp only [Bool.and_eq_true] at hp; exact hp.2
        subst hopP
        obtain ⟨arr, restArgs, pw, hargsEq, hisD, hkEq⟩ := ArrayNative.staticPush_packed hsp
        rw [hkEq] at hcid
        simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
        subst hcid
        subst hargsEq
        rw [show kKind = ElemKind.packed pw from hkEq] at hrelArgs hkIn ⊢
        have huniqA : ∀ a rest l, vs = a :: rest → a = .loc l →
            ∃ b, H.cell? l = some (.live 1 .dyn b) := by
          intro a rest l hvsEq haEq
          cases ha0 : Own.evalArg ownedEnv (.var arr) with
          | none => simp [Own.evalArgs, ha0] at hvs
          | some v0 =>
            cases hvr : Own.evalArgs ownedEnv restArgs with
            | none => simp [Own.evalArgs, ha0, hvr] at hvs
            | some vsr =>
              simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
              rw [← hvs, List.cons.injEq] at hvsEq
              obtain ⟨rfl, rfl⟩ := hvsEq
              have hgetT := DropUniq.isUniqDec_get? hisD
              rcases DropUniq.UniqDecsOkSome.classifiedPush before.uniqDecsOk before.uok hgetT with
                himm | huniq
              · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this; exact absurd rfl (himmV l)
              · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu
                exact ⟨b, hcb⟩
        cases pw <;>
          exact arr_wrapPushUniq_spec hwrapOk (arrRaw_opsPushUniq hlen main _ ll)
            (arrRaw_wrapPushUniq hlen main _ ll) heap.ready heap.ordered hc0 hconsBound
            hrelArgs (by cases vs <;> exact hkIn) huniqA
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
        obtain ⟨wFn, wObj, hwid, hfnW, hokSpec, htrapSpec⟩ :=
          arr_wrapper_spec hwrapOk admission.listLayoutOk hlcMatch hsup htoListPin
            heap.ready heap.ordered hc0 hconsBound hdup hbnd hrelArgs hkIn
        have hfnIdEq : wFn = callee := Option.some.inj (hwid.symm.trans hcid)
        subst hfnIdEq
        exact ⟨wObj, hfnW, hokSpec, htrapSpec⟩
  -- Step the source & owned semantics via `Own.Plain.arr_step`
  rcases Own.Plain.arr_step before.owned fresh hbind with
    hstuck | ⟨hfirTrap, hownTrap⟩ | ⟨logical, res, H', owned', hfirOk, hownOk, st', hreach, hpriv⟩
  · rw [hstuck]; trivial
  · -- Out-of-bounds trap (`get` or `set`)
    rw [hfirTrap]; simp only [Sem.Result.bind]
    have hevalTrap : Own.Plain.evalArr H op vs lc = .trap := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownTrap
    -- Fit-args precondition for `CursorRaw.step_call_nat64` and `ArrInputsKindOk`
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; exact admission.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inl hevalTrap)
    have hfitArgs := arr_prim_fitArgs (P := P) (pairs := pairs) before.shape.envOk harrC.1
      hvs hws hds habi.1 hneStuck
    have hkIn := arr_prim_inputsKindOkN (natCells := false) heap.ready heap.ordered hparts
      before.shape.toPrim havail
      hvs hws hds hneStuck (by intro h; cases h)
    rcases CursorRaw.step_call_nat64
        (source := { source with rest := .bind x (.fir (.call callee args)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply
        rfl hreal hframeArgs hfitArgs memory context callers with
      ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, _, _⟩ | failure
    · have hlenVs : vs.length = (arrOpParamWidths kKind op).length := by
        have hlv := Own.evalArgs_length source.env hframeArgs
        cases kKind <;> cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
      have hrelArgs : ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords := by
        have habi1 := habi.1
        cases hkk : kKind with
        | boxed =>
          rw [hkk] at habi1; simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
          exact arrArgsRel_of_slotsRelW_nil (by cases op <;> simp [arrOpParamWidths])
            (by simpa [hkk] using hlenVs) hslots
        | packed pw =>
          rw [hkk] at habi1
          cases op with
          | empty | size | toLimbs | ofLimbs =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_nil (by simp [arrOpParamWidths])
              (by simpa [hkk] using hlenVs) hslots
          | _ =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_mapped (by simpa [hkk] using hlenVs) hslots
      obtain ⟨wObj, hfnW, _, htrapSpec⟩ := hdispatchSpec hrelArgs hkIn
      obtain ⟨entryEnv, hbindE, htrapOut⟩ := htrapSpec hevalTrap
      have henter : Lir.enter lp callee argWords =
          some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, hfnW, hbindE]
      have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem := memory, ctx := context,
              stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      obtain ⟨cTrap, hreachTrap⟩ :=
        htrapOut ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
      obtain ⟨costTrap, finalS, hstarTrap, hstepTrap⟩ := arr_reaches_trap_star (hreachTrap 0)
      exact .inl ⟨0 + 1 + costTrap, finalS,
        by rw [hinit]; exact (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))).trans hstarTrap,
        hstepTrap⟩
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)
  · -- Successful array operation
    rw [hfirOk, Sem.Result.bind_ok]
    have hevalOk : Own.Plain.evalArr H op vs lc = .ok (res, H') := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownOk
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; exact admission.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inr ⟨(res, H'), hevalOk⟩)
    have hfitArgs := arr_prim_fitArgs (P := P) (pairs := pairs) before.shape.envOk harrC.1
      hvs hws hds habi.1 hneStuck
    have hkIn := arr_prim_inputsKindOkN (natCells := false) heap.ready heap.ordered hparts
      before.shape.toPrim havail
      hvs hws hds hneStuck (by intro h; cases h)
    rcases CursorRaw.step_call_nat64
        (source := { source with rest := .bind x (.fir (.call callee args)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply
        rfl hreal hframeArgs hfitArgs memory context callers with
      ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | failure
    · have hlenVs : vs.length = (arrOpParamWidths kKind op).length := by
        have hlv := Own.evalArgs_length source.env hframeArgs
        cases kKind <;> cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
      have hrelArgs : ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords := by
        have habi1 := habi.1
        cases hkk : kKind with
        | boxed =>
          rw [hkk] at habi1; simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
          exact arrArgsRel_of_slotsRelW_nil (by cases op <;> simp [arrOpParamWidths])
            (by simpa [hkk] using hlenVs) hslots
        | packed pw =>
          rw [hkk] at habi1
          cases op with
          | empty | size | toLimbs | ofLimbs =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_nil (by simp [arrOpParamWidths])
              (by simpa [hkk] using hlenVs) hslots
          | _ =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_mapped (by simpa [hkk] using hlenVs) hslots
      obtain ⟨wObj, hfnW, hokSpec, _⟩ := hdispatchSpec hrelArgs hkIn
      obtain ⟨entryEnv, hbindE, hout⟩ := hokSpec hevalOk
      have henter : Lir.enter lp callee argWords =
          some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, hfnW, hbindE]
      have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem := memory, ctx := context,
              stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      rcases hout with ⟨resW, mem', bump', addrs', slots', lists', charges,
          hret1, hready', -, hresRel, holdAddr, hak, hresKindOk, _, _⟩ | ⟨_, -, hresFail⟩
      · have hretStar := hret1 { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] }
          callers dst rfl
        have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
          intro l'; have := st'.counts l'; simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
        have hextEq : arrNextExternal (holdRoots external (roots ++ slotVals)) op vs res =
            holdRoots external (owned' ++ slotVals) :=
          arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
        have hready'' := hready'.congr_external hextEq
        have hvsOk : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v :=
          before.frame.compatible.args hliveArgs hframeArgs
        obtain ⟨hheapOkCtor', hresOkCtor⟩ := heap.compatible.evalArr hlcCtorOk hvsOk hevalOk
        obtain ⟨hHok', hgrow, hresBnd⟩ :=
          Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.ordered hbnd hevalOk
        have hhist : HeapHistory H.size addresses H'.size addrs' := ⟨hgrow, holdAddr⟩
        have hlb : LiveBack H H' := LiveBack.of_evalArr hevalOk
        have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (fs.var x) logical :=
          Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk hfirOk
        have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
          Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
        have hdenRes : Own.Proof.Den H' res logical := by
          obtain ⟨v', w', hv', hw', hd⟩ := st'.den x (primStep_avail_self hbind)
          have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
          have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
          subst_vars; exact hd
        have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
        have hslotRet : SlotValW addrs' ((arrRawTablesOf F P pairs).retWidth callee) res resW := by
          rw [habi.2]; exact slotValW_of_arrResRel hresRel
        have hW1 : FusedWords addrs'
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
          hhist.words (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy))
            before.frame.bounded
        have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
          before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
        rcases hresume (addresses' := addrs') (mem' := mem') (callers' := callers)
            hslotRet hfitRes hW1 hR1 with
          ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
        · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x res) := by
            intro y v hy
            by_cases hyx : y = x
            · subst hyx; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
            · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
              exact (before.frame.bounded y v hy).mono hgrow
          have hframe' : ArrFrameState F P pairs lp addrs' H'.size
              (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x res } after
              (arrUniqSetsOf F bodies borrows uniqs) :=
            ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
              before.frame.compatible.bind x hresOkCtor⟩
          have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
            (source.env.insert x res)
          have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
              (((arrLayoutOf F).cert.fn source.fn).var x) res :=
            arr_prim_resValRepOkN heap.ready heap.ordered hparts before.shape.toPrim havail
              hvs hws hds hbnd hnoArrF hevalOk hdenRes hvalOk hak hlb hresKindOk
              (by intro h; cases h)
          have hshape' : ArrShapeState F H' addrs' mem' source.fn Γ'
              (sourceEnv.insert x logical) (ownedEnv.insert x res) sourceJoins ownedJoins k :=
            arrShape_bind_update before.shape heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
              ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
              hvalOk hresRep (primStep_avail_sub before.owned.pre.epochs hbind) (fun z v hne ha hz => by
                obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
                rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
                have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
                exact ⟨w', hdw⟩)
          have heap' : ArrHeapState P pairs H' addrs' mem' external (owned' ++ slotVals)
              context base bump' limit regionBytes slots' lists' :=
            ⟨hready'', hHok', hheapOkCtor', heap.extent⟩
          have huok' : ArrayUniq.UOk Γ'
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors) :=
            before.uok.bindStep (borrows := borrows) hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
          have activation : ArrActivation F P pairs lp H' addrs' mem' external (live ++ [x]) Γ' Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex sourceJoins ownedJoins
              k (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x res } after
              borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
            ⟨st', typed, continuation res, hframe', hshape', bodyScope, afterRun, hfused',
              hkTL, before.joinsNoToList, huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_primStep (projOf_none_of_fresh before.owned fresh).1 hbind,
              before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
                rw [rset_primStep hbind] at hs; exact hs)⟩
          have htrace : Sem.Star (Lir.semStep lp)
              { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + charges) + 0)
              { mem := mem', ctx := context, stack := after :: callers } := by
            rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
            have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
            exact (hpreStar.trans hmid).trans hpostStar
          exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨mem', rfl, hak⟩ (by omega)
            (next H' addrs' external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors)
              (live ++ [x]) Γ' Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex ownedJoins
              sourceFunction function { source with rest := tail, env := source.env.insert x res }
              after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
              activation heap')
        · refine ArrResultAt.of_fails ?_
          rw [hinit]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
          exact fails_prefix (hpreStar.trans hmid) hfailPost
      · obtain ⟨cFail, hfail⟩ :=
          hresFail ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
        exact ArrResultAt.of_fails (by
          rw [hinit]
          exact reaches_resource_fails
            (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) (hfail 0)))
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

/-! ## Section 7: Certified Loop-Entry `ensureUnique` (`.ensureUnique dst src k`) -/

theorem arr_ensureUnique_continuation {F : Fir.Program} {P : Program} {fr : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {dst src : Fir.Var} {k : Own.Plain.Code}
    {rslots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.ensureUnique dst src k) rslots) :
    ∃ rest, fr.rest = ensureUniqMarker P.base.size dst src :: rest ∧
      ∀ v, At F P { fr with rest, env := fr.env.insert dst v } (ρ.insert dst v) saved k rslots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  change reuseCtorsOk F.ctors k = true at rc
  change Cfg.Proof.Impl fd.block? fr.fn scope fr.blk params (ensureUniqMarker P.base.size dst src :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = ensureUniqMarker P.base.size dst src ::
    Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  refine ⟨_, cursor, fun v => ?_⟩
  refine ⟨fd, scope, params, ensureUniqMarker P.base.size dst src :: acc, next, first, dst + 1, slotBase,
    lookup, range, layout, rfl, Cfg.Proof.Sub.insert env dst v, ?_, ⟨vb.1, loSlot.2⟩,
    slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
  · intro y value hy
    by_cases eq : y = dst
    · subst y; exact Nat.lt_succ_self dst
    · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
      exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
  · apply (joins.agree ?_).mono (show lo ≤ dst + 1 by omega)
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ dst)

theorem checked_ensureUniq_realN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {nc : Bool}
    (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {dst src : Fir.Var} {k : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.ensureUnique dst src k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction) :
    dst < funcFirst bodies source.fn sourceFunction := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, _,
    _, _, _, _, _, _, _, _⟩ := before
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block
    (checked_source_boundsN checked range sourceLookup lookup) blockLookup
  have member : ensureUniqMarker P.base.size dst src ∈
      acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size first (.ensureUnique dst src k) F.ctors slotBase) := by
    simp [skeleton, ensureUniqMarker, Cfg.Proof.spine]
  have hbi := List.all_eq_true.mp bound.2.1 _ member
  have hnr : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnru : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have heu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  simp only [instrBound, hnr, hnru, heu, Bool.false_eq_true, ↓reduceIte] at hbi
  simp only [decodeEnsureUniq, ensureUniqMarker, beq_self_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hbi
  exact hbi.1

theorem checked_ensureUniq_real {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {dst src : Fir.Var} {k : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.ensureUnique dst src k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction) :
    dst < funcFirst bodies source.fn sourceFunction :=
  checked_ensureUniq_realN (nc := false) checked before sourceLookup

theorem ensureUnique_avail_sub {Γ Γ' : Ctx} {dst src : Fir.Var}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Γ.ensureUnique dst src = .ok Γ') :
    (Γ.avail src = true) ∧ (∀ z, z ≠ dst → Γ'.avail z = true → Γ.avail z = true) := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      refine ⟨by simp [Own.Plain.Ctx.avail_eq, hi], fun z hne hz => ?_⟩
      split at hz
      · exact ctx_setImmUniq_avail_ne hne hz
      · exact ctx_setImm_avail_ne hne hz
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        have hw := Own.Plain.Ctx.take_weaker ht
        have he1 : ∀ y e, Γ₁.brw.get? y = some e → e ≤ Γ₁.epoch := by
          rw [hw.brw, hw.epoch]; exact hepoch
        refine ⟨ctx_take_avail ht, fun z hne hz =>
          hw.avail (ctx_release_avail_sub he1 (ctx_addUniqOwn_avail_ne hne hz))⟩

theorem ensureUnique_avail_self {Γ Γ' : Ctx} {dst src : Fir.Var}
    (h : Γ.ensureUnique dst src = .ok Γ') : Γ'.avail dst = true := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      split <;> simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
        Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_self]
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert_self]

private theorem liveBack_of_evalEnsureUnique {H H' : Own.Heap} {ρ : Own.Env} {src : Fir.Var}
    {res : Own.RVal} (h : Own.Plain.evalEnsureUnique ρ H src = .ok (res, H')) :
    LiveBack H H' := by
  unfold Own.Plain.evalEnsureUnique at h
  cases hg : ρ.get? src with
  | none => simp [hg] at h
  | some u =>
    simp only [hg] at h
    cases u with
    | lit _ | ctor0 _ | erased =>
      simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
    | loc l =>
      cases hc : H.cell? l with
      | none => simp [hc] at h
      | some cell =>
        cases cell with
        | dead => simp [hc] at h
        | live rc m b =>
          by_cases hu : rc = 1 ∧ m = .dyn
          · obtain ⟨rfl, rfl⟩ := hu
            simp only [hc, Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h; exact LiveBack.refl H
          · have hcl : (match Own.Plain.incList H b.fields with
              | some H₁ =>
                let (r, H₂) := H₁.alloc .rc b
                Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
              | none => .stuck) = .ok (res, H') := by
              simp only [hc] at h
              cases rc with
              | zero => exact h
              | succ r' => cases r' with
                | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact h
                | succ _ => exact h
            cases hi : Own.Plain.incList H b.fields with
            | none => simp [hi] at hcl
            | some H₁ =>
              simp only [hi] at hcl
              cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
              | none => simp [hd, Sem.Result.ofOption] at hcl
              | some H₃ =>
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                  Prod.mk.injEq] at hcl
                obtain ⟨_, rfl⟩ := hcl
                exact ((LiveBack.of_incList hi).trans (LiveBack.of_alloc H₁ .rc b)).trans
                  (LiveBack.of_dropAll (H₁.alloc .rc b).2 [.loc l] hd)

/-- **`.ensureUnique dst src k`** on the certified RC array route (via `CursorRaw.step_call_nat64` +
`Own.Plain.ensureUnique_step` + `arr_wrapEnsureUniq_spec`). -/
theorem arr_ensureUnique_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {dst src : Fir.Var} {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.ensureUnique dst src k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind dst (.arg (.var src)) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_bind_arg]
  -- Extract `allowUniqReset = false`, `Γ.ensureUnique dst src = .ok Γ'`, and `typed` from `before.typed`
  have htypedEU := before.typed
  simp only [Own.Plain.checkCode] at htypedEU
  have hstrictF : (!Own.Plain.mapHasEnsureUnique bodies) = false := by
    cases hs : (!Own.Plain.mapHasEnsureUnique bodies) with
    | false => rfl
    | true =>
      simp only [hs, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at htypedEU
      cases htypedEU
  simp only [hstrictF, Bool.false_eq_true, ↓reduceIte] at htypedEU
  obtain ⟨Γ', hEU, typed⟩ :
      ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs false false
          duns retDun jDuns = .ok () := by
    cases h1 : Γ.ensureUnique dst src with
    | error e => simp [h1, bind, Except.bind] at htypedEU
    | ok Γ' => simp only [h1, bind, Except.bind] at htypedEU; exact ⟨Γ', rfl, htypedEU⟩
  have scope : dst ∉ live ∧ Own.Plain.argIn live (.var src) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [dst])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
      and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hkTL : F.hasToList = false → (Own.Plain.eraseCode k).hasToList = false :=
    fun hno => (code_hasToList_bind (before.noToList hno)).2
  have hownedF : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv
      roots lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
      jUniqs false duns retDun jDuns := by
    have h0 := before.owned
    rw [hstrictF] at h0; exact h0
  obtain ⟨logical, res, H', owned', hfirOk, hevalEU, st'F, hreach, hpriv⟩ :=
    Own.Plain.ensureUnique_step hownedF fresh hEU rfl
  have st' : Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [dst]) Γ'
      (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex Δ sourceJoins ownedJoins
      borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns := by
    rw [hstrictF]; exact st'F
  rw [hfirOk, Sem.Result.bind_ok]
  obtain ⟨hsrcAvail, havailSub⟩ := ensureUnique_avail_sub before.owned.pre.epochs hEU
  obtain ⟨aVal, wSrc, haOwn, hwSrc, hdenSrc⟩ := before.owned.den src hsrcAvail
  have hlogEq : wSrc = logical := by
    simp only [Fir.evalRhs, Fir.Arg.eval, hwSrc, Sem.Result.ofOption, Sem.Result.ok.injEq] at hfirOk
    exact hfirOk
  subst wSrc
  -- Lowering receipt: `ensureUniqMarker` -> `ArrayUniq.ensureUniqId l kKind`
  obtain ⟨tail, head, continuation⟩ := arr_ensureUnique_continuation before.layout
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨hisArr, hkindEq, hactEq⟩ := arrConsume_ensureUnique hcons
  subst hactEq
  let kKind : ElemKind := (arrLayoutOf F).arrKind source.fn src
  let callee : Nat := ArrayUniq.ensureUniqId (layoutOf P) kKind
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hframeArgs : Own.evalArgs source.env [.var src] = some [aVal] := by
    simp [Own.evalArgs, Own.evalArg, before.lexical.1 src aVal haOwn]
  have hreal : dst < funcFirst bodies source.fn sourceFunction :=
    checked_ensureUniq_real admission.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
  have hwrapOk := arrRaw_wrapperOk hlen main ll
  have habi := arrEnsureUniq_abi_match F P pairs kKind
  have hfitArgs : ∀ i sw v, ((arrRawTablesOf F P pairs).paramWidths callee 0).getD i none = some sw →
      ([aVal] : List Own.RVal)[i]? = some v → ∃ n, v = .lit (.nat n) ∧ (sw ≠ .w64 → n < sw.size) := by
    intro i sw v hsw; rw [habi.1] at hsw; simp at hsw
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  -- Extract array shape and representation invariants of `src` from `hisArr`!
  have hsrcArrShape : ∃ e len, ((arrLayoutOf F).cert.fn source.fn).var src = .arr e len := by
    cases hs : ((arrLayoutOf F).cert.fn source.fn).var src with
    | arr e len => exact ⟨e, len, rfl⟩
    | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at hisArr
  obtain ⟨eSrc, lenSrc, hvarSrc⟩ := hsrcArrShape
  have hsrcRep0 := before.shape.envRepOk src aVal hsrcAvail haOwn
  rw [hvarSrc] at hsrcRep0
  have hkKindEq : Cfg.Rc.Raw.shapeElemKindToRt eSrc.elemKind = kKind := by
    simp [kKind, Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hvarSrc]
  have hkA : ∀ l, aVal = .loc l → LiveArrKind addresses memory l kKind :=
    hkKindEq ▸ ValRepOk_liveArrKind heap.ready heap.ordered hsrcRep0
  cases hsrcRep0 with | @arr _ _ _ _ xs0 hAsArr hKMatch hElemsRep =>
  obtain ⟨fsA, hasA⟩ : ∃ fs, aVal.asArr H = some fs := by
    cases aVal with
    | lit _ | erased => simp [arrRepModel] at hAsArr
    | ctor0 c =>
      simp only [arrRepModel] at hAsArr
      split at hAsArr
      · rename_i hEq; have hEq' := beq_iff_eq.mp hEq; subst hEq'; exact ⟨[], by simp [Own.RVal.asArr, Fir.arrInfo]⟩
      · cases hAsArr
    | loc l =>
      simp only [arrRepModel] at hAsArr
      cases hcl : H.cell? l with
      | none => simp [hcl] at hAsArr
      | some cell => cases cell with
        | dead => simp [hcl] at hAsArr
        | live r m bd =>
          simp only [hcl] at hAsArr
          split at hAsArr
          · rename_i hct; have hct' := beq_iff_eq.mp hct; exact ⟨bd.fields, by simp [Own.RVal.asArr, hcl, hct', Fir.arrInfo]⟩
          · cases hAsArr
  have hc0A : ∀ c, aVal = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro c hEq hck
    have hok := before.frame.compatible.args hliveArgs hframeArgs aVal List.mem_cons_self
    rw [hEq] at hok
    rcases hok with ⟨hof, _⟩ | hArr0
    · exfalso
      have htab := hof.table; rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab; rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := admission.noArrCtor; simp [hany] at hna
    · exact hArr0
  have hconsA : ∀ l', refsIn l' [aVal] ≤ holdRoots external (roots ++ slotVals) l' := by
    intro l'
    unfold Own.Plain.Ctx.ensureUnique at hEU
    cases hk : Γ.known dst with
    | true =>
      simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at hEU; cases hEU
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at hEU
      cases hi : Γ.isImm src with
      | true =>
        obtain ⟨v', hv', himmV⟩ := before.owned.immOk src hi
        have : v' = aVal := Option.some.inj (hv'.symm.trans haOwn); subst v'
        cases aVal with
        | loc l => exact absurd rfl (himmV l)
        | lit _ | ctor0 _ | erased => simp [refsIn]
      | false =>
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at hEU
        cases ht : Γ.take src with
        | error _ => simp [ht, bind, Except.bind] at hEU
        | ok Γ₁ =>
          obtain ⟨v', _, owned₁, hv', _, _, _, hs₁, _⟩ := Own.Plain.take_sem before.owned.takeInv ht
          have : v' = aVal := Option.some.inj (hv'.symm.trans haOwn); subst v'
          have := hs₁ l'; simp only [holdRoots, refsIn_append, refsIn] at this ⊢; omega
  have hevalEU0 : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 aVal) H 0 = .ok (res, H') := by
    simpa [Own.Plain.evalEnsureUnique, haOwn, Src.NatMap.get?_insert_self] using hevalEU
  -- Execute call to `wrapEnsureUniq` via `CursorRaw.step_call_nat64`!
  rcases CursorRaw.step_call_nat64
      (source := { source with rest := .bind dst (.fir (.call callee [.var src])) :: rest })
      before.frame.lookup pos before.frame.words before.frame.raws supply
      rfl hreal hframeArgs hfitArgs memory context callers with
    ⟨lbl, ppos, dstReg, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
      hevalArgs, hslots, hkeep1, hresume⟩ | failure
  · rw [habi.1] at hslots
    cases hslots with | cons hslotA hnil => cases hnil with | nil =>
    rename_i wA
    have hfnEU : lp.funcs[callee]? =
        some (ArrayUniq.wrapEnsureUniqFunc (ArrayNative.staticFns (layoutOf P)) kKind) :=
      arrRaw_wrapEnsureUniq hlen main kKind ll
    obtain ⟨wObj, entryEnv, hfnW, hbindE, hout⟩ :=
      arr_wrapEnsureUniq_spec hwrapOk hfnEU heap.ready heap.ordered hc0A hconsA hslotA hasA hkA hevalEU0
    have henter : Lir.enter lp callee [wA] =
        some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
      simp [Lir.enter, lp, arrSourceStage, hfnW, hbindE]
    have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
        .next
          { mem := memory, ctx := context,
            stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
              { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] } :: callers }
          true :=
      Lir.step_call (mem := memory) (ctx := context) (rest := callers)
        hfnObj hblk hppos hstmt hevalArgs henter
    rcases hout with ⟨resW, mem', bump', addrs', slots', lists', charges,
        hret1, hready', -, hresW, holdAddr, hak, hresKindOk, _, _⟩ | hfailEU
    · have hretStar := hret1 { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] }
        callers dstReg rfl
      have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
        intro l'; have := st'.counts l'; simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
      have hextEq : (fun l' => holdRoots external (roots ++ slotVals) l' - refsIn l' [aVal] + refsIn l' [res]) =
          holdRoots external (owned' ++ slotVals) :=
        arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
      have hready'' := hready'.congr_external hextEq
      obtain ⟨hHok', hgrow, hresBnd⟩ :=
        Own.Plain.evalEnsureUnique_shape heap.ordered before.lexical.2.2.2.1 hevalEU
      have hhist : HeapHistory H.size addresses H'.size addrs' := ⟨hgrow, holdAddr⟩
      have hlb : LiveBack H H' := liveBack_of_evalEnsureUnique hevalEU
      -- `ArrHeapCtorOk` and `ArrValueCtorOk` preservation across `evalEnsureUnique`
      have hctorPres : ArrHeapCtorOk (arrTablesOf P pairs) H' ∧ ArrValueCtorOk (arrTablesOf P pairs) res := by
        have haOk : ArrValueCtorOk (arrTablesOf P pairs) aVal :=
          before.frame.compatible.args hliveArgs hframeArgs aVal List.mem_cons_self
        unfold Own.Plain.evalEnsureUnique at hevalEU
        rw [haOwn] at hevalEU
        cases aVal with
        | lit _ | ctor0 _ | erased =>
          simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
          obtain ⟨rfl, rfl⟩ := hevalEU; exact ⟨heap.compatible, haOk⟩
        | loc l =>
          cases hcl : H.cell? l with
          | none => simp [hcl] at hevalEU
          | some cell => cases cell with
            | dead => simp [hcl] at hevalEU
            | live rc m bd =>
              by_cases hu : rc = 1 ∧ m = .dyn
              · obtain ⟨rfl, rfl⟩ := hu
                simp only [hcl, Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
                obtain ⟨rfl, rfl⟩ := hevalEU; exact ⟨heap.compatible, trivial⟩
              · have hcl' : (match Own.Plain.incList H bd.fields with
                  | some H₁ =>
                    let (r, H₂) := H₁.alloc .rc bd
                    Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
                  | none => .stuck) = .ok (res, H') := by
                  simp only [hcl] at hevalEU
                  cases rc with
                  | zero => exact hevalEU
                  | succ r' => cases r' with
                    | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact hevalEU
                    | succ _ => exact hevalEU
                cases hi : Own.Plain.incList H bd.fields with
                | none => simp [hi] at hcl'
                | some H₁ =>
                  simp only [hi] at hcl'
                  cases hd : Own.Rc.dropAll (H₁.alloc .rc bd).2 [.loc l] with
                  | none => simp [hd, Sem.Result.ofOption] at hcl'
                  | some H₃ =>
                    simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                      Prod.mk.injEq] at hcl'
                    obtain ⟨rfl, rfl⟩ := hcl'
                    have hbdOk := heap.compatible l rc m bd hcl
                    exact ⟨((heap.compatible.incList hi).alloc hbdOk).dropAll _ _ hd, by
                      rw [Own.Proof.alloc_fst]; trivial⟩
      obtain ⟨hheapOkCtor', hresOkCtor⟩ := hctorPres
      -- Shape & representation preservation for `dst` (erases to `.bind dst (.arg (.var src)) k`)
      have hparts := admission.arrLayoutParts
      obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
      have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
      cases hcodeOk with | bind hrhsOk hkOk =>
      have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (fs.var dst) logical :=
        Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk hfirOk
      have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
          (((arrLayoutOf F).cert.fn source.fn).var dst) logical :=
        Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le dst) hvalOkFs
      have hdenRes : Own.Proof.Den H' res logical := by
        obtain ⟨v', w', hv', hw', hd⟩ := st'.den dst (ensureUnique_avail_self hEU)
        have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
        have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
        subst_vars; exact hd
      have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
      have hslotRet : SlotValW addrs' ((arrRawTablesOf F P pairs).retWidth callee) res resW := by
        rw [habi.2]; exact hresW
      have hW1 : FusedWords addrs'
          (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
          (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
        hhist.words (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy))
          before.frame.bounded
      have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
        before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
      rcases hresume (addresses' := addrs') (mem' := mem') (callers' := callers)
          hslotRet hfitRes hW1 hR1 with
        ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
      · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert dst res) := by
          intro y v hy
          by_cases hyd : y = dst
          · subst hyd; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
          · rw [Src.NatMap.get?_insert_ne _ _ hyd] at hy
            exact (before.frame.bounded y v hy).mono hgrow
        have hframe' : ArrFrameState F P pairs lp addrs' H'.size
            (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert dst res } after
            (arrUniqSetsOf F bodies borrows uniqs) :=
          ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
            before.frame.compatible.bind dst hresOkCtor⟩
        have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
          (source.env.insert dst res)
        -- Prove `ValRepOk` for `res` at `dst`'s shape via `flowOkRep_sound_rep` on `eSrc`!
        have hflows := before.shape.codeFlows
        simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
          Bool.and_eq_true] at hflows
        have hargLe : ShapeLeRep (.arr eSrc lenSrc)
            (((arrLayoutOf F).cert.fn source.fn).var dst) := by
          have hvarSrcFs : fs.var src = .arr eSrc lenSrc :=
            (href.var_arr_iff src eSrc lenSrc).mpr hvarSrc
          have rec_le : ∀ {r τ}, Fir.Shape.RhsOk F (arrLayoutOf F).cert fs
              r τ → r = .arg (.var src) → ShapeLeRep (.arr eSrc lenSrc) τ := by
            intro r τ hr hEq
            induction hr with
            | arg ha =>
              cases hEq
              cases ha with | var hle => rw [hvarSrcFs] at hle; exact ShapeLeRep.of_le hle
            | weaken _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
            | _ => cases hEq
          exact ShapeLeRep.trans (rec_le hrhsOk rfl) (ShapeLeRep.of_le (href.var_le dst))
        have hresArrRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
            (.arr eSrc lenSrc) res := by
          have hsrcRepA : ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
              (.arr eSrc lenSrc) aVal := by
            have := before.shape.envRepOk src aVal hsrcAvail haOwn; rwa [hvarSrc] at this
          unfold Own.Plain.evalEnsureUnique at hevalEU
          rw [haOwn] at hevalEU
          cases aVal with
          | lit _ | erased => simp [Own.RVal.asArr] at hasA
          | ctor0 c =>
            simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
            obtain ⟨rfl, rfl⟩ := hevalEU
            have hcEq := hc0A c rfl (by
              simp only [Own.RVal.asArr] at hasA
              split at hasA
              · assumption
              · cases hasA)
            subst hcEq
            exact .arr (k := none) (xs := []) (by simp [arrRepModel]) (fun _ h => by cases h) (fun _ h => by cases h)
          | loc l =>
            cases hcl : H.cell? l with
            | none => simp [hcl] at hevalEU
            | some cell => cases cell with
              | dead => simp [hcl] at hevalEU
              | live rc m bd =>
                by_cases hu : rc = 1 ∧ m = .dyn
                · obtain ⟨rfl, rfl⟩ := hu
                  simp only [hcl, Sem.Result.ok.injEq, Prod.mk.injEq] at hevalEU
                  obtain ⟨rfl, rfl⟩ := hevalEU
                  exact ValRepOk_preserve heap.ready heap.ordered hak hlb.2 hsrcRepA
                    ⟨logical, hdenRes⟩ (before.lexical.2.2.2.1 src (.loc l) haOwn)
                · have hcl' : (match Own.Plain.incList H bd.fields with
                    | some H₁ =>
                      let (r, H₂) := H₁.alloc .rc bd
                      Sem.Result.ofOption ((Own.Rc.dropAll H₂ [.loc l]).map (r, ·))
                    | none => .stuck) = .ok (res, H') := by
                    simp only [hcl] at hevalEU
                    cases rc with
                    | zero => exact hevalEU
                    | succ r' => cases r' with
                      | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact hevalEU
                      | succ _ => exact hevalEU
                  cases hi : Own.Plain.incList H bd.fields with
                  | none => simp [hi] at hcl'
                  | some H₁ =>
                    simp only [hi] at hcl'
                    cases hd : Own.Rc.dropAll (H₁.alloc .rc bd).2 [.loc l] with
                    | none => simp [hd, Sem.Result.ofOption] at hcl'
                    | some H₃ =>
                      simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                        Prod.mk.injEq] at hcl'
                      obtain ⟨rfl, rfl⟩ := hcl'
                      have hsz1 : H₁.size = H.size := incList_size hi
                      have hresL : (H₁.alloc .rc bd).1 = .loc H.size := by rw [Own.Proof.alloc_fst, hsz1]
                      rw [hresL]
                      have hcellNew2 : (H₁.alloc .rc bd).2.cell? H.size = some (.live 1 .dyn bd) := by
                        rw [← hsz1]; exact Own.Proof.alloc_cell .rc H₁ bd
                      have hresK := hresKindOk H.size hresL
                      have ⟨hbdCtor, hxsEq⟩ : bd.ctor = Fir.arrInfo bd.fields.length ∧ xs0 = bd.fields := by
                        simp only [arrRepModel, hcl] at hAsArr
                        split at hAsArr
                        · rename_i hct
                          simp only [Option.some.injEq, Prod.mk.injEq] at hAsArr
                          exact ⟨beq_iff_eq.mp hct, hAsArr.2.symm⟩
                        · cases hAsArr
                      -- `hdenRes` on `.loc H.size` directly yields live cell `H₃.cell? H.size` AND `Den H₃` for every field!
                      rw [hresL] at hdenRes
                      obtain ⟨r3, m3, bd3, ws3, hcell3, _, hds3⟩ := Own.Proof.den_loc hdenRes
                      have hbd3Eq : bd3 = bd ∧ m3 = .dyn := by
                        obtain ⟨r2, hc2⟩ := (LiveBack.of_dropAll (H₁.alloc .rc bd).2 [.loc l] hd).2
                          H.size r3 m3 bd3 (Own.Proof.cell?_some hcellNew2) hcell3
                        rw [hcellNew2] at hc2; cases hc2; exact ⟨rfl, rfl⟩
                      obtain ⟨hbd3, hm3⟩ := hbd3Eq; subst bd3; subst m3
                      have hdenField : ∀ u ∈ bd.fields, ∃ w, Own.Proof.Den H₃ u w := by
                        have haux : ∀ (as : List Own.RVal) (bs : List Fir.Val),
                            Own.toFirList H₃ H₃.size as = some bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H₃ u w := by
                          intro as
                          induction as with
                          | nil => intro _ _ _ hm; cases hm
                          | cons a as' ih =>
                            intro bs h
                            simp only [Own.toFirList] at h
                            cases ha : Own.toFir H₃ H₃.size a with
                            | none => simp [ha] at h
                            | some w =>
                              cases has' : Own.toFirList H₃ H₃.size as' with
                              | none => simp [ha, has'] at h
                              | some ws' =>
                                intro u hm; rcases List.mem_cons.mp hm with rfl | hm'
                                · exact ⟨w, Own.Proof.toFir_ext (Own.Proof.Ext.refl H₃) (Nat.le_succ _) ha⟩
                                · exact ih ws' has' u hm'
                        exact haux bd.fields ws3 hds3
                      have hElems3 : ∀ u ∈ bd.fields,
                          RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H₃ addrs' mem') eSrc u := by
                        intro u huMem
                        have huRep : RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory) eSrc u :=
                          hElemsRep u (hxsEq ▸ huMem)
                        have huBnd : Own.Plain.Bounded H.size u := by
                          cases huEq : u with
                          | lit _ | ctor0 _ | erased => trivial
                          | loc ch =>
                            rw [huEq] at huMem
                            have := (heap.ordered l rc m bd hcl).2.2.2.2 ch huMem
                            have hll : l < H.size := Own.Proof.cell?_some hcl
                            show ch < H.size; omega
                        exact ValRepOk_preserve heap.ready heap.ordered hak hlb.2 huRep
                          (hdenField u huMem) huBnd
                      have hcellK : cellShapeElemKind addrs' mem' H.size = eSrc.elemKind := by
                        rw [cellShapeElemKind_of_liveArrKind hresK, ← hkKindEq]
                        cases eSrc.elemKind with
                        | boxed => rfl
                        | packed w => cases w <;> rfl
                      refine .arr (k := some (cellShapeElemKind addrs' mem' H.size)) (xs := bd.fields)
                        ?_ (fun k' hk' => by cases hk'; exact hcellK) hElems3
                      simp only [arrRepModel, hcell3, hbdCtor, beq_self_eq_true, ↓reduceIte]
        have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
            (((arrLayoutOf F).cert.fn source.fn).var dst) res := by
          have hfl1 := hflows.1
          simp only [Fir.Shape.argShape, hvarSrc] at hfl1
          exact flowOkRep_sound_rep hparts.allBoxedOk hargLe hfl1 hresArrRep
        have hshapeAsBind : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv
            sourceJoins ownedJoins (.bind dst (.arg (.var src)) k) :=
          ⟨before.shape.codeOk, before.shape.codeFlows, before.shape.arrCode,
           before.shape.noSwitchRaw, before.shape.envOk, before.shape.envRepOk,
           before.shape.immEnvRepOk, before.shape.joinsOk, before.shape.joinsImmRepOk⟩
        have hshape' : ArrShapeState F H' addrs' mem' source.fn Γ'
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) sourceJoins ownedJoins k :=
          arrShape_bind_update hshapeAsBind heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
            ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
            hvalOk hresRep havailSub (fun z v hne ha hz => by
              obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
              rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
              have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
              exact ⟨w', hdw⟩)
        have heap' : ArrHeapState P pairs H' addrs' mem' external (owned' ++ slotVals)
            context base bump' limit regionBytes slots' lists' :=
          ⟨hready'', hHok', hheapOkCtor', heap.extent⟩
        have huok' : ArrayUniq.UOk Γ' (Src.NatSet.insert (uniqVars.erase src) dst) :=
          before.uok.ensureUnique hEU
        have activation : ArrActivation F P pairs lp H' addrs' mem' external (live ++ [dst]) Γ' Δ
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex sourceJoins ownedJoins
            k (funcFirst bodies source.fn sourceFunction) function
            { source with rest := tail, env := source.env.insert dst res } after
            borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
            (Src.NatSet.insert (uniqVars.erase src) dst) (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
          ⟨st', (by rw [hstrictF]; exact typed), continuation res, hframe', hshape', bodyScope, afterRun, hfused',
            hkTL, before.joinsNoToList, huok', before.uniqSetsOk, before.joinsUniqOk, before.uniqDecsOk, before.joinsDecsOk,
            before.projNotIn.of_ensureUnique (projOf_none_of_fresh before.owned fresh).1 hEU,
            before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
              rw [rset_ensureUnique hEU] at hs; exact hs)⟩
        have htrace : Sem.Star (Lir.semStep lp)
            { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + charges) + 0)
            { mem := mem', ctx := context, stack := after :: callers } := by
          rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
          exact (hpreStar.trans hmid).trans hpostStar
        exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨mem', rfl, hak⟩ (by omega)
          (next H' addrs' external retUniq priv rslots slotVals jUniqs retDun jDuns
            (Src.NatSet.insert (uniqVars.erase src) dst) (live ++ [dst]) Γ' Δ
            (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex ownedJoins
            sourceFunction function { source with rest := tail, env := source.env.insert dst res }
            after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
            activation heap')
      · refine ArrResultAt.of_fails ?_
        rw [hinit]
        have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
        exact fails_prefix (hpreStar.trans hmid) hfailPost
    · obtain ⟨cFail, hfail⟩ :=
        hfailEU ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dstReg] } :: callers)
      exact ArrResultAt.of_fails (by
        rw [hinit]
        exact reaches_resource_fails
          (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) (hfail 0)))
  · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)

end ArrPrimStep

end IxCC.Cfg.Rc.Proof.Array
