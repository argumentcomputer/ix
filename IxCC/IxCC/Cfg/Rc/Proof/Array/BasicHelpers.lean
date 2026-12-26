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

/-! # Certified RC Array Step Helpers (`IxCC.Cfg.Rc.Proof.Array.BasicHelpers`) -/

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

theorem arr_slotVals_erase_sameRefs {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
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


section Actions
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

theorem arrShape_withCode {F : Fir.Program} {H : Own.Heap nc} {addresses : AddressMap}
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

theorem ctx_release_avail_sub {Γ : Ctx}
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

theorem ctx_setImmUniq_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImmUniq x).avail z = true) : Γ.avail z = true :=
  ctx_setImm_avail_ne hne hz

theorem ctx_addOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} {n : Nat} (hne : z ≠ x)
    (hz : (Γ.addOwn x n).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem ctx_addUniqOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.addUniqOwn x).avail z = true) : Γ.avail z = true :=
  ctx_addOwn_avail_ne hne hz

theorem ctx_setBorrow_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setBorrow x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setBorrow, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem ctx_setPbrw_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setPbrw x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setPbrw, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem ctx_take_avail {Γ Γ' : Ctx} {x : Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ.avail x = true := by
  rcases Own.Plain.Ctx.take_ok h with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
  · simp [Own.Plain.Ctx.avail_eq, hi]
  · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens, Src.NatMap.getD, hn]

theorem arr_inc_avail_sub {Γ Γ' : Ctx} {x : Fir.Var} {n : Nat}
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

theorem arr_dec_avail_sub {Γ Γ' : Ctx} {x : Fir.Var}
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

end Actions

end IxCC.Cfg.Rc.Proof.Array
