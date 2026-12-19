import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuse
import IxCC.Cfg.Rc.Proof.Array.CellsStepArg
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps
import IxCC.Cfg.Rc.Proof.Physical.CheckedPrefix

/-! # The reference-counting results of the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The `RcResultSpec` statements, each from the cells step of its consumed form:

* `cells_inc_result`: an `inc x` marker is the increment wrapper's call on a tagged `x`
  (`cells_inc_step`), or, on a raw `x`, the elided binding of a dummy (`CellsCursor.step_arg`).
* `cells_dec_result`: a `dec x` marker is the release wrapper's call or, for a static drop, the
  call of `freeLeaf` (both through `cells_release_step`), or, on a raw `x`, the elided binding of
  a dummy.

The marker's dummy register lies at or above `funcFirst`; that the cells layout gives it no raw
width is the named premise `dummyTagged`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Lists and registers -/

theorem rcMapM_cons_ok {α β ε : Type} {g : α → Except ε β} {a : α} {l : List α} {r : List β}
    (h : (a :: l).mapM g = .ok r) : ∃ b r', g a = .ok b ∧ l.mapM g = .ok r' ∧ r = b :: r' := by
  rw [List.mapM_cons] at h
  cases hb : g a with
  | error e => rw [hb] at h; cases h
  | ok b =>
    cases hl : l.mapM g with
    | error e => rw [hb, hl] at h; cases h
    | ok r' =>
      rw [hb, hl] at h
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨b, r', rfl, rfl, h.symm⟩

theorem rcFoldlMax_ge_init : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
  | [], init => Nat.le_refl init
  | a :: xs, init => Nat.le_trans (Nat.le_max_left init a) (rcFoldlMax_ge_init xs (max init a))

theorem rcFoldlMax_mem : ∀ {xs : List Nat} {x : Nat} (init : Nat),
    x ∈ xs → x ≤ xs.foldl max init
  | [], _, _, h => nomatch h
  | a :: xs, x, init, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_trans (Nat.le_max_right init x) (rcFoldlMax_ge_init xs (max init x))
    · exact rcFoldlMax_mem (max init a) hm

/-- A register bound by an instruction at a cell-lowering position is below the function's
register supply. -/
theorem CellsCursor.bind_lt_supOf {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x : Nat} {rhs : Own.Rhs} {rest : List Cfg.Instr} (head : source.rest = .bind x rhs :: rest) :
    x < supOf fd := by
  obtain ⟨fd', block, _, _, _, _, _, _, hfd, hblk, -, -, -, -, -, -, -, -, -, ⟨pre, hbody⟩, -⟩ :=
    cursor
  rw [lookup] at hfd; cases hfd
  have hmemBlk : block ∈ fd.blocks := List.mem_of_getElem? hblk
  have hmemInstr : Cfg.Instr.bind x rhs ∈ block.body := by rw [← hbody, head]; simp
  have hmemDef : x ∈ Cfg.Check.blockDefs block := by
    simp only [Cfg.Check.blockDefs, List.mem_append]
    right
    exact List.mem_map.mpr ⟨.bind x rhs, hmemInstr, rfl⟩
  have hmemFlat : x ∈ fd.blocks.flatMap Cfg.Check.blockDefs :=
    List.mem_flatMap.mpr ⟨block, hmemBlk, hmemDef⟩
  have hle : x ≤ Rt.Lower.maxVar fd := rcFoldlMax_mem 0 hmemFlat
  unfold Rt.Proof.supOf
  omega

/-- A block whose last instruction binds a register by a right-hand side other than a primitive is
not fused. -/
theorem CellsCursor.last_notFusable {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d : Nat} {rhs : Own.Rhs} (head : source.rest = [.bind d rhs])
    (hnp : ∀ op as, rhs ≠ .fir (.prim op as)) :
    ∀ block, fd.blocks[source.blk]? = some block → fusable R.base (useCounts fd) block = none := by
  obtain ⟨fd', block, _, _, _, _, _, _, sourceLookup, blockLookup, -, -, -, -, -, -, -, -, -,
    ⟨pre, body⟩, -⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  intro block' hb
  rw [blockLookup] at hb; cases hb
  rw [head] at body
  cases hf : fusable R.base (useCounts fd) block with
  | none => rfl
  | some q =>
    obtain ⟨init, c, a, a'⟩ := q
    obtain ⟨y, op, _, _, hi, _⟩ := fused_last hf body
    simp only [Cfg.Instr.bind.injEq] at hi
    exact absurd hi.2 (hnp _ _)

/-- **The block's end after a consumed non-primitive binding**: when the instruction at a consumed
cursor is consumed to a binding by a right-hand side other than a primitive and nothing follows
it, the block is not fused. -/
theorem CellsConsumedCursor.last_notFusable {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    {fd : Cfg.Fun} (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : CellsConsumedCursor F P pairs slow lp source target uniqSets)
    {i : Cfg.Instr} (head : source.rest = [i]) {d : Nat} {rhs : Own.Rhs}
    (hc : ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn i uniqSets true true =
      .ok (.bind d rhs))
    (hnp : ∀ op as, rhs ≠ .fir (.prim op as)) :
    ∀ block, fd.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts fd) block = none := by
  obtain ⟨rest, hmap, cur⟩ := cursor
  rw [head] at hmap
  obtain ⟨b, r', hb, hr', rfl⟩ := rcMapM_cons_ok hmap
  rw [hc] at hb; cases hb
  have hnil : r' = [] := by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hr'
    exact hr'.symm
  subst hnil
  exact CellsCursor.last_notFusable (source := { source with rest := [.bind d rhs] }) lookup cur
    rfl hnp

/-! ## The marker at the head of the frame -/

/-- **A one-action prefix at the cursor**: the frame's rest starts with the action's marker on a
dummy register `first` at or above `funcFirst`, every register from `first` on is absent from the
frame, and the frame after the marker is laid out for the code that follows. -/
theorem cells_prefix_marker {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramN true F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {action : Action}
    {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (layout : At F P source ρ saved (Own.Plain.actionPrefix [action] code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    {addresses : AddressMap} {D : Nat → Prop} {target : Lir.Env}
    (words : FusedWords addresses D (funcFirst bodies source.fn sourceFunction) source.env target) :
    ∃ first tail, source.rest = marker P.base.size first action :: tail ∧
      At F P { source with rest := tail } ρ saved code rslots ∧
      funcFirst bodies source.fn sourceFunction ≤ first ∧
      (∀ dummy, first ≤ dummy → source.env.get? dummy = none) := by
  obtain ⟨emitted, slotBase, head, after⟩ := layout.action_prefix_cursor
  obtain ⟨fd, scope, params, acc, next, supply, lower, slotBase', lookup, range, codeLayout, cursor,
    sub, bounded, loSlot, slotSub, names, vb, rc, joins⟩ := layout
  obtain ⟨terminal, blockLookup⟩ := Cfg.Proof.impl_head codeLayout
  have member : marker P.base.size emitted action ∈
      (acc.reverse ++ Cfg.Proof.spine (skeleton P.base.size supply
        (Own.Plain.actionPrefix [action] code) F.ctors slotBase')) := by
    rw [← cursor, head]
    simp [encodePrefix]
  have markerBound := (checked_marker_boundsN checked range sourceLookup lookup blockLookup
    member (reserved_marker P.base.size emitted action) (decode_marker P.base.size emitted action)).1
  exact ⟨emitted, _, by simpa [encodePrefix] using head, after, markerBound,
    fun dummy bound => words.reserved_absent (Nat.le_trans markerBound bound)⟩

/-- The consumed form of an `inc` marker: the marker itself on a tagged non-immediate register, or
the elided binding of the dummy on a raw or guaranteed-immediate one. -/
theorem cellsConsume_inc {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dummy x : Nat}
    {uniqSets : ArrayUniq.ProgramUniqSets} {out : Cfg.Instr}
    (hc : ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets true true =
      .ok out) :
    (L.varWidth f x = none ∧ ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false ∧
      out = marker P.base.size dummy (.inc x 1)) ∨
    (((L.varWidth f x).isSome = true ∨ ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) ∧
      out = .bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  cases hw : L.varWidth f x with
  | none =>
    cases hi : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) with
    | false =>
      simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, hi, Option.isSome_none,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      exact .inl ⟨rfl, rfl, hc.symm⟩
    | true =>
      simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, hi, Option.isSome_none,
        Bool.false_or, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      exact .inr ⟨.inr rfl, hc.symm⟩
  | some w =>
    simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, Option.isSome_some,
      Bool.true_or, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
    exact .inr ⟨.inl rfl, hc.symm⟩

/-! ## The shape and heap states across a marker -/

/-- **The shape state across a step that binds no source register**: the code may change
without changing its erasure, the context may only lose available registers, and the heap may
move on keeping its live cells and their array kinds. -/
theorem CellsShapeState.keep {F : Fir.Program} {L : Raw.ArrLayout} {H H' : Own.Heap true}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code code' : Own.Plain.Code}
    (before : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins
      code)
    (herase : Own.Plain.eraseCode code' = Own.Plain.eraseCode code)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H') (hbnd : Own.Plain.EnvBounded H.size ownedEnv)
    (havailSub : ∀ x, Γ'.avail x = true → Γ.avail x = true)
    (hden' : ∀ x v, Γ'.avail x = true → ownedEnv.get? x = some v → ∃ w, Own.Proof.Den H' v w) :
    CellsShapeState F L H' addresses' mem' f Γ' sourceEnv ownedEnv sourceJoins ownedJoins
      code' where
  codeOk := by rw [herase]; exact before.codeOk
  codeFlows := by rw [herase]; exact before.codeFlows
  arrCode := by rw [herase]; exact before.arrCode
  noSwitchRaw := by rw [herase]; exact before.noSwitchRaw
  envOk := before.envOk
  envRepOk := fun x v ha hx =>
    ValRepOk_preserve hready hHok hak hlb.2 (before.envRepOk x v (havailSub x ha) hx)
      (hden' x v ha hx) (hbnd x v hx)
  immEnvRepOk := fun x v hx himm => ValRepOk_imm_irrel himm (before.immEnvRepOk x v hx himm)
  joinsOk := before.joinsOk
  joinsImmRepOk := fun je hje x v hx himm =>
    ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje x v hx himm)

/-- A step that keeps the heap's size and its live cells keeps every live array body. -/
theorem ArrBodiesBack.of_liveBack {H H' : Own.Heap true} (hlb : LiveBack H H')
    (hsize : H'.size = H.size) : ArrBodiesBack H H' := by
  intro l rc m b hc _
  obtain ⟨r0, h0⟩ := hlb.2 l rc m b (hsize ▸ Own.Proof.cell?_some hc) hc
  exact ⟨r0, m, h0⟩

/-- The cells relation reads its roots only through the counts they hold outside the heap. -/
theorem CellsHeapState.congr_roots {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {roots roots' : List Own.RVal} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (h : CellsHeapState P pairs H addresses mem external roots context base bump limit
      regionBytes slots lists)
    (he : Own.Rc.holdRoots external roots = Own.Rc.holdRoots external roots') :
    CellsHeapState P pairs H addresses mem external roots' context base bump limit regionBytes
      slots lists :=
  ⟨⟨h.arr.ready.congr_external he, h.arr.ordered, h.arr.compatible, h.arr.extent⟩, h.packed⟩

/-! ## Contexts -/

theorem rcCtx_addOwn_avail_ne {Γ : Ctx} {x z : Fir.Var} {n : Nat} (hne : z ≠ x)
    (hz : (Γ.addOwn x n).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addOwn, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.getD, Src.NatMap.get?_insert, hne, ↓reduceIte] at hz ⊢
  exact hz

theorem rcCtx_inc_avail_sub {Γ Γ' : Ctx} {x : Fir.Var} {n : Nat}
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
        · exact rcCtx_addOwn_avail_ne hzx hz
      · split at hinc
        · rename_i hp; cases hinc
          by_cases hzx : z = x
          · subst hzx; simp [Own.Plain.Ctx.avail_eq, hp]
          · exact rcCtx_addOwn_avail_ne hzx hz
        · split at hinc
          · rename_i hb; cases hinc
            by_cases hzx : z = x
            · subst hzx; simp [Own.Plain.Ctx.avail_eq, hb]
            · have hz1 := rcCtx_addOwn_avail_ne hzx hz
              simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.isImm, Own.Plain.Ctx.tokens,
                Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw, Src.NatMap.get?_erase, hzx,
                ↓reduceIte] at hz1 ⊢
              exact hz1
          · split at hinc <;> cases hinc


section RcResults
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`inc x n; k`** at `Heap true` (the analogue of `arr_physical_inc`). The marker is the
increment wrapper's call on a tagged `x` (`cells_inc_step`), or the elided binding of its dummy on
a raw `x`, whose value is then an immediate the increment leaves alone. Outside premise:
`dummyTagged` (a marker's dummy register has no raw width). -/
theorem cells_inc_result (facts : CellsFunFacts F bodies P pairs slow)
    (dummyTagged : ∀ (f : Nat) (sfd : Fir.Fun) (d : Nat), F.fun? f = some sfd →
      funcFirst bodies f sfd ≤ d → (cellsL F P).varWidth f d = none) :
    IncResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x n adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hinc, typed⟩ := Own.Plain.checkCode_inc before.typed
  obtain ⟨value, H', owned', rfl, ownLookup, permission, ownAction, state, -, hreach, refs,
    hpriv⟩ := Own.Plain.inc_step_refs before.owned hinc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.inc x 1] k) rslots :=
    before.layout
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, tail, head, after, hfirst, absent⟩ :=
    cells_prefix_marker adm.scopedProgram layout sourceLookup words0
  have hsingle : Own.Plain.evalActions ownedEnv H [.inc x 1] = .ok H' := by
    simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
  have hsize : H'.size = H.size := actions_size hsingle
  have refsAll : Own.Plain.SameRefs (owned' ++ slotVals) (value :: (roots ++ slotVals)) := by
    intro l; have h1 := refs l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hdummy : (cellsTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [cellsTablesOf_varWidth]; exact dummyTagged _ _ _ sourceLookup hfirst
  have hcons := before.frame.cursor
  obtain ⟨rest, hmap, cursor⟩ := hcons
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
    intro ht
    rcases cellsConsume_inc hout with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
    · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
  rcases cellsConsume_inc hout with ⟨hw, _, rfl⟩ | ⟨hw, rfl⟩
  · -- a tagged register: the increment wrapper's call
    have tagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none := by
      rw [cellsTablesOf_varWidth]; exact hw
    rcases cells_inc_step (W := cellsW F P)
        (source := { source with rest := marker P.base.size first (.inc x 1) :: rest' })
        before.frame.lookup cursor rfl
        (cellsTablesOf_inc_abi F P pairs slow).1 (cellsTablesOf_inc_abi F P pairs slow).2 tagged
        hdummy prog.runtime.incWrap prog.runtime.incProc frameLookup
        (fun _ h => h.elim
          (fun hx => before.frame.env.imm x value
            (by rw [← facts.immT source.fn function before.frame.lookup]; exact hx) frameLookup)
          (fun hb => before.frame.below63 x value hb frameLookup))
        permission (absent first (Nat.le_refl _)) heap.arr.ready
        (before.frame.env.withRest _) before.running callers with
      ⟨H₂, mem', cost, afterF, hrun, hincH, ready', kinds, hlb, trace, cursor', env'⟩ |
        failed
    · have heq : H' = H₂ := by
        simp only [Own.Plain.evalAction, ownLookup, hincH, Sem.Result.ofOption,
          Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
      subst heq
      have heap' : CellsHeapState P pairs H' addresses mem' external (owned' ++ slotVals) context
          base bump limit regionBytes slots lists :=
        CellsHeapState.of_heap heap
          (ready'.congr_external (funext fun l => by
            have h1 := refsAll l
            simp only [holdRoots, refsIn] at h1 ⊢; omega))
          kinds (actions_heapOk heap.arr.ordered hsingle)
          (heap.arr.compatible.changeCount hincH) (ArrBodiesBack.of_liveBack hlb hsize)
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered kinds hlb hbnd (rcCtx_inc_avail_sub hinc)
        (fun z v ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
      have frame' : CellsFrameState F P pairs slow lp addresses H'
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'⟩
          env := env'.withRest tail
          below63 := before.frame.below63
          bounded := by rw [hsize]; exact before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : CellsActivation F P pairs slow lp H' addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.inc hinc
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_inc hinc
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb
            (fun s hs => by rw [rset_inc hinc] at hs; exact hs)
          user := before.user }
      exact CellsResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb kinds
        (Nat.le_add_right _ _)
        (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
          (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
          function { source with rest := tail } afterF mem' context base bump limit regionBytes
          slots lists callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap failed
  · -- a raw or guaranteed-immediate register: the elided binding of the dummy
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases hw with hw | himm
      · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
        have hraw : (cellsTablesOf F P pairs slow).varWidth source.fn x = some sw := by
          rw [cellsTablesOf_varWidth]; exact hsw
        obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
        obtain ⟨nv, rfl, _, _⟩ := RawW.RawValW.lit hrv
        intro l h; cases h
      · have hav : Γ.avail x = true := by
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
        exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.arr.compatible
    have hH : H' = H := by
      cases hv : value with
      | loc l => exact absurd hv (hnoLoc l)
      | lit _ | ctor0 _ | erased =>
        simp only [Own.Plain.evalAction, ownLookup, hv, Own.Rc.inc, Own.Rc.changeCount,
          Sem.Result.ofOption, Sem.Result.ok.injEq] at ownAction
        exact ownAction.symm
    subst H'
    have hlt : source.fn < P.base.size :=
      by rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
         exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
    have hsupply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
    have hreal : first < supOf function := CellsCursor.bind_lt_supOf
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
    have envSup : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses
        (supOf function) { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' }
        target.env :=
      { words := { dom := fun h => Nat.lt_of_lt_of_le (before.frame.env.words.dom h) hsupply
                   word := before.frame.env.words.word }
        raws := before.frame.env.raws
        imm := before.frame.env.imm
        wl := before.frame.env.wl }
    have hbal : Own.Rc.Balance H external (roots ++ slotVals) :=
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
        (balance_of_ready heap.arr.ready)
    obtain ⟨-, stepped | failed⟩ := CellsCursor.step_arg
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
      (facts.funOk source.fn function hlt before.frame.lookup)
      (facts.defs source.fn function hlt before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup)
      envSup (Nat.le_refl _) hreal (H' := H) (v := .lit (.nat 0)) rfl
      (by rw [hdummy]; intro _ h; cases h) (heap.slowHeap hbal) callers
    · obtain ⟨afterF, c, mem', bump', slots', lists', w, hrun, trace, cursor', -, slowStep,
        -, -, hkeep, -, -⟩ := stepped
      have hsame : Own.Rc.holdRoots external (roots ++ slotVals) =
          Own.Rc.holdRoots external (owned' ++ slotVals) := funext fun l => by
        have h1 := refsAll l
        have hrv0 : refsIn l [value] = 0 := by
          cases hv : value with
          | loc l' => exact absurd hv (hnoLoc l')
          | lit _ | ctor0 _ | erased => simp [refsIn]
        simp only [holdRoots, refsIn, refsIn_append] at h1 hrv0 ⊢; omega
      have heap' : CellsHeapState P pairs H addresses mem' external (owned' ++ slotVals) context
          base bump' limit regionBytes slots' lists' :=
        (CellsHeapState.of_slowHeap slowStep.inv).1.congr_roots hsame
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered slowStep.kinds (LiveBack.refl H) hbnd (rcCtx_inc_avail_sub hinc)
        (fun z v ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
      have env' : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses
          (funcFirst bodies source.fn sourceFunction) { source with rest := tail } afterF.env :=
        ((before.frame.env.of_keep fun y hy =>
            hkeep y (Nat.lt_of_lt_of_le hy hsupply)
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hfirst))).mono
          (fun _ _ _ => rfl)).withRest tail
      have frame' : CellsFrameState F P pairs slow lp addresses H
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'.withEnvs source.env afterF.env afterF.dsts⟩
          env := env'
          below63 := before.frame.below63
          bounded := before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : CellsActivation F P pairs slow lp H addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.inc hinc
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_inc hinc
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned (LiveBack.refl H)
            (fun s hs => by rw [rset_inc hinc] at hs; exact hs)
          user := before.user }
      exact CellsResultAt.prefix (by rw [arr_state_eq before.running]; exact trace) hreach hpriv
        ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H) slowStep.kinds
        (Nat.le_add_right _ _)
        (by
          rw [← arr_state_eq hrun]
          exact next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
            function { source with rest := tail } afterF mem' context base bump' limit regionBytes
            slots' lists' callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap (by rw [arr_state_eq before.running]; exact failed)

end RcResults

/-! ## Releases -/

/-- The consumed form of a `dec` marker: the marker itself (a counted release), the static drop's
call of `freeLeaf`, or, on a raw or guaranteed-immediate register, the elided binding of the dummy. -/
theorem cellsConsume_dec {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dummy x : Nat}
    {uniqSets : ArrayUniq.ProgramUniqSets} {out : Cfg.Instr}
    (hc : ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets true true =
      .ok out) :
    (L.varWidth f x = none ∧ ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false ∧
      ArrayNative.staticDrop L uniqSets f x = false ∧
      out = marker P.base.size dummy (.dec x)) ∨
    (L.varWidth f x = none ∧ ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false ∧
      ArrayNative.staticDrop L uniqSets f x = true ∧
      out = .bind dummy (.fir (.call (ArrayNative.freeLeafId l) [.var x]))) ∨
    (((L.varWidth f x).isSome = true ∨ ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) ∧
      out = .bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  cases hw : L.varWidth f x with
  | none =>
    cases hi : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) with
    | false =>
      cases hs : ArrayNative.staticDrop L uniqSets f x with
      | false =>
        simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, hi, hs,
          Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hc
        exact .inl ⟨rfl, rfl, rfl, hc.symm⟩
      | true =>
        simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, hi, hs,
          Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hc
        exact .inr (.inl ⟨rfl, rfl, rfl, hc.symm⟩)
    | true =>
      simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, hi, Option.isSome_none,
        Bool.false_or, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      exact .inr (.inr ⟨.inr rfl, hc.symm⟩)
  | some w =>
    simp only [ArrayNative.consume, reserved_marker, decode_marker, hw, Option.isSome_some,
      Bool.true_or, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
    exact .inr (.inr ⟨.inl rfl, hc.symm⟩)

theorem rcCtx_release_avail_sub {Γ : Ctx}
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

theorem rcCtx_take_avail {Γ Γ' : Ctx} {x : Fir.Var} (h : Γ.take x = .ok Γ') :
    Γ.avail x = true := by
  rcases Own.Plain.Ctx.take_ok h with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
  · simp [Own.Plain.Ctx.avail_eq, hi]
  · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens, Src.NatMap.getD, hn]

theorem rcCtx_dec_avail_sub {Γ Γ' : Ctx} {x : Fir.Var}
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
    exact hw.avail (rcCtx_release_avail_sub he1 hz)

section RcDec
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- The release of a tagged register `x` at the head of the frame's rest, in either consumed form:
the release wrapper's call (`cells_dec_step`) or, for a static drop, the call of `freeLeaf`
(`cells_free_step`). The static drop's premise `hleaf` is needed only on that form. -/
theorem cells_release_step
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {U : ArrayUniq.ProgramUniqSets} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : (consumed P pairs).fun? source.fn = some fd)
    (cursor : CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp source target)
    {d x : Nat} {out : Cfg.Instr} {tail : List Cfg.Instr} (head : source.rest = out :: tail)
    (hform : ((cellsL F P).varWidth source.fn x = none ∧
        ArrayNative.isImmShape P (cellsL F P).cert (((cellsL F P).cert.fn source.fn).var x) = false ∧
        ArrayNative.staticDrop (cellsL F P) U source.fn x = false ∧
        out = marker P.base.size d (.dec x)) ∨
      ((cellsL F P).varWidth source.fn x = none ∧
        ArrayNative.isImmShape P (cellsL F P).cert (((cellsL F P).cert.fn source.fn).var x) = false ∧
        ArrayNative.staticDrop (cellsL F P) U source.fn x = true ∧
        out = .bind d (.fir (.call (ArrayNative.freeLeafId (layoutOf P)) [.var x]))))
    (dummy : (cellsTablesOf F P pairs slow).varWidth source.fn d = none)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (hbelow63 : (cellsTablesOf F P pairs slow).below63 source.fn x = true → ImmVal value)
    (hleaf : ArrayNative.staticDrop (cellsL F P) U source.fn x = true →
      ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
        ∀ kk, Own.Rc.refsIn kk body.fields = 0)
    (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem (fun l => ext l + Own.Rc.refsIn l [value]) ctx
      base bump limit slots lists)
    {bound : Nat}
    (env : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) fd addresses bound source
      target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ (H₂ : Own.Heap true) (mem' : X86.Memory) (slots' : List Slot)
      (lists' : Nat → List Lir.Word) (cost : Nat) (afterF : Lir.Frame),
      afterF.dsts = [] ∧ Own.Rc.dropAll H [value] = some H₂ ∧
      UnifiedAllocatorReady H₂ addresses mem' ext ctx base bump limit slots' lists' ∧
      ArrKindsPreserved H H₂ addresses addresses mem mem' ∧ LiveBack H H₂ ∧
      Sem.Star (Lir.semStep lp) { mem := mem, ctx := ctx, stack := target :: callers }
        cost { mem := mem', ctx := ctx, stack := afterF :: callers } ∧
      CellsCursor (cellsTablesOf F P pairs slow) (consumed P pairs) lp
        { source with rest := tail } afterF ∧
      CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) fd addresses bound
        { source with rest := tail } afterF.env := by
  have tagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [cellsTablesOf_varWidth]; rcases hform with ⟨hw, _⟩ | ⟨hw, _⟩ <;> exact hw
  have himm : (cellsTablesOf F P pairs slow).immVar source.fn x = true ∨
      (cellsTablesOf F P pairs slow).below63 source.fn x = true → ImmVal value := fun h =>
    h.elim
      (fun hx => env.imm x value
        (by
          rw [cellsTablesOf_eq] at hx
          have hc := cellTables_immVar (l := layoutOf P) (L := cellsL F P)
            (slow := cellsSlow F P slow) (bounded := NatCells.boundedRegs (cellsArrL F) F)
            (bounded63 := NatCells.boundedRegs63 (cellsArrL F) F)
            (natMap_inv_ofList pairs) lookup x
          rw [← cellsTablesOf_eq] at hc
          rwa [← hc]) frameLookup)
      hbelow63
  rcases hform with ⟨_, _, _, rfl⟩ | ⟨_, _, hsd, rfl⟩
  · exact cells_dec_step (d := d) (x := x) (g := P.base.size + 1)
      (tail := tail) lookup cursor head (cellsTablesOf_dec_abi F P pairs slow).1
      (cellsTablesOf_dec_abi F P pairs slow).2 tagged dummy prog.runtime.decWrap
      prog.runtime.decProc frameLookup (fun _ => himm) absent ready env running callers
  · exact cells_free_step lookup cursor head
      (cellsTablesOf_freeLeaf_abi F P pairs slow).1 (cellsTablesOf_freeLeaf_abi F P pairs slow).2
      tagged dummy prog.freeLeaf frameLookup (fun _ => himm) (hleaf hsd) absent ready
      env running callers

/-- **`dec x; k`** at `Heap true` (the analogue of `arr_physical_dec`). The marker is the release
wrapper's call (`cells_dec_step`), the static drop's call of `freeLeaf` (`cells_free_step`), or,
on a raw `x`, the elided binding of its dummy, whose value is then an immediate the release leaves
alone. Outside premise: `dummyTagged` (a marker's dummy register has no raw width). -/
theorem cells_dec_result (facts : CellsFunFacts F bodies P pairs slow)
    (dummyTagged : ∀ (f : Nat) (sfd : Fir.Fun) (d : Nat), F.fun? f = some sfd →
      funcFirst bodies f sfd ≤ d → (cellsL F P).varWidth f d = none) :
    DecResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdec, typed⟩ := Own.Plain.checkCode_dec before.typed
  obtain ⟨value, H', owned', ownLookup, refs, ownAction, state, -, hreach, hpriv⟩ :=
    Own.Plain.dec_step_refs before.owned hdec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some value := sub x value ownLookup
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have layout : At F P source ownedEnv ownedJoins (Own.Plain.actionPrefix [.dec x] k) rslots :=
    before.layout
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, tail, head, after, hfirst, absent⟩ :=
    cells_prefix_marker adm.scopedProgram layout sourceLookup words0
  have hsingle : Own.Plain.evalActions ownedEnv H [.dec x] = .ok H' := by
    simp [Own.Plain.evalActions, ownAction, Sem.Result.bind]
  have hsize : H'.size = H.size := actions_size hsingle
  have hdummy : (cellsTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [cellsTablesOf_varWidth]; exact dummyTagged _ _ _ sourceLookup hfirst
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => Own.Rc.holdRoots external (owned' ++ slotVals) l + refsIn l [value])
      context base bump limit slots lists := by
    refine heap.arr.ready.congr_external ?_
    funext l; have h1 := refs l; simp only [holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  have hcons := before.frame.cursor
  obtain ⟨rest, hmap, cursor⟩ := hcons
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
    intro ht
    rcases cellsConsume_dec hout with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩
    · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
  have hden : ∀ z v, Γ'.avail z = true → ownedEnv.get? z = some v →
      ∃ w, Own.Proof.Den H' v w := fun z v ha hz => by
    obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
    have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
    exact ⟨w', hdw⟩
  rcases or_assoc.mpr (cellsConsume_dec hout) with hcounted | ⟨hw, rfl⟩
  · -- a tagged register: the counted release or the static drop
    have hleaf : ArrayNative.staticDrop (cellsL F P) (arrUniqSetsOf F bodies borrows uniqs true)
        source.fn x = true → ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
          ∀ kk, refsIn kk body.fields = 0 := by
      intro hsd l hl
      have hsd' := hsd
      simp only [ArrayNative.staticDrop, Bool.and_eq_true, Bool.not_eq_true'] at hsd'
      obtain ⟨⟨huniqDec, harr⟩, hnb⟩ := hsd'
      have hcls := DropUniq.isUniqDec_get? huniqDec
      rcases DropUniq.UniqDecsOkSome.classified before.uniqDecsOk before.uok hcls with
        himm | huniq
      · obtain ⟨v', hv', himmV⟩ := before.owned.immOk x himm
        have hvv : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
        rw [hvv] at himmV
        exact absurd hl (himmV l)
      · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk x huniq
        have hvv : v' = .loc l :=
          Option.some.inj (hv'.symm.trans (ownLookup.trans (congrArg some hl)))
        rw [hvv] at hvu
        obtain ⟨b, hcb, _, _, _⟩ := hvu
        refine ⟨b, hcb, ?_⟩
        obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
        have hrep := before.shape.envRepOk x value (rcCtx_take_avail ht) ownLookup
        rw [hl] at hrep
        cases hs : ((cellsL F P).cert.fn source.fn).var x with
        | arr e len =>
          rw [hs] at hrep
          have hpk : (Raw.shapeElemKindToRt e.elemKind).isBoxed = false := by
            simpa [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hs] using hnb
          exact ValRepOk_packed_noRefs heap.arr.ready heap.arr.ordered hrep hpk l 1 b rfl hcb
        | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at harr
    obtain ⟨H₂, mem', slots', lists', cost, afterF, hrun, hdrop, ready', kinds,
      hlb, trace, cursor', env'⟩ :=
      cells_release_step (source := { source with rest := out :: rest' }) prog
        before.frame.lookup cursor rfl hcounted hdummy frameLookup
        (fun hb => before.frame.below63 x value hb frameLookup) hleaf
        (absent first (Nat.le_refl _)) hreadySplit
        (before.frame.env.withRest _) before.running callers
    have heq : H' = H₂ := by
      simp only [Own.Plain.evalAction, ownLookup, hdrop, Sem.Result.ofOption,
        Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst heq
    have heap' : CellsHeapState P pairs H' addresses mem' external (owned' ++ slotVals) context
        base bump limit regionBytes slots' lists' :=
      CellsHeapState.of_heap heap ready' kinds
        (actions_heapOk heap.arr.ordered hsingle) (heap.arr.compatible.dropAll H [value] hdrop)
        (ArrBodiesBack.of_liveBack hlb hsize)
    have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
      heap.arr.ordered kinds hlb hbnd (rcCtx_dec_avail_sub before.owned.pre.epochs hdec) hden
    have frame' : CellsFrameState F P pairs slow lp addresses H'
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cursor'⟩
        env := env'.withRest tail
        below63 := before.frame.below63
        bounded := by rw [hsize]; exact before.frame.bounded
        compatible := before.frame.compatible
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have activation : CellsActivation F P pairs slow lp H' addresses mem' external live Γ' Δ
        sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
        (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := state
        typed := typed
        layout := after
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hrun
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := before.uok.dec hdec
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk.dec
        joinsDecsOk := before.joinsDecsOk
        projNotIn := before.projNotIn.of_dec hdec
        slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb
          (fun s hs => by rw [rset_dec hdec] at hs; exact hs)
        user := before.user }
    exact CellsResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb kinds
      (Nat.le_add_right _ _)
      (next H' addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
        (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
        function { source with rest := tail } afterF mem' context base bump limit regionBytes
        slots' lists' callers sourceLookup activation heap')
  · -- a raw or guaranteed-immediate register: the elided binding of the dummy
    have hnoLoc : ∀ l, value ≠ .loc l := by
      rcases hw with hw | himm
      · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
        have hraw : (cellsTablesOf F P pairs slow).varWidth source.fn x = some sw := by
          rw [cellsTablesOf_varWidth]; exact hsw
        obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
        obtain ⟨nv, rfl, _, _⟩ := RawW.RawValW.lit hrv
        intro l h; cases h
      · obtain ⟨Γ₁, ht, _⟩ := Own.Plain.Ctx.dec_ok hdec
        obtain ⟨v', w', hv', hfw', hden'⟩ := before.owned.den x (rcCtx_take_avail ht)
        have hveq : v' = value := Option.some.inj (hv'.symm.trans ownLookup)
        subst hveq
        exact isImmShape_no_loc himm hden' (before.shape.envOk x w' hfw') heap.arr.compatible
    have hd0 : Own.Rc.dropAll H [value] = some H := by
      cases hv : value with
      | loc l => exact absurd hv (hnoLoc l)
      | lit _ | ctor0 _ | erased => simp [Own.Rc.dropAll, Own.Rc.releaseOne]
    have hH : H' = H := by
      simp only [Own.Plain.evalAction, ownLookup, hd0, Sem.Result.ofOption,
        Sem.Result.ok.injEq] at ownAction
      exact ownAction.symm
    subst H'
    have hlt : source.fn < P.base.size := by
      rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
      exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
    have hsupply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
    have hreal : first < supOf function := CellsCursor.bind_lt_supOf
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
    have envSup : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses
        (supOf function) { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' }
        target.env :=
      { words := { dom := fun h => Nat.lt_of_lt_of_le (before.frame.env.words.dom h) hsupply
                   word := before.frame.env.words.word }
        raws := before.frame.env.raws
        imm := before.frame.env.imm
        wl := before.frame.env.wl }
    have hbal : Own.Rc.Balance H external (roots ++ slotVals) :=
      (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
        (balance_of_ready heap.arr.ready)
    obtain ⟨-, stepped | failed⟩ := CellsCursor.step_arg
      (source := { source with rest := .bind first (.fir (.arg (.lit (.nat 0)))) :: rest' })
      before.frame.lookup cursor rfl
      (facts.funOk source.fn function hlt before.frame.lookup)
      (facts.defs source.fn function hlt before.frame.lookup)
      (facts.immT source.fn function before.frame.lookup)
      envSup (Nat.le_refl _) hreal (H' := H) (v := .lit (.nat 0)) rfl
      (by rw [hdummy]; intro _ h; cases h) (heap.slowHeap hbal) callers
    · obtain ⟨afterF, c, mem', bump', slots', lists', w, hrun, trace, cursor', -, slowStep,
        -, -, hkeep, -, -⟩ := stepped
      have hsame : Own.Rc.holdRoots external (roots ++ slotVals) =
          Own.Rc.holdRoots external (owned' ++ slotVals) := funext fun l => by
        have h1 := refs l
        have hrv0 : refsIn l [value] = 0 := by
          cases hv : value with
          | loc l' => exact absurd hv (hnoLoc l')
          | lit _ | ctor0 _ | erased => simp [refsIn]
        simp only [holdRoots, refsIn, refsIn_append] at h1 hrv0 ⊢; omega
      have heap' : CellsHeapState P pairs H addresses mem' external (owned' ++ slotVals) context
          base bump' limit regionBytes slots' lists' :=
        (CellsHeapState.of_slowHeap slowStep.inv).1.congr_roots hsame
      have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
        heap.arr.ordered slowStep.kinds (LiveBack.refl H) hbnd
        (rcCtx_dec_avail_sub before.owned.pre.epochs hdec) hden
      have env' : CellsEnvRel (cellsTablesOf F P pairs slow) (cellsW F P) function addresses
          (funcFirst bodies source.fn sourceFunction) { source with rest := tail } afterF.env :=
        ((before.frame.env.of_keep fun y hy =>
            hkeep y (Nat.lt_of_lt_of_le hy hsupply)
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hfirst))).mono
          (fun _ _ _ => rfl)).withRest tail
      have frame' : CellsFrameState F P pairs slow lp addresses H
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          (arrUniqSetsOf F bodies borrows uniqs true) :=
        { lookup := before.frame.lookup
          cursor := ⟨rest', hrest', cursor'.withEnvs source.env afterF.env afterF.dsts⟩
          env := env'
          below63 := before.frame.below63
          bounded := before.frame.bounded
          compatible := before.frame.compatible
          fused := fun block hb init c a a' hf hr => by
            rw [nf hr block hb] at hf; cases hf
          tested := fun block hb init c a a' hf _ _ hr => by
            rw [nf hr block hb] at hf; cases hf }
      have activation : CellsActivation F P pairs slow lp H addresses mem' external live Γ' Δ
          sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
          (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
          borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
          (uniqVars.erase x) (!Own.Plain.mapHasEnsureUnique bodies)
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
        { owned := state
          typed := typed
          layout := after
          frame := frame'
          shape := shape'
          scope := before.scope
          running := hrun
          noToList := before.noToList
          joinsNoToList := before.joinsNoToList
          uok := before.uok.dec hdec
          uniqSetsOk := before.uniqSetsOk
          joinsUniqOk := before.joinsUniqOk
          uniqDecsOk := before.uniqDecsOk.dec
          joinsDecsOk := before.joinsDecsOk
          projNotIn := before.projNotIn.of_dec hdec
          slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned (LiveBack.refl H)
            (fun s hs => by rw [rset_dec hdec] at hs; exact hs)
          user := before.user }
      exact CellsResultAt.prefix (by rw [arr_state_eq before.running]; exact trace) hreach hpriv
        ⟨Nat.le_refl _, fun _ _ => rfl⟩ (LiveBack.refl H) slowStep.kinds
        (Nat.le_add_right _ _)
        (by
          rw [← arr_state_eq hrun]
          exact next H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
            (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins sourceFunction
            function { source with rest := tail } afterF mem' context base bump' limit regionBytes
            slots' lists' callers sourceLookup activation heap')
    · exact CellsResultAt.of_failsHeap (by rw [arr_state_eq before.running]; exact failed)

end RcDec

end IxCC.Cfg.Rc.Proof.Array.Cells
