import IxCC.Rt.Rc.Proof.LayListRcBase
import IxCC.Rt.Rc.Array.Proof.OpsListBoxed
import IxCC.Cfg.Rc.Proof.Array.InlineRuntime
import IxCC.Cfg.Rc.Proof.Array.ReuseInline
import IxCC.Cfg.Rc.Proof.FastDecArr

/-! # Plain-RC `layList` Array-Using (`hasArrPrim = true`) Bridge (`IxCC.Rt.Rc.Proof.LayListRcArr`) -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Proof

open IxCC.Lir
open IxCC.X86 (Memory Driver)
open IxCC.X86.Exe.Bytes (consHeader byteWord nilWord writeCells layList
  writeCells_nil writeCells_cons writeCells_snoc writeCells_addr writeCells_head
  writeCells_outside write_bytes_perm write_bytes_congr)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64
  firByteList)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes dynamicHeader)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind FreeChain freeHeadAddress
  bumpAddress limitAddress bumpAddress_eq limitAddress_eq)
open IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Recheck.RcReplay
open IxCC.Sem (Result Sim ClockMono)

/-! ## Section 3: Array-using (`hasArrPrim = true`) bridge (`bytesArrEntry_sim_fir`) -/

theorem incAll_odd {mem : Memory} :
    ∀ {xs : List Word}, (∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = true) → IncAll mem xs mem
  | [], _ => .nil mem
  | y :: _, hodd =>
    .cons (.inl ⟨hodd y List.mem_cons_self, rfl⟩)
      (incAll_odd fun z hz => hodd z (List.mem_cons_of_mem _ hz))

theorem countWords_odd_false {xs : List Word}
    (hodd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = true) (x : Nat) :
    ¬ CountWords xs x := by
  intro ⟨y, hy, hnot, _⟩
  rw [hodd y hy] at hnot
  cases hnot

theorem arrElemRel_byteWords (addresses : AddressMap) :
    ∀ bs : List UInt8,
      ListRel (arrElemRel addresses .boxed) (bs.map fun b => Own.RVal.lit (.nat b.toNat)) (bs.map byteWord)
  | [] => .nil
  | b :: bs => by
    refine .cons ?_ (arrElemRel_byteWords addresses bs)
    have hlt : b.toNat < Rt.natLimit := by
      have := b.toNat_lt; unfold Rt.natLimit; omega
    simp only [arrElemRel, valueWord, Rt.natWord, hlt, ↓reduceIte, byteWord]

private theorem den_byteLits {H : Own.Heap} :
    ∀ bs : List UInt8,
      Sem.Forall2 (Own.Proof.Den H) (bs.map fun b => Own.RVal.lit (.nat b.toNat))
        (bs.map fun b => Fir.Val.lit (.nat b.toNat))
  | [] => .nil
  | b :: bs => .cons (Own.Proof.den_lit H (.nat b.toNat)) (den_byteLits bs)

private theorem allBoxed_byteLits {H : Own.Heap} {addresses : AddressMap} {mem : Memory} :
    ∀ bs : List UInt8,
      ∀ v ∈ bs.map fun b => Own.RVal.lit (.nat b.toNat),
        RawW.AllBoxed (arrRepModel H addresses mem) v := by
  intro bs v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  exact .atom rfl rfl

/-- Single-cell unified heap invariant for a freshly allocated non-empty boxed byte array at
location `0`, address `b`, class `cls`, capacity `cap`, with `refs = 1` and empty free lists. -/
private theorem singleArrCell_ready {mem : Memory} {ctx base bump limit b : Word}
    {cls cap : Nat} {bs : List UInt8}
    (hne : 0 < bs.length)
    (hcell : ArrCell mem b 1 cls cap .boxed (bs.map byteWord))
    (halloc : ArrayAllocator mem ctx base bump limit (fun _ => []))
    (hloc : Allocated base bump (fun _ => []) b (classBytes cls))
    (hstep : ∀ x, base.toNat ≤ x → x < bump.toNat → b.toNat ≤ x ∧ x < b.toNat + classBytes cls) :
    let H : Own.Heap := ({} : Own.Heap).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩ |>.2
    let addresses : AddressMap := fun l => if l = 0 then some b else none
    UnifiedAllocatorReady H addresses mem (fun l => if l = 0 then 1 else 0)
      ctx base bump limit [⟨b, cls, .live 0⟩] (fun _ => []) := by
  intro H addresses
  have hHcell : ∀ l, H.cell? l = if l = 0 then some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩) else none := by
    intro l
    cases l with
    | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap) _
    | succ k => exact alloc_cell_none (H := ({} : Own.Heap)) (by simp [Own.Heap.size])
  have hcls1 : 1 ≤ cls := by have := hcell.shell.cls_lo; unfold minArrayClass at this; omega
  have hclsMax : cls ≤ maxClass := hcell.shell.cls_hi
  have hedge : ∀ l, Own.Rc.edgeCount H l = 0 := by
    intro l
    have h0 : Own.Rc.refsIn l (bs.map fun b => Own.RVal.lit (.nat b.toNat)) = 0 :=
      Own.Plain.refsIn_zero_of_avoid fun v hv => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
    show Own.Rc.total (Own.Rc.fieldRefs l) ((({} : Own.Heap).alloc .rc _).2.cells).toList = 0
    simp [Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
  refine
    { idle :=
        { balance := fun k => by
            cases k with
            | zero => simp [Own.Rc.dynCount, hHcell 0, hedge 0, unifiedCursorTokens, Own.Rc.refsIn]
            | succ k => simp [Own.Rc.dynCount, hHcell (k + 1), hedge (k + 1), unifiedCursorTokens, Own.Rc.refsIn]
          fields_live := fun l refs body child hc hmem => by
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨_, _, rfl⟩ := hc
              obtain ⟨b', _, hb'⟩ := List.mem_map.mp hmem
              cases hb'
            · cases hc
          bounds := ⟨halloc.base_le_bump, halloc.bump_le_limit, halloc.limit_fit⟩
          slot_valid := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨hcls1, hclsMax, hcell.shell.aligned, hcell.shell.nonzero, hloc.1, hloc.2.1⟩
          slot_disjoint := fun i j si sj hi hj hij => by
            cases i <;> cases j
            · exact absurd rfl hij
            · simp at hj
            · simp at hi
            · simp at hi
          slot_accounted := fun n h1 h2 =>
            ⟨⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, hstep n h1 h2⟩
          slot_live := fun s hs l hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
            exact ⟨1, _, by rw [hHcell 0]; rfl, rfl,
              .arr (by simp) (by simpa using hne) .boxed trivial cap
                (bs.map byteWord) hcell (arrElemRel_byteWords addresses bs)⟩
          placed := fun l refs mode body hc => by
            rw [hHcell l] at hc
            split at hc
            · rename_i hl; subst hl
              simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨rfl, ⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, rfl⟩
            · cases hc
          slot_pending := fun s hs _ _ _ hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
          cursors := trivial
          cursor_distinct := List.nodup_nil
          cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
          pending_exact := fun s hs _ _ _ => by
            simp only [List.mem_singleton] at hs; subst hs
            constructor
            · intro h; cases h
            · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
          free_exact := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          free_distinct := fun _ => List.nodup_nil
          free_placed := by intro _ _ h; cases h
          free_chains := fun _ => trivial
          free_heads := halloc.free_heads
          head_writable := halloc.head_writable
          context_lower := halloc.context_lower
          context_fit := halloc.context_fit
          context_before := halloc.context_before }
      bump_aligned := halloc.bump_aligned
      bump_word := halloc.bump_word
      limit_word := halloc.limit_word
      bump_writable := halloc.bump_writable
      arena_access := halloc.arena_access }

/-- Direct simulation from `rawPublicArrProgram` to `{ lowered.runtime.program with main := target }`
for any `target` (including runtime wrappers like `wrapOfList`). -/
private theorem raw_to_arrLowered_eval_sim {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : Cfg.Rc.ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : Cfg.Rc.ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (target : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (Cfg.Rc.ArrayInline.arrLoweredClock lowered.runtime.program)
      (fun clock => Lir.eval (rawPublicArrProgram (layoutOf P)
          (Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) target ll)
        clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := target }
        clock words memory context) := by
  have hlen : (Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length =
      (layoutOf P).sourceCount := by
    rw [Cfg.Rc.PtrEq.instrumentFuncs_length]
    simpa [layoutOf] using (functionsRaw_spec hfn).1
  let raw := rawPublicArrProgram (layoutOf P)
    (Cfg.Rc.PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) target ll
  let inl := Cfg.Rc.ArrayInline.inlineProgram (layoutOf P) raw
  let inst := Cfg.Rc.ArrayInline.finishProgram (layoutOf P) raw
  have hrt : Cfg.Rc.ArrayInline.ArrRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrRuntimeFuncs hlen target ll
  have hrtReuse : Cfg.Rc.ArrayInline.ArrReuseRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrReuseRuntimeFuncs hlen target ll
  have hdecGe : (layoutOf P).sourceCount ≤ (layoutOf P).decProc := by
    simp only [Cfg.Rc.Native.Layout.decProc, Cfg.Rc.Native.Layout.incProc]; omega
  have hdecInl : inl.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
    rw [Cfg.Rc.ArrayInline.inlineProgram_get_ge (layoutOf P) raw hdecGe]
    exact hrt.decProc
  have hsplitEq : { lowered.runtime.program with main := target } = inst.splitCriticalEdges :=
    arr_inlined_program_eq accepted hca hfn target
  have hleInst : ∀ n, Lir.fuelFor inst n ≤ Lir.fuelFor lowered.runtime.program n := fun n => by
    have h1 := Cfg.Rc.Inline.fuelFor_le_split inst n
    have hsame : Lir.fuelFor inst.splitCriticalEdges n = Lir.fuelFor lowered.runtime.program n := by
      rw [← hsplitEq]; rfl
    omega
  have hle : ∀ n, Lir.fuelFor inl n ≤ Lir.fuelFor lowered.runtime.program n := fun n =>
    Nat.le_trans (Cfg.Rc.FastDecArr.fuelFor_le_install hdecInl n) (hleInst n)
  have hfuel : ∀ k, Cfg.Rc.ArrayInline.arrInlineClock inl k ≤
      Cfg.Rc.ArrayInline.arrInlineClock lowered.runtime.program k := by
    intro k
    have hmono : ∀ {a b}, a ≤ b →
        Lir.fuelFor lowered.runtime.program a ≤ Lir.fuelFor lowered.runtime.program b :=
      fun hab => by unfold Lir.fuelFor; exact Nat.mul_le_mul_right _ (by omega)
    unfold Cfg.Rc.ArrayInline.arrInlineClock
    dsimp only
    have h0 := hle k
    have hk1 : k + 4 * Lir.fuelFor inl k ≤ k + 4 * Lir.fuelFor lowered.runtime.program k := by omega
    have h1 := Nat.le_trans (hle (k + 4 * Lir.fuelFor inl k)) (hmono hk1)
    omega
  have hsimInl := Cfg.Rc.ArrayInline.inlineProgram_sim_clock hrt hrtReuse words memory context hfuel
  have hsimInst : Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor lowered.runtime.program k)
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval inst clock words memory context) :=
    Cfg.Rc.FastDecArr.install_sim_clock hdecInl words memory context (fun k => by
      have := hleInst k
      change k + 3 * Lir.fuelFor inst k ≤ k + 3 * Lir.fuelFor lowered.runtime.program k
      omega)
  have hsim2 : Sem.Sim Eq id
      (fun clock => Lir.eval inst clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := target } clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval inst k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · have htr := program_eval_transfer (hsplitEq ▸ Cfg.Rc.Public.Spec.program_split inst) k words memory context hst
        exact ⟨k, by rw [htr]; exact Sem.Result.Refines.refl fun _ => rfl⟩
    timeout := fun k hto => by
      have hst : Lir.eval inst k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((program_eval_transfer (hsplitEq ▸ Cfg.Rc.Public.Spec.program_split inst) k words memory context hst).trans hto) }
  have hcomp12 := Sem.Sim.comp (Lir.eval_mono inst words memory context) hsimInl hsimInst
  exact (Sem.Sim.comp (Lir.eval_mono _ words memory context) hcomp12 hsim2).mono
    (by rintro _ _ ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; rfl)

/-- Helper: step a `bytesArrEntry` call to `wrapFn` given an `.ok ([r], mem2)` or `.resource res`
outcome of `{ prog' with main := wrapFn }`, either yielding a `.resource res` refinement or
simulating `{ prog' with main := rootFn }` via `id`. -/
private theorem bytesArrEntry_step_call {prog' : Program} {entryFn rootFn wrapFn : FunId}
    {sym : String} {rf : Func} {w : Word} {mem1 : Memory} {ctx : Word}
    (hEntry : prog'.funcs[entryFn]? = some (bytesArrEntry sym wrapFn rootFn))
    (hRoot : prog'.funcs[rootFn]? = some { rf with conv := .internal })
    (hRootParams : rf.params.length = 1)
    {k' : Nat} {resW : Lir.Outcome}
    (hEvalWrap : Lir.eval { prog' with main := wrapFn } k' [w] mem1 ctx = resW)
    (hWrapRes : (∃ res, resW = .resource res) ∨ (∃ r mem2, resW = .ok ([r], mem2))) :
    (∀ {α : Type} {R : α → (List Word × Memory) → Prop} (src : Nat → Sem.Result α),
      Sem.Sim R id src (fun k => Lir.eval { prog' with main := entryFn } k [w] mem1 ctx)) ∨
    (∃ r mem2, resW = .ok ([r], mem2) ∧
      Sem.Sim Eq id
        (fun k => Lir.eval { prog' with main := rootFn } k [r] mem2 ctx)
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem1 ctx)) := by
  have hInitEntry : State.initial { prog' with main := entryFn } [w] mem1 ctx =
      some { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] } := by
    simp [State.initial, enter, hEntry, bytesArrEntry, bindParams]
  cases hWrapInit : State.initial { prog' with main := wrapFn } [w] mem1 ctx with
  | none =>
    simp only [Lir.eval, hWrapInit] at hEvalWrap
    rcases hWrapRes with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [← hEvalWrap] at h <;> cases h
  | some sWrap =>
    have hEnterWrap : ∃ frWrap, enter prog' wrapFn [w] = some frWrap ∧
        sWrap = { mem := mem1, ctx, stack := [frWrap] } := by
      unfold State.initial at hWrapInit
      change ((enter prog' wrapFn [w]).bind fun fr => some { mem := mem1, ctx, stack := [fr] }) = some sWrap at hWrapInit
      cases he : enter prog' wrapFn [w] with
      | none => rw [he] at hWrapInit; cases hWrapInit
      | some frW =>
        rw [he] at hWrapInit
        simp only [Option.bind_some, Option.some.injEq] at hWrapInit
        exact ⟨frW, rfl, hWrapInit.symm⟩
    obtain ⟨frWrap, hEnterW, hsWrap⟩ := hEnterWrap
    have hCallStep : semStep { prog' with main := entryFn }
        (State.mk mem1 ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
        .next (State.mk mem1 ctx
          (frWrap :: [{ fn := entryFn, label := 0, pos := 1,
                        env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
      have hBlk : (bytesArrEntry sym wrapFn rootFn).blocks[0]? =
          some { body := #[.call [1] wrapFn [.v 0]], term := .tail rootFn [.v 1] } := rfl
      have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
        simp [evalArgs, Arg.eval]
      have hEnt : enter { prog' with main := entryFn } wrapFn [w] = some frWrap := hEnterW
      unfold semStep Lir.step
      simp only [hEntry, hBlk]
      simp [hArgs, hEnt, Step.toSem]
    have hReachWrap : Sem.Reaches (semStep prog') sWrap k' resW := by
      have hr : Sem.Reaches (semStep { prog' with main := wrapFn }) sWrap k'
          (Lir.eval { prog' with main := wrapFn } k' [w] mem1 ctx) :=
        (Lir.runs_eval hWrapInit) k'
      rw [hEvalWrap] at hr
      exact hr
    rcases hWrapRes with ⟨res, hres⟩ | ⟨r, mem2, hok⟩
    · left
      subst hres
      have hLift : Sem.Reaches (semStep { prog' with main := entryFn })
          { mem := mem1, ctx,
            stack := frWrap :: [{ fn := entryFn, label := 0, pos := 1,
                                  env := ({} : Env).insert 0 w, dsts := [1] }] }
          k' (.resource res) := by
        rw [hsWrap] at hReachWrap
        exact reaches_frame_fail hReachWrap (by simp) _
      intro α R src
      refine sim_of_reaches_resource hInitEntry (c := k' + 1) (r := res) (fun k => ?_) src
      rw [show k + (k' + 1) = (k + k') + 1 by omega]
      exact .charge hCallStep (hLift.mono (by intro h; cases h) (by omega))
    · right
      subst hok
      have hBindRet : bindParams (({} : Env).insert 0 w) [1] [r] = some ((({} : Env).insert 0 w).insert 1 r) := by
        simp [bindParams]
      rw [hsWrap] at hReachWrap
      obtain ⟨cCall, _, hStarCall⟩ := reaches_frame_ok hReachWrap (by simp)
        { fn := entryFn, label := 0, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] } [] hBindRet
      obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
        cases hps : rf.params with
        | nil => simp [hps] at hRootParams
        | cons x xs =>
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp [hps] at hRootParams
      have hBindRoot : bindParams {} ({ rf with conv := .internal } : Func).params [r] =
          some (({} : Env).insert p0 r) := by
        simp [hp0, bindParams]
      have hTail := star_tail1 (p := { prog' with main := entryFn })
        (fn := entryFn) (lbl := 0) (f := bytesArrEntry sym wrapFn rootFn)
        (gFunc := { rf with conv := .internal })
        (blk := { body := #[.call [1] wrapFn [.v 0]], term := .tail rootFn [.v 1] })
        (g := rootFn) (arg := .v 1) (val := r)
        (env := (({} : Env).insert 0 w).insert 1 r)
        (calleeEnv := ({} : Env).insert p0 r) (mem := mem2) (ctx := ctx)
        hEntry rfl rfl (by simp [Arg.eval]) hRoot hBindRoot
      have hInitRoot : State.initial { prog' with main := rootFn } [r] mem2 ctx =
          some { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 r }] } := by
        simp [State.initial, enter, hRoot, hBindRoot]
      have hStarFull : Sem.Star (semStep { prog' with main := entryFn })
          { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
          (1 + cCall + 1)
          { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 r }] } := by
        have h1 : Sem.Star (semStep { prog' with main := entryFn })
            { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
            (cCall + 1)
            { mem := mem2, ctx, stack := [{ fn := entryFn, label := 0, pos := 1, env := (({} : Env).insert 0 w).insert 1 r }] } :=
          .charge hCallStep hStarCall
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hTail
      exact ⟨r, mem2, rfl, sim_of_star_to_initial hInitEntry hInitRoot hStarFull⟩


/-- **Plain-RC array-using (`hasArrPrim = true`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `bytesArrEntry` in `wrapBytesProgram f`
simulates `Fir.run f.fir` on `[firByteArr bs]` viewed through `f.tys 0`. -/
theorem bytesArrEntry_sim_fir {cfg : Recheck.Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    (harr : f.fir.hasArrPrim = true)
    {prog' : Program} {entryFn : FunId}
    (hwrap : wrapBytesProgram f = some (prog', entryFn))
    {rootFn : FunId} {sym : String}
    (hr0 : f.lowered.roots[0]? = some (rootFn, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    {D : Driver} (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    {mem0 : Memory} {base limit : Word} {regionBytes : Nat}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    let entry : Rt.Entry := { fn := rootFn, params := 1, ty := f.tys 0 }
    ∃ clockMap : Nat → Nat,
      Sem.Sim (fun logical out => ViewedArrFirRel f 0 logical (entry.observe (regionBytes / 8) out.1 out.2))
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteArr bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1 entry
  obtain ⟨_, _, _, _, _, generated, checked, _, _⟩ := runFrontUnified_spec accepted
  obtain ⟨original, harrPub, _⟩ := runFrontUnified_original accepted
  obtain ⟨_, pairs, funcs, admission, _⟩ := ArrCodeAdmission.of_public harrPub
  have hlen : funcs.length = (layoutOf f.cfg).sourceCount := by
    simpa [layoutOf] using (functionsRaw_spec admission.lowering).1
  obtain ⟨rootFn', sym', rf, hr0', _, _, hrf, hrfParams, _, hEntryIdx, _, hEntryFunc, _, hRoot', _⟩ :=
    wrapBytesProgram_spec hwrap
  rw [hr0] at hr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hr0'
  obtain ⟨rfl, rfl⟩ := hr0'
  simp only [harr, ↓reduceIte] at hEntryFunc
  have hExported : rootFn ∈ f.fir.exports := by
    rw [← loaded_root_shape_unified accepted]
    exact List.mem_map.mpr ⟨(rootFn, sym), List.mem_of_getElem? hr0, rfl⟩
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, _, hlist1, _, hready1, halloc1, hapart, _⟩ :=
    layList_rc_init hreg hctxLo hready0 hlay
  let bump' := base + UInt64.ofNat (24 * bs.length)
  let wrapFn := Cfg.Rc.ArrayNative.arrOpWrapperId (layoutOf f.cfg) 10
  have hLayoutEq : f.layout = layoutOf f.cfg := rfl
  rw [hLayoutEq] at hEntryFunc
  let instFuncs := Cfg.Rc.PtrEq.instrumentFuncs (layoutOf f.cfg) (arrPtrEqPlan f.fir f.own.borrows) funcs
  have hinstLen : instFuncs.length = (layoutOf f.cfg).sourceCount := by
    rw [Cfg.Rc.PtrEq.instrumentFuncs_length]; exact hlen
  let raw := rawPublicArrProgram (layoutOf f.cfg) instFuncs wrapFn ll
  have hWrapOk := arrRaw_wrapperOk (l := layoutOf f.cfg) (funcs := instFuncs) hinstLen wrapFn ll
  obtain ⟨wrapFn', wf', hEqId, hEqWf, hRawWrap⟩ := hWrapOk.wrapperBoxed .ofList (by decide)
  have hWrapIdEq : wrapFn' = wrapFn := by
    simp only [Cfg.Rc.ArrayNative.arrStaticOpId, arrOpIndex, Option.map_some, Option.some.injEq] at hEqId
    exact hEqId.symm
  subst hWrapIdEq
  have hWfEq : wf' = wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed :=
    Option.some.inj (by simpa [arrOpWrapperFunc] using hEqWf.symm)
  subst hWfEq
  have hRawWrap' : raw.funcs[wrapFn]? = some (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed) := hRawWrap
  have hRawMain : raw.main = wrapFn := rfl
  have hRawOfList : raw.funcs[(Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList]? =
      some (Ops.ofList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ops .boxed) := hWrapOk.ofList
  have hRawSim₀ :=
    raw_to_arrLowered_eval_sim harrPub admission.consuming admission.lowering wrapFn [w] mem1 D.ctx
  have hWrapEq :
      (fun clock => Lir.eval { f.lowered.program with main := wrapFn } clock [w] mem1 D.ctx) =
      fun clock => Lir.eval { original.runtime.program with main := wrapFn } clock [w] mem1 D.ctx := by
    funext k
    rw [runFrontUnified_stub accepted harrPub]
    exact Cfg.Rc.Public.Lowered.stub_eval_ofList harr k [w] mem1 D.ctx
  have hRawSim : Sem.Sim Eq (Cfg.Rc.ArrayInline.arrLoweredClock original.runtime.program)
      (fun clock => Lir.eval raw clock [w] mem1 D.ctx)
      (fun clock => Lir.eval { f.lowered.program with main := wrapFn } clock [w] mem1 D.ctx) := by
    rw [hWrapEq]
    exact hRawSim₀
  have hWrapXfer : ∀ k, Lir.eval { f.lowered.program with main := wrapFn } k [w] mem1 D.ctx ≠ .stuck →
      Lir.eval { prog' with main := wrapFn } k [w] mem1 D.ctx =
        Lir.eval { f.lowered.program with main := wrapFn } k [w] mem1 D.ctx :=
    fun k hreg => wrapBytesProgram_eval_transfer hwrap wrapFn k [w] mem1 D.ctx hreg
  have hRootXfer : ∀ r m k, Lir.eval { f.lowered.program with main := rootFn } k [r] m D.ctx ≠ .stuck →
      Lir.eval { prog' with main := rootFn } k [r] m D.ctx =
        Lir.eval { f.lowered.program with main := rootFn } k [r] m D.ctx :=
    fun r m k hreg => wrapBytesProgram_eval_transfer hwrap rootFn k [r] m D.ctx hreg
  -- Dispatch on empty vs non-empty (room vs refused) byte list
  cases bs with
  | nil =>
    -- Empty ByteArray: `wrapOfList` branches true on odd `w` and returns `[1]` in 0 charges.
    cases hlist1 with
    | nil hwOdd =>
      have hRawOk : Lir.eval raw 0 [w] mem1 D.ctx = .ok ([1], mem1) := by
        have hInitRaw : State.initial raw [w] mem1 D.ctx =
            some (State.mk mem1 D.ctx [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
          simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
        have hStep1 : semStep raw (State.mk mem1 D.ctx [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
            .next (State.mk mem1 D.ctx [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) false := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval, hwOdd, takeEdge, evalArgs, bindParams, Step.toSem]
        have hStep2 : semStep raw (State.mk mem1 D.ctx [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) =
            .done ([1], mem1) := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.i, evalArgs, Arg.eval, Step.toSem]
        exact ((Lir.runs_eval hInitRaw) 0).det (.free hStep1 (.final (by rw [hStep2]; exact .done)))
      obtain ⟨k', hRef⟩ := hRawSim.forward 0 (by rw [hRawOk]; simp)
      rw [hRawOk] at hRef
      have hWrapCase : (∃ res, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res) ∨
          (∃ r mem2, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .ok ([r], mem2) ∧ r = 1 ∧ mem2 = mem1) := by
        generalize hev : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
        cases hRef with
        | ok heq =>
          have hne : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          right; exact ⟨1, mem1, (hWrapXfer k' hne).trans (hev.trans (congrArg Sem.Result.ok heq.symm)), rfl, rfl⟩
        | resource res =>
          have hne : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          left; exact ⟨res, (hWrapXfer k' hne).trans hev⟩
      rcases hWrapCase with ⟨res, hres⟩ | ⟨r, mem2, hok, hr1, hm1⟩
      · rcases bytesArrEntry_step_call hEntryFunc hRoot' hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hr1, hm1] at hok
        rcases bytesArrEntry_step_call hEntryFunc hRoot' hrfParams hok (.inr ⟨1, mem1, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.own.borrows.getD rootFn [])
              (f.own.uniqs.getD rootFn ([], false)).1 [Own.RVal.ctor0 (Fir.arrInfo 0)],
              Own.Plain.UniqVal f.fir.ctors ({} : Own.Heap) (fun _ => 0)
                (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            cases hhd : (f.own.borrows.getD rootFn []).headD false with
            | true => rw [(hbrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .ctor0 (Fir.arrInfo 0) := (hbrwF hhd).2.2 _ v hv
              subst hveq
              intro _ info hofKey
              have hmem : ∃ c ∈ f.fir.ctors, c.key = .arr := by
                unfold Fir.CtorInfo.ofKey at hofKey
                cases hf : f.fir.ctors.find? (·.key == (Fir.arrInfo 0).key) with
                | none => rw [hf] at hofKey; cases hofKey
                | some c =>
                  have hck := List.find?_some hf
                  simp only [Fir.arrInfo, beq_iff_eq] at hck
                  exact ⟨c, List.mem_of_find?_eq_some hf, hck⟩
              have hno := admission.noArrCtor
              rw [Cfg.Rc.generate_ctors generated] at hno
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true, beq_iff_eq,
                not_exists, not_and] at hno
              obtain ⟨c, hc, hck⟩ := hmem
              exact absurd hck (hno c hc)
          have hHold0 : Own.Rc.holdRoots (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) =
              fun _ => 0 := by
            obtain ⟨hEq, _, _⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            have h0 : (fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)]) = fun _ => 0 := by
              funext l; simp [Own.Rc.refsIn]
            have hExt0 : (if (f.own.borrows.getD rootFn []).headD false then
                fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)] else fun _ => 0) = fun _ => 0 := by
              split
              · exact h0
              · rfl
            rw [hExt0, h0] at hEq
            exact hEq
          have hReadyUni : UnifiedAllocatorReady ({} : Own.Heap) (fun _ => none) mem1
              (Own.Rc.holdRoots (fun _ => 0)
                (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]))
              D.ctx bump' bump' limit [] (fun _ => []) := by
            rw [hHold0]
            exact hready1.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
          have hbn0 : bump'.toNat = base.toNat := by simp [bump']
          have hArrHeap : ArrHeapState f.cfg pairs ({} : Own.Heap) (fun _ => none) mem1 (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)])
              D.ctx bump' bump' limit regionBytes [] (fun _ => []) :=
            ⟨hReadyUni, Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, by rw [hbn0]; exact hextent⟩
          have hBal : Own.Rc.Balance ({} : Own.Heap) (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) := by
            intro l
            have h0 := congrFun hHold0 l
            simp only [Own.Rc.holdRoots, Nat.zero_add] at h0
            simp [Own.Rc.dynCount, Own.Heap.cell?, Own.Rc.edgeCount, Own.Rc.total, h0]
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.own.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)],
              Own.Plain.ReachableFrom ({} : Own.Heap) (fun _ => 0) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            cases hhd : (f.own.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hbrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .imm (by simp [Own.Plain.ImmVal])
            | false => rw [(hbrwF hhd).2.1] at hv; cases hv
          have hAllBox : ∀ v ∈ [Own.RVal.ctor0 (Fir.arrInfo 0)],
              RawW.AllBoxed (arrRepModel ({} : Own.Heap) (fun _ => none) mem1) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            exact .arr (k := none) (xs := []) (by simp [arrRepModel]) (fun _ h => by cases h) (fun _ h => by cases h)
          have hRepEmpty : ListRel (fun v w => valueWord (fun _ => none) v = some w)
              [Own.RVal.ctor0 (Fir.arrInfo 0)] [1] :=
            .cons (by simp [valueWord, Rt.ctor0Word, Fir.arrInfo, Fir.CtorInfo.arity]) .nil
          have hEntrySim := runFrontUnified_sim_export accepted harrPub hExported <|
            arr_public_entry_eval_sim admission harrPub hExported sourceLookup
            (.cons (Own.Proof.den_ctor0 {} (Fir.arrInfo 0)) .nil) hBal hBrw hUniq
            hRepEmpty
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact .inr rfl)
            hAllBox (by simp [hparam1]) hArrHeap
          have hProgSim := eval_transfer_sim (hRootXfer 1 mem1) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => by
            obtain ⟨ret, rfl⟩ := hret
            exact arrReturned_view ret entry rfl⟩
  | cons b0 bs' =>
    let bs := b0 :: bs'
    have hne : 0 < bs.length := by simp [bs]
    have hbsLt64 : bs.length < 2 ^ 64 := by
      have hlim := hready0.idle.partition.bounds.2.2
      change (b0 :: bs').length < 2 ^ 64
      omega
    have hOddAll : ∀ y ∈ bs.map byteWord, Cond.holds .tnz .w64 y 1 = true := by
      intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact byteWord_odd b
    have hwEven : Cond.holds .tnz .w64 w 1 = false := by
      cases hlist1 with
      | cons hw _ _ _ _ => exact hw
    -- Helper: step `wrapOfList` from entry to `Ops.ofList`
    have hInitRaw : State.initial raw [w] mem1 D.ctx =
        some { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] } := by
      simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
    have hWrapToBlock2 : Sem.Star (semStep raw)
        { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
        0
        { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }] } := by
      refine .free ?_ (.refl _)
      simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval, hwEven, takeEdge, evalArgs, bindParams, Step.toSem]
    -- Split on whether the boxed array fits in capacity & arena room
    by_cases hFits : bs.length ≤ ElemKind.boxed.maxCap ∧
        AllocRoom bump' limit (fun _ => []) .boxed bs.length
    · obtain ⟨hCap, hRoom⟩ := hFits
      obtain ⟨b, mem2, bump2, lists2, hRetOf, hCell, hAlloc2, hLoc, _, _, _, hStep⟩ :=
        ofList_boxed_step hWrapOk.ofList hWrapOk.fns halloc1 hlist1 hapart
          (by simpa only [bs, List.length_map] using hCap)
          (by simpa only [bs, List.length_map] using hRoom) (incAll_odd hOddAll)
          (fun y hy hev => absurd hev (by rw [hOddAll y hy]; decide))
          (fun y hy hev => absurd hev (by rw [hOddAll y hy]; decide))
          (fun x hx => absurd hx (countWords_odd_false hOddAll x))
      simp only [List.length_map] at hRetOf hCell hLoc hStep
      have hStepInfo : lists2 = (fun _ => []) ∧ b = bump' ∧
          bump2 = bump' + UInt64.ofNat (classBytes (allocClass .boxed bs.length)) := by
        rcases hStep with ⟨hCons, _, _⟩ | hBump
        · cases hCons
        · exact ⟨hBump.2.1, hBump.2.2.1, hBump.2.2.2⟩
      obtain ⟨rfl, hbEq, hbump2Eq⟩ := hStepInfo
      have hRawOk : Lir.eval raw (3 * bs.length + 4) [w] mem1 D.ctx = .ok ([b], mem2) := by
        have hCallOf : Sem.Star (semStep raw)
            (State.mk mem1 D.ctx [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }])
            (3 * bs.length + 4)
            (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }]) := by
          have hCallStep : semStep raw (State.mk mem1 D.ctx
                [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }]) =
              .next (State.mk mem1 D.ctx
                      ({ fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                         label := 0, pos := 0, env := ofListEnv w } ::
                       [{ fn := wrapFn, label := 2, pos := 1,
                          env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
            have hBlk2 : (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed).blocks[2]? =
                some { body := #[.call [1] (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [.v 0]],
                       term := .ret [.v 1] } := rfl
            have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
              simp [evalArgs, Arg.eval]
            have hEntOf : enter raw (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [w] =
                some { fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                       label := 0, pos := 0, env := ofListEnv w } := by
              simp [enter, hRawOfList, Ops.ofList, bindParams, ofListEnv]
            unfold semStep Lir.step
            simp only [hRawWrap', hBlk2]
            simp [hArgs, hEntOf, Step.toSem]
          let frWrapRet : Frame := { fn := wrapFn, label := 2, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] }
          exact .charge hCallStep (hRetOf frWrapRet [] 1 rfl)
        have hRetStep : semStep raw (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }]) =
            .done ([b], mem2) := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, evalArgs, Arg.eval, Step.toSem]
        have hAll := hWrapToBlock2.trans hCallOf
        simp only [Nat.zero_add] at hAll
        have hFin : Sem.Reaches (semStep raw)
            (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }])
            0 (.ok ([b], mem2)) :=
          .final (by rw [hRetStep]; exact .done)
        exact ((Lir.runs_eval hInitRaw) (3 * bs.length + 4)).det
          (by simpa only [Nat.zero_add] using Sem.Reaches.star hAll hFin)
      obtain ⟨k', hRef⟩ := hRawSim.forward (3 * bs.length + 4) (by rw [hRawOk]; simp)
      rw [hRawOk] at hRef
      have hWrapCase : (∃ res, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res) ∨
          (∃ r m2, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .ok ([r], m2) ∧ r = b ∧ m2 = mem2) := by
        generalize hev : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
        cases hRef with
        | ok heq =>
          have hne' : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          right; exact ⟨b, mem2, (hWrapXfer k' hne').trans (hev.trans (congrArg Sem.Result.ok heq.symm)), rfl, rfl⟩
        | resource res =>
          have hne' : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          left; exact ⟨res, (hWrapXfer k' hne').trans hev⟩
      rcases hWrapCase with ⟨res, hres⟩ | ⟨r, m2, hok, hrEq, hm2Eq⟩
      · rcases bytesArrEntry_step_call hEntryFunc hRoot' hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hrEq, hm2Eq] at hok
        rcases bytesArrEntry_step_call hEntryFunc hRoot' hrfParams hok (.inr ⟨b, mem2, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          -- Construct single-cell ArrHeapState for `bs` at location 0, address `b`
          let H : Own.Heap := (({} : Own.Heap).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩).2
          let addresses : AddressMap := fun l => if l = 0 then some b else none
          let ext : Nat → Nat := if (f.own.borrows.getD rootFn []).headD false
            then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0
          obtain ⟨hHoldEq, hBrwT, hBrwF⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) (.loc 0)
          have hHold1 : Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [.loc 0]) =
              (fun l => if l = 0 then 1 else 0) := by
            rw [hHoldEq]; funext l
            by_cases hl : l = 0
            · subst hl; simp [Own.Rc.refsIn]
            · have hne0 : Own.RVal.loc 0 ≠ .loc l := fun h => hl (Own.RVal.loc.inj h).symm
              simp [Own.Rc.refsIn, hl, hne0]
          have hStepAcc : ∀ x, bump'.toNat ≤ x → x < bump2.toNat →
              b.toNat ≤ x ∧ x < b.toNat + classBytes (allocClass .boxed bs.length) := by
            intro x h1 h2
            have hbn2 : bump2.toNat = b.toNat + classBytes (allocClass .boxed bs.length) := by
              rw [hbump2Eq, ← hbEq]
              have hfit : b.toNat + classBytes (allocClass .boxed bs.length) < 2 ^ 63 := hCell.shell.fit
              exact addr_toNat (by omega)
            rw [hbEq] at hbn2 ⊢
            exact ⟨h1, by omega⟩
          have hReadyUni0 := singleArrCell_ready hne hCell hAlloc2 hLoc hStepAcc
          have hReadyUni : UnifiedAllocatorReady H addresses mem2
              (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [.loc 0]))
              D.ctx bump' bump2 limit [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) := by
            rw [hHold1]; exact hReadyUni0
          have hHcell : ∀ l, H.cell? l = if l = 0 then
              some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩) else none := by
            intro l
            cases l with
            | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap) _
            | succ k => exact alloc_cell_none (H := ({} : Own.Heap)) (by simp [Own.Heap.size])
          have hEdge0 : ∀ l, Own.Rc.edgeCount H l = 0 := by
            intro l
            have h0 : Own.Rc.refsIn l (bs.map fun x => Own.RVal.lit (.nat x.toNat)) = 0 :=
              Own.Plain.refsIn_zero_of_avoid fun v hv => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
            show Own.Rc.total (Own.Rc.fieldRefs l) ((({} : Own.Heap).alloc .rc _).2.cells).toList = 0
            simp [Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
          have hHeapOk : Own.Rc.HeapOk H := by
            intro l rc m body hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              refine ⟨rfl, Nat.zero_lt_one, by simp [Fir.arrInfo, Fir.CtorInfo.arity],
                by simp [Fir.arrInfo, Fir.CtorInfo.arity, hne], fun child hmem => ?_⟩
              obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem; cases hx
            · cases hc
          have hCtorOk : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
            intro l refs mode body hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨.inr (.inl ⟨by simp, by simpa using hne⟩), fun v hv => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; trivial⟩
            · cases hc
          have hbnArr : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
          have hArrHeap : ArrHeapState f.cfg pairs H addresses mem2 ext
              (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [.loc 0])
              D.ctx bump' bump2 limit regionBytes [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) :=
            ⟨hReadyUni, hHeapOk, hCtorOk, by omega⟩
          have hBal : Own.Rc.Balance H ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [.loc 0]) := by
            intro l
            have h1 := congrFun hHold1 l
            simp only [Own.Rc.holdRoots] at h1
            rw [h1, hEdge0 l, Own.Rc.dynCount, hHcell l]
            by_cases hl : l = 0 <;> simp [hl]
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.own.borrows.getD rootFn []) [.loc 0],
              Own.Plain.ReachableFrom H ext v := by
            intro v hv
            cases hhd : (f.own.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hBrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .root (by
                show 0 < (if (f.own.borrows.getD rootFn []).headD false = true
                  then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0
                rw [hhd]; simp [Own.Rc.refsIn])
            | false => rw [(hBrwF hhd).2.1] at hv; cases hv
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.own.borrows.getD rootFn [])
              (f.own.uniqs.getD rootFn ([], false)).1 [.loc 0],
              Own.Plain.UniqVal f.fir.ctors H ext
                (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [.loc 0]) v := by
            intro v hv
            cases hhd : (f.own.borrows.getD rootFn []).headD false with
            | true => rw [(hBrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .loc 0 := (hBrwF hhd).2.2 _ v hv
              subst hveq
              refine ⟨_, by rw [hHcell 0]; rfl, ?_, hEdge0 0, ?_⟩
              · show (if (f.own.borrows.getD rootFn []).headD false = true
                  then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0 = 0
                rw [hhd]; rfl
              · rw [(hBrwF hhd).1]; simp [Own.Rc.refsIn]
          have hDen : Sem.Forall2 (Own.Proof.Den H) [.loc 0] [firByteArr bs] :=
            .cons (by simpa [H, Own.Heap.alloc, firByteArr] using
              Own.Proof.den_alloc .rc ({} : Own.Heap) (Fir.arrInfo bs.length) (den_byteLits bs)) .nil
          have hAllBox : ∀ v ∈ [Own.RVal.loc 0], RawW.AllBoxed (arrRepModel H addresses mem2) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            have hKind : cellShapeElemKind addresses mem2 0 = .boxed :=
              cellShapeElemKind_of_liveArrKind (LiveArrKind.of_arrCell (by simp [addresses]) hCell)
            refine .arr (k := some .boxed) (xs := bs.map fun x => .lit (.nat x.toNat)) ?_
              (fun _ hk => Option.some.inj hk.symm) (allBoxed_byteLits bs)
            simp only [arrRepModel, hHcell 0, List.length_map, beq_self_eq_true, ↓reduceIte, hKind]
          have hRepArr : ListRel (fun v w => valueWord addresses v = some w) [.loc 0] [b] :=
            .cons (by simp [valueWord, addresses]) .nil
          have hEntrySim := runFrontUnified_sim_export accepted harrPub hExported <|
            arr_public_entry_eval_sim admission harrPub hExported sourceLookup
            hDen hBal hBrw hUniq hRepArr
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial)
            hAllBox (by simp [hparam1]) hArrHeap
          have hProgSim := eval_transfer_sim (hRootXfer b mem2) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => by
            obtain ⟨ret, rfl⟩ := hret
            exact arrReturned_view ret entry rfl⟩
    · -- Refused: `ofList_refuses` hits `.resource .heap`
      have hRefused : Refused bump' limit (fun _ => []) .boxed bs.length := by
        unfold Refused AllocRoom at *
        by_cases hc : bs.length ≤ ElemKind.boxed.maxCap
        · right
          refine ⟨hc, rfl, ?_⟩
          have hNotRoom : ¬ (bump'.toNat + classBytes (allocClass .boxed bs.length) ≤ limit.toNat) :=
            fun hle => hFits ⟨hc, Or.inr hle⟩
          omega
        · left; omega
      have hRawFail : Lir.eval raw (bs.length + 4) [w] mem1 D.ctx = .resource .heap := by
        have hCallStep : semStep raw (State.mk mem1 D.ctx
              [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }]) =
            .next (State.mk mem1 D.ctx
                    ({ fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                       label := 0, pos := 0, env := ofListEnv w } ::
                     [{ fn := wrapFn, label := 2, pos := 1,
                        env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
          have hBlk2 : (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed).blocks[2]? =
              some { body := #[.call [1] (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [.v 0]],
                     term := .ret [.v 1] } := rfl
          have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
            simp [evalArgs, Arg.eval]
          have hEntOf : enter raw (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [w] =
              some { fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                     label := 0, pos := 0, env := ofListEnv w } := by
            simp [enter, hRawOfList, Ops.ofList, bindParams, ofListEnv]
          unfold semStep Lir.step
          simp only [hRawWrap', hBlk2]
          simp [hArgs, hEntOf, Step.toSem]
        have hRefOf := ofList_refuses hWrapOk.ofList hWrapOk.fns halloc1 hlist1
          (by simpa only [bs, List.length_map] using hbsLt64)
          (by simpa only [bs, List.length_map] using hRefused)
          [{ fn := wrapFn, label := 2, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] }] 0
        simp only [List.length_map, Nat.zero_add] at hRefOf
        have hR : Sem.Reaches (semStep raw)
            { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
            (bs.length + 4) (.resource .heap) := by
          have := Sem.Reaches.star hWrapToBlock2 (.charge hCallStep hRefOf)
          simpa [bs, List.length_cons, Nat.add_assoc] using this
        exact ((Lir.runs_eval hInitRaw) (bs.length + 4)).det hR
      obtain ⟨k', hRef⟩ := hRawSim.forward (bs.length + 4) (by rw [hRawFail]; simp)
      rw [hRawFail] at hRef
      generalize hev : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
      cases hRef with
      | resource res =>
        have hne' : Lir.eval { f.lowered.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
          rw [hev]; intro h; cases h
        have hFailProg : Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res :=
          (hWrapXfer k' hne').trans hev
        rcases bytesArrEntry_step_call hEntryFunc hRoot' hrfParams hFailProg (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h


end IxCC.Rt.Rc.Proof
