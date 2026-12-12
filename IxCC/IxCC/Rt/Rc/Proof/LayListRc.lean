import IxCC.Recheck.Rc.BytesReplay
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Rt.Proof.LayList
import IxCC.Rt.Rc.Array.Proof.OpsListBoxed

/-! # Plain-RC Soundness Bridge for `X86.Exe.Bytes.layList` (`IxCC.Rt.Rc.Proof.LayListRc`)

Bridges the standard-input shell's cell builder (`X86.Exe.Bytes.layList`) into the certified
plain-RC runtime semantics (`Cfg.Rc.Proof.Array.arr_public_entry_eval_sim` and
`Cfg.Rc.Native.Spec.deep_public_entry_eval_sim`) through the entry wrappers of
`Recheck.RcReplay.wrapBytesProgram`, without touching `X86.Exe.Bytes.Proof` or any
counted-heap runtime proof:

1. **Program extension (`wrapBytesProgram_progSim`)**: demoting root 0's `.sysvExport` to
   `.internal` and appending `entryFunc` at `funcs.size` preserves `Lir.eval` identically for
   every pre-existing function (`cx_init`, `wrapOfList`, `rootFn`, all runtime procs).
2. **`layList` geometry (`layList_cells_rc`)**: after `cx_init` + `layList`, the cells written
   into `[base, bump')` form `ListAt mem1 w (bs.map byteWord) cells`, while `ArrayAllocator`
   holds starting at `bump'` with `SrcApart` for every cell in `cells` and `limit` / free-list
   heads / stack budget preserved.
3. **Array-using (`hasArrPrim = true`) bridge (`bytesArrEntry_sim_fir`)**: executing
   `bytesArrEntry` runs `wrapOfList` (empty immediate `1`, or `OpsListBoxed.ofList_boxed`
   producing a fresh dynamic `.boxed` `ArrCell` in `[bump', limit)`, or `OpsList.ofList_refuses`
   yielding `.resource .heap`), constructs `ArrHeapState` + `AllBoxed` + `Balance` + `UniqVal`
   + `ReachableFrom`, and tail-calls `rootFn`, simulating `Fir.run` on `firByteArr bs`.
4. **Array-free (`hasArrPrim = false`) bridge (`bytesListEntry_sim_fir`)**: executing
   `bytesListEntry` re-stamps each `List.cons` cell's header in-place to
   `Rt.Rc.dynamicHeader 2 3 1 1`, constructs `Gen.AllocatorReady` + `Balance` + `UniqVal` +
   `ReachableFrom`, and tail-calls `rootFn`, simulating `Fir.run` on
   `firByteList nilInfo consInfo bs`. On the deep static-free lowering the heap is a `HeapState`;
   on the array lowering it is lifted to `ArrHeapState` (`AllocatorReady.toUnified`, no cell keyed
   `.arr`), every cons cell and `nil` boxed. -/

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

/-! ## Canonical Fir `ByteArray` value (native array route) -/

/-- Canonical Fir value of `ByteArray` when native arrays are enabled (`I.hasArray = true`):
`.ctor (Fir.arrInfo bs.length) (bs.map fun b => .lit (.nat b.toNat))`. -/
def firByteArr (bs : List UInt8) : Fir.Val :=
  .ctor (Fir.arrInfo bs.length) (bs.map fun b => .lit (.nat b.toNat))

/-! ## Section 1: `ProgSim` & `Lir.eval` transfer for `wrapBytesProgram` -/

private theorem funcSim_refl (F : Func) : FuncSim F F Eq where
  params := rfl
  entry := rfl
  block := by
    intro l l' B hl hB
    subst hl
    refine ⟨B.term, B.cold, hB, ?_⟩
    cases B.term with
    | jump e => exact ⟨e, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | br _ _ _ _ t f => exact ⟨t, f, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | brOvf _ _ _ _ ok ovf => exact ⟨ok, ovf, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | ret _ | tail _ _ | fail _ | trap => rfl

private theorem funcSim_conv (F : Func) (c : Conv) : FuncSim F { F with conv := c } Eq where
  params := rfl
  entry := rfl
  block := by
    intro l l' B hl hB
    subst hl
    refine ⟨B.term, B.cold, hB, ?_⟩
    cases B.term with
    | jump e => exact ⟨e, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | br _ _ _ _ t f => exact ⟨t, f, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | brOvf _ _ _ _ ok ovf => exact ⟨ok, ovf, rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
    | ret _ | tail _ _ | fail _ | trap => rfl

/-- Decomposition of an accepted `wrapBytesProgram f = some (prog', entryFn)`. -/
theorem wrapBytesProgram_spec {f : Front} {prog' : Program} {entryFn : FunId}
    (hw : wrapBytesProgram f = some (prog', entryFn)) :
    ∃ rootFn sym rf,
      f.lowered.roots[0]? = some (rootFn, sym) ∧
      rootFn ≠ f.lowered.init ∧ rootFn ≠ f.drop ∧
      f.lowered.program.funcs[rootFn]? = some rf ∧
      rf.params.length = 1 ∧ rf.results = 1 ∧
      entryFn = f.lowered.program.funcs.size ∧
      prog'.funcs.size = f.lowered.program.funcs.size + 1 ∧
      prog'.funcs[entryFn]? = some
        (if f.fir.hasArrPrim then bytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
         else bytesListEntry sym rootFn) ∧
      (∀ g, g < f.lowered.program.funcs.size → g ≠ rootFn →
        prog'.funcs[g]? = f.lowered.program.funcs[g]?) ∧
      prog'.funcs[rootFn]? = some { rf with conv := .internal } ∧
      prog'.check = .ok () := by
  unfold wrapBytesProgram at hw
  cases hr0 : f.lowered.roots[0]? with
  | none => simp [hr0] at hw
  | some p0 =>
    rcases p0 with ⟨rootFn, sym⟩
    simp only [hr0] at hw
    by_cases hne : (rootFn == f.lowered.init || rootFn == f.drop) = true
    · simp [hne] at hw
    · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
      cases hrf : f.lowered.program.funcs[rootFn]? with
      | none => simp [hrf] at hw
      | some rf =>
        simp only [hrf] at hw
        by_cases hpr : (rf.params.length == 1 && rf.results == 1) = true
        · simp only [hpr, ↓reduceIte] at hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hpr
          split at hw
          · rename_i hchk
            simp only [Option.some.injEq, Prod.mk.injEq] at hw
            obtain ⟨rfl, rfl⟩ := hw
            have hltRoot : rootFn < f.lowered.program.funcs.size :=
              (Array.getElem?_eq_some_iff.mp hrf).1
            have hszSet : (f.lowered.program.funcs.set! rootFn { rf with conv := .internal }).size =
                f.lowered.program.funcs.size := by
              simp [Array.set!, Array.setIfInBounds, hltRoot]
            refine ⟨rootFn, sym, rf, rfl, hne.1, hne.2, hrf, hpr.1, hpr.2, rfl,
              by simp only [Array.size_push, hszSet], ?_, ?_, ?_, hchk⟩
            · rw [← hszSet, Array.getElem?_push_size]
            · intro g hglt hgne
              rw [Array.getElem?_push_lt (by rw [hszSet]; exact hglt),
                Array.getElem?_eq_getElem hglt]
              congr 1
              simp [Array.set!, hglt, Ne.symm hgne]
            · rw [Array.getElem?_push_lt (by rw [hszSet]; exact hltRoot)]
              congr 1
              simp [Array.set!]
          · cases hw
        · simp [hpr] at hw

/-- `wrapBytesProgram` simulates the original lowered program at every pre-existing function `g`. -/
theorem wrapBytesProgram_progSim {f : Front} {prog' : Program} {entryFn : FunId}
    (hw : wrapBytesProgram f = some (prog', entryFn)) (g : FunId) :
    ProgSim { f.lowered.program with main := g } { prog' with main := g } (fun _ => Eq) := by
  obtain ⟨rootFn, _, rf, -, -, -, hrf, -, -, -, -, -, hother, hroot', -⟩ := wrapBytesProgram_spec hw
  refine ⟨rfl, ?_⟩
  intro h F hF
  have hlt : h < f.lowered.program.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  by_cases heq : h = rootFn
  · subst heq
    have hFeq : F = rf := Option.some.inj (hF.symm.trans hrf)
    subst hFeq
    exact ⟨{ F with conv := .internal }, hroot', funcSim_conv F .internal⟩
  · exact ⟨F, (hother h hlt heq).trans hF, funcSim_refl F⟩

/-- Exact `Lir.eval` equality between `f.lowered.program` and `prog'` at any pre-existing `g`
whenever the original does not go stuck. -/
theorem wrapBytesProgram_eval_transfer {f : Front} {prog' : Program} {entryFn : FunId}
    (hw : wrapBytesProgram f = some (prog', entryFn)) (g : FunId)
    (clock : Nat) (words : List Word) (mem : Memory) (ctx : Word)
    (hreg : Lir.eval { f.lowered.program with main := g } clock words mem ctx ≠ .stuck) :
    Lir.eval { prog' with main := g } clock words mem ctx =
      Lir.eval { f.lowered.program with main := g } clock words mem ctx :=
  program_eval_transfer (wrapBytesProgram_progSim hw g) clock words mem ctx hreg

/-- Stepping `Lir.eval` across a `Sem.Star` prefix ending at `State.initial { p with main := g }`:
any outcome of `g` at clock `k` is matched by `p` at clock `k + c`, and a timeout of `g` at
`k` implies a timeout of `p` at `k` (via `Reaches.down`). -/
theorem sim_of_star_to_initial {p : Program} {args0 args1 : List Word} {mem0 mem1 : Memory}
    {ctx : Word} {g : FunId} {c : Nat}
    {s0 s1 : Lir.State}
    (hi0 : State.initial p args0 mem0 ctx = some s0)
    (hi1 : State.initial { p with main := g } args1 mem1 ctx = some s1)
    (hstar : Sem.Star (semStep p) s0 c s1) :
    Sem.Sim Eq id
      (fun k => Lir.eval { p with main := g } k args1 mem1 ctx)
      (fun k => Lir.eval p k args0 mem0 ctx) where
  forward k _ := by
    have hr1 : Sem.Reaches (semStep p) s1 k (Lir.eval { p with main := g } k args1 mem1 ctx) :=
      (Lir.runs_eval hi1) k
    have hcomb : Sem.Reaches (semStep p) s0 (k + c) (Lir.eval { p with main := g } k args1 mem1 ctx) :=
      Sem.Reaches.star hstar hr1
    have heq : Lir.eval p (k + c) args0 mem0 ctx = Lir.eval { p with main := g } k args1 mem1 ctx :=
      ((Lir.runs_eval hi0) (k + c)).det hcomb
    exact ⟨k + c, by rw [heq]; exact Sem.Result.Refines.refl fun _ => rfl⟩
  timeout k ht := by
    have hr1 : Sem.Reaches (semStep p) s1 k .timeout := ht ▸ (Lir.runs_eval hi1) k
    have hcomb : Sem.Reaches (semStep p) s0 (k + c) .timeout := Sem.Reaches.star hstar hr1
    have hdown : Sem.Reaches (semStep p) s0 k .timeout := by
      rcases hcomb.down (k' := k) (by omega) with h | h <;> exact h
    exact .inl (((Lir.runs_eval hi0) k).det hdown)

/-- Stepping `Lir.eval` across a `Sem.Reaches ... (.resource r)` prefix: `p` refines any
computation via `.resource r`. -/
theorem sim_of_reaches_resource {α : Type} {R : α → (List Word × Memory) → Prop}
    {p : Program} {args0 : List Word} {mem0 : Memory} {ctx : Word}
    {s0 : Lir.State} {c : Nat} {r : Sem.Resource}
    (hi0 : State.initial p args0 mem0 ctx = some s0)
    (hreach : ∀ k, Sem.Reaches (semStep p) s0 (k + c) (.resource r))
    (src : Nat → Sem.Result α) :
    Sem.Sim R id src (fun k => Lir.eval p k args0 mem0 ctx) where
  forward _ _ := by
    have heq : Lir.eval p (0 + c) args0 mem0 ctx = .resource r :=
      ((Lir.runs_eval hi0) (0 + c)).det (hreach 0)
    exact ⟨0 + c, by rw [heq]; exact .resource r⟩
  timeout k _ := by
    have hres : Sem.Reaches (semStep p) s0 (k + c) (.resource r) := hreach k
    rcases hres.down (by omega : k ≤ k + c) with hr | hto
    · exact .inr ⟨r, ((Lir.runs_eval hi0) k).det hr⟩
    · exact .inl (((Lir.runs_eval hi0) k).det hto)

/-- Executing a 1-arg tail call from `State.mk mem ctx [fr]` at block `lbl`, `pos = blk.body.size`. -/
theorem star_tail1 {p : Program} {fn lbl : Nat} {f gFunc : Func} {blk : Block}
    {g : FunId} {arg : Arg} {val : Word} {env calleeEnv : Env}
    {mem : Memory} {ctx : Word}
    (hf : p.funcs[fn]? = some f) (hb : f.blocks[lbl]? = some blk)
    (hterm : blk.term = .tail g [arg]) (harg : arg.eval env = some val)
    (hg : p.funcs[g]? = some gFunc) (hbind : bindParams {} gFunc.params [val] = some calleeEnv) :
    Sem.Star (semStep p)
      (State.mk mem ctx [{ fn, label := lbl, pos := blk.body.size, env }]) 1
      (State.mk mem ctx [{ fn := g, label := 0, pos := 0, env := calleeEnv }]) := by
  have hstep : semStep p (State.mk mem ctx [{ fn, label := lbl, pos := blk.body.size, env }]) =
      .next (State.mk mem ctx [{ fn := g, label := 0, pos := 0, env := calleeEnv }]) true := by
    have hargs : evalArgs env [arg] = some [val] := by simp [evalArgs, harg]
    simp only [semStep, Lir.step, hf, hb, Nat.lt_irrefl, ↓reduceDIte, hterm,
      hargs, Option.bind_eq_bind, Option.bind_some, Lir.enter, hg, hbind, Step.toSem]
  exact .charge hstep (.refl _)

/-! ### Stack-frame lifting for `Lir.step` / `Sem.Reaches` -/

private theorem takeEdge_pushTail (f : Func) (mem : Memory) (ctx : Word) (fr : Frame)
    (rest tail : List Frame) (ρ : Env) (e : Edge) {s' : Lir.State} {b : Bool}
    (h : takeEdge f { mem, ctx, stack := fr :: rest } fr rest ρ e = .next s' b) :
    takeEdge f { mem, ctx, stack := fr :: (rest ++ tail) } fr (rest ++ tail) ρ e =
      .next { s' with stack := s'.stack ++ tail } b ∧ s'.stack ≠ [] ∧ s'.ctx = ctx := by
  unfold takeEdge at h ⊢
  cases he : evalArgs ρ e.args with
  | none => simp [he] at h
  | some vals =>
    cases hb : f.blocks[e.target]? with
    | none => simp [he, hb] at h
    | some target =>
      cases hp : bindParams ρ target.params vals with
      | none => simp [he, hb, hp] at h
      | some ρ' =>
        simp only [he, hb, hp, Step.next.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [hp, List.cons_append], by simp, rfl⟩

private theorem step_pushTail_next {p : Program} {s s' : Lir.State} {b : Bool}
    (hne : s.stack ≠ []) (hstep : Lir.step p s = .next s' b) (tail : List Frame) :
    Lir.step p { s with stack := s.stack ++ tail } =
      .next { s' with stack := s'.stack ++ tail } b ∧ s'.stack ≠ [] ∧ s'.ctx = s.ctx := by
  rcases s with ⟨mem, ctx, st⟩
  cases st with
  | nil => exact absurd rfl hne
  | cons fr rest =>
    simp only [List.cons_append]
    unfold Lir.step at hstep ⊢
    cases hf : p.funcs[fr.fn]? with
    | none => simp [hf] at hstep
    | some f =>
      simp only [hf] at hstep ⊢
      cases hb : f.blocks[fr.label]? with
      | none => simp [hb] at hstep
      | some blk =>
        simp only [hb] at hstep ⊢
        split at hstep
        · rename_i hpos
          simp only [hpos, ↓reduceDIte]
          cases hstmt : blk.body[fr.pos] with
          | call rs g as =>
            simp only [hstmt] at hstep ⊢
            cases he : evalArgs fr.env as >>= enter p g with
            | none => simp [he] at hstep
            | some callee =>
              simp only [he, Step.next.injEq] at hstep ⊢
              obtain ⟨rfl, rfl⟩ := hstep
              exact ⟨by simp [List.cons_append], by simp, rfl⟩
          | assign x rhs =>
            simp only [hstmt] at hstep ⊢
            cases hx : Stmt.exec fr.env mem ctx (.assign x rhs) with
            | none => simp [hx] at hstep
            | some pm =>
              simp only [hx, Step.next.injEq] at hstep ⊢
              obtain ⟨rfl, rfl⟩ := hstep
              exact ⟨by simp [List.cons_append], by simp, rfl⟩
          | limb r1 r2 op =>
            simp only [hstmt] at hstep ⊢
            cases hx : Stmt.exec fr.env mem ctx (.limb r1 r2 op) with
            | none => simp [hx] at hstep
            | some pm =>
              simp only [hx, Step.next.injEq] at hstep ⊢
              obtain ⟨rfl, rfl⟩ := hstep
              exact ⟨by simp [List.cons_append], by simp, rfl⟩
          | store w m a =>
            simp only [hstmt] at hstep ⊢
            cases hx : Stmt.exec fr.env mem ctx (.store w m a) with
            | none => simp [hx] at hstep
            | some pm =>
              simp only [hx, Step.next.injEq] at hstep ⊢
              obtain ⟨rfl, rfl⟩ := hstep
              exact ⟨by simp [List.cons_append], by simp, rfl⟩
        · rename_i hpos
          split
          · exact absurd ‹_› hpos
          cases hterm : blk.term with
          | jump e =>
            simp only [hterm] at hstep ⊢
            exact takeEdge_pushTail f mem ctx fr rest tail fr.env e hstep
          | br c w a b' t e =>
            simp only [hterm] at hstep ⊢
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb =>
                simp only [ha, hbv] at hstep ⊢
                exact takeEdge_pushTail f mem ctx fr rest tail fr.env
                  (if c.holds w va vb then t else e) hstep
          | brOvf o x a b' ok ovf =>
            simp only [hterm] at hstep ⊢
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb =>
                simp only [ha, hbv] at hstep ⊢
                exact takeEdge_pushTail f mem ctx fr rest tail (fr.env.insert x (o.eval va vb).1)
                  (if (o.eval va vb).2 then ovf else ok) hstep
          | ret as =>
            simp only [hterm] at hstep ⊢
            cases he : evalArgs fr.env as with
            | none => simp [he] at hstep
            | some vals =>
              simp only [he] at hstep ⊢
              cases rest with
              | nil => simp at hstep
              | cons caller rest' =>
                simp only [List.cons_append] at hstep ⊢
                cases hp : bindParams caller.env caller.dsts vals with
                | none => simp [hp] at hstep
                | some ρ =>
                  simp only [hp, Step.next.injEq] at hstep ⊢
                  obtain ⟨rfl, rfl⟩ := hstep
                  exact ⟨by simp [List.cons_append], by simp, rfl⟩
          | tail g as =>
            simp only [hterm] at hstep ⊢
            cases he : evalArgs fr.env as >>= enter p g with
            | none => simp [he] at hstep
            | some callee =>
              simp only [he, Step.next.injEq] at hstep ⊢
              obtain ⟨rfl, rfl⟩ := hstep
              exact ⟨by simp [List.cons_append], by simp, rfl⟩
          | fail _ => simp [hterm] at hstep
          | trap => simp [hterm] at hstep

private theorem takeEdge_ne_done (f : Func) (s : Lir.State) (fr : Frame) (rest : List Frame)
    (ρ : Env) (e : Edge) (vals : List Word) (mem' : Memory) :
    takeEdge f s fr rest ρ e ≠ .done vals mem' := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> simp
  cases f.blocks[e.target]? <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem takeEdge_ne_fail (f : Func) (s : Lir.State) (fr : Frame) (rest : List Frame)
    (ρ : Env) (e : Edge) (r : Sem.Resource) :
    takeEdge f s fr rest ρ e ≠ .fail r := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> simp
  cases f.blocks[e.target]? <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem step_pushTail_done {p : Program} {s : Lir.State} {vals : List Word} {mem' : Memory}
    (hstep : Lir.step p s = .done vals mem') (caller : Frame) (tail : List Frame)
    {ρ' : Env} (hbind : bindParams caller.env caller.dsts vals = some ρ') :
    mem' = s.mem ∧
    Lir.step p { s with stack := s.stack ++ caller :: tail } =
      .next { mem := mem', ctx := s.ctx, stack := { caller with env := ρ', dsts := [] } :: tail } false := by
  rcases s with ⟨mem, ctx, st⟩
  cases st with
  | nil => simp [Lir.step] at hstep
  | cons fr rest =>
    unfold Lir.step at hstep ⊢
    cases hf : p.funcs[fr.fn]? with
    | none => simp [hf] at hstep
    | some f =>
      simp only [hf] at hstep ⊢
      cases hb : f.blocks[fr.label]? with
      | none => simp [hb] at hstep
      | some blk =>
        simp only [hb] at hstep ⊢
        split at hstep
        · rename_i hpos
          cases hstmt : blk.body[fr.pos] with
          | call rs g as =>
            simp only [hstmt] at hstep
            cases he : evalArgs fr.env as >>= enter p g <;> simp [he] at hstep
          | assign x rhs =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.assign x rhs) <;> simp [hx] at hstep
          | limb r1 r2 op =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.limb r1 r2 op) <;> simp [hx] at hstep
          | store w m a =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.store w m a) <;> simp [hx] at hstep
        · rename_i hpos
          cases hterm : blk.term with
          | ret as =>
            simp only [hterm] at hstep
            cases he : evalArgs fr.env as with
            | none => simp [he] at hstep
            | some vs =>
              simp only [he] at hstep
              cases rest with
              | nil =>
                simp only [Step.done.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                refine ⟨rfl, ?_⟩
                simp only [List.cons_append, List.nil_append, hf, hb, dite_eq_right hpos, hterm, he, hbind]
              | cons c' rest' =>
                simp only at hstep
                cases hp : bindParams c'.env c'.dsts vs <;> simp [hp] at hstep
          | jump e =>
            simp only [hterm] at hstep; exact False.elim (takeEdge_ne_done _ _ _ _ _ _ _ _ hstep)
          | br c w a b' t e =>
            simp only [hterm] at hstep
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb => simp only [ha, hbv] at hstep; exact False.elim (takeEdge_ne_done _ _ _ _ _ _ _ _ hstep)
          | brOvf o x a b' ok ovf =>
            simp only [hterm] at hstep
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb => simp only [ha, hbv] at hstep; exact False.elim (takeEdge_ne_done _ _ _ _ _ _ _ _ hstep)
          | tail g as =>
            simp only [hterm] at hstep
            cases he : evalArgs fr.env as >>= enter p g <;> simp [he] at hstep
          | fail _ => simp [hterm] at hstep
          | trap => simp [hterm] at hstep

private theorem step_pushTail_fail {p : Program} {s : Lir.State} {r : Sem.Resource}
    (hne : s.stack ≠ []) (hstep : Lir.step p s = .fail r) (tail : List Frame) :
    Lir.step p { s with stack := s.stack ++ tail } = .fail r := by
  rcases s with ⟨mem, ctx, st⟩
  cases st with
  | nil => exact absurd rfl hne
  | cons fr rest =>
    simp only [List.cons_append]
    unfold Lir.step at hstep ⊢
    cases hf : p.funcs[fr.fn]? with
    | none => simp [hf] at hstep
    | some f =>
      simp only [hf] at hstep ⊢
      cases hb : f.blocks[fr.label]? with
      | none => simp [hb] at hstep
      | some blk =>
        simp only [hb] at hstep ⊢
        split at hstep
        · rename_i hpos
          cases hstmt : blk.body[fr.pos] with
          | call rs g as =>
            simp only [hstmt] at hstep
            cases he : evalArgs fr.env as >>= enter p g <;> simp [he] at hstep
          | assign x rhs =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.assign x rhs) <;> simp [hx] at hstep
          | limb r1 r2 op =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.limb r1 r2 op) <;> simp [hx] at hstep
          | store w m a =>
            simp only [hstmt] at hstep
            cases hx : Stmt.exec fr.env mem ctx (.store w m a) <;> simp [hx] at hstep
        · rename_i hpos
          split
          · exact absurd ‹_› hpos
          cases hterm : blk.term with
          | fail r' =>
            simp only [hterm, Step.fail.injEq] at hstep ⊢
            exact hstep
          | jump e =>
            simp only [hterm] at hstep; exact False.elim (takeEdge_ne_fail f { mem, ctx, stack := fr :: rest } fr rest fr.env e r hstep)
          | br c w a b' t e =>
            simp only [hterm] at hstep
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb =>
                simp only [ha, hbv] at hstep
                exact False.elim (takeEdge_ne_fail f { mem, ctx, stack := fr :: rest } fr rest fr.env (if c.holds w va vb then t else e) r hstep)
          | brOvf o x a b' ok ovf =>
            simp only [hterm] at hstep
            cases ha : a.eval fr.env with
            | none => simp [ha] at hstep
            | some va =>
              cases hbv : b'.eval fr.env with
              | none => simp [ha, hbv] at hstep
              | some vb =>
                simp only [ha, hbv] at hstep
                exact False.elim (takeEdge_ne_fail f { mem, ctx, stack := fr :: rest } fr rest (fr.env.insert x (o.eval va vb).1) (if (o.eval va vb).2 then ovf else ok) r hstep)
          | ret as =>
            simp only [hterm] at hstep
            cases he : evalArgs fr.env as with
            | none => simp [he] at hstep
            | some vs =>
              simp only [he] at hstep
              cases rest with
              | nil => simp at hstep
              | cons c' _ => cases hp : bindParams c'.env c'.dsts vs <;> simp [hp] at hstep
          | tail g as =>
            simp only [hterm] at hstep
            cases he : evalArgs fr.env as >>= enter p g <;> simp [he] at hstep
          | trap => simp [hterm] at hstep

private theorem reaches_frame_ok {p : Program} {s : Lir.State} {k : Nat}
    {vals : List Word} {mem' : Memory}
    (hr : Sem.Reaches (semStep p) s k (.ok (vals, mem'))) (hne : s.stack ≠ [])
    (caller : Frame) (tail : List Frame) {ρ' : Env}
    (hbind : bindParams caller.env caller.dsts vals = some ρ') :
    ∃ c ≤ k, Sem.Star (semStep p) { s with stack := s.stack ++ caller :: tail } c
      { mem := mem', ctx := s.ctx, stack := { caller with env := ρ', dsts := [] } :: tail } := by
  have aux : ∀ {s : Lir.State} {k : Nat} {res : Lir.Outcome},
      Sem.Reaches (semStep p) s k res →
      res = .ok (vals, mem') → s.stack ≠ [] →
      ∃ c ≤ k, Sem.Star (semStep p) { s with stack := s.stack ++ caller :: tail } c
        { mem := mem', ctx := s.ctx, stack := { caller with env := ρ', dsts := [] } :: tail } := by
    intro s k res hr
    induction hr with
    | @final s1 k1 r1 hfin =>
      intro hres _
      subst hres
      have hout := Sem.Final.iff_outcome.mp hfin
      cases hs : semStep p s1 with
      | done v =>
        simp only [hs, Sem.Final.outcome, Option.some.injEq, Sem.Result.ok.injEq] at hout
        subst hout
        have hst := Lir.semStep_done.mp hs
        obtain ⟨_, hstep'⟩ := step_pushTail_done hst caller tail hbind
        exact ⟨0, Nat.zero_le _, .free (Lir.semStep_next.mpr hstep') (.refl _)⟩
      | next _ _ | fail _ | trap | stuck => simp [hs, Sem.Final.outcome] at hout
    | @free s1 s2 k1 r1 hstep _ ih =>
      intro hres hne'
      obtain ⟨hst', hneNext, hctx⟩ := step_pushTail_next hne' (Lir.semStep_next.mp hstep) (caller :: tail)
      obtain ⟨c, hck, hstar⟩ := ih hres hneNext
      have hstar' : Sem.Star (semStep p) { s2 with stack := s2.stack ++ caller :: tail } c
          { mem := mem', ctx := s1.ctx, stack := { caller with env := ρ', dsts := [] } :: tail } := by
        simpa only [hctx] using hstar
      exact ⟨c, hck, .free (Lir.semStep_next.mpr hst') hstar'⟩
    | @charge s1 s2 k1 r1 hstep _ ih =>
      intro hres hne'
      obtain ⟨hst', hneNext, hctx⟩ := step_pushTail_next hne' (Lir.semStep_next.mp hstep) (caller :: tail)
      obtain ⟨c, hck, hstar⟩ := ih hres hneNext
      have hstar' : Sem.Star (semStep p) { s2 with stack := s2.stack ++ caller :: tail } c
          { mem := mem', ctx := s1.ctx, stack := { caller with env := ρ', dsts := [] } :: tail } := by
        simpa only [hctx] using hstar
      exact ⟨c + 1, Nat.succ_le_succ hck, .charge (Lir.semStep_next.mpr hst') hstar'⟩
    | timeout _ => intro hres; cases hres
  exact aux hr rfl hne

private theorem reaches_frame_fail {p : Program} {s : Lir.State} {k : Nat} {r : Sem.Resource}
    (hr : Sem.Reaches (semStep p) s k (.resource r)) (hne : s.stack ≠ []) (tail : List Frame) :
    Sem.Reaches (semStep p) { s with stack := s.stack ++ tail } k (.resource r) := by
  have aux : ∀ {s : Lir.State} {k : Nat} {res : Lir.Outcome},
      Sem.Reaches (semStep p) s k res →
      res = .resource r → s.stack ≠ [] →
      Sem.Reaches (semStep p) { s with stack := s.stack ++ tail } k (.resource r) := by
    intro s k res hr
    induction hr with
    | @final s1 k1 r1 hfin =>
      intro hres hne'
      subst hres
      have hout := Sem.Final.iff_outcome.mp hfin
      cases hs : semStep p s1 with
      | fail rf =>
        simp only [hs, Sem.Final.outcome, Option.some.injEq, Sem.Result.resource.injEq] at hout
        subst hout
        have hst := Lir.semStep_fail.mp hs
        exact .final (by rw [Lir.semStep_fail.mpr (step_pushTail_fail hne' hst tail)]; exact .fail)
      | next _ _ | done _ | trap | stuck => simp [hs, Sem.Final.outcome] at hout
    | free hstep _ ih =>
      intro hres hne'
      obtain ⟨hst', hneNext, _⟩ := step_pushTail_next hne' (Lir.semStep_next.mp hstep) tail
      exact .free (Lir.semStep_next.mpr hst') (ih hres hneNext)
    | charge hstep _ ih =>
      intro hres hne'
      obtain ⟨hst', hneNext, _⟩ := step_pushTail_next hne' (Lir.semStep_next.mp hstep) tail
      exact .charge (Lir.semStep_next.mpr hst') (ih hres hneNext)
    | timeout _ => intro hres; cases hres
  exact aux hr rfl hne

/-! ## Section 2: `X86.Exe.Bytes.layList` geometry & `ListAt` -/

private theorem byteWord_odd (b : UInt8) : Cond.holds .tnz .w64 (byteWord b) 1 = true := by
  have hlt : b.toNat < 256 := b.toNat_lt
  unfold byteWord Cond.holds
  have hnat : (UInt64.ofNat (2 * b.toNat + 1)).toNat = 2 * b.toNat + 1 :=
    UInt64.toNat_ofNat_of_lt' (by show 2 * b.toNat + 1 < 18446744073709551616; omega)
  have hm : X86.Width.w64.mask.toNat = 2 ^ 64 - 1 := rfl
  simp only [X86.Width.truncate, bne_iff_ne]
  intro h
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, UInt64.toNat_and, hm, hnat, show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_zero] at this
  omega

private theorem byteWord_even_false (b : UInt8) :
    Cond.holds .tnz .w64 (byteWord b) 1 = false → False := by
  rw [byteWord_odd b]; intro h; cases h

private theorem nilWord_odd : Cond.holds .tnz .w64 nilWord 1 = true := by decide

private theorem aligned8_even {a : Word} (h : a.toNat % 8 = 0) :
    Cond.holds .tnz .w64 a 1 = false := by
  have hm : X86.Width.w64.mask.toNat = 2 ^ 64 - 1 := rfl
  unfold Cond.holds
  simp only [X86.Width.truncate, bne_eq_false_iff_eq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, hm, show (1 : Word).toNat = 1 from rfl,
    Nat.and_one_is_mod, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_zero]
  omega

/-- Cell addresses written by `writeCells` from `addr` on `rev` (`bs.reverse`):
cell `i` (from the head of `bs`) lives at `addr + 24 * (bs.length - 1 - i)`. -/
def revCells (addr : Word) : Nat → List Word
  | 0 => []
  | n + 1 => (addr + UInt64.ofNat (24 * n)) :: revCells addr n

private theorem revCells_length (addr : Word) : ∀ n, (revCells addr n).length = n
  | 0 => rfl
  | n + 1 => by simp [revCells, revCells_length addr n]

private theorem revCells_mem {addr : Word} {n : Nat} {c : Word}
    (hc : c ∈ revCells addr n) :
    ∃ i < n, c = addr + UInt64.ofNat (24 * i) := by
  induction n with
  | zero => cases hc
  | succ k ih =>
    simp only [revCells, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ih hc'
      exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩

/-- `writeCells` constructs `ListAt` over `revCells` with every cell in `[addr, addr + 24*n)`,
exact per-cell head/tail words, and returns head word `nilWord` when `bs = []` or
`addr + 24 * (bs.length - 1)` when `bs ≠ []`. -/
private theorem writeCells_listAt (m : Word → UInt8) (rd wr : Word → Bool)
    (addr : Word) (halign : addr.toNat % 8 = 0) :
    ∀ (bs : List UInt8),
      addr.toNat + 24 * bs.length < 2 ^ 63 →
      (∀ a : Word, addr.toNat ≤ a.toNat → a.toNat < addr.toNat + 24 * bs.length →
        rd a = true ∧ wr a = true) →
      let r := writeCells m addr nilWord bs.reverse
      r.2.1 = addr + UInt64.ofNat (24 * bs.length) ∧
      r.2.2 = (if bs.length = 0 then nilWord else addr + UInt64.ofNat (24 * (bs.length - 1))) ∧
      ListAt ⟨r.1, rd, wr⟩ r.2.2 (bs.map byteWord) (revCells addr bs.length) ∧
      (∀ i (hi : i < bs.length),
        let c := addr + UInt64.ofNat (24 * i)
        WordAt ⟨r.1, rd, wr⟩ (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
        WordAt ⟨r.1, rd, wr⟩ (c + 16) (if i = 0 then nilWord else addr + UInt64.ofNat (24 * (i - 1))))
  | [], hfit, _ => by
    simp only [List.reverse_nil, writeCells, List.length_nil, Nat.mul_zero,
      show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero, List.map_nil, revCells,
      ↓reduceIte]
    exact ⟨trivial, trivial, .nil nilWord_odd, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | b :: bs, hfit, hacc => by
    simp only [List.reverse_cons, writeCells_snoc]
    have hfit' : addr.toNat + 24 * bs.length < 2 ^ 63 := by simp at hfit; omega
    have hacc' : ∀ a : Word, addr.toNat ≤ a.toNat → a.toNat < addr.toNat + 24 * bs.length →
        rd a = true ∧ wr a = true := fun a h1 h2 => hacc a h1 (by simp at *; omega)
    obtain ⟨haddr', hhead', hlist', hfields'⟩ := writeCells_listAt m rd wr addr halign bs hfit' hacc'
    let r0 := writeCells m addr nilWord bs.reverse
    let cell := r0.2.1
    have hcellEq : cell = addr + UInt64.ofNat (24 * bs.length) := haddr'
    have hcellNat : cell.toNat = addr.toNat + 24 * bs.length := by
      rw [hcellEq]; exact addr_toNat (by omega)
    have hcellAlign : cell.toNat % 8 = 0 := by rw [hcellNat]; omega
    have hcellFit : cell.toNat + 24 < 2 ^ 63 := by simp at hfit; omega
    have hcell24 : cell + 24 = addr + UInt64.ofNat (24 * (b :: bs).length) := by
      apply UInt64.toNat_inj.mp
      have h1 : (cell + 24).toNat = cell.toNat + 24 := addr_toNat (i := 24) (by omega)
      have h2 : (addr + UInt64.ofNat (24 * (b :: bs).length)).toNat =
          addr.toNat + 24 * (b :: bs).length := addr_toNat (by omega)
      rw [h1, h2, hcellNat]; simp; omega
    let m0 : Memory := ⟨r0.1, rd, wr⟩
    let m1 : Memory := ((m0.write .w64 cell consHeader).write .w64 (cell + 8) (byteWord b)).write .w64 (cell + 16) r0.2.2
    have hbytesEq : X86.Exe.Bytes.cellBytes r0.1 cell r0.2.2 b = m1.bytes := by
      unfold X86.Exe.Bytes.cellBytes
      have p1 := write_bytes_perm ⟨r0.1, fun _ => true, fun _ => true⟩ rd wr .w64 cell consHeader
      have p2 := write_bytes_congr p1 .w64 (cell + 8) (byteWord b)
      have p2' := p2.trans (write_bytes_perm ⟨(m0.write .w64 cell consHeader).bytes, fun _ => true, fun _ => true⟩
        rd wr .w64 (cell + 8) (byteWord b))
      have p3 := write_bytes_congr p2' .w64 (cell + 16) r0.2.2
      exact p3.trans (write_bytes_perm
        ⟨((m0.write .w64 cell consHeader).write .w64 (cell + 8) (byteWord b)).bytes, fun _ => true, fun _ => true⟩
        rd wr .w64 (cell + 16) r0.2.2)
    have hcellRd : ∀ off < 24, rd (cell + UInt64.ofNat off) = true := by
      intro off hoff
      have ho : (cell + UInt64.ofNat off).toNat = cell.toNat + off := addr_toNat (by omega)
      exact (hacc _ (by rw [ho]; omega) (by rw [ho]; simp; omega)).1
    have h8 : (cell + 8).toNat = cell.toNat + 8 := addr_toNat (i := 8) (by omega)
    have h16 : (cell + 16).toNat = cell.toNat + 16 := addr_toNat (i := 16) (by omega)
    have hHead : WordAt m1 (cell + 8) (byteWord b) := by
      have hw : WordAt ((m0.write .w64 cell consHeader).write .w64 (cell + 8) (byteWord b)) (cell + 8) (byteWord b) :=
        wordAt_write64 fun j hj => by
          change rd (cell + 8 + UInt64.ofNat j) = true
          have hj' : cell + 8 + UInt64.ofNat j = cell + UInt64.ofNat (8 + j) := by
            apply UInt64.toNat_inj.mp
            rw [addr_toNat (by rw [h8]; omega), h8, addr_toNat (by omega)]
            omega
          rw [hj']; exact hcellRd (8 + j) (by omega)
      exact hw.write_disjoint (by rw [h16]; simp [X86.Width.bytes]; omega) (by rw [h8]; omega)
        (Or.inl (by rw [h8, h16]; simp))
    have hTail : WordAt m1 (cell + 16) r0.2.2 :=
      wordAt_write64 fun j hj => by
        change rd (cell + 16 + UInt64.ofNat j) = true
        have hj' : cell + 16 + UInt64.ofNat j = cell + UInt64.ofNat (16 + j) := by
          apply UInt64.toNat_inj.mp
          rw [addr_toNat (by rw [h16]; omega), h16, addr_toNat (by omega)]
          omega
        rw [hj']; exact hcellRd (16 + j) (by omega)
    have hFrame : MemFrame m0 m1 (fun x => cell.toNat ≤ x ∧ x < cell.toNat + 24) := by
      refine ⟨rfl, rfl, fun a ha => ?_⟩
      have ha' : a.toNat < cell.toNat ∨ cell.toNat + 24 ≤ a.toNat := by omega
      have hne16 : a.toNat < (cell + 16).toNat ∨ (cell + 16).toNat + 8 ≤ a.toNat := by rw [h16]; omega
      have hne8 : a.toNat < (cell + 8).toNat ∨ (cell + 8).toNat + 8 ≤ a.toNat := by rw [h8]; omega
      have hne0 : a.toNat < cell.toNat ∨ cell.toNat + 8 ≤ a.toNat := by omega
      have e3 := Rt.Proof.writeLittle_bytes_out (m := (m0.write .w64 cell consHeader).write .w64 (cell + 8) (byteWord b))
        (a := cell + 16) (v := r0.2.2) (n := 8) (by decide) (by rw [h16]; omega) hne16
      have e2 := Rt.Proof.writeLittle_bytes_out (m := m0.write .w64 cell consHeader)
        (a := cell + 8) (v := byteWord b) (n := 8) (by decide) (by rw [h8]; omega) hne8
      have e1 := Rt.Proof.writeLittle_bytes_out (m := m0)
        (a := cell) (v := consHeader) (n := 8) (by decide) (by omega) hne0
      exact e3.trans (e2.trans e1)
    have hRest : ListAt m1 r0.2.2 (bs.map byteWord) (revCells addr bs.length) := by
      refine hFrame.listAt hlist' fun c hc x hx1 hx2 ⟨hlo, _⟩ => ?_
      obtain ⟨i, hi, rfl⟩ := revCells_mem hc
      have hcn : (addr + UInt64.ofNat (24 * i)).toNat = addr.toNat + 24 * i :=
        addr_toNat (by omega)
      omega
    have hFieldsNew : ∀ i (hi : i < (b :: bs).length),
        let c := addr + UInt64.ofNat (24 * i)
        WordAt m1 (c + 8) (byteWord ((b :: bs)[(b :: bs).length - 1 - i]'(by omega))) ∧
        WordAt m1 (c + 16) (if i = 0 then nilWord else addr + UInt64.ofNat (24 * (i - 1))) := by
      intro i hi
      by_cases heq : i = bs.length
      · subst heq
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
        rw [← hcellEq]
        refine ⟨hHead, ?_⟩
        rw [hhead'] at hTail
        cases hbl : bs.length <;> simpa [hbl] using hTail
      · have hi' : i < bs.length := by simp at hi; omega
        obtain ⟨hH0, hT0⟩ := hfields' i hi'
        have hcn : (addr + UInt64.ofNat (24 * i)).toNat = addr.toNat + 24 * i := addr_toNat (by omega)
        have h8i : (addr + UInt64.ofNat (24 * i) + 8).toNat = addr.toNat + 24 * i + 8 :=
          (addr_toNat (i := 8) (by rw [hcn]; omega)).trans (by rw [hcn])
        have h16i : (addr + UInt64.ofNat (24 * i) + 16).toNat = addr.toNat + 24 * i + 16 :=
          (addr_toNat (i := 16) (by rw [hcn]; omega)).trans (by rw [hcn])
        have hH1 := hFrame.wordAt hH0 (by rw [h8i]; omega) fun x h1 h2 ⟨lo, _⟩ => by rw [h8i] at h1 h2; omega
        have hT1 := hFrame.wordAt hT0 (by rw [h16i]; omega) fun x h1 h2 ⟨lo, _⟩ => by rw [h16i] at h1 h2; omega
        have hidx : (b :: bs)[(b :: bs).length - 1 - i]'(by omega) = bs[bs.length - 1 - i]'(by omega) := by
          have he : (b :: bs).length - 1 - i = (bs.length - 1 - i) + 1 := by simp; omega
          simp only [he, List.getElem_cons_succ]
        rw [hidx]
        exact ⟨hH1, hT1⟩
    have hHeadOut : r0.2.1 = if (b :: bs).length = 0 then nilWord else addr + UInt64.ofNat (24 * ((b :: bs).length - 1)) := by
      simpa [List.length_cons] using haddr'
    have hm1Eq : (⟨m1.bytes, rd, wr⟩ : Memory) = m1 := rfl
    refine ⟨hcell24, hHeadOut, ?_, ?_⟩
    · show ListAt ⟨X86.Exe.Bytes.cellBytes r0.1 cell r0.2.2 b, rd, wr⟩ cell
        (byteWord b :: bs.map byteWord) (revCells addr (bs.length + 1))
      rw [hbytesEq, hm1Eq, revCells, ← hcellEq]
      exact .cons (aligned8_even hcellAlign) hcellFit hHead hTail hRest
    · intro i hi
      rw [hbytesEq, hm1Eq]
      exact hFieldsNew i hi

/-- After `cx_init` (`Gen.AllocatorReady`) and `layList D mem0.bytes bs = some (bytes', w)`:
1. `bump' := base + 24 * bs.length` satisfies `bump' ≤ limit`, 8-aligned;
2. `w = if bs.length = 0 then nilWord else base + 24 * (bs.length - 1)`;
3. `ListAt mem1 w (bs.map byteWord) (revCells base bs.length)` holds;
4. Per-cell head/tail `WordAt` facts hold for every `i < bs.length`;
5. `ArrayAllocator mem1 D.ctx bump' bump' limit (fun _ => [])` holds;
6. `Gen.AllocatorReady maxClass {} (fun _ => none) mem1 (fun _ => 0) D.ctx bump' bump' limit [] (fun _ => [])` holds;
7. Every cell `c ∈ revCells base bs.length` satisfies `SrcApart D.ctx bump' bump' limit (fun _ => []) c 24`;
8. `mem1` agrees with `mem0` at `D.ctx - 48` (stack budget) and everywhere outside `[D.region + 24, D.region + 32) ∪ [base, bump')`. -/
theorem layList_rc_init {D : Driver} {mem0 : Memory} {base limit : Word}
    (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    let bump' : Word := base + UInt64.ofNat (24 * bs.length)
    bump'.toNat = base.toNat + 24 * bs.length ∧
    bump'.toNat ≤ limit.toNat ∧
    bump'.toNat % 8 = 0 ∧
    w = (if bs.length = 0 then nilWord else base + UInt64.ofNat (24 * (bs.length - 1))) ∧
    ListAt mem1 w (bs.map byteWord) (revCells base bs.length) ∧
    (∀ i (hi : i < bs.length),
      let c := base + UInt64.ofNat (24 * i)
      WordAt mem1 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
      WordAt mem1 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1)))) ∧
    Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem1 (fun _ => 0)
      D.ctx bump' bump' limit [] (fun _ => []) ∧
    ArrayAllocator mem1 D.ctx bump' bump' limit (fun _ => []) ∧
    (∀ c ∈ revCells base bs.length, SrcApart D.ctx bump' bump' limit (fun _ => []) c 24) ∧
    (∀ a : Word, a.toNat < D.region.toNat + 24 → mem1.bytes a = mem0.bytes a) := by
  have hcb := hready0.context_before
  have hcf := hready0.idle.context_fit
  have hctxLt : D.ctx.toNat < 2 ^ 63 := by unfold maxClass at hcf; omega
  have hbl := hready0.idle.partition.bounds
  have hbAl := hready0.bump_aligned
  have hregion : D.region = D.ctx - 64 := by
    rw [hreg]; simp
  have hregNat : D.region.toNat = D.ctx.toNat - 64 := by
    rw [hregion]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
  have h24Eq : D.region + 24 = bumpAddress D.ctx := by
    rw [bumpAddress_eq, hregion]
    apply UInt64.toNat_inj.mp
    have h1 : (D.ctx - 64 + 24).toNat = D.ctx.toNat - 64 + 24 := by
      have h64 : (D.ctx - 64).toNat = D.ctx.toNat - 64 := Rt.Proof.ctx_sub_toNat hctxLo (by decide : 64 ≤ 64)
      exact (addr_toNat (i := 24) (by rw [h64]; omega)).trans (by rw [h64])
    have h2 : (D.ctx - 40).toNat = D.ctx.toNat - 40 := Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    rw [h1, h2]; omega
  have h32Eq : D.region + 32 = limitAddress D.ctx := by
    rw [limitAddress_eq, hregion]
    apply UInt64.toNat_inj.mp
    have h1 : (D.ctx - 64 + 32).toNat = D.ctx.toNat - 64 + 32 := by
      have h64 : (D.ctx - 64).toNat = D.ctx.toNat - 64 := Rt.Proof.ctx_sub_toNat hctxLo (by decide : 64 ≤ 64)
      exact (addr_toNat (i := 32) (by rw [h64]; omega)).trans (by rw [h64])
    have h2 : (D.ctx - 32).toNat = D.ctx.toNat - 32 := Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    rw [h1, h2]; omega
  have hreadBump : (⟨mem0.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 24) = base := by
    rw [h24Eq]
    have hw := hready0.bump_word
    have h64 := hw.read64
    unfold Memory.read? at h64
    split at h64
    · simp only [Except.ok.injEq] at h64
      exact (X86.Memory.readLittle_congr ⟨mem0.bytes, fun _ => true, fun _ => true⟩ mem0 _ 8
        (fun _ _ => rfl)).trans h64
    · cases h64
  have hreadLim : (⟨mem0.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 (D.region + 32) = limit := by
    rw [h32Eq]
    have hw := hready0.limit_word
    have h64 := hw.read64
    unfold Memory.read? at h64
    split at h64
    · simp only [Except.ok.injEq] at h64
      exact (X86.Memory.readLittle_congr ⟨mem0.bytes, fun _ => true, fun _ => true⟩ mem0 _ 8
        (fun _ _ => rfl)).trans h64
    · cases h64
  unfold layList at hlay
  dsimp only at hlay
  rw [hreadBump, hreadLim] at hlay
  split at hlay
  · rename_i hcond
    obtain ⟨_, hge640, hlimLe, hble, hfits⟩ := hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hlay
    obtain ⟨rfl, rfl⟩ := hlay
    have hfit63 : base.toNat + 24 * bs.length < 2 ^ 63 := by omega
    have hbumpNat : (base + UInt64.ofNat (24 * bs.length)).toNat = base.toNat + 24 * bs.length :=
      addr_toNat (by omega)
    have hbumpLe : (base + UInt64.ofNat (24 * bs.length)).toNat ≤ limit.toNat := by omega
    have hbumpAl : (base + UInt64.ofNat (24 * bs.length)).toNat % 8 = 0 := by omega
    obtain ⟨hrAddr, hrHead, hlist0, hfields0⟩ := writeCells_listAt mem0.bytes mem0.readable mem0.writable base hbAl bs
      hfit63 (fun a h1 h2 => hready0.arena_access a h1 (by omega))
    let r := writeCells mem0.bytes base nilWord bs.reverse
    let bump' := base + UInt64.ofNat (24 * bs.length)
    let mCells : Memory := ⟨r.1, mem0.readable, mem0.writable⟩
    let mem1 : Memory :=
      ⟨((⟨r.1, fun _ => true, fun _ => true⟩ : Memory).write .w64 (D.region + 24) r.2.1).bytes,
        mem0.readable, mem0.writable⟩
    have hm1Eq : mem1 = mCells.write .w64 (bumpAddress D.ctx) bump' := by
      have hp := write_bytes_perm ⟨r.1, fun _ => true, fun _ => true⟩ mem0.readable mem0.writable
        .w64 (D.region + 24) r.2.1
      have hbytes : mem1.bytes = (mCells.write .w64 (bumpAddress D.ctx) bump').bytes := by
        show ((⟨r.1, fun _ => true, fun _ => true⟩ : Memory).write .w64 (D.region + 24) r.2.1).bytes =
          (mCells.write .w64 (bumpAddress D.ctx) (base + UInt64.ofNat (24 * bs.length))).bytes
        rw [← h24Eq, ← hrAddr]
        exact hp.symm
      exact (Memory.mk.injEq ..).mpr ⟨hbytes, rfl, rfl⟩
    have h24Nat : (bumpAddress D.ctx).toNat = D.ctx.toNat - 40 := by
      rw [bumpAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    have hcellsFrame : MemFrame mem0 mCells (fun x => base.toNat ≤ x ∧ x < bump'.toNat) := by
      refine ⟨rfl, rfl, fun a ha => ?_⟩
      refine writeCells_outside bs.reverse mem0.bytes base nilWord a fun j hj heq => ?_
      rw [List.length_reverse] at hj
      have hjNat : (base + UInt64.ofNat j).toNat = base.toNat + j := addr_toNat (by omega)
      have haEq := congrArg UInt64.toNat heq
      rw [hjNat] at haEq
      have : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
      omega
    have hbumpFrame : MemFrame mCells mem1 (fun x => (bumpAddress D.ctx).toNat ≤ x ∧ x < (bumpAddress D.ctx).toNat + 8) := by
      rw [hm1Eq]
      refine ⟨rfl, rfl, fun a ha => ?_⟩
      exact Rt.Proof.writeLittle_bytes_out (m := mCells) (a := bumpAddress D.ctx) (v := bump') (n := 8)
        (by decide) (by rw [h24Nat]; omega) (by omega)
    have hlist1 : ListAt mem1 r.2.2 (bs.map byteWord) (revCells base bs.length) := by
      refine hbumpFrame.listAt hlist0 fun c hc x hx1 hx2 ⟨hlo, hhi⟩ => ?_
      obtain ⟨i, hi, rfl⟩ := revCells_mem hc
      have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
      unfold maxClass at hcb
      omega
    have hfullFrame : MemFrame mem0 mem1
        (fun x => ((bumpAddress D.ctx).toNat ≤ x ∧ x < (bumpAddress D.ctx).toNat + 8) ∨
                  (base.toNat ≤ x ∧ x < bump'.toNat)) :=
      (hcellsFrame.mono fun _ h => Or.inr h).trans (hbumpFrame.mono fun _ h => Or.inl h)
    have hbumpWord1 : WordAt mem1 (bumpAddress D.ctx) bump' := by
      rw [hm1Eq]
      refine wordAt_write64 fun j hj => ?_
      have hja : (bumpAddress D.ctx + UInt64.ofNat j).toNat = (bumpAddress D.ctx).toNat + j :=
        addr_toNat (by rw [h24Nat]; omega)
      exact hready0.bump_word.readable j hj
    have hlimWord1 : WordAt mem1 (limitAddress D.ctx) limit := by
      have h32Nat : (limitAddress D.ctx).toNat = D.ctx.toNat - 32 := by
        rw [limitAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
      refine hfullFrame.wordAt hready0.limit_word (by rw [h32Nat]; omega) fun x hx1 hx2 ht => ?_
      unfold maxClass at hcb
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hfreeHeads1 : ∀ cls, 1 ≤ cls → cls ≤ maxClass →
        WordAt mem1 (freeHeadAddress D.ctx (UInt64.ofNat cls)) 0 := by
      intro cls hc1 hc2
      have hhn := Gen.freeHead_toNat hcf hc2
      refine hfullFrame.wordAt (hready0.idle.free_heads cls hc1 hc2) (by omega) fun x hx1 hx2 ht => ?_
      unfold maxClass at hcb hc2
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hready1 : Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem1 (fun _ => 0)
        D.ctx bump' bump' limit [] (fun _ => []) := by
      refine
        { idle :=
            { balance := hready0.idle.balance
              live := ⟨fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc,
                fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc,
                fun _ _ _ _ _ _ _ _ hc => by simp [Own.Heap.cell?] at hc⟩
              partition :=
                { bounds := ⟨Nat.le_refl _, hbumpLe, hbl.2.2⟩
                  valid := by intro _ h; cases h
                  bounded := by intro _ h; cases h
                  disjoint := by intro _ _ _ _ h; simp at h
                  accounted := by intro n h1 h2; omega
                  live := by intro _ h; cases h
                  placed := by intro l r b hc; simp [Own.Heap.cell?] at hc
                  pending := by intro _ h; cases h }
              cursors := trivial
              cursor_distinct := List.nodup_nil
              cursor_nonzero := by intro _ h; cases h
              cursor_layout := by intro _ h; cases h
              cursor_access := by intro _ h; cases h
              cursor_class := by intro _ h; cases h
              cursor_scan := by intro _ h; cases h
              cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
              pending_exact := by intro _ h; cases h
              free_exact := by intro _ h; cases h
              free_distinct := fun _ => List.nodup_nil
              free_placed := by intro _ _ h; cases h
              free_chains := fun _ => trivial
              free_heads := hfreeHeads1
              head_writable := fun cls hc1 hc2 j hj => by
                rw [hfullFrame.writable]; exact hready0.idle.head_writable cls hc1 hc2 j hj
              head_fit := hready0.idle.head_fit
              context_fit := hcf
              head_disjoint := by intro _ _ _ _ h; cases h }
          context_lower := hready0.context_lower
          context_before := by change D.ctx.toNat + 8 * (maxClass + 1) ≤ (base + UInt64.ofNat (24 * bs.length)).toNat; rw [hbumpNat]; omega
          bump_aligned := hbumpAl
          bump_word := hbumpWord1
          limit_word := hlimWord1
          bump_writable := fun j hj => by rw [hfullFrame.writable]; exact hready0.bump_writable j hj
          arena_access := fun a ha1 ha2 => by
            rw [hfullFrame.readable, hfullFrame.writable]
            have h1' : base.toNat ≤ a.toNat := by
              change (base + UInt64.ofNat (24 * bs.length)).toNat ≤ a.toNat at ha1
              rw [hbumpNat] at ha1; omega
            exact hready0.arena_access a h1' ha2 }
    have halloc1 : ArrayAllocator mem1 D.ctx bump' bump' limit (fun _ => []) :=
      (hready1.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)).toArrayAllocator
    have hapart : ∀ c ∈ revCells base bs.length,
        SrcApart D.ctx bump' bump' limit (fun _ => []) c 24 := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := revCells_mem hc
      have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
      refine ⟨fun x hx1 hx2 hall => ?_, fun b' n' _ hb1 _ => Or.inl ?_⟩
      · rcases hall with ⟨h1, h2⟩ | ⟨_, _, ha, _⟩
        · rw [hcn] at hx1; omega
        · cases ha
      · change (base + UInt64.ofNat (24 * bs.length)).toNat ≤ b'.toNat at hb1
        rw [hbumpNat] at hb1; omega
    have hlow : ∀ a : Word, a.toNat < D.region.toNat + 24 → mem1.bytes a = mem0.bytes a := by
      intro a ha
      refine hfullFrame.bytes a fun ht => ?_
      unfold maxClass at hcb
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hfields1 : ∀ i (hi : i < bs.length),
        let c := base + UInt64.ofNat (24 * i)
        WordAt mem1 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
        WordAt mem1 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1))) := by
      intro i hi
      obtain ⟨hH0, hT0⟩ := hfields0 i hi
      have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
      have h8i : (base + UInt64.ofNat (24 * i) + 8).toNat = base.toNat + 24 * i + 8 :=
        (addr_toNat (i := 8) (by rw [hcn]; omega)).trans (by rw [hcn])
      have h16i : (base + UInt64.ofNat (24 * i) + 16).toNat = base.toNat + 24 * i + 16 :=
        (addr_toNat (i := 16) (by rw [hcn]; omega)).trans (by rw [hcn])
      refine ⟨hbumpFrame.wordAt hH0 (by rw [h8i]; omega) fun x h1 h2 ⟨lo, hi'⟩ => by unfold maxClass at hcb; rw [h8i] at h1; omega,
        hbumpFrame.wordAt hT0 (by rw [h16i]; omega) fun x h1 h2 ⟨lo, hi'⟩ => by unfold maxClass at hcb; rw [h16i] at h1; omega⟩
    exact ⟨hbumpNat, hbumpLe, hbumpAl, hrHead, hlist1, hfields1, hready1, halloc1, hapart, hlow⟩
  · cases hlay

/-! ## Section 3: Array-using (`hasArrPrim = true`) bridge (`bytesArrEntry_sim_fir`) -/

private theorem incAll_odd {mem : Memory} :
    ∀ {xs : List Word}, (∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = true) → IncAll mem xs mem
  | [], _ => .nil mem
  | y :: _, hodd =>
    .cons (.inl ⟨hodd y List.mem_cons_self, rfl⟩)
      (incAll_odd fun z hz => hodd z (List.mem_cons_of_mem _ hz))

private theorem countWords_odd_false {xs : List Word}
    (hodd : ∀ y ∈ xs, Cond.holds .tnz .w64 y 1 = true) (x : Nat) :
    ¬ CountWords xs x := by
  intro ⟨y, hy, hnot, _⟩
  rw [hodd y hy] at hnot
  cases hnot

private theorem arrElemRel_byteWords (addresses : AddressMap) :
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
      (fun clock => Lir.eval (rawPublicArrProgram (layoutOf P) funcs target ll)
        clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := target }
        clock words memory context) := by
  have hlen : funcs.length = (layoutOf P).sourceCount := by
    simpa [layoutOf] using (functionsRaw_spec hfn).1
  let raw := rawPublicArrProgram (layoutOf P) funcs target ll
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

/-- Select `external` for a single-value root argument `[v]` so that
`holdRoots external (selectOwnedVals b [v]) = fun l => refsIn l [v]`, matching both borrowed
and owned calling conventions of `rootFn`. -/
private theorem single_arg_ownership (b : List Bool) (v : Own.RVal) :
    let ext : Nat → Nat := if b.headD false then fun l => Own.Rc.refsIn l [v] else fun _ => 0
    Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals b [v]) = (fun l => Own.Rc.refsIn l [v]) ∧
    (b.headD false = true →
      Own.Plain.selectOwnedVals b [v] = [] ∧
      Own.Plain.selectBorrowedVals b [v] = [v] ∧
      ∀ u, Own.Plain.selectUniqueVals b u [v] = []) ∧
    (b.headD false = false →
      Own.Plain.selectOwnedVals b [v] = [v] ∧
      Own.Plain.selectBorrowedVals b [v] = [] ∧
      ∀ u w, w ∈ Own.Plain.selectUniqueVals b u [v] → w = v) := by
  cases b with
  | nil =>
    refine ⟨?_, (fun h => by cases h), (fun _ => ⟨rfl, rfl, fun u w hw => ?_⟩)⟩
    · funext l; simp [Own.Rc.holdRoots, Own.Plain.selectOwnedVals]
    · cases u with
      | nil => cases hw
      | cons flag _ =>
        cases flag <;> simp [Own.Plain.selectUniqueVals] at hw
        exact hw
  | cons hd tl =>
    cases hd with
    | true =>
      refine ⟨?_, (fun _ => ⟨rfl, rfl, fun u => ?_⟩), (fun h => by cases h)⟩
      · funext l; simp [Own.Rc.holdRoots, Own.Plain.selectOwnedVals, Own.Rc.refsIn]
      · cases u <;> rfl
    | false =>
      refine ⟨?_, (fun h => by cases h), (fun _ => ⟨rfl, rfl, fun u w hw => ?_⟩)⟩
      · funext l; simp [Own.Rc.holdRoots, Own.Plain.selectOwnedVals]
      · cases u with
        | nil => cases hw
        | cons flag _ =>
          cases flag <;> simp [Own.Plain.selectUniqueVals] at hw
          exact hw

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
  obtain ⟨_, _, _, _, _, generated, checked, _, hlow⟩ := runFrontUnified_spec accepted
  have harrPub : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
      f.own.borrows f.own.uniqs ll = .ok ⟨f.lowered, f.drop⟩ := by
    simpa [Cfg.Rc.Public.lowerUnifiedAuto, Cfg.Rc.Public.usesArrLowering_of_hasArrPrim harr] using hlow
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
  let raw := rawPublicArrProgram (layoutOf f.cfg) funcs wrapFn ll
  have hWrapOk := arrRaw_wrapperOk (l := layoutOf f.cfg) (funcs := funcs) hlen wrapFn ll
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
  have hRawSim := raw_to_arrLowered_eval_sim harrPub admission.consuming admission.lowering wrapFn [w] mem1 D.ctx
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
          have hEntrySim := arr_public_entry_eval_sim admission harrPub hExported sourceLookup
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
          have hEntrySim := arr_public_entry_eval_sim admission harrPub hExported sourceLookup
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

/-! ## Section 4: Array-free (`hasArrPrim = false`) bridge (`bytesListEntry_sim_fir`) -/

/-- Inductive dynamic-RC `Own.Heap` and head `Own.RVal` representing `bs : List UInt8`:
cell `i < bs.length` lives at location `i` (corresponding to address `base + 24 * i`),
holding `cons(bs[bs.length - 1 - i], if i = 0 then nil else loc (i - 1))` with `refs = 1`. -/
def listHeap (nilInfo consInfo : Fir.CtorInfo) : List UInt8 → Own.Heap × Own.RVal
  | [] => ({}, .ctor0 nilInfo)
  | b :: bs =>
    let (H, tail) := listHeap nilInfo consInfo bs
    let (v, H') := H.alloc .rc ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    (H', v)

private theorem listHeap_spec (nilInfo consInfo : Fir.CtorInfo) (hConsAr : consInfo.arity = 2) :
    ∀ bs : List UInt8,
      let (H, v) := listHeap nilInfo consInfo bs
      H.size = bs.length ∧
      v = (if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1)) ∧
      (∀ l, H.cell? l = if h : l < bs.length then
        some (.live 1 .dyn ⟨consInfo,
          [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
           if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none) ∧
      Own.Rc.HeapOk H ∧
      Own.Proof.Den H v (firByteList nilInfo consInfo bs) ∧
      (∀ l, Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0)
  | [] => by
    refine ⟨rfl, rfl, fun l => by simp [Own.Heap.cell?], Own.Rc.heapOk_empty,
      Own.Proof.den_ctor0 {} nilInfo,
      fun l => by simp [Own.Rc.edgeCount, Own.Rc.total]⟩
  | b :: bs => by
    obtain ⟨hsz, hv, hcell, hok, hden, hedge⟩ := listHeap_spec nilInfo consInfo hConsAr bs
    simp only [listHeap]
    let H := (listHeap nilInfo consInfo bs).1
    let tail := (listHeap nilInfo consInfo bs).2
    let body : Own.Body := ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    have hAllocSz : (H.alloc .rc body).2.size = H.size + 1 := Own.Proof.alloc_size .rc H body
    have hAllocFst : (H.alloc .rc body).1 = .loc H.size := Own.Proof.alloc_fst .rc H body
    have hAllocCell : ∀ l, (H.alloc .rc body).2.cell? l =
        if l = H.size then some (.live 1 .dyn body) else H.cell? l := by
      intro l
      by_cases hlt : l < H.size
      · have hne : l ≠ H.size := by omega
        rw [ite_eq_right (fun h => absurd h hne)]
        unfold Own.Heap.alloc Own.Heap.cell?
        exact (Array.getElem?_push_lt hlt).trans (Array.getElem?_eq_getElem hlt).symm
      · by_cases heq : l = H.size
        · subst heq; simp only [↓reduceIte]; exact Own.Proof.alloc_cell .rc H body
        · rw [ite_eq_right (fun h => absurd h heq)]
          have hnone1 : (H.alloc .rc body).2.cell? l = none := alloc_cell_none (by omega)
          have hnone2 : H.cell? l = none := Array.getElem?_eq_none (by unfold Own.Heap.size at hlt; omega)
          exact hnone1.trans hnone2.symm
    have hCellNew : ∀ l, (H.alloc .rc body).2.cell? l =
        if h : l < (b :: bs).length then
          some (.live 1 .dyn ⟨consInfo,
            [.lit (.nat ((b :: bs)[(b :: bs).length - 1 - l]'(by omega)).toNat),
             if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none := by
      intro l
      rw [hAllocCell l, hsz]
      by_cases heq : l = bs.length
      · subst heq
        simp only [List.length_cons, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel,
          Nat.sub_self, List.getElem_cons_zero]
        congr 1
        simp only [body, Own.Cell.live.injEq, Own.Body.mk.injEq, List.cons.injEq, true_and, and_true]
        change tail = _
        have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
        rw [hv']
      · rw [ite_eq_right (fun h => absurd h heq)]
        have hc' : H.cell? l = if h : l < bs.length then _ else none := hcell l
        rw [hc']
        by_cases hlt : l < bs.length
        · have hlt' : l < (b :: bs).length := by simp; omega
          rw [dite_eq_left hlt, dite_eq_left hlt']
          have hidx : (b :: bs)[(b :: bs).length - 1 - l]'(by omega) = bs[bs.length - 1 - l]'(by omega) := by
            have he : (b :: bs).length - 1 - l = (bs.length - 1 - l) + 1 := by simp; omega
            simp only [he, List.getElem_cons_succ]
          rw [hidx]
        · have hlt' : ¬ (l < (b :: bs).length) := by simp; omega
          rw [dite_eq_right hlt, dite_eq_right hlt']
    have hOkNew : Own.Rc.HeapOk (H.alloc .rc body).2 := by
      intro l rc m bd hc
      rw [hAllocCell l] at hc
      by_cases heq : l = H.size
      · rw [ite_eq_left heq] at hc
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, Nat.zero_lt_one, by simp [body, hConsAr], by simp [body, hConsAr], fun child hmem => ?_⟩
        simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · have hv0 : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
          rw [hv0] at h2
          split at h2
          · cases h2
          · cases h2; rw [heq, hsz]; omega
      · rw [ite_eq_right (fun h => absurd h heq)] at hc
        exact hok l rc m bd hc
    have hDenNew : Own.Proof.Den (H.alloc .rc body).2 (H.alloc .rc body).1
        (firByteList nilInfo consInfo (b :: bs)) :=
      Own.Proof.den_alloc .rc H consInfo (.cons (Own.Proof.den_lit H (.nat b.toNat)) (.cons hden .nil))
    have hEdgeNew : ∀ l, Own.Rc.edgeCount (H.alloc .rc body).2 l = if l + 1 < (b :: bs).length then 1 else 0 := by
      intro l
      have hStepEdge : Own.Rc.edgeCount (H.alloc .rc body).2 l =
          Own.Rc.edgeCount H l + Own.Rc.refsIn l body.fields := by
        show Own.Rc.total (Own.Rc.fieldRefs l) (H.cells.push (.live 1 .dyn body)).toList =
          Own.Rc.total (Own.Rc.fieldRefs l) H.cells.toList + Own.Rc.refsIn l body.fields
        rw [Array.toList_push, Own.Rc.total_append]
        simp [Own.Rc.total, Own.Rc.fieldRefs]
      rw [hStepEdge]
      have hedge' : Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0 := hedge l
      have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
      rw [hedge']
      have hlitNe : Own.RVal.lit (.nat b.toNat) ≠ .loc l := fun h => by cases h
      have hrefsBody : Own.Rc.refsIn l body.fields =
          if bs.length ≠ 0 ∧ l = bs.length - 1 then 1 else 0 := by
        simp only [body, Own.Rc.refsIn, hv', hlitNe, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        by_cases h0 : bs.length = 0
        · simp [h0]
        · by_cases hl : l = bs.length - 1
          · subst hl; simp [h0]
          · have hne : Own.RVal.loc (bs.length - 1) ≠ .loc l := fun h => hl (Own.RVal.loc.inj h).symm
            simp [h0, hl, hne]
      rw [hrefsBody, List.length_cons]
      by_cases h0 : bs.length = 0
      · simp [h0]
      · by_cases hl : l = bs.length - 1
        · subst hl
          have h1 : ¬ (bs.length - 1 + 1 < bs.length) := by omega
          have h2 : bs.length - 1 + 1 < bs.length + 1 := by omega
          simp [h0, h1, h2]
        · have hiff : (l + 1 < bs.length) ↔ (l + 1 < bs.length + 1) := by omega
          simp [hiff, hl]
    exact ⟨by rw [hAllocSz, hsz]; rfl, by rw [hAllocFst, hsz]; simp, hCellNew, hOkNew, hDenNew, hEdgeNew⟩

/-- Stamping loop of `bytesListEntry`: walks `revCells base bs.length` from `w`, writing
`dynamicHeader 2 3 1 1` to `[c + 0]` of every cell `c ∈ revCells base bs.length`, preserving
all bytes outside `⋃_{i < bs.length} [base + 24*i, base + 24*i + 8)`, and returning to
block 3 in `bs.length` charges. -/
private theorem stampList_star {p : Program} {entryFn rootFn : FunId} {sym : String}
    (hEntry : p.funcs[entryFn]? = some (bytesListEntry sym rootFn))
    {base : Word} (hAlign : base.toNat % 8 = 0) {ctx w0 : Word} :
    ∀ (bs : List UInt8) (cur : Word) (m : Memory) (e : Env),
      base.toNat + 24 * bs.length < 2 ^ 63 →
      (∀ i < bs.length, ∀ j < 24,
        m.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
        m.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true) →
      ListAt m cur (bs.map byteWord) (revCells base bs.length) →
      e[0]? = some w0 → e[1]? = some cur →
      ∃ m' e',
        MemFrame m m' (fun x => ∃ i < bs.length, base.toNat + 24 * i ≤ x ∧ x < base.toNat + 24 * i + 8) ∧
        (∀ i < bs.length, WordAt m' (base + UInt64.ofNat (24 * i)) (dynamicHeader 2 3 1 1)) ∧
        e'[0]? = some w0 ∧
        Sem.Star (semStep p)
          (State.mk m ctx [{ fn := entryFn, label := 1, pos := 0, env := e }])
          bs.length
          (State.mk m' ctx [{ fn := entryFn, label := 3, pos := 0, env := e' }])
  | [], cur, m, e, _, _, hlist, h0, h1 => by
    cases hlist with
    | nil hwOdd =>
      refine ⟨m, e, MemFrame.refl _ _, fun _ hi => absurd hi (Nat.not_lt_zero _), h0, ?_⟩
      refine .free ?_ (.refl _)
      simp [semStep, Lir.step, hEntry, bytesListEntry, Arg.eval, h1, hwOdd, takeEdge, evalArgs, bindParams, Step.toSem]
  | b :: bs, cur, m, e, hfit, hacc, hlist, h0, h1 => by
    simp only [List.length_cons] at hfit
    simp only [List.map_cons, List.length_cons, revCells] at hlist
    cases hlist with
    | cons hwEven hcellFit hHead hTail hRest =>
      rename_i next
      let cell := base + UInt64.ofNat (24 * bs.length)
      have hcellNat : cell.toNat = base.toNat + 24 * bs.length :=
        addr_toNat (by omega)
      have haccCell : ∀ j < 24, m.readable (cell + UInt64.ofNat j) = true ∧
          m.writable (cell + UInt64.ofNat j) = true :=
        hacc bs.length (by simp)
      have hWr : m.write? .w64 cell (dynamicHeader 2 3 1 1) =
          .ok (m.write .w64 cell (dynamicHeader 2 3 1 1)) :=
        write?_ok fun j hj => (haccCell j (by simp [X86.Width.bytes] at hj; omega)).2
      let m1 := m.write .w64 cell (dynamicHeader 2 3 1 1)
      have hFrame1 : MemFrame m m1 (fun x => cell.toNat ≤ x ∧ x < cell.toNat + 8) :=
        (MemFrame.write m .w64 cell (dynamicHeader 2 3 1 1) (by simp [X86.Width.bytes]; omega)).mono
          fun x hx => by simpa [Span, X86.Width.bytes] using hx
      have h16 : (cell + 16).toNat = cell.toNat + 16 := addr_toNat (i := 16) (by omega)
      have hTail1 : WordAt m1 (cell + 16) next :=
        hFrame1.wordAt hTail (by rw [h16]; omega) fun x h1' h2' ⟨lo, hi⟩ => by rw [h16] at h1'; omega
      have hHdr1 : WordAt m1 cell (dynamicHeader 2 3 1 1) :=
        wordAt_write64 fun j hj => (haccCell j (by omega)).1
      have hRest1 : ListAt m1 next (bs.map byteWord) (revCells base bs.length) := by
        refine hFrame1.listAt hRest fun c hc x hx1 hx2 ⟨hlo, _⟩ => ?_
        obtain ⟨i, hi, rfl⟩ := revCells_mem hc
        have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i :=
          addr_toNat (by omega)
        omega
      have hacc' : ∀ i < bs.length, ∀ j < 24,
          m1.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
          m1.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true := by
        intro i hi j hj
        rw [hFrame1.readable, hFrame1.writable]
        exact hacc i (by simp; omega) j hj
      let e1 := (e.insert 2 next).insert 1 next
      obtain ⟨m2, e2, hFrame2, hHdrs2, h0', hStar2⟩ :=
        stampList_star hEntry hAlign (ctx := ctx) (w0 := w0) bs next m1 e1
          (by omega) hacc' hRest1
          (by simp only [e1, Std.HashMap.getElem?_insert, show ((1 : VReg) == 0) = false from rfl,
                show ((2 : VReg) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact h0)
          (by simp [e1])
      have hFrameAll : MemFrame m m2
          (fun x => ∃ i < bs.length + 1, base.toNat + 24 * i ≤ x ∧ x < base.toNat + 24 * i + 8) :=
        (hFrame1.mono fun x ⟨lo, hi⟩ => ⟨bs.length, Nat.lt_succ_self _, by omega, by omega⟩).trans
          (hFrame2.mono fun x ⟨i, hi, lo, hi2⟩ => ⟨i, Nat.lt_succ_of_lt hi, lo, hi2⟩)
      have hHdrsAll : ∀ i < bs.length + 1, WordAt m2 (base + UInt64.ofNat (24 * i)) (dynamicHeader 2 3 1 1) := by
        intro i hi
        by_cases heq : i = bs.length
        · subst heq
          refine hFrame2.wordAt hHdr1 (by rw [hcellNat]; omega) fun x hx1 hx2 ⟨j, hj, lo, hi2⟩ => ?_
          rw [hcellNat] at hx1 hx2; omega
        · exact hHdrs2 i (by omega)
      have hBlk1 : (bytesListEntry sym rootFn).blocks[1]? =
          some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
      have hBlk2 : (bytesListEntry sym rootFn).blocks[2]? =
          some { body := #[.store .w64 { base := some (.v 1), disp := 0 } (.imm (dynamicHeader 2 3 1 1)),
                           .assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })],
                 term := .jump { target := 1, args := [.v 2] } } := rfl
      have hBrFalse : semStep p (State.mk m ctx [{ fn := entryFn, label := 1, pos := 0, env := e }]) =
          .next (State.mk m ctx [{ fn := entryFn, label := 2, pos := 0, env := e }]) false := by
        unfold semStep Lir.step
        simp only [hEntry, hBlk1, Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, Arg.eval, h1, hwEven,
          Bool.false_eq_true, ↓reduceIte, takeEdge, evalArgs, List.mapM_nil, Option.pure_def,
          hBlk2, bindParams, Step.toSem]
        rfl
      have hStoreStep : semStep p (State.mk m ctx [{ fn := entryFn, label := 2, pos := 0, env := e }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 1, env := e }]) false := by
        have hAddr0 : ({ base := some (.v 1), disp := 0 } : Addr).eval e ctx = some cell := by
          simp only [Addr.eval, h1, dispWord]
          exact congrArg some (by simp [cell])
        have hExec0 : Stmt.exec e m ctx (.store .w64 { base := some (.v 1), disp := 0 } (.imm (dynamicHeader 2 3 1 1))) =
            some (e, m1) := by
          simp [Stmt.exec, hAddr0, Arg.eval, hWr, m1]
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [hExec0, Step.toSem]
      have hLoadStep : semStep p (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 1, env := e }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 2, env := e.insert 2 next }]) false := by
        have hAddr16 : ({ base := some (.v 1), disp := 16 } : Addr).eval e ctx = some (cell + 16) := by
          have hd16 : dispWord 16 = 16 := rfl
          simp only [Addr.eval, h1, hd16]
          exact congrArg some (by simp [cell])
        have hLd : loadWord m1 .w64 .zero (cell + 16) = some next := wordAt_load64 hTail1
        have hExec1 : Stmt.exec e m1 ctx (.assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })) =
            some (e.insert 2 next, m1) := by
          simp [Stmt.exec, Rhs.eval, hAddr16, hLd]
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [hExec1, Step.toSem]
      have hBackStep : semStep p (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 2, env := e.insert 2 next }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 1, pos := 0, env := e1 }]) true := by
        have hArgs : evalArgs (e.insert 2 next) [.v 2] = some [next] := by simp [evalArgs, Arg.eval]
        have hBind1 : bindParams (e.insert 2 next) [1] [next] = some e1 := rfl
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [takeEdge, hArgs, hBlk1, hBind1, Step.toSem]
      exact ⟨m2, e2, hFrameAll, hHdrsAll, h0',
        .free hBrFalse (.free hStoreStep (.free hLoadStep (.charge hBackStep hStar2)))⟩

/-- **Plain-RC array-free (`hasArrPrim = false`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `bytesListEntry` in `wrapBytesProgram f`
re-stamps all `List.cons` headers to `dynamicHeader 2 3 1 1` and simulates `Fir.run f.fir`
on `[firByteList nilInfo consInfo bs]` viewed through `f.tys 0`. -/
theorem bytesListEntry_sim_fir {cfg : Recheck.Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    (hnoArr : f.fir.hasArrPrim = false)
    {prog' : Program} {entryFn : FunId}
    (hwrap : wrapBytesProgram f = some (prog', entryFn))
    {rootFn : FunId} {sym : String}
    (hr0 : f.lowered.roots[0]? = some (rootFn, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    {nilInfo consInfo : Fir.CtorInfo}
    (hNilKey : Fir.CtorInfo.ofKey f.cfg.base.ctors nilInfo.key = some nilInfo)
    (hNilNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) nilInfo.key = false)
    (hNilTag : nilInfo.tag = 0) (hNilArity : nilInfo.arity = 0) (hNilFl : nilInfo.fieldless = true)
    (hConsKey : Fir.CtorInfo.ofKey f.cfg.base.ctors consInfo.key = some consInfo)
    (hConsNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) consInfo.key = false)
    (hConsTag : consInfo.tag = 1) (hConsArity : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    (hConsNobj : consInfo.nobj = 2) (hConsNsc : consInfo.nscalar = 0)
    (hConsShared : consInfo.fieldKinds = List.replicate 2 .shared)
    (hNilNotArr : nilInfo.key ≠ .arr) (hConsNotArr : consInfo.key ≠ .arr)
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
        (fun clock => Fir.run f.fir clock rootFn [firByteList nilInfo consInfo bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1 entry
  obtain ⟨_, _, _, _, _, generated, checked, _, hlow⟩ := runFrontUnified_spec accepted
  obtain ⟨rootFn', sym', rf, hr0', _, _, hrf, hrfParams, _, _, _, hEntryFunc, _, hRoot', _⟩ :=
    wrapBytesProgram_spec hwrap
  rw [hr0] at hr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hr0'
  obtain ⟨rfl, rfl⟩ := hr0'
  simp only [hnoArr, Bool.false_eq_true, ↓reduceIte] at hEntryFunc
  have hExported : rootFn ∈ f.cfg.base.exports := by
    rw [Cfg.Rc.generate_exports generated, ← loaded_root_shape_unified accepted]
    exact List.mem_map.mpr ⟨(rootFn, sym), List.mem_of_getElem? hr0, rfl⟩
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, hwEq, hlist1, hfields1, hready1, _, _, _⟩ :=
    layList_rc_init hreg hctxLo hready0 hlay
  let bump' := base + UInt64.ofNat (24 * bs.length)
  have hcb0 := hready0.context_before
  have hcf0 := hready0.idle.context_fit
  have hbl0 := hready0.idle.partition.bounds
  have hbAl0 := hready0.bump_aligned
  have hfit63 : base.toNat + 24 * bs.length < 2 ^ 63 := by omega
  have haccCells : ∀ i < bs.length, ∀ j < 24,
      mem1.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
      mem1.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true := by
    intro i hi j hj
    have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have hcj : (base + UInt64.ofNat (24 * i) + UInt64.ofNat j).toNat = base.toNat + 24 * i + j := by
      rw [addr_toNat (by rw [hci]; omega), hci]
    exact hready0.arena_access _ (by rw [hcj]; omega) (by rw [hcj]; omega)
  -- Run `bytesListEntry` from block 0 through stamping loop and tail call to `rootFn`
  let pE := { prog' with main := entryFn }
  have hInitEntry : State.initial pE [w] mem1 D.ctx =
      some (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
    simp [pE, State.initial, enter, hEntryFunc, bytesListEntry, bindParams]
  have hJump0 : semStep pE (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
      .next (State.mk mem1 D.ctx [{ fn := entryFn, label := 1, pos := 0, env := (({} : Env).insert 0 w).insert 1 w }]) false := by
    have hBlk0 : (bytesListEntry sym rootFn).blocks[0]? = some { term := .jump { target := 1, args := [.v 0] } } := rfl
    have hBlk1 : (bytesListEntry sym rootFn).blocks[1]? =
        some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
    have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by simp [evalArgs, Arg.eval]
    unfold semStep Lir.step
    simp only [pE, hEntryFunc, hBlk0]
    simp [takeEdge, hArgs, hBlk1, bindParams, Step.toSem]
  obtain ⟨mem2, e3, hFrameStamp, hHdrs2, h0e3, hStarLoop⟩ :=
    stampList_star (p := pE) hEntryFunc hbAl0 (ctx := D.ctx) (w0 := w) bs w mem1 ((({} : Env).insert 0 w).insert 1 w)
      hfit63 haccCells hlist1
      (by simp only [Std.HashMap.getElem?_insert, show ((1 : VReg) == 0) = false from rfl,
            show ((0 : VReg) == 0) = true from rfl, Bool.false_eq_true, ↓reduceIte])
      (by simp)
  obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
    cases hps : rf.params with
    | nil => simp [hps] at hrfParams
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hps] at hrfParams
  have hBindRoot : bindParams {} ({ rf with conv := .internal } : Func).params [w] =
      some (({} : Env).insert p0 w) := by
    simp [hp0, bindParams]
  have hTail := star_tail1 (p := pE) (fn := entryFn) (lbl := 3)
    (f := bytesListEntry sym rootFn) (gFunc := { rf with conv := .internal })
    (blk := { term := .tail rootFn [.v 0] })
    (g := rootFn) (arg := .v 0) (val := w) (env := e3)
    (calleeEnv := ({} : Env).insert p0 w) (mem := mem2) (ctx := D.ctx)
    hEntryFunc rfl rfl (by simp [Arg.eval, h0e3]) hRoot' hBindRoot
  have hInitRoot : State.initial { prog' with main := rootFn } [w] mem2 D.ctx =
      some { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } := by
    simp [State.initial, enter, hRoot', hBindRoot]
  have hStarFull : Sem.Star (semStep pE)
      { mem := mem1, ctx := D.ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
      (bs.length + 1)
      { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } :=
    .free hJump0 (hStarLoop.trans hTail)
  have hEntryToRootSim := sim_of_star_to_initial hInitEntry hInitRoot hStarFull
  -- Build `HeapState` over `listHeap nilInfo consInfo bs`
  let H := (listHeap nilInfo consInfo bs).1
  let v := (listHeap nilInfo consInfo bs).2
  obtain ⟨hHsz, hvForm, hHcell, hHeapOk, hDenV, hEdge⟩ := listHeap_spec nilInfo consInfo hConsArity bs
  let addresses : AddressMap := fun l => if l < bs.length then some (base + UInt64.ofNat (24 * l)) else none
  let slots : List Slot := (List.range bs.length).map fun i => ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩
  let ext : Nat → Nat := if (f.own.borrows.getD rootFn []).headD false
    then fun l => Own.Rc.refsIn l [v] else fun _ => 0
  obtain ⟨hHoldEq, hBrwT, hBrwF⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) v
  have hList2 : ListAt mem2 w (bs.map byteWord) (revCells base bs.length) := by
    refine hFrameStamp.listAt hlist1 fun c hc x hx1 hx2 ⟨j, hj, lo, hi⟩ => ?_
    obtain ⟨i, hi', rfl⟩ := revCells_mem hc
    have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    omega
  have hFrameArena : MemFrame mem1 mem2 (fun x => base.toNat ≤ x ∧ x < bump'.toNat) :=
    hFrameStamp.mono fun x ⟨i, hi, lo, hi2⟩ => ⟨by omega, by change x < (base + UInt64.ofNat (24 * bs.length)).toNat; rw [hbumpNat]; omega⟩
  have hBumpWord2 : WordAt mem2 (bumpAddress D.ctx) bump' := by
    have h24 : (bumpAddress D.ctx).toNat = D.ctx.toNat - 40 := by
      rw [bumpAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.bump_word (by rw [h24]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hLimWord2 : WordAt mem2 (limitAddress D.ctx) limit := by
    have h32 : (limitAddress D.ctx).toNat = D.ctx.toNat - 32 := by
      rw [limitAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.limit_word (by rw [h32]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hFreeHeads2 : ∀ cls, 1 ≤ cls → cls ≤ maxClass →
      WordAt mem2 (freeHeadAddress D.ctx (UInt64.ofNat cls)) 0 := by
    intro cls hc1 hc2
    have hhn := Gen.freeHead_toNat hcf0 hc2
    exact hFrameArena.wordAt (hready1.idle.free_heads cls hc1 hc2) (by omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0 hc2; omega
  have hConsLayout : Gen.layoutOf consInfo = ⟨2, 0, 1⟩ := by
    simp [Gen.layoutOf, hConsNobj, hConsNsc, hConsTag]
  have hConsClass : Gen.classOf consInfo = 3 := by
    simp [Gen.classOf, hConsLayout]; rfl
  have hConsBytes : Gen.cellBytesOf consInfo = 24 := by
    simp [Gen.cellBytesOf, hConsClass]; rfl
  have hvForm' : v = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hvForm
  have hRefsV : ∀ l, Own.Rc.refsIn l [v] = if 0 < bs.length ∧ l = bs.length - 1 then 1 else 0 := by
    intro l
    rw [hvForm']
    cases hbl : bs.length with
    | zero => simp [Own.Rc.refsIn]
    | succ k =>
      by_cases hlk : l = k
      · subst hlk; simp [Own.Rc.refsIn]
      · have hne : Own.RVal.loc k ≠ .loc l := fun h => hlk (Own.RVal.loc.inj h).symm
        simp [Own.Rc.refsIn, hlk, hne]
  have hBal : Own.Rc.Balance H ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) := by
    intro l
    have hh := congrFun hHoldEq l
    simp only [Own.Rc.holdRoots] at hh
    rw [hh, hEdge l, hRefsV l, Own.Rc.dynCount, hHcell l]
    by_cases hlt : l < bs.length
    · simp only [hlt, ↓reduceDIte]
      by_cases hlast : l = bs.length - 1
      · subst hlast; split <;> simp_all <;> omega
      · split <;> simp_all <;> omega
    · simp only [hlt, ↓reduceDIte]
      split <;> simp_all <;> omega
  have hFields2 : ∀ i (hi : i < bs.length),
      let c := base + UInt64.ofNat (24 * i)
      WordAt mem2 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
      WordAt mem2 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1))) := by
    intro i hi
    obtain ⟨hH1, hT1⟩ := hfields1 i hi
    have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have h8i : (base + UInt64.ofNat (24 * i) + 8).toNat = base.toNat + 24 * i + 8 :=
      (addr_toNat (i := 8) (by rw [hcn]; omega)).trans (by rw [hcn])
    have h16i : (base + UInt64.ofNat (24 * i) + 16).toNat = base.toNat + 24 * i + 16 :=
      (addr_toNat (i := 16) (by rw [hcn]; omega)).trans (by rw [hcn])
    refine ⟨hFrameStamp.wordAt hH1 (by rw [h8i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h8i] at h1 h2; omega,
      hFrameStamp.wordAt hT1 (by rw [h16i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h16i] at h1 h2; omega⟩
  have hLive : Gen.HeapLive H addresses mem2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro l refs mode body hc
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, base + UInt64.ofNat (24 * l), by simp [addresses, hlt], ?_⟩
        have hcn : (base + UInt64.ofNat (24 * l)).toNat = base.toNat + 24 * l := addr_toNat (by omega)
        have hreads := Gen.dynamicHeader_reads (by decide) (by decide) (by decide) (hHdrs2 l hlt)
        obtain ⟨hHeadW, hTailW⟩ := hFields2 l hlt
        refine
          { positive := Nat.zero_lt_one
            bounded := by unfold maxCount; omega
            layout := by rw [hConsLayout]; rfl
            arity := by simp [hConsNobj, hConsNsc]
            shared := by rw [hConsNobj]; exact hConsShared
            nonzero := by
              intro h0
              have := congrArg UInt64.toNat h0
              simp only [UInt64.toNat_zero] at this
              unfold maxClass at hcb0
              omega
            aligned := by rw [hcn]; omega
            fit := by rw [hConsBytes, hcn]; omega
            readable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.readable]; exact (haccCells l hlt j hj).1
            writable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.writable]; exact (haccCells l hlt j hj).2
            header := by rw [hConsNobj, hConsClass, hConsTag]; exact hreads.1
            count := by simpa using hreads.2
            fields := fun j val hj => by
              match j with
              | 0 =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                have hblt : (bs[bs.length - 1 - l]'(by omega)).toNat < Rt.natLimit := by
                  have := (bs[bs.length - 1 - l]'(by omega)).toNat_lt; unfold Rt.natLimit; omega
                refine ⟨byteWord (bs[bs.length - 1 - l]'(by omega)), ?_, by simpa using hHeadW⟩
                simp [Gen.fieldWord, hConsNobj, valueWord, Rt.natWord, hblt, byteWord]
              | 1 =>
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                refine ⟨if l = 0 then nilWord else base + UInt64.ofNat (24 * (l - 1)), ?_, by simpa using hTailW⟩
                by_cases hl0 : l = 0
                · subst hl0
                  simp [Gen.fieldWord, hConsNobj, valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord]
                · simp [Gen.fieldWord, hConsNobj, valueWord, addresses, hl0, show l - 1 < bs.length by omega]
              | _ + 2 => simp at hj }
      · cases hc
    · intro l refs body child hc hmem
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, _, rfl⟩ := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · split at h2
          · cases h2
          · rename_i hl0
            cases h2
            have hprev := hHcell (l - 1)
            simp only [show l - 1 < bs.length by omega, ↓reduceDIte] at hprev
            exact ⟨1, _, hprev⟩
      · cases hc
    · intro l1 l2 _ _ b1 b2 a1 a2 hc1 hc2 ha1 ha2 hne
      rw [hHcell l1] at hc1; rw [hHcell l2] at hc2
      split at hc1
      · rename_i h1
        split at hc2
        · rename_i h2
          simp only [Option.some.injEq, Own.Cell.live.injEq] at hc1 hc2
          obtain ⟨_, _, rfl⟩ := hc1; obtain ⟨_, _, rfl⟩ := hc2
          simp only [addresses, h1, h2, ↓reduceIte, Option.some.injEq] at ha1 ha2
          subst ha1; subst ha2
          have h1n : (base + UInt64.ofNat (24 * l1)).toNat = base.toNat + 24 * l1 := addr_toNat (by omega)
          have h2n : (base + UInt64.ofNat (24 * l2)).toNat = base.toNat + 24 * l2 := addr_toNat (by omega)
          rw [hConsBytes, h1n, h2n]
          omega
        · cases hc2
      · cases hc1
  have hSlotMem : ∀ s, s ∈ slots ↔ ∃ i < bs.length, s = ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩ := by
    intro s; simp [slots, eq_comm]
  have hbn : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
  have hcw3 : classWords 3 = 3 := rfl
  have hReady2 : Gen.AllocatorReady maxClass H addresses mem2
      (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]))
      D.ctx base bump' limit slots (fun _ => []) := by
    refine
      { idle :=
          { balance := hBal
            live := hLive
            partition :=
              { bounds := ⟨by rw [hbn]; omega, hbumpLe, hbl0.2.2⟩
                valid := fun s hs => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  dsimp only
                  refine ⟨by omega, by unfold maxClass; omega, by rw [hci]; omega,
                    by rw [hci]; omega, by rw [hci, hcw3, hbn]; omega, by rw [hcw3]; omega, by rw [hcw3]; omega⟩
                bounded := fun s hs => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; dsimp only; unfold maxClass; omega
                disjoint := fun i j si sj hi hj hij => by
                  simp only [slots, List.getElem?_map, Option.map_eq_some_iff] at hi hj
                  obtain ⟨a, ha, rfl⟩ := hi
                  obtain ⟨b, hb, rfl⟩ := hj
                  have hlti : i < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at ha; cases ha
                  have hltj : j < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
                  rw [List.getElem?_range hlti] at ha; cases ha
                  rw [List.getElem?_range hltj] at hb; cases hb
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  have hcj : (base + UInt64.ofNat (24 * j)).toNat = base.toNat + 24 * j := addr_toNat (by omega)
                  dsimp only
                  rw [hci, hcj, hcw3]; omega
                accounted := fun n h1 h2 => by
                  let i := (n - base.toNat) / 24
                  have hi : i < bs.length := by rw [hbn] at h2; omega
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  refine ⟨⟨base + UInt64.ofNat (24 * i), 3, .live i⟩, (hSlotMem _).mpr ⟨i, hi, rfl⟩,
                    by dsimp only; rw [hci]; omega, by dsimp only; rw [hci, hcw3]; omega⟩
                live := fun s hs l hk => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  cases hk
                  have hcl := hHcell l
                  simp only [hi, ↓reduceDIte] at hcl
                  exact ⟨1, _, hcl, by simp [addresses, hi], by dsimp only; exact hConsClass.symm⟩
                placed := fun l refs body hc => by
                  rw [hHcell l] at hc
                  split at hc
                  · rename_i hlt
                    exact ⟨⟨base + UInt64.ofNat (24 * l), 3, .live l⟩, (hSlotMem _).mpr ⟨l, hlt, rfl⟩, rfl⟩
                  · cases hc
                pending := fun s hs _ _ _ hk => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; cases hk }
            cursors := trivial
            cursor_distinct := List.nodup_nil
            cursor_nonzero := by intro _ h; cases h
            cursor_layout := by intro _ h; cases h
            cursor_access := by intro _ h; cases h
            cursor_class := by intro _ h; cases h
            cursor_scan := by intro _ h; cases h
            cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
            pending_exact := fun s hs _ _ _ => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
            free_exact := fun s hs => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · intro h; cases h
            free_distinct := fun _ => List.nodup_nil
            free_placed := by intro _ _ h; cases h
            free_chains := fun _ => trivial
            free_heads := hFreeHeads2
            head_writable := fun cls hc1 hc2 j hj => by
              rw [hFrameArena.writable]; exact hready1.idle.head_writable cls hc1 hc2 j hj
            head_fit := hready1.idle.head_fit
            context_fit := hcf0
            head_disjoint := fun c hc1 hc2 s hs => by
              obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
              have hhn := Gen.freeHead_toNat hcf0 hc2
              have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
              dsimp only
              left; unfold maxClass at hc2 hcb0; omega }
        context_lower := hready0.context_lower
        context_before := hcb0
        bump_aligned := hbumpAl
        bump_word := hBumpWord2
        limit_word := hLimWord2
        bump_writable := fun j hj => by rw [hFrameArena.writable]; exact hready1.bump_writable j hj
        arena_access := fun a ha1 ha2 => by
          rw [hFrameArena.readable, hFrameArena.writable]
          exact hready0.arena_access a ha1 ha2 }
  have hBrw : ∀ u ∈ Own.Plain.selectBorrowedVals (f.own.borrows.getD rootFn []) [v],
      Own.Plain.ReachableFrom H ext u := by
    intro u hu
    cases hhd : (f.own.borrows.getD rootFn []).headD false with
    | true =>
      rw [(hBrwT hhd).2.1] at hu
      simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']
      split
      · exact .imm (by simp [Own.Plain.ImmVal])
      · rename_i hne0
        exact .root (by
          show 0 < (if (f.own.borrows.getD rootFn []).headD false = true
            then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1)
          rw [hhd]; simp only [↓reduceIte, hRefsV (bs.length - 1)]
          have : 0 < bs.length := by omega
          simp [this])
    | false => rw [(hBrwF hhd).2.1] at hu; cases hu
  have hNilOfKey : ∀ info, Fir.CtorInfo.ofKey f.fir.ctors nilInfo.key = some info → info.arity = 0 := by
    intro info hofKey
    rw [← Cfg.Rc.generate_ctors generated] at hofKey
    have hEqInfo : info = nilInfo := Option.some.inj (hofKey.symm.trans hNilKey)
    subst hEqInfo; exact hNilArity
  have hUniqV : (f.own.borrows.getD rootFn []).headD false = false →
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) v := by
    intro hhd
    rw [hvForm']
    split
    · intro _ info hofKey
      exact hNilOfKey info hofKey
    · rename_i hne0
      have hlt : bs.length - 1 < bs.length := by omega
      have hcl := hHcell (bs.length - 1)
      simp only [hlt, ↓reduceDIte] at hcl
      refine ⟨_, hcl, ?_, ?_, ?_⟩
      · show (if (f.own.borrows.getD rootFn []).headD false = true
          then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1) = 0
        rw [hhd]; rfl
      · rw [hEdge (bs.length - 1)]; simp [show ¬ (bs.length - 1 + 1 < bs.length) by omega]
      · have hownV := (hBrwF hhd).1
        rw [hvForm'] at hownV
        simp only [hne0, ↓reduceIte] at hownV
        rw [hownV]; simp [Own.Rc.refsIn]
  have hUniq : ∀ u ∈ Own.Plain.selectUniqueVals (f.own.borrows.getD rootFn [])
      (f.own.uniqs.getD rootFn ([], false)).1 [v],
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) u := by
    intro u hu
    cases hhd : (f.own.borrows.getD rootFn []).headD false with
    | true => rw [(hBrwT hhd).2.2] at hu; cases hu
    | false =>
      have hueq : u = v := (hBrwF hhd).2.2 _ u hu
      subst hueq
      exact hUniqV hhd
  -- Every cell reachable from the list head is one of the `bs.length` stamped cons cells.
  have hReachLt : ∀ k, Own.Plain.ReachFromVal H v k → k < bs.length := by
    intro k hr
    induction hr with
    | root hv =>
      rw [hvForm'] at hv
      split at hv
      · cases hv
      · rename_i hne0
        cases hv
        omega
    | @step l rc m body k _ hc hm _ =>
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨_, _, rfl⟩ := hc
        rcases List.mem_cons.mp hm with h1 | h2
        · cases h1
        · rcases List.mem_cons.mp h2 with h3 | h4
          · split at h3
            · cases h3
            · cases h3
              omega
          · cases h4
      · omega
  have hDun : ∀ us : List Bool, ∀ u ∈ Own.Plain.selectUniqueVals (f.own.borrows.getD rootFn []) us [v],
      Own.Plain.DeepUniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) u := by
    intro us u hu
    cases hhd : (f.own.borrows.getD rootFn []).headD false with
    | true => rw [(hBrwT hhd).2.2] at hu; cases hu
    | false =>
      have hueq : u = v := (hBrwF hhd).2.2 _ u hu
      subst hueq
      refine ⟨hUniqV hhd, fun k hr => ?_⟩
      have hlt := hReachLt k hr
      have hcl := hHcell k
      simp only [hlt, ↓reduceDIte] at hcl
      refine ⟨_, hcl, ?_, ?_⟩
      · show (if (f.own.borrows.getD rootFn []).headD false = true
          then fun l => Own.Rc.refsIn l [v] else fun _ => 0) k = 0
        rw [hhd]; rfl
      · intro c hc _ info hofKey
        rcases List.mem_cons.mp hc with h1 | h2
        · cases h1
        · rcases List.mem_cons.mp h2 with h3 | h4
          · split at h3
            · cases h3
              exact hNilOfKey info hofKey
            · cases h3
          · cases h4
  have hRepV : valueWord addresses v = some w := by
    rw [hvForm', hwEq]
    split
    · simp only [valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord, beq_self_eq_true]
      rfl
    · rename_i hne0
      have hlt : bs.length - 1 < bs.length := by omega
      simp only [valueWord, addresses, hlt, ↓reduceIte]
  have hExportedFir : rootFn ∈ f.fir.exports := Cfg.Rc.generate_exports generated ▸ hExported
  have hNilNe : nilInfo ≠ Fir.arrInfo 0 := fun h => hNilNotArr (by rw [h]; rfl)
  have hConsNe : consInfo ≠ Fir.arrInfo 2 := fun h => hConsNotArr (by rw [h]; rfl)
  cases huse : Cfg.Rc.Public.usesArrLowering f.fir f.own.bodies f.own.borrows f.own.uniqs with
  | false =>
    have hpubAuto : Cfg.Rc.Public.lowerAuto { names := cfg.names } f.fir f.own.bodies f.cfg
        f.own.borrows f.own.uniqs = .ok ⟨f.lowered, f.drop⟩ := by
      simpa [Cfg.Rc.Public.lowerUnifiedAuto, huse] using hlow
    obtain ⟨_, native, _, _⟩ := Cfg.Rc.Public.Spec.lowerAuto_parts hpubAuto
    obtain ⟨_, pairs, _, _, _, _, _, consuming, rawChecked, _⟩ :=
      Cfg.Rc.Native.Spec.lowerAuto_parts native
    have hTablesEq : (tablesOf f.cfg pairs).ctors = f.cfg.base.ctors ∧
        (tablesOf f.cfg pairs).known = f.cfg.base.known := ⟨rfl, rfl⟩
    have hNilCtorOk : Rt.Proof.CtorOk (tablesOf f.cfg pairs) nilInfo :=
      ⟨hNilKey, hNilNotNat, by rw [hNilTag]; decide⟩
    have hConsCtorOk : Rt.Proof.CtorOk (tablesOf f.cfg pairs) consInfo :=
      ⟨hConsKey, hConsNotNat, by rw [hConsTag]; decide⟩
    have hHeapCtorOk : HeapCtorOk (tablesOf f.cfg pairs) H := by
      intro l refs mode body hc
      rw [hHcell l] at hc
      split at hc
      · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨hConsCtorOk, hConsFl, fun u hu => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · trivial
        · split
          · exact ⟨hNilCtorOk, hNilFl⟩
          · trivial
      · cases hc
    have hHeapState : HeapState f.cfg pairs H addresses mem2 ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v])
        D.ctx base bump' limit regionBytes slots (fun _ => []) :=
      ⟨hReady2, hHeapOk, hHeapCtorOk, hextent⟩
    have hValCtorOk : ∀ u ∈ [v], ValueCtorOk (tablesOf f.cfg pairs) u := by
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']; split
      · exact ⟨hNilCtorOk, hNilFl⟩
      · trivial
    have hEntryRaw := entry_of_export rawChecked hExported
    have huseDeep := Cfg.Rc.Public.useDeepStaticFree_of_not_usesArrLowering huse
    rcases Cfg.Rc.checkScopedProgramAuto_cases_deepFirst checked with ⟨hno, _⟩ | ⟨_, _, hdeep⟩
    · rw [huseDeep] at hno; cases hno
    · obtain ⟨_, pairs', _, admission, _⟩ := DeepCodeAdmission.of_publicAuto hdeep hpubAuto
      have hsame : pairs' = pairs := Except.ok.inj (admission.consuming.symm.trans consuming)
      subst hsame
      have hEntrySim := deep_public_entry_eval_sim admission hpubAuto sourceLookup
        (.cons hDenV .nil) hBal hBrw hUniq (hDun _) (.cons hRepV .nil) hEntryRaw hValCtorOk
        (by simp [hparam1]) hHeapState
      have hProgSim := eval_transfer_sim (wrapBytesProgram_eval_transfer hwrap rootFn · [w] mem2 D.ctx) hEntrySim
      have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hEntryToRootSim
      exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => by
        obtain ⟨ret, rfl⟩ := hret
        exact returned_view_arr ret entry rfl⟩
  | true =>
    have harrPub : Cfg.Rc.ArrayPublic.lower { names := cfg.names } f.fir f.own.bodies f.cfg
        f.own.borrows f.own.uniqs ll = .ok ⟨f.lowered, f.drop⟩ := by
      simpa [Cfg.Rc.Public.lowerUnifiedAuto, huse] using hlow
    obtain ⟨_, pairs, _, admission, _⟩ := ArrCodeAdmission.of_public harrPub
    have hNilCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) nilInfo :=
      ⟨hNilKey, hNilNotNat, by rw [hNilTag]; decide⟩
    have hConsCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) consInfo :=
      ⟨hConsKey, hConsNotNat, by rw [hConsTag]; decide⟩
    have hArrCtorOk : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
      intro l refs mode body hc
      rw [hHcell l] at hc
      split at hc
      · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨.inl ⟨hConsCtorOk, hConsFl⟩, fun u hu => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · trivial
        · split
          · exact .inl ⟨hNilCtorOk, hNilFl⟩
          · trivial
      · cases hc
    have hNoArr : ∀ l rc m b, H.cell? l = some (.live rc m b) → b.ctor.key ≠ .arr := by
      intro l rc m b hc
      rw [hHcell l] at hc
      split at hc
      · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact hConsNotArr
      · cases hc
    have hArrHeap : ArrHeapState f.cfg pairs H addresses mem2 ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v])
        D.ctx base bump' limit regionBytes slots (fun _ => []) :=
      ⟨hReady2.toUnified hNoArr, hHeapOk, hArrCtorOk, hextent⟩
    have hNilBox : RawW.AllBoxed (arrRepModel H addresses mem2) (.ctor0 nilInfo) :=
      .ctor (c := nilInfo.key) (fs := []) (by simp [arrRepModel, hNilNe])
        (by simp [arrRepModel, hNilNe]) (by simp)
    have hcellAt : ∀ l (hl : l < bs.length), H.cell? l = some (.live 1 .dyn ⟨consInfo,
        [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
         if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩) := by
      intro l hl; rw [hHcell l]; simp only [hl, ↓reduceDIte]
    have hLocBox : ∀ l, l < bs.length → RawW.AllBoxed (arrRepModel H addresses mem2) (.loc l) := by
      intro l
      induction l with
      | zero =>
        intro hl
        refine .ctor (c := consInfo.key)
          (fs := [.lit (.nat (bs[bs.length - 1 - 0]'(by omega)).toNat),
            if 0 = 0 then .ctor0 nilInfo else .loc (0 - 1)]) ?_ ?_ ?_
        · simp only [arrRepModel]; rw [hcellAt 0 hl]
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
            hConsNe, ↓reduceIte]
        · simp only [arrRepModel]; rw [hcellAt 0 hl]
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
            hConsNe, ↓reduceIte]
        · intro x hx
          simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .atom rfl rfl
          · exact hNilBox
      | succ k ih =>
        intro hl
        refine .ctor (c := consInfo.key)
          (fs := [.lit (.nat (bs[bs.length - 1 - (k + 1)]'(by omega)).toNat),
            if k + 1 = 0 then .ctor0 nilInfo else .loc (k + 1 - 1)]) ?_ ?_ ?_
        · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
            hConsNe, ↓reduceIte]
        · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
            hConsNe, ↓reduceIte]
        · intro x hx
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .atom rfl rfl
          · exact ih (by omega)
    have hAllBox : ∀ u ∈ [v], RawW.AllBoxed (arrRepModel H addresses mem2) u := by
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']; split
      · exact hNilBox
      · exact hLocBox _ (by omega)
    have hArrValOk : ∀ u ∈ [v], ArrValueCtorOk (arrTablesOf f.cfg pairs) u := by
      intro u hu; simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']; split
      · exact .inl ⟨hNilCtorOk, hNilFl⟩
      · trivial
    have hEntrySim := arr_public_entry_eval_sim admission harrPub hExportedFir sourceLookup
      (.cons hDenV .nil) hBal hBrw hUniq (.cons hRepV .nil) hArrValOk hAllBox
      (by simp [hparam1]) hArrHeap
    have hProgSim := eval_transfer_sim (wrapBytesProgram_eval_transfer hwrap rootFn · [w] mem2 D.ctx) hEntrySim
    have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hEntryToRootSim
    exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => by
      obtain ⟨ret, rfl⟩ := hret
      exact arrReturned_view ret entry rfl⟩

end IxCC.Rt.Rc.Proof
