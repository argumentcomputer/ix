import IxCC.Recheck.Rc.BytesReplay
import IxCC.Recheck.Rc.Proof.UnifiedSound
import IxCC.Rt.Proof.ByteList
import IxCC.X86.Exe.Bytes.Proof.Cells
import IxCC.Rt.Rc.Array.Proof.OpsList

/-! # Plain-RC `layList` Program-Extension & Geometry Base (`IxCC.Rt.Rc.Proof.LayListRcBase`) -/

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

theorem reaches_frame_ok {p : Program} {s : Lir.State} {k : Nat}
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

theorem reaches_frame_fail {p : Program} {s : Lir.State} {k : Nat} {r : Sem.Resource}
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

theorem byteWord_odd (b : UInt8) : Cond.holds .tnz .w64 (byteWord b) 1 = true := by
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

theorem revCells_mem {addr : Word} {n : Nat} {c : Word}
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


/-- Select `external` for a single-value root argument `[v]` so that
`holdRoots external (selectOwnedVals b [v]) = fun l => refsIn l [v]`, matching both borrowed
and owned calling conventions of `rootFn`. -/
theorem single_arg_ownership (b : List Bool) (v : Own.RVal) :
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


end IxCC.Rt.Rc.Proof
