import IxCC.Rt.Proof.Chunk
import IxCC.Own.Semantics

/-!
# Pure `Rt.Lower.M` unfolding and chunk-growth lemmas (`IxCC.Rt.Proof.LowerUnfold`)

Pure monad-unfolding, `Grows`/`Labels`/`Open`, and closed-block lemmas for
`Rt.Lower` factored above `Rt.Proof.Chunk` so `Rt.Proof.Mono`, `Block`,
`Layout`, `LayoutFun`, `Prune`, `Fused`, and `Cfg.Rc.Proof.Array.RawLower`
compile without waiting on the immortal-heap simulation chain
(`Procs`..`SwitchSim`..`Term`..`Program`).
-/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.Lir (Word)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- A root's calling convention. -/
def convOf (roots : List (Nat × String)) (f : Nat) : Lir.Conv :=
  match roots.lookup f with
  | some s => .sysvExport s
  | none => .internal

/-- Cfg's tables, as `Rt.lower` reads them. -/
def ownTables (T : Tables) : Own.Tables := { ctors := T.ctors, known := T.known }

theorem throw_not_ok {α : Type} (e : Error) (s : St) : ¬ ((throw e : M α).run s).isOk := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run, Except.isOk,
    Except.toBool]

theorem run_bind {α β : Type} {a : M α} {g : α → M β} {s s' : St} {r : β}
    (h : (a >>= g).run s = .ok (r, s')) : ∃ x s₁, a.run s = .ok (x, s₁) ∧ (g x).run s₁ = .ok (r, s') := by
  simp only [StateT.run, bind, StateT.bind, Except.bind] at h
  cases ha : a s with
  | error e => simp [ha] at h
  | ok p => exact ⟨p.1, p.2, by rw [StateT.run, ha], by simp only [ha] at h; exact h⟩

/-! ## Operands and instructions -/

/-- The state after closing the open block with `t`. -/
def closeSt (st : St) (t : PTerm) : St :=
  { st with done := st.done.insert st.cur { params := st.params, body := st.acc.reverse, term := t },
            params := [], acc := [] }

theorem withOperands_run {f : Fir.FunId} {as : List Fir.Arg} {k : List Lir.Arg → M Unit} {st st' : St} {b : Bool}
    (h : (withOperands f as k).run st = .ok (b, st')) :
    (∃ las, operands f as = .ok (some las) ∧ b = true ∧ (k las).run st = .ok ((), st')) ∨
    (operands f as = .ok none ∧ b = false ∧ st' = closeSt st (.fail .natOverflow)) := by
  unfold withOperands at h
  cases hop : operands f as with
  | error e =>
    simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind] at h
  | ok o =>
    cases o with
    | none =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
        close, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, pure, StateT.pure,
        Except.pure] at h
      exact .inr ⟨rfl, h.1, h.2.symm⟩
    | some las =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
        pure, StateT.pure, Except.pure] at h
      cases hk : k las st with
      | error e => simp [hk] at h
      | ok v =>
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨las, rfl, rfl, by rw [StateT.run, hk]⟩

theorem withOperandsAt_run {f : Fir.FunId} {raw : List Bool} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St} {b : Bool}
    (h : (withOperandsAt f raw as k).run st = .ok (b, st')) :
    (∃ las, operandsAt f raw as = .ok (some las) ∧ b = true ∧ (k las).run st = .ok ((), st')) ∨
    (operandsAt f raw as = .ok none ∧ b = false ∧ st' = closeSt st (.fail .natOverflow)) := by
  unfold withOperandsAt at h
  cases hop : operandsAt f raw as with
  | error e =>
    simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind] at h
  | ok o =>
    cases o with
    | none =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
        close, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, pure, StateT.pure,
        Except.pure] at h
      exact .inr ⟨rfl, h.1, h.2.symm⟩
    | some las =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
        pure, StateT.pure, Except.pure] at h
      cases hk : k las st with
      | error e => simp [hk] at h
      | ok v =>
        simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨las, rfl, rfl, by rw [StateT.run, hk]⟩

theorem operandsAt_one {f : Fir.FunId} {raw : List Bool} {a : Fir.Arg} {las : List Lir.Arg}
    (h : operandsAt f raw [a] = .ok (some las)) :
    ∃ la, las = [la] ∧ operandAt f (raw.headD false) a = .ok (some la) := by
  rw [operandsAt.eq_2] at h
  generalize operandAt f (raw.headD false) a = r at h ⊢
  simp only [operandsAt, bind, Except.bind, pure, Except.pure] at h
  cases r with
  | error e => simp at h
  | ok o =>
    cases o with
    | none => simp at h
    | some la => simp only [Except.ok.injEq, Option.some.injEq] at h; exact ⟨la, h.symm, rfl⟩

/-- A primitive binding off the raw path is today's. -/
theorem instr_prim_tagged {T : Tables} {f : Fir.FunId} {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    (h : rawPrim T f x op as = false) :
    instr f T (.bind x (.fir (.prim op as))) = withOperands f as (primitive f T x op) := by
  simp only [instr, h, Bool.false_eq_true, ↓reduceIte]

theorem instr_prim_raw {T : Tables} {f : Fir.FunId} {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    (h : rawPrim T f x op as = true) :
    instr f T (.bind x (.fir (.prim op as))) = rawPrimCode f T x op as := by
  simp only [instr, h, ↓reduceIte]

/-- The raw path, where it ends the block, ends it with `fail natOverflow`. -/
theorem rawPrimCode_false {T : Tables} {f : Fir.FunId} {x : Nat} {op : Lam.Prim} {as : List Fir.Arg}
    {st st' : St} (hrun : (rawPrimCode f T x op as).run st = .ok (false, st')) :
    st' = closeSt st (.fail .natOverflow) := by
  unfold rawPrimCode at hrun
  split at hrun
  · unfold rawWord at hrun
    rcases withOperandsAt_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
    · cases h
    · exact h
  · rcases withOperands_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
    · cases h
    · exact h

theorem instr_false {T : Tables} {f : Fir.FunId} {st st' : St} {i : Cfg.Instr}
    (hrun : (instr f T i).run st = .ok (false, st')) : st' = closeSt st (.fail .natOverflow) := by
  match i, hrun with
  | .bind x (.fir (.arg a)), hrun =>
    rcases withOperandsAt_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
    · cases h
    · exact h
  | .bind x (.fir (.prim op as)), hrun =>
    cases hr : rawPrim T f x op as
    · rw [instr_prim_tagged hr] at hrun
      rcases withOperands_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
      · cases h
      · exact h
    · rw [instr_prim_raw hr] at hrun
      exact rawPrimCode_false hrun
  | .bind x (.fir (.call g as)), hrun =>
    rcases withOperandsAt_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
    · cases h
    · exact h
  | .bind x (.alloc c as κ), hrun =>
    rcases withOperands_run hrun with ⟨_, _, h, _⟩ | ⟨-, -, h⟩
    · cases h
    · exact h
  | .bind x (.fir (.ctor ..)), hrun =>
    simp [instr, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run]
      at hrun
  | .bind x (.fir (.proj ..)), hrun =>
    simp [instr, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run]
      at hrun
  | .bind x (.proj y c i), hrun =>
    exfalso
    simp only [instr, bind, StateT.bind, StateT.run, pure, StateT.pure, Except.bind, Except.pure] at hrun
    revert hrun
    cases Lower.proj f T x y c i st <;> simp

theorem proj_run {f : Fir.FunId} {T : Tables} {x y : Nat} {c : Key.CtorKey} {i : Nat} {st st' : St}
    (h : (Lower.proj f T x y c i).run st = .ok ((), st')) :
    (T.known.natSucc = some c ∧ i = 0 ∧
      st' = { st with acc := [.assign x (.bin .sub .w64 (.v y) (.imm 2))].reverse ++ st.acc, fresh := st.fresh }) ∨
    (T.known.natSucc ≠ some c ∧ T.known.natZero ≠ some c ∧ ∃ info, Fir.CtorInfo.ofKey T.ctors c = some info ∧
      i < info.arity ∧
      st' = { st with
        acc := [.assign x (.load .w64 .zero (mem y (fieldOffset i)))].reverse ++ st.acc, fresh := st.fresh }) := by
  cases h1 : (T.known.natSucc == some c)
  · cases h2 : (T.known.natZero == some c)
    · cases hk : Fir.CtorInfo.ofKey T.ctors c with
      | none =>
        simp [Lower.proj, h1, h2, hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
          StateT.run] at h
      | some info =>
        by_cases hi : i < info.arity
        · simp only [Lower.proj, h1, h2, hk, hi, Bool.false_eq_true, ↓reduceIte] at h
          have := (assign_run st x (.load .w64 .zero (mem y (fieldOffset i)))).symm.trans h
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at this
          exact .inr ⟨by simpa using h1, by simpa using h2, info, rfl, hi, this.symm⟩
        · simp [Lower.proj, h1, h2, hk, hi, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
            StateT.run] at h
    · simp [Lower.proj, h1, h2, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
        StateT.run] at h
  · by_cases hi : i = 0
    · subst hi
      simp only [Lower.proj, h1, ↓reduceIte, BEq.rfl] at h
      have := (assign_run st x (.bin .sub .w64 (.v y) (.imm 2))).symm.trans h
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at this
      exact .inl ⟨by simpa using h1, rfl, this.symm⟩
    · have hi' : (i == 0) = false := by simpa using hi
      simp [Lower.proj, h1, hi', throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind,
        StateT.run] at h

/-! ## Lowered edges and closed blocks -/

/-- The state after adding a cold block. -/
def coldSt (st : St) (t : PTerm) : St :=
  { st with done := st.done.insert st.next { term := t, cold := true }, next := st.next + 1 }

theorem edge_run {f : Fir.FunId} {T : Tables} {src : Nat} {e : Cfg.Edge} {st st' : St} {pe : PEdge}
    (h : (edge f T src e).run st = .ok (pe, st')) :
    e.back = decide (e.target ≤ src) ∧
      ((∃ las, operandsAt f (T.rawParams f e.target) e.args = .ok (some las) ∧ pe = ⟨.blk e.target, las⟩ ∧ st' = st) ∨
       (operandsAt f (T.rawParams f e.target) e.args = .ok none ∧ pe = loc st.next ∧ st' = coldSt st (.fail .natOverflow))) := by
  unfold edge at h
  by_cases hb : (e.back == decide (e.target ≤ src)) = true
  · have hb' : e.back = decide (e.target ≤ src) := by simpa using hb
    refine ⟨hb', ?_⟩
    simp only [hb, ↓reduceIte] at h
    cases hop : operandsAt f (T.rawParams f e.target) e.args with
    | error err =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind
        ] at h
    | ok o =>
      cases o with
      | none =>
        simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
          pure, StateT.pure, Except.pure, coldBlock, newLabel, put, modify, modifyGet, MonadStateOf.modifyGet,
          StateT.modifyGet, MonadState.modifyGet] at h
        exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
      | some las =>
        simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift, StateT.lift, Except.bind,
          pure, StateT.pure, Except.pure] at h
        exact .inl ⟨las, rfl, h.1.symm, h.2.symm⟩
  · simp only [Bool.not_eq_true] at hb
    simp [hb, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.bind, StateT.run] at h

/-- What the lowered edge `pe` of `e` is in the final chunk `C`. -/
def EdgeOk (C : List PBlock) (f : Fir.FunId) (T : Tables) (e : Cfg.Edge) (pe : PEdge) : Prop :=
  (∃ las, operandsAt f (T.rawParams f e.target) e.args = .ok (some las) ∧ pe = ⟨.blk e.target, las⟩) ∨
  (∃ l, operandsAt f (T.rawParams f e.target) e.args = .ok none ∧ pe = loc l ∧ C[l]? = some { term := .fail .natOverflow, cold := true })

theorem grows_cold {st : St} (hl : Labels st) (t : PTerm) : Grows st (coldSt st t) where
  next := by simp [coldSt]
  fresh := Nat.le_refl _
  done {j b} h := by
    have := hl.done h
    simp only [coldSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega)]
    exact h
  cur ho := .inl ⟨rfl, by
    simp only [Open, coldSt, NatMap.get?_insert]
    rw [ite_eq_right (by have := hl.cur; omega)]
    exact ho, rfl, List.prefix_refl _⟩

theorem labels_cold {st : St} (hl : Labels st) (t : PTerm) : Labels (coldSt st t) where
  cur := by have := hl.cur; simp [coldSt]; omega
  done {j b} h := by
    simp only [coldSt, NatMap.get?_insert] at h
    show j < st.next + 1
    split at h
    · omega
    · have := hl.done h; omega

/-- A lowered edge: the facts later steps need. -/
theorem edge_facts {f : Fir.FunId} {T : Tables} {src : Nat} {e : Cfg.Edge} {st st' : St} {pe : PEdge}
    (h : (edge f T src e).run st = .ok (pe, st')) (hl : Labels st) :
    e.back = decide (e.target ≤ src) ∧ Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧
      st'.params = st.params ∧ st'.fresh = st.fresh ∧ (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St}, Grows st' stF → Ext C stF → EdgeOk C f T e pe := by
  obtain ⟨hb, ⟨las, hop, rfl, rfl⟩ | ⟨hop, rfl, rfl⟩⟩ := edge_run h
  · exact ⟨hb, Grows.refl _, hl, rfl, rfl, rfl, rfl, id, fun _ _ => .inl ⟨las, hop, rfl⟩⟩
  · have hg := grows_cold hl (.fail .natOverflow)
    refine ⟨hb, hg, labels_cold hl _, rfl, rfl, rfl, rfl, fun ho => ?_, fun hg' hC => ?_⟩
    · rcases hg.cur ho with ⟨-, ho', -⟩ | ⟨b, hb', -⟩
      · exact ho'
      · simp only [coldSt, NatMap.get?_insert] at hb'
        rw [ite_eq_right (by have := hl.cur; omega)] at hb'
        rw [ho] at hb'; cases hb'
    · exact .inr ⟨st.next, hop, rfl, hC.done (hg'.done (by simp [coldSt, NatMap.get?_insert]))⟩

/-- A block closed with `t` at `st.cur`. -/
theorem closed_block {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hH : Holds f F off starts C) {st : St} {t : PTerm}
    (hC : C[st.cur]? = some { params := st.params, body := st.acc.reverse, term := t }) :
    ∃ lb, F.blocks[off + st.cur]? = some lb ∧ lb.params = st.params ∧ lb.body.size = st.acc.length ∧
      resolveTerm f off starts t = .ok lb.term := by
  obtain ⟨lb, hres, hlb⟩ := hH hC
  obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
  exact ⟨lb, hlb, hp, by rw [← Array.length_toList, hbody]; simp, hterm⟩

theorem close_ext {st : St} {t : PTerm} {C : List PBlock} {stF : St}
    (hg : Grows (closeSt st t) stF) (hC : Ext C stF) :
    C[st.cur]? = some { params := st.params, body := st.acc.reverse, term := t } :=
  hC.done (hg.done (by simp [closeSt, NatMap.get?_insert]))

/-- A block closed by the lowering, in the Lir function. -/
def ClosedAt (F : Lir.Func) (off : Nat) (st : St) (t : Lir.Term) : Prop :=
  ∃ lb, F.blocks[off + st.cur]? = some lb ∧ lb.body.size = st.acc.length ∧ lb.term = t

theorem closedAt_of {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hH : Holds f F off starts C) {st stF : St} {t : PTerm} (hg : Grows (closeSt st t) stF) (hC : Ext C stF)
    {lt : Lir.Term} (hres : resolveTerm f off starts t = .ok lt) : ClosedAt F off st lt := by
  obtain ⟨lb, hlb, -, hsize, hterm⟩ := closed_block hH (close_ext hg hC)
  rw [hres] at hterm
  exact ⟨lb, hlb, hsize, (Except.ok.inj hterm).symm⟩

/-- A closed block's terminator fails. -/
theorem fails_closed {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat} {st : St}
    (hF : lp.funcs[fn]? = some F) (h : ClosedAt F off st (.fail .natOverflow)) (mem : X86.Memory) (ctx : Word)
    (ρl : Lir.Env) (rest : List Lir.Frame) :
    Sem.Fails (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨lb, hlb, hsize, hterm⟩ := h
  exact ⟨0, _, .natOverflow, .refl _, Lir.semStep_fail.2 (Lir.fail_at hF hlb hsize.symm hterm)⟩

/-! ## Closing, chains, and switches -/

theorem grows_close {st : St} (ho : Open st) (t : PTerm) : Grows st (closeSt st t) where
  next := Nat.le_refl _
  fresh := Nat.le_refl _
  done {j b} h := by
    simp only [closeSt, NatMap.get?_insert]
    rw [ite_eq_right (by intro e; subst e; rw [ho] at h; cases h)]
    exact h
  cur _ := .inr ⟨{ params := st.params, body := st.acc.reverse, term := t }, by simp [closeSt, NatMap.get?_insert],
    rfl, List.prefix_refl _⟩

theorem labels_close {st : St} (hl : Labels st) (t : PTerm) : Labels (closeSt st t) where
  cur := hl.cur
  done {j b} h := by
    simp only [closeSt, NatMap.get?_insert] at h
    split at h
    · rename_i hj; subst hj; exact hl.cur
    · exact hl.done h

theorem not_open_close (st : St) (t : PTerm) : ¬ Open (closeSt st t) := by
  simp [Open, closeSt, NatMap.get?_insert]

/-- The state after one test of a chain: the test's block closed, the next
one open at a new label. -/
def chainSt (st : St) (x w : Lir.Arg) (e : PEdge) : St :=
  { closeSt { st with next := st.next + 1 } (.br .eq x w e (loc st.next)) with
    cur := st.next, params := [], acc := [] }

theorem chain_nil_run (st : St) (x : Lir.Arg) (els : PEdge) :
    (chain x [] els).run st = .ok ((), closeSt st (.jump els)) := rfl

theorem chain_one_run (st : St) (x w : Lir.Arg) (e els : PEdge) :
    (chain x [(w, e)] els).run st = .ok ((), closeSt st (.br .eq x w e els)) := rfl

theorem chain_cons_run (st : St) (x w : Lir.Arg) (e : PEdge) (t : Lir.Arg × PEdge) (rest : List (Lir.Arg × PEdge))
    (els : PEdge) : (chain x ((w, e) :: t :: rest) els).run st = (chain x (t :: rest) els).run (chainSt st x w e) :=
  rfl

theorem grows_chainSt {st : St} (_ : Labels st) (ho : Open st) (x w : Lir.Arg) (e : PEdge) :
    Grows st (chainSt st x w e) where
  next := by simp [chainSt, closeSt]
  fresh := Nat.le_refl _
  done {j b} h := by
    simp only [chainSt, closeSt, NatMap.get?_insert]
    rw [ite_eq_right (by intro e; subst e; rw [ho] at h; cases h)]
    exact h
  cur _ := .inr ⟨{ params := st.params, body := st.acc.reverse, term := .br .eq x w e (loc st.next) },
    by simp [chainSt, closeSt, NatMap.get?_insert], rfl, List.prefix_refl _⟩

theorem labels_chainSt {st : St} (hl : Labels st) (x w : Lir.Arg) (e : PEdge) : Labels (chainSt st x w e) where
  cur := by simp [chainSt, closeSt]
  done {j b} h := by
    simp only [chainSt, closeSt, NatMap.get?_insert] at h
    show j < st.next + 1
    split at h
    · have := hl.cur; omega
    · have := hl.done h; omega

theorem open_chainSt {st : St} (hl : Labels st) (x w : Lir.Arg) (e : PEdge) : Open (chainSt st x w e) := by
  simp only [Open, chainSt, closeSt, NatMap.get?_insert]
  rw [ite_eq_right (by have := hl.cur; omega)]
  cases h : st.done.get? st.next with
  | none => rfl
  | some b => have := hl.done h; omega

/-- A chain finishes every block it opens. -/
theorem chain_grows {x : Lir.Arg} {els : PEdge} :
    ∀ {tests : List (Lir.Arg × PEdge)} {st st' : St}, (chain x tests els).run st = .ok ((), st') → Labels st →
      Open st → Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ st'.fresh = st.fresh
  | [], st, st', h, hl, ho => by
    rw [chain_nil_run] at h
    cases h
    exact ⟨grows_close ho _, labels_close hl _, not_open_close _ _, rfl⟩
  | [(w, e)], st, st', h, hl, ho => by
    rw [chain_one_run] at h
    cases h
    exact ⟨grows_close ho _, labels_close hl _, not_open_close _ _, rfl⟩
  | (w, e) :: t :: rest, st, st', h, hl, ho => by
    rw [chain_cons_run] at h
    obtain ⟨hg, hl', ho', hf⟩ := chain_grows h (labels_chainSt hl x w e) (open_chainSt hl x w e)
    exact ⟨(grows_chainSt hl ho x w e).trans hg, hl', ho', hf⟩

/-- The labels a chain finishes: its first block's and new ones. -/
def NewKeys (st st' : St) : Prop :=
  ∀ {j : Nat} {b : PBlock}, st'.done.get? j = some b → st.done.get? j = some b ∨ j = st.cur ∨ st.next ≤ j

theorem chain_keys {x : Lir.Arg} {els : PEdge} :
    ∀ {tests : List (Lir.Arg × PEdge)} {st st' : St}, (chain x tests els).run st = .ok ((), st') →
      NewKeys st st'
  | [], st, st', h, j, b, hj => by
    rw [chain_nil_run] at h
    cases h
    simp only [closeSt, NatMap.get?_insert] at hj
    split at hj
    · exact .inr (.inl (by assumption))
    · exact .inl hj
  | [(w, e)], st, st', h, j, b, hj => by
    rw [chain_one_run] at h
    cases h
    simp only [closeSt, NatMap.get?_insert] at hj
    split at hj
    · exact .inr (.inl (by assumption))
    · exact .inl hj
  | (w, e) :: t :: rest, st, st', h, j, b, hj => by
    rw [chain_cons_run] at h
    rcases chain_keys h hj with hj | rfl | hj
    · simp only [chainSt, closeSt, NatMap.get?_insert] at hj
      split at hj
      · exact .inr (.inl (by assumption))
      · exact .inl hj
    · exact .inr (.inr (by simp [chainSt]))
    · exact .inr (.inr (by simp [chainSt, closeSt] at hj; omega))

theorem chainOr_keys {x : Lir.Arg} {tests : List (Lir.Arg × PEdge)} {dd : Option PEdge} {st st' : St}
    (h : (chainOr x tests dd).run st = .ok ((), st')) : NewKeys st st' := by
  cases dd with
  | some d => exact chain_keys h
  | none =>
    simp only [chainOr] at h
    split at h
    · exact chain_keys h
    · have : (close .trap).run st = .ok ((), closeSt st .trap) := rfl
      rw [this] at h
      cases h
      intro j b hj
      simp only [closeSt, NatMap.get?_insert] at hj
      split at hj
      · exact .inr (.inl (by assumption))
      · exact .inl hj

/-- The last element and the ones before it. -/
theorem unsnoc_eq {α : Type} : ∀ {l : List α} {init : List α} {last : α}, unsnoc l = some (init, last) →
    l = init ++ [last]
  | [a], init, last, h => by simp [unsnoc] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | a :: b :: l, init, last, h => by
    simp only [unsnoc, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨i, la⟩, hu, rfl, rfl⟩ := h
    rw [unsnoc_eq hu]
    rfl
  | [], _, _, h => by simp [unsnoc] at h

theorem unsnoc_none {α : Type} : ∀ {l : List α}, unsnoc l = none → l = []
  | [], _ => rfl
  | [a], h => by simp [unsnoc] at h
  | a :: b :: l, h => by
    simp only [unsnoc, Option.map_eq_none_iff] at h
    exact absurd (unsnoc_none h) (by simp)

theorem chainOr_grows {x : Lir.Arg} {tests : List (Lir.Arg × PEdge)} {dd : Option PEdge} {st st' : St}
    (h : (chainOr x tests dd).run st = .ok ((), st')) (hl : Labels st) (ho : Open st) :
    Grows st st' ∧ Labels st' ∧ ¬ Open st' ∧ st'.fresh = st.fresh := by
  cases dd with
  | some d => exact chain_grows h hl ho
  | none =>
    simp only [chainOr] at h
    split at h
    · exact chain_grows h hl ho
    · have : (close .trap).run st = .ok ((), closeSt st .trap) := rfl
      rw [this] at h
      cases h
      exact ⟨grows_close ho _, labels_close hl _, not_open_close _ _, rfl⟩

/-- A run of `l.mapM g` from `st` to `st'` with results `r`, action by
action. -/
inductive MapRun {α β : Type} (g : α → M β) : List α → St → List β → St → Prop
  | nil {st : St} : MapRun g [] st [] st
  | cons {a : α} {l : List α} {st st₁ st' : St} {b : β} {r : List β} :
    (g a).run st = .ok (b, st₁) → MapRun g l st₁ r st' → MapRun g (a :: l) st (b :: r) st'

theorem mapM_run {α β : Type} {g : α → M β} :
    ∀ {l : List α} {st st' : St} {r : List β}, (l.mapM g).run st = .ok (r, st') → MapRun g l st r st'
  | [], st, st', r, h => by
    simp only [List.mapM_nil, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | a :: l, st, st', r, h => by
    simp only [List.mapM_cons, StateT.run, bind, StateT.bind, Except.bind] at h
    cases hg : g a st with
    | error e => simp [hg] at h
    | ok p =>
      obtain ⟨b, st₁⟩ := p
      simp only [hg] at h
      cases hl : List.mapM g l st₁ with
      | error e => simp [hl] at h
      | ok q =>
        obtain ⟨r', st₂⟩ := q
        simp only [hl, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons hg (mapM_run hl)

theorem switchAlt_run {f : Fir.FunId} {T : Tables} {src : Nat} {ke : Key.CtorKey × Cfg.Edge}
    {kp : KeyKind × PEdge} {st st' : St} (h : (switchAlt f T src ke).run st = .ok (kp, st')) :
    keyKind T ke.1 = some kp.1 ∧ (edge f T src ke.2).run st = .ok (kp.2, st') := by
  unfold switchAlt at h
  cases hk : keyKind T ke.1 with
  | none =>
    simp [hk, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind, bind, StateT.run] at h
  | some kind =>
    simp only [hk, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
    cases he : edge f T src ke.2 st with
    | error e => simp [he] at h
    | ok p =>
      simp only [he, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by rw [StateT.run, he]⟩

/-- What a lowered alternative is in the final chunk. -/
def AltRel (C : List PBlock) (f : Fir.FunId) (T : Tables) (src : Nat) (ke : Key.CtorKey × Cfg.Edge)
    (kp : KeyKind × PEdge) : Prop :=
  keyKind T ke.1 = some kp.1 ∧ EdgeOk C f T ke.2 kp.2 ∧ ke.2.back = decide (ke.2.target ≤ src)

theorem alts_grows {f : Fir.FunId} {T : Tables} {src : Nat} :
    ∀ {alts : List (Key.CtorKey × Cfg.Edge)} {st st' : St} {es : List (KeyKind × PEdge)},
      MapRun (switchAlt f T src) alts st es st' → Labels st →
      Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧ st'.params = st.params ∧
        st'.fresh = st.fresh ∧ (Open st → Open st')
  | [], st, _, _, .nil, hl => ⟨Grows.refl _, hl, rfl, rfl, rfl, rfl, id⟩
  | ke :: alts, st, st', _, .cons h hrest, hl => by
    obtain ⟨-, he⟩ := switchAlt_run h
    obtain ⟨-, hg₁, hl₁, hc₁, ha₁, hp₁, hf₁, ho₁, -⟩ := edge_facts he hl
    obtain ⟨hg₂, hl₂, hc₂, ha₂, hp₂, hf₂, ho₂⟩ := alts_grows hrest hl₁
    exact ⟨hg₁.trans hg₂, hl₂, hc₂.trans hc₁, ha₂.trans ha₁, hp₂.trans hp₁, hf₂.trans hf₁, ho₂ ∘ ho₁⟩

/-- The default's lowered edge. -/
theorem dflt_run {f : Fir.FunId} {T : Tables} {src : Nat} {d : Option Cfg.Edge} {st st' : St} {dd : Option PEdge}
    (h : (d.mapM (edge f T src)).run st = .ok (dd, st')) (hl : Labels st) :
    Grows st st' ∧ Labels st' ∧ st'.cur = st.cur ∧ st'.acc = st.acc ∧ st'.params = st.params ∧
      st'.fresh = st.fresh ∧ (Open st → Open st') ∧
      ∀ {C : List PBlock} {stF : St}, Grows st' stF → Ext C stF →
        ((d = none ∧ dd = none) ∨
         ∃ e pe, d = some e ∧ dd = some pe ∧ EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src)) := by
  cases d with
  | none =>
    simp only [Option.mapM_none, StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, hl, rfl, rfl, rfl, rfl, id, fun _ _ => .inl ⟨rfl, rfl⟩⟩
  | some e =>
    simp only [Option.mapM_some, StateT.run, Functor.map, StateT.map, bind, Except.bind, pure,
      Except.pure] at h
    cases he : edge f T src e st with
    | error err => simp [he] at h
    | ok p =>
      obtain ⟨pe, st₁⟩ := p
      simp only [he, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hb, hg, hl', hc, ha, hp, hf, ho, hok⟩ := edge_facts (st' := st₁) (by rw [StateT.run, he]) hl
      exact ⟨hg, hl', hc, ha, hp, hf, ho, fun hg' hC => .inr ⟨e, pe, rfl, rfl, hok hg' hC, hb⟩⟩

theorem natSwitch_grows {x : Nat} {es : List (KeyKind × PEdge)} {dd : Option PEdge} {st st' : St}
    (h : (natSwitch x es dd).run st = .ok ((), st')) : ∃ t, st' = closeSt st t := by
  unfold natSwitch at h
  split at h <;> (rw [close_run] at h; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h; exact ⟨_, h.symm⟩)

/-- The tag load's statement. -/
def tagStmt (t x : Nat) : Lir.Stmt := .assign t (.load .w16 .zero (mem x tagOffset))

/-- The block a mixed switch ends with its low-bit test. -/
def tzBlock (st : St) (x : Nat) : PBlock :=
  { params := st.params, body := st.acc.reverse, term := .br .tz (.v x) (.imm 1) (loc st.next) (loc (st.next + 1)) }

/-- The state after loading the tag in the open block. -/
def loadSt (st : St) (x : Nat) : St :=
  { st with fresh := st.fresh + 1, acc := [tagStmt st.fresh x].reverse ++ st.acc }

/-- The state after the low-bit test, in the cell block with the tag
loaded. -/
def mixSt (st : St) (x : Nat) : St :=
  { closeSt { st with next := st.next + 2 } (.br .tz (.v x) (.imm 1) (loc st.next) (loc (st.next + 1))) with
    cur := st.next, params := [], acc := [tagStmt st.fresh x], fresh := st.fresh + 1 }

/-- The state in the word block. -/
def wordSt (st : St) (_ : Nat) (s₄ : St) : St := { s₄ with cur := st.next + 1, params := [], acc := [] }

theorem mixed_run {x : Nat} {cells imms : List (Lir.Arg × PEdge)} {dd : Option PEdge} {st st' : St}
    (h : (do
      let p ← newLabel
      let i ← newLabel
      close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
      openAt p
      chainOr (← loadTag x) cells dd
      openAt i
      chainOr (.v x) imms dd : M Unit).run st = .ok ((), st')) :
    ∃ s₄, (chainOr (.v st.fresh) cells dd).run (mixSt st x) = .ok ((), s₄) ∧
      (chainOr (.v x) imms dd).run (wordSt st x s₄) = .ok ((), st') := by
  have key : (do
      let p ← newLabel
      let i ← newLabel
      close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
      openAt p
      chainOr (← loadTag x) cells dd
      openAt i
      chainOr (.v x) imms dd : M Unit).run st =
      (do chainOr (.v st.fresh) cells dd; openAt (st.next + 1); chainOr (.v x) imms dd : M Unit).run (mixSt st x) :=
    rfl
  rw [key] at h
  obtain ⟨_, s₄, h₁, h₂⟩ := run_bind h
  obtain ⟨_, s₅, h₃, h₄⟩ := run_bind h₂
  rw [openAt_run] at h₃
  cases h₃
  exact ⟨s₄, h₁, h₄⟩

theorem cellsOnly_run {x : Nat} {cells : List (Lir.Arg × PEdge)} {st st' : St}
    (h : (do chainOr (← loadTag x) cells none : M Unit).run st = .ok ((), st')) :
    (chainOr (.v st.fresh) cells none).run (loadSt st x) = .ok ((), st') := by
  obtain ⟨_, s₁, h₁, h₂⟩ := run_bind h
  have : (loadTag x).run st = .ok (.v st.fresh, loadSt st x) := rfl
  rw [this] at h₁
  cases h₁
  exact h₂

theorem labels_mixSt {st : St} (hl : Labels st) (x : Nat) : Labels (mixSt st x) where
  cur := by simp [mixSt, closeSt]
  done {j b} h := by
    simp only [mixSt, closeSt, NatMap.get?_insert] at h
    show j < st.next + 2
    split at h
    · have := hl.cur; omega
    · have := hl.done h; omega

theorem open_mixSt {st : St} (hl : Labels st) (x : Nat) : Open (mixSt st x) := by
  simp only [Open, mixSt, closeSt, NatMap.get?_insert]
  rw [ite_eq_right (by have := hl.cur; omega)]
  cases h : st.done.get? st.next with
  | none => rfl
  | some b => have := hl.done h; omega

theorem grows_mixSt {st : St} (_ : Labels st) (ho : Open st) (x : Nat) : Grows st (mixSt st x) where
  next := by simp [mixSt, closeSt]
  fresh := by simp [mixSt, closeSt]
  done {j b} h := by
    simp only [mixSt, closeSt, NatMap.get?_insert]
    rw [ite_eq_right (by intro e; subst e; rw [ho] at h; cases h)]
    exact h
  cur _ := .inr ⟨tzBlock st x,
    by simp [tzBlock, mixSt, closeSt, NatMap.get?_insert], rfl, List.prefix_refl _⟩

/-- What the mixed shape's two chains leave. -/
theorem mixed_facts {x : Nat} {cells imms : List (Lir.Arg × PEdge)} {dd : Option PEdge} {st s₄ st' : St}
    (hl : Labels st) (h₁ : (chainOr (.v st.fresh) cells dd).run (mixSt st x) = .ok ((), s₄))
    (h₂ : (chainOr (.v x) imms dd).run (wordSt st x s₄) = .ok ((), st')) :
    Grows (mixSt st x) s₄ ∧ Grows s₄ (wordSt st x s₄) ∧ Grows (wordSt st x s₄) st' ∧
      Labels (wordSt st x s₄) ∧ Open (wordSt st x s₄) := by
  have hl₃ := labels_mixSt hl x
  have ho₃ := open_mixSt hl x
  obtain ⟨hg₄, hl₄, ho₄, -⟩ := chainOr_grows h₁ hl₃ ho₃
  have hk₄ : NewKeys (mixSt st x) s₄ := chainOr_keys h₁
  have hl₅ : Labels (wordSt st x s₄) :=
    { cur := by have := hg₄.next; simp [wordSt, mixSt, closeSt] at this ⊢; omega, done := hl₄.done }
  have ho₅ : Open (wordSt st x s₄) := by
    simp only [Open, wordSt]
    cases hj : s₄.done.get? (st.next + 1) with
    | none => rfl
    | some b =>
      rcases hk₄ hj with hj' | hj' | hj'
      · simp only [mixSt, closeSt, NatMap.get?_insert] at hj'
        split at hj'
        · have := hl.cur; omega
        · have := hl.done hj'; omega
      · simp [mixSt] at hj'
      · simp [mixSt, closeSt] at hj'
  have hg₅ : Grows s₄ (wordSt st x s₄) :=
    { next := Nat.le_refl _, fresh := Nat.le_refl _, done := id, cur := fun h => absurd h ho₄ }
  obtain ⟨hg₆, -, -, -⟩ := chainOr_grows h₂ hl₅ ho₅
  exact ⟨hg₄, hg₅, hg₆, hl₅, ho₅⟩

/-- A switch on tags and words finishes every block it opens. -/
theorem tagSwitch_grows {x : Nat} {es : List (KeyKind × PEdge)} {dd : Option PEdge} {st st' : St}
    (h : (tagSwitch x es dd).run st = .ok ((), st')) (hl : Labels st) (ho : Open st) : Grows st st' := by
  cases hc : cellTests es with
  | nil =>
    simp only [tagSwitch, hc] at h
    exact (chainOr_grows h hl ho).1
  | cons c cs =>
    have hmixed : ∀ (imms : List (Lir.Arg × PEdge)) (dd' : Option PEdge), (do
        let p ← newLabel
        let i ← newLabel
        close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
        openAt p
        chainOr (← loadTag x) (c :: cs) dd'
        openAt i
        chainOr (.v x) imms dd' : M Unit).run st = .ok ((), st') → Grows st st' := by
      intro imms dd' hm
      obtain ⟨s₄, h₁, h₂⟩ := mixed_run hm
      obtain ⟨hg₄, hg₅, hg₆, -, -⟩ := mixed_facts hl h₁ h₂
      exact (((grows_mixSt hl ho x).trans hg₄).trans hg₅).trans hg₆
    cases hi : immTests es with
    | nil =>
      cases dd with
      | none =>
        simp only [tagSwitch, hc, hi] at h
        have h' := cellsOnly_run h
        exact (grows_acc _ _ (Nat.le_succ _)).trans (chainOr_grows h' (labels_acc _ _ hl) (open_acc _ _ ho)).1
      | some d => simp only [tagSwitch, hc, hi] at h; exact hmixed _ _ h
    | cons i is => simp only [tagSwitch, hc, hi] at h; exact hmixed _ _ h

/-! ## Terminators -/

theorem term_jump {f : Fir.FunId} {T : Tables} {src : Nat} {e : Cfg.Edge} {st st' : St}
    (h : (term f T src (.jump e)).run st = .ok ((), st')) (hl : Labels st) (ho : Open st) :
    ∃ pe st₁, (edge f T src e).run st = .ok (pe, st₁) ∧ st' = closeSt st₁ (.jump pe) ∧ Grows st st' ∧
      st₁.cur = st.cur ∧ st₁.acc = st.acc := by
  simp only [term] at h
  obtain ⟨pe, st₁, h₁, h₂⟩ := run_bind h
  rw [close_run] at h₂
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h₂
  obtain ⟨-, hg, hl₁, hc, ha, -, -, ho₁, -⟩ := edge_facts h₁ hl
  exact ⟨pe, st₁, h₁, h₂.symm, h₂ ▸ hg.trans (grows_close (ho₁ ho) _), hc, ha⟩

theorem term_ret {f : Fir.FunId} {T : Tables} {src : Nat} {a : Fir.Arg} {st st' : St}
    (h : (term f T src (.ret a)).run st = .ok ((), st')) (ho : Open st) :
    Grows st st' ∧ ((∃ la, operandAt f (T.rawRet f) a = .ok (some la) ∧ st' = closeSt st (.ret la)) ∨
      st' = closeSt st (.fail .natOverflow)) := by
  simp only [term] at h
  obtain ⟨b, st₁, h₁, h₂⟩ := run_bind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h₂
  subst h₂
  rcases withOperandsAt_run h₁ with ⟨las, hops, -, hk⟩ | ⟨-, -, rfl⟩
  · obtain ⟨la, rfl, hop⟩ := operandsAt_one hops
    rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    exact ⟨grows_close ho _, .inl ⟨la, hop, rfl⟩⟩
  · exact ⟨grows_close ho _, .inr rfl⟩

theorem term_tcall {f : Fir.FunId} {T : Tables} {src : Nat} {g : Nat} {as : List Fir.Arg} {st st' : St}
    (h : (term f T src (.tcall g as)).run st = .ok ((), st')) (ho : Open st) :
    Grows st st' ∧ ((∃ las, operandsAt f (T.rawParams g 0) as = .ok (some las) ∧ st' = closeSt st (.tail g las)) ∨
      st' = closeSt st (.fail .natOverflow)) := by
  simp only [term] at h
  obtain ⟨b, st₁, h₁, h₂⟩ := run_bind h
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at h₂
  subst h₂
  rcases withOperandsAt_run h₁ with ⟨las, hops, -, hk⟩ | ⟨-, -, rfl⟩
  · rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    exact ⟨grows_close ho _, .inl ⟨las, hops, rfl⟩⟩
  · exact ⟨grows_close ho _, .inr rfl⟩

theorem term_trap {f : Fir.FunId} {T : Tables} {src : Nat} {st st' : St}
    (h : (term f T src .trap).run st = .ok ((), st')) : st' = closeSt st .trap := by
  simp only [term] at h
  rw [close_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
  exact h.symm

theorem fusedClose_run {c : Lir.Cond} {a b : Lir.Arg} {te fe : Option PEdge} {st st' : St}
    (h : (fusedClose c a b te fe).run st = .ok ((), st')) :
    ∃ t, st' = closeSt st t ∧
      (∀ pt pf, te = some pt → fe = some pf → t = .br c a b pt pf) ∧
      (∀ pt, te = some pt → fe = none → t = .jump pt) ∧
      (∀ pf, te = none → fe = some pf → t = .jump pf) := by
  unfold fusedClose at h
  split at h <;> rw [close_run] at h <;> simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h <;> subst h <;>
    exact ⟨_, rfl, by simp, by simp, by simp⟩

end IxCC.Rt.Proof
