import IxCC.Cfg.Rc.Proof.Array.CellsCompareRaw

/-! # Comparisons read raw with both operands below `2^64` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.instrRaw` on a comparison `x := op a b` that `compareReadsRaw` reads
raw while neither operand is wide (`CellTables.wideSide = none`): both operands are coerced by
`Rt.NatCells.toRaw` and `x` is assigned the select of the two raw words. Each operand is then a
raw register, a tagged register known to be an immediate or certified below `2^64`, or a literal
below `2^64`; on each of them `toRaw` reaches its continuation with the operand's raw word, and the
select decides as the model does (`compare_select_eval`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The lowering state only grows -/

/-- A run that closes the open block (with its parameters and statements, under any terminator),
changes no block below `st.next` other than that one, places blocks only below its own `next`,
and leaves a fresh block open: the chunk grows. -/
theorem grows_closeOpen {st st' : St} (hl : Labels st) (ho : Open st) (t : PTerm)
    (hnext : st.next ≤ st'.next) (hfresh : st.fresh ≤ st'.fresh)
    (hcl : st'.done.get? st.cur =
      some { params := st.params, body := st.acc.reverse, term := t })
    (hkeep : ∀ j, j < st.next → j ≠ st.cur → st'.done.get? j = st.done.get? j)
    (hlab : ∀ {j : Nat} {b : PBlock}, st'.done.get? j = some b → j < st'.next)
    (hcur : st'.cur < st'.next) (hopen : Open st') :
    Grows st st' ∧ Labels st' ∧ Open st' := by
  refine ⟨⟨hnext, hfresh, ?_, ?_⟩, ⟨hcur, hlab⟩, hopen⟩
  · intro j b hj
    have hjlt := hl.done hj
    have hjne : j ≠ st.cur := fun e => by subst e; rw [ho] at hj; cases hj
    rw [hkeep j hjlt hjne]
    exact hj
  · intro _
    exact .inr ⟨_, hcl, rfl, List.prefix_refl _⟩

/-- `untagW .w64 t failHere` grows the chunk and leaves its join open. -/
theorem mono_untagW_w64_fail (t : VReg) :
    Mono (Rt.NatCells.untagW .w64 t Rt.NatCells.failHere) := by
  intro st r st' h hl ho
  have h' : (Rt.NatCells.untagW .w64 t (coldBlock (.fail .natOverflow))).run st = .ok (r, st') := h
  rw [untagW_w64_run] at h'
  simp only [Except.ok.injEq, Prod.mk.injEq] at h'
  obtain ⟨-, rfl⟩ := h'
  have hcur := hl.cur
  refine grows_closeOpen hl ho (.br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.le_add_right _ 5
  · exact Nat.le_add_right _ 4
  · simp only [untagSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [↓reduceIte]
  · intro j hj hjc
    simp only [untagSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right hjc, ite_eq_right (by omega)]
  · intro j b hj
    simp only [untagSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · show st.next + 3 < st.next + 5; omega
  · simp only [Open, untagSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (st.next + 3) with
    | none => rfl
    | some b => have := hl.done hq; omega

/-- `Rt.NatCells.toRaw` grows the chunk and leaves a block open. -/
theorem mono_toRaw_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toRaw f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRaw]
    split
    · exact Mono.bind' (mono_untagW_w64_fail y) fun _ => Mono.pure' _
    · exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables (.var y)
  | lit l => exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables (.lit l)
  | erased => exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables .erased

/-- `Rt.NatCells.untagSat` grows the chunk and leaves its join open. -/
theorem mono_untagSat (t : VReg) : Mono (Rt.NatCells.untagSat t) := by
  intro st r st' h hl ho
  rw [untagSat_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hcur := hl.cur
  refine grows_closeOpen hl ho (.br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.le_add_right _ 5
  · exact Nat.le_add_right _ 4
  · simp only [untagStT, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [↓reduceIte]
  · intro j hj hjc
    simp only [untagStT, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right hjc, ite_eq_right (by omega)]
  · intro j b hj
    simp only [untagStT, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · show st.next + 3 < st.next + 5; omega
  · simp only [Open, untagStT, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (st.next + 3) with
    | none => rfl
    | some b => have := hl.done hq; omega

/-- `Rt.NatCells.toRawSat` grows the chunk and leaves a block open. -/
theorem mono_toRawSat_cells (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toRawSat f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawSat]
    split
    · exact Mono.bind' (mono_untagSat y) fun _ => Mono.pure' _
    · exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables (.var y)
  | lit l =>
    cases l with
    | nat _ => exact Mono.pure' _
    | str s =>
      simp only [Rt.NatCells.toRawSat]
      exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables (.lit (.str s))
  | erased =>
    simp only [Rt.NatCells.toRawSat]
    exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables .erased

/-! ## Operands that are not wide -/

/-- An operand that is not wide (`CellTables.wideOperand`), not erased, and that denotes `n` as
the layout promises (`RawOperand`), with a register certified below `2^64` denoting a natural
below `2^64`: `toRaw` gives a raw word, and `n` is below `2^64`. -/
theorem toRaw_bounded {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl : Lir.Env} {a : Fir.Arg} {n : Nat} {st st' : St} {o : Option Lir.Arg}
    (hrun : (Rt.NatCells.toRaw f R a).run st = .ok (o, st'))
    (hop : RawOperand f R mem ρl a n) (hne : a ≠ .erased) (hw : R.wideOperand f a = false)
    (hbelow : ∀ y, a = .var y → R.below64 f y = true → n < 2 ^ 64) :
    n < 2 ^ 64 ∧ ∃ la, o = some la := by
  cases a with
  | var y =>
    have hsome : ∃ la, o = some la := by
      simp only [Rt.NatCells.toRaw] at hrun
      split at hrun
      · obtain ⟨u, s1, -, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        exact ⟨_, h2.1.symm⟩
      · simp only [LowerRaw.toRaw] at hrun
        split at hrun
        · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hrun
          exact ⟨_, hrun.1.symm⟩
        · obtain ⟨u, s1, -, h2⟩ := run_bind hrun
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          exact ⟨_, h2.1.symm⟩
    refine ⟨?_, hsome⟩
    cases hvw : R.varWidth f y with
    | some w =>
      obtain ⟨hlt, -⟩ := hop.raw y w rfl hvw
      exact Nat.lt_of_lt_of_le hlt (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w)
    | none =>
      cases him : R.immVar f y with
      | true => exact Nat.lt_trans (hop.imm y rfl hvw him) (by decide)
      | false =>
        apply hbelow y rfl
        simpa [Rt.NatCells.CellTables.wideOperand, hvw, him] using hw
  | lit l =>
    cases l with
    | nat m =>
      have hm := hop.lit m rfl
      subst hm
      have hlt : m < 2 ^ 64 := by
        simpa [Rt.NatCells.CellTables.wideOperand] using hw
      refine ⟨hlt, ?_⟩
      simp only [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq, hlt, ↓reduceIte] at hrun
      exact ⟨_, hrun.1.symm⟩
    | str s =>
      simp [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, Functor.map, Except.map] at hrun
  | erased => exact absurd rfl hne

/-- With no wide operand (`wideSide = none`) neither operand is wide. -/
theorem wideSide_none {R : Rt.NatCells.CellTables} {f : Fir.FunId} {a b : Fir.Arg}
    (h : R.wideSide f a b = none) : R.wideOperand f a = false ∧ R.wideOperand f b = false := by
  simp only [Rt.NatCells.CellTables.wideSide] at h
  cases ha : R.wideOperand f a <;> cases hb : R.wideOperand f b <;> simp_all

theorem compareOf_cases {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c) :
    (op = .natBeq ∧ c = .eq) ∨ (op = .natBle ∧ c = .ule) ∨ (op = .natBlt ∧ c = .ult) := by
  cases op <;> simp_all [Rt.Lower.compareOf]

/-- `coerceArgs` on two raw 64-bit positions: `toRaw` of the first operand, then (when it gives a
word) `toRaw` of the second. -/
theorem coerceArgs_w64_two {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a b : Fir.Arg}
    {st s2 : St} {o : Option (List Lir.Arg)}
    (h : (Rt.NatCells.coerceArgs f R [some .w64, some .w64] [a, b]).run st = .ok (o, s2)) :
    ∃ oa s1, (Rt.NatCells.toRaw f R a).run st = .ok (oa, s1) ∧
      ((oa = none ∧ o = none ∧ s2 = s1) ∨ ∃ la ob, oa = some la ∧
        (Rt.NatCells.toRaw f R b).run s1 = .ok (ob, s2) ∧ o = ob.map (fun lb => [la, lb])) := by
  simp only [Rt.NatCells.coerceArgs, Rt.NatCells.coerceAt, List.headD, List.tail] at h
  obtain ⟨oa, s1, h1, h2⟩ := run_bind h
  refine ⟨oa, s1, h1, ?_⟩
  cases oa with
  | none =>
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    exact .inl ⟨rfl, h2.1.symm, h2.2.symm⟩
  | some la =>
    obtain ⟨o', s', h3, h4⟩ := run_bind h2
    obtain ⟨ob, s'', h5, h6⟩ := run_bind h3
    refine .inr ⟨la, ob, rfl, ?_⟩
    cases ob with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h6 h4
      obtain ⟨rfl, rfl⟩ := h6
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨h5, rfl⟩
    | some lb =>
      obtain ⟨o'', s''', h7, h8⟩ := run_bind h6
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h7 h8 h4
      obtain ⟨rfl, rfl⟩ := h7
      obtain ⟨rfl, rfl⟩ := h8
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨h5, rfl⟩

/-- `RawOperand` reads only the operand's register: it transfers to an environment agreeing there. -/
theorem RawOperand.agree {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {ρl ρ' : Lir.Env} {a : Fir.Arg} {n : Nat} (h : RawOperand f R mem ρl a n)
    (hag : ∀ y, a = .var y → ρ'[y]? = ρl[y]?) : RawOperand f R mem ρ' a n where
  raw y w hy hw := by rw [hag y hy]; exact h.raw y w hy hw
  tagged y hy hw := by rw [hag y hy]; exact h.tagged y hy hw
  imm := h.imm
  lit := h.lit

theorem arg_eval_agree {sup : Nat} {ρ ρ' : Lir.Env} (hag : ∀ y, y < sup → ρ'[y]? = ρ[y]?)
    {la : Lir.Arg} (h : ArgReads sup la) : la.eval ρ' = la.eval ρ := by
  cases la with
  | v y => exact hag y (h y rfl)
  | imm _ => rfl

/-- **A comparison read raw with no wide operand** (`Rt.NatCells.instrRaw` on `x := op a b`, the
comparison `op` lowered to the condition `c`, `compareReadsRaw` holding and `wideSide = none`):
both operands are coerced by `toRaw` and `x` is assigned the select of the raw words. With
operands denoting `na`, `nb` as the layout promises (`RawOperand`), neither erased, and a tagged
register certified below `2^64` (`CellTables.below64`) denoting a natural below `2^64`, the run
reaches its end with no clock step and the memory unchanged, `x` holding `t` when the model's
comparison `op.sem [na, nb]` holds and `e` otherwise, and every register below `st.fresh` other
than `x` kept. -/
theorem compareRaw_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {x : VReg} {c : Lir.Cond} {op : Lam.Prim} {a b : Fir.Arg}
    {t e : Word} {st st' : St} {ok : Bool}
    (hc : Rt.Lower.compareOf op = some c) (hraw : R.rawCompare f a b = true)
    (hside : R.wideSide f a b = none) (hbools : R.base.bools = some (t, e))
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b])))).run st = .ok (ok, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hreads : ∀ y, (a = .var y ∨ b = .var y) → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {na nb : Nat}
    (ha : RawOperand f R mem ρl a na) (hb : RawOperand f R mem ρl b nb)
    (hae : a ≠ .erased) (hbe : b ≠ .erased)
    (hba : ∀ y, a = .var y → R.below64 f y = true → na < 2 ^ 64)
    (hbb : ∀ y, b = .var y → R.below64 f y = true → nb < 2 ^ 64) :
    ok = true ∧ ∃ ρl' r, op.sem [na, nb] = some (.bool r) ∧
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (if r then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
  obtain ⟨hwa, hwb⟩ := wideSide_none hside
  rcases compareOf_cases hc with ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ | ⟨rfl, hc'⟩ <;>
  · simp only [Rt.NatCells.instrRaw, Rt.Lower.compareOf, hraw, hside, ↓reduceIte] at hrun
    rw [← hc'] at hrun
    obtain ⟨o, s2, hco, hk⟩ := run_bind hrun
    obtain ⟨oa, s1, h1, hrest⟩ := coerceArgs_w64_two hco
    obtain ⟨hna, la, rfl⟩ := toRaw_bounded h1 ha hae hwa hba
    rcases hrest with ⟨h, -⟩ | ⟨la', ob, hla, h2, rfl⟩
    · cases h
    cases hla
    obtain ⟨hnb, lb, rfl⟩ := toRaw_bounded h2 hb hbe hwb hbb
    simp only [Option.map, hbools] at hk
    obtain ⟨u, s3, h3, h4⟩ := run_bind hk
    rw [assign_run] at h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨rfl, ?_⟩
    obtain ⟨hg1, hl1, ho1⟩ := mono_toRaw_cells f R a h1 hl ho
    obtain ⟨hg2, hl2, ho2⟩ := mono_toRaw_cells f R b h2 hl1 ho1
    have hg3 := grows_acc (st := s2) [.assign x (.select c .w64 la lb (.imm t) (.imm e))]
      s2.fresh (Nat.le_refl _)
    have hC2 : Ext C s2 := hg3.ext hC
    have hC1 : Ext C s1 := hg2.ext hC2
    obtain ⟨ρ1, hstar1, hkeep1, hla1, hrd1⟩ :=
      (toRaw_star_cells (ctx := ctx) (rest := rest) hF hH h1 hC1 hl ho
        (fun y hy => hreads y (.inl hy)) ha).1 hna
    have hb1 : RawOperand f R mem ρ1 b nb :=
      hb.agree fun y hy => hkeep1 y (hreads y (.inr hy))
    obtain ⟨ρ2, hstar2, hkeep2, hlb2, -⟩ :=
      (toRaw_star_cells (ctx := ctx) (rest := rest) hF hH h2 hC2 hl1 ho1
        (fun y hy => Nat.lt_of_lt_of_le (hreads y (.inr hy)) hg1.fresh) hb1).1 hnb
    have hla2 : la.eval ρ2 = some (UInt64.ofNat na) := by
      rw [arg_eval_agree hkeep2 hrd1, hla1]
    obtain ⟨r, hsem, hsel⟩ := compare_select_eval (mem := mem) (ctx := ctx) (t := t) (e := e)
      hc hla2 hlb2 hna hnb
    have hx : Lir.execList ρ2 mem ctx [.assign x (.select c .w64 la lb (.imm t) (.imm e))] =
        some (ρ2.insert x (if r then t else e), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, hsel]
    have hC' : Ext C { s2 with
        acc := [Lir.Stmt.assign x (.select c .w64 la lb (.imm t) (.imm e))].reverse ++ s2.acc,
        fresh := s2.fresh } := hC
    have hstar3 := straight_star (rest := rest) hF hH hC' ho2 (by simp [Lir.Stmt.isCall]) hx
    refine ⟨_, r, hsem, hstar1.trans (hstar2.trans (by simpa using hstar3)), by simp,
      fun y hy hyx => ?_⟩
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx), hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh),
      hkeep1 y hy]

end IxCC.Cfg.Rc.Proof.Array.Cells
