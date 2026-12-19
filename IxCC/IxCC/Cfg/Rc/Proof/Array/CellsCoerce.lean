import IxCC.Cfg.Rc.Proof.Array.CellsCode

/-! # Coercing an operand to a raw word in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.toRaw` and `Rt.NatCells.toRawSat` on an operand denoting the natural `n`.
The layout enters only through what it promises of the operand: a register kept raw holds `n`'s
word and `n` is below the width's bound, a tagged register holds a word `NatRep` relates to `n`,
and a tagged register the analysis marks immediate holds a natural below `2^63`. Below `2^64`
`toRaw` reaches the continuation with `UInt64.ofNat n`, with no clock step and the memory
unchanged; from `2^64` on it fails. `toRawSat` always reaches the continuation with
`UInt64.ofNat (min n (2^64 - 1))`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- What the layout promises of an operand denoting `n` for `Rt.NatCells.toRaw`: on a register
kept raw at width `w`, `n < w.size` and the register holds `UInt64.ofNat n`; on a tagged register,
the register holds a word `NatRep` relates to `n`, and `n < 2^63` when the analysis marks it
immediate; a literal is `n` itself. -/
structure RawOperand (f : Fir.FunId) (R : Rt.NatCells.CellTables) (mem : Memory) (ρl : Lir.Env)
    (a : Fir.Arg) (n : Nat) : Prop where
  raw : ∀ y w, a = .var y → R.varWidth f y = some w →
    n < w.size ∧ ρl[y]? = some (UInt64.ofNat n)
  tagged : ∀ y, a = .var y → R.varWidth f y = none → ∃ w, ρl[y]? = some w ∧ NatRep mem n w
  imm : ∀ y, a = .var y → R.varWidth f y = none → R.immVar f y = true → n < 2 ^ 63
  lit : ∀ m, a = .lit (.nat m) → m = n

theorem ofNat_untag {n : Nat} (h : n < 2 ^ 63) :
    UInt64.ofNat (2 * n + 1) >>> 1 = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [untag_toNat (natWord_of_lt h), toNat_ofNat_lt (by omega)]

/-- **`toRaw` in the cell layout** (`Rt.NatCells.toRaw`): on an operand denoting `n` as
`RawOperand` describes, below `2^64` the code reaches the continuation with the raw word of `n`,
keeping the registers below `st.fresh`, with no clock step and the memory unchanged; from `2^64`
on it fails. -/
theorem toRaw_star_cells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (Rt.NatCells.toRaw f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hreads : ∀ y, a = .var y → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {n : Nat}
    (hop : RawOperand f R mem ρl a n) :
    (n < 2 ^ 64 → ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ la.eval ρl' = some (UInt64.ofNat n) ∧
      ArgReads st'.fresh la) ∧
    (2 ^ 64 ≤ n → Sem.Fails (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)) := by
  cases a with
  | var y =>
    have hy := hreads y rfl
    cases hw : R.varWidth f y with
    | some w =>
      obtain ⟨hlt, hreg⟩ := hop.raw y w rfl hw
      have hrun' := hrun
      simp only [Rt.NatCells.toRaw, hw, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, LowerRaw.toRaw, Option.isSome_some, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      have hlt64 :=
        Nat.lt_of_lt_of_le hlt (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w)
      refine ⟨fun _ => ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, hreg, ?_⟩, fun h => absurd hlt64
        (Nat.not_lt.mpr h)⟩
      intro z hz; cases hz; exact hy
    | none =>
      obtain ⟨wt, hwt, hrep⟩ := hop.tagged y rfl hw
      cases him : R.immVar f y with
      | true =>
        have hlt := hop.imm y rfl hw him
        have hwt' : wt = UInt64.ofNat (2 * n + 1) := by
          rcases hrep with ⟨_, h⟩ | ⟨hge, _⟩
          · exact h
          · exact absurd hlt (Nat.not_lt.mpr hge)
        subst hwt'
        have hrun' := hrun
        simp only [Rt.NatCells.toRaw, hw, him, Option.isNone_none, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, LowerRaw.toRaw, Option.isSome_none] at hrun'
        obtain ⟨x, s₁, h1, h2⟩ := run_bind hrun'
        rw [bin_run] at h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hC' : Ext C { st with
            acc := [Lir.Stmt.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))].reverse ++ st.acc
            fresh := st.fresh + 1 } := hC
        have hstar := straight_star (rest := rest) hF hH hC' ho (by simp [Lir.Stmt.isCall])
          (exec_shr (mem := mem) (ctx := ctx) (x := st.fresh) hwt)
        have hlt' : n < 2 ^ 63 := hlt
        refine ⟨fun _ => ⟨ρl.insert st.fresh (UInt64.ofNat (2 * n + 1) >>> 1), by simpa using hstar,
          fun z hz => Lir.env_insert_ne _ _
          (Nat.ne_of_gt hz), ?_, ?_⟩, fun h => absurd (Nat.lt_trans hlt' (by decide))
          (Nat.not_lt.mpr h)⟩
        · rw [Lir.Arg.eval_v, Lir.env_insert_get, ite_eq_left rfl, ofNat_untag hlt']
        · intro z hz; cases hz; exact Nat.lt_succ_self _
      | false =>
        have hrun' := hrun
        simp only [Rt.NatCells.toRaw, hw, him, Option.isNone_none, Bool.not_false,
          Bool.and_self, ↓reduceIte] at hrun'
        obtain ⟨x, s₁, h1, h2⟩ := run_bind hrun'
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hspec := untagW_w64_star (ctx := ctx) (rest := rest) hF hH (res := .natOverflow) h1 hC
          hl hy hwt hrep
        refine ⟨fun hn => ?_, hspec.2⟩
        obtain ⟨ρl', u, hstar, hkeep, hu, hun, hrd⟩ := hspec.1 hn
        refine ⟨ρl', hstar, hkeep, ?_, hrd⟩
        rw [hu, ← hun, UInt64.ofNat_toNat]
  | lit l =>
    cases l with
    | nat m =>
      have hm := hop.lit m rfl
      subst hm
      simp only [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
      by_cases hlt : m < 2 ^ 64
      · rw [ite_eq_left hlt] at hrun
        simp only [Option.some.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨fun _ => ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, ?_⟩,
          fun h => absurd hlt (Nat.not_lt.mpr h)⟩
        intro z hz; cases hz
      · rw [ite_eq_right hlt] at hrun
        simp at hrun
    | str s =>
      simp [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, Functor.map, Except.map] at hrun
  | erased =>
    simp [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure] at hrun

/-- **`toRawSat` in the cell layout** (`Rt.NatCells.toRawSat`): on an operand denoting any natural
`n` as `RawOperand` describes, the code reaches the continuation with the raw word of
`min n (2^64 - 1)`, keeping the registers below `st.fresh` and leaving memory unchanged. -/
theorem toRawSat_star_cells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (Rt.NatCells.toRawSat f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hreads : ∀ y, a = .var y → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {n : Nat}
    (hop : RawOperand f R mem ρl a n) :
    ∃ c ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      la.eval ρl' = some (UInt64.ofNat (min n (2 ^ 64 - 1))) ∧
      ArgReads st'.fresh la := by
  cases a with
  | var y =>
    have hy := hreads y rfl
    cases hw : R.varWidth f y with
    | some w =>
      obtain ⟨hlt, hreg⟩ := hop.raw y w rfl hw
      have hrun' := hrun
      simp only [Rt.NatCells.toRawSat, hw, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, LowerRaw.toRaw, Option.isSome_some, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      have hlt64 :=
        Nat.lt_of_lt_of_le hlt (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w)
      have hmin : min n (2 ^ 64 - 1) = n := by omega
      refine ⟨0, ρl, Sem.Star.refl _, fun _ _ => rfl, by rw [hmin]; exact hreg, ?_⟩
      intro z hz; cases hz; exact hy
    | none =>
      obtain ⟨wt, hwt, hrep⟩ := hop.tagged y rfl hw
      cases him : R.immVar f y with
      | true =>
        have hlt := hop.imm y rfl hw him
        have hwt' : wt = UInt64.ofNat (2 * n + 1) := by
          rcases hrep with ⟨_, h⟩ | ⟨hge, _⟩
          · exact h
          · exact absurd hlt (Nat.not_lt.mpr hge)
        subst hwt'
        have hrun' := hrun
        simp only [Rt.NatCells.toRawSat, hw, him, Option.isNone_none, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, LowerRaw.toRaw,
          Option.isSome_none] at hrun'
        obtain ⟨x, s₁, h1, h2⟩ := run_bind hrun'
        rw [bin_run] at h1
        simp only [Except.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hC' : Ext C { st with
            acc := [Lir.Stmt.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))].reverse ++ st.acc
            fresh := st.fresh + 1 } := hC
        have hstar := straight_star (rest := rest) hF hH hC' ho (by simp [Lir.Stmt.isCall])
          (exec_shr (mem := mem) (ctx := ctx) (x := st.fresh) hwt)
        have hmin : min n (2 ^ 64 - 1) = n := by omega
        refine ⟨0, ρl.insert st.fresh (UInt64.ofNat (2 * n + 1) >>> 1), by simpa using hstar,
          fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz), ?_, ?_⟩
        · rw [hmin, Lir.Arg.eval_v, Lir.env_insert_get, ite_eq_left rfl, ofNat_untag hlt]
        · intro z hz; cases hz; exact Nat.lt_succ_self _
      | false =>
        have hrun' := hrun
        simp only [Rt.NatCells.toRawSat, hw, him, Option.isNone_none, Bool.not_false,
          Bool.and_self, ↓reduceIte] at hrun'
        obtain ⟨x, s₁, h1, h2⟩ := run_bind hrun'
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨c, ρl', u, hstar, hkeep, hu, hun, hrd⟩ :=
          untagSat_star (ctx := ctx) (rest := rest) hF hH h1 hC hl hy hwt hrep
        refine ⟨c, ρl', hstar, hkeep, ?_, hrd⟩
        rw [hu, ← hun, UInt64.ofNat_toNat]
  | lit l =>
    cases l with
    | nat m =>
      have hm := hop.lit m rfl
      subst hm
      simp only [Rt.NatCells.toRawSat, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨0, ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, fun _ h => by cases h⟩
    | str s =>
      simp [Rt.NatCells.toRawSat, LowerRaw.toRaw, StateT.run, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | erased =>
    simp [Rt.NatCells.toRawSat, LowerRaw.toRaw, StateT.run, pure, StateT.pure, Except.pure] at hrun

/-! ## Saturation flags at non-saturating positions -/

theorem coerceAtSat_false (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (want : Option Src.Width) (a : Fir.Arg) :
    Rt.NatCells.coerceAtSat f R want false a = Rt.NatCells.coerceAt f R want a :=
  rfl

theorem coerceAtSat_none (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (sat : Bool) (a : Fir.Arg) :
    Rt.NatCells.coerceAtSat f R none sat a = Rt.NatCells.coerceAt f R none a := by
  simp [Rt.NatCells.coerceAtSat]

theorem coerceArgsSat_nil (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (as : List Fir.Arg),
      Rt.NatCells.coerceArgsSat f R ws [] as = Rt.NatCells.coerceArgs f R ws as
  | _, [] => rfl
  | ws, a :: as => by
    simp only [Rt.NatCells.coerceArgsSat, Rt.NatCells.coerceArgs, List.headD_nil, List.tail_nil,
      coerceAtSat_false, coerceArgsSat_nil f R ws.tail as]

theorem coerceArgsSat_all_none (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ (ws : List (Option Src.Width)) (sats : List Bool) (as : List Fir.Arg),
      (∀ w ∈ ws, w = none) →
      Rt.NatCells.coerceArgsSat f R ws sats as = Rt.NatCells.coerceArgs f R ws as
  | _, _, [], _ => rfl
  | ws, sats, a :: as, hws => by
    have hhd : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w _ => exact hws w List.mem_cons_self
    have htl : ∀ w ∈ ws.tail, w = none := by
      cases ws with
      | nil => intro _ h; cases h
      | cons _ _ => exact fun w hw => hws w (List.mem_cons_of_mem _ hw)
    simp only [Rt.NatCells.coerceArgsSat, Rt.NatCells.coerceArgs, hhd, coerceAtSat_none,
      coerceArgsSat_all_none f R ws.tail sats.tail as htl]

theorem withCoercedArgsSat_nil (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (ws : List (Option Src.Width)) (as : List Fir.Arg) (k : List Lir.Arg → M Unit) :
    Rt.NatCells.withCoercedArgsSat f R ws [] as k = Rt.NatCells.withCoercedArgs f R ws as k := by
  simp [Rt.NatCells.withCoercedArgsSat, Rt.NatCells.withCoercedArgs, coerceArgsSat_nil]

theorem withCoercedArgsSat_all_none (f : Fir.FunId) (R : Rt.NatCells.CellTables)
    (ws : List (Option Src.Width)) (sats : List Bool) (as : List Fir.Arg)
    (k : List Lir.Arg → M Unit) (hws : ∀ w ∈ ws, w = none) :
    Rt.NatCells.withCoercedArgsSat f R ws sats as k =
      Rt.NatCells.withCoercedArgs f R ws as k := by
  simp [Rt.NatCells.withCoercedArgsSat, Rt.NatCells.withCoercedArgs,
    coerceArgsSat_all_none f R ws sats as hws]

end IxCC.Cfg.Rc.Proof.Array.Cells
