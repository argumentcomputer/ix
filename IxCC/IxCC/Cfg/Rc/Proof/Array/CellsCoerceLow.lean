import IxCC.Cfg.Rc.Proof.Array.CellsRoot
import IxCC.Cfg.Rc.Proof.Array.CellsEdgeMono
import IxCC.Cfg.Rc.Proof.Array.CellsCompareBounded

/-! # The low word of a natural and a raw word delivered as a natural (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.untagLow` (the operand of `UInt*.ofNat`, read modulo `2^64`): an
immediate is untagged and a cell gives its least significant limb, which is the natural modulo
`2^64` since the cell is canonical with at least one limb. It never fails.

Execution of `Rt.NatCells.checked64Cells` with an allocator (a raw 64-bit word delivered as a
tagged natural, `UInt64.toNat`): below `2^63` the word is retagged; from `2^63` on a counted leaf
cell of one limb is allocated (`leafCounted_spec`), which is the model's `Own.Plain.placeNat`, or
the run stops with `.heap`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (elemAddr ElemKind UnifiedAllocatorReady FnsOk placeAddr placeAddr_new)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW (SlotValW deliverRaw_run mono_deliverRaw)

/-! ## The low limb of a canonical cell -/

/-- The natural of a limb array with at least one limb, modulo `2^64`, is its first limb. -/
theorem bigNat_toNat_mod_low (xs : Array UInt64) (h : 0 < xs.size) :
    BigNat.toNat xs % 2 ^ 64 = (xs[0]'h).toNat := by
  have hsplit := BigNat.toNatPrefix_add xs 1 (xs.size - 1)
  rw [show 1 + (xs.size - 1) = xs.size by omega] at hsplit
  unfold BigNat.toNat
  rw [hsplit]
  have h1 : BigNat.toNatPrefix xs 1 = (xs[0]'h).toNat := by
    simp [BigNat.toNatPrefix, BigNat.getLimb, h]
  rw [h1, Nat.pow_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

/-- The word of a natural's cell's first limb is the natural modulo `2^64`. -/
theorem NatCellView.low {mem : Memory} {w : Word} {limbs : List Word} {n : Nat}
    (h : NatCellView mem w limbs n) (hpos : 0 < limbs.length) :
    limbs[0] = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  have hof : (UInt64.ofNat n).toNat = n % 2 ^ 64 := by
    first
    | exact UInt64.toNat_ofNat'
    | exact UInt64.toNat_ofNat
    | simp
  rw [hof, ← h.val, bigNat_toNat_mod_low _ (by simpa using hpos)]
  simp

/-! ## `untagLow` -/

/-- The lowering state after `untagLow t`: the open block closed on the tag test, the immediate
and cell blocks placed, and the join open with the result register as its parameter. -/
def lowSt (st : St) (t : VReg) : St :=
  { done := ((st.done.insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next) }).insert st.next
        { body := [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 1)]⟩ }).insert (st.next + 1)
        { body := [.assign (st.fresh + 2) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 2)]⟩
          cold := true }
    cur := st.next + 2, params := [st.fresh], acc := [], next := st.next + 3,
    fresh := st.fresh + 3 }

theorem untagLow_run (st : St) (t : VReg) :
    (Rt.NatCells.untagLow t).run st = .ok (.v st.fresh, lowSt st t) := by
  simp only [Rt.NatCells.untagLow]
  iterate 10 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

/-- **`untagLow`** (`Rt.NatCells.untagLow t`): on the word of a natural `n` (an immediate or the
address of a leaf cell), the run reaches the join with the raw word `UInt64.ofNat n` (`n` modulo
`2^64`), with no clock step, the memory unchanged and the registers below `st.fresh` kept. It
never fails. -/
theorem untagLow_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : VReg} {st st' : St} {r : Lir.Arg}
    (hrun : (Rt.NatCells.untagLow t).run st = .ok (r, st'))
    (hC : Ext C st') (hl : Labels st)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) :
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ r.eval ρl' = some (UInt64.ofNat n) ∧
      ArgReads st'.fresh r := by
  rw [untagLow_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (by
    simp only [lowSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨ib, hib, hibp, hibody, hiterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [lowSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨cb, hcb, hcbp, hcbody, hcterm⟩ := blockAt hH (hC.done (j := st.next + 1) (by
    simp only [lowSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    simp only [Open, lowSt, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 2) with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm hiterm hcterm
  simp only at hibp hcbp hibody hcbody hjbp
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hjoin : ∀ {L : Nat} {B : Lir.Block} {ρ : Lir.Env} {k : Nat} (v : Word),
      F.blocks[L]? = some B → B.body.size = 1 →
      B.term = .jump ⟨off + (st.next + 2), [.v (st.fresh + k)]⟩ → ρ[st.fresh + k]? = some v →
      L < off + (st.next + 2) →
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 1 ρ rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 2)) 0 (ρ.insert st.fresh v) rest) := by
    intro L B ρ k v hB hsz hjt hv hL
    have h := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ)
      (ρ' := ρ.insert st.fresh v) (vals := [v]) hF hB hsz.symm hjt (by simp [hv]) hjlb
      (by simp [hjlbp, hjbp, lowSt, Lir.bindParams])
    have hfwd : decide (off + (st.next + 2) ≤ L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h
    exact Lir.star_of_step h
  have hreads : ArgReads (lowSt st t).fresh (.v st.fresh) := by
    intro y hy; cases hy; show st.fresh < st.fresh + 3; exact Nat.lt_add_of_pos_right (by decide)
  rcases hrep with ⟨hlt, rfl⟩ | ⟨hge, limbs, hv⟩
  · have hnat : natWord n = some (UInt64.ofNat (2 * n + 1)) := natWord_of_lt hlt
    have hodd : UInt64.ofNat (2 * n + 1) &&& 1 = 1 := IxCC.Rt.BigNat.natWord_low_bit hnat
    have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st.next, []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
      (by rw [holds_tz_odd hodd] <;> rfl) rfl hib (by simp [hibp, Lir.bindParams])
    have hf1 : decide (off + st.next ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hf1] at h1
    have hx : Lir.execList ρl mem ctx [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))] =
        some (ρl.insert (st.fresh + 1) (UInt64.ofNat (2 * n + 1) >>> 1), mem) := exec_shr ht
    have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hib
      (by simpa using hibody) (by simp [Lir.Stmt.isCall]) hx
    have h3 := hjoin (k := 1) (ρ := ρl.insert (st.fresh + 1) (UInt64.ofNat (2 * n + 1) >>> 1))
      (UInt64.ofNat (2 * n + 1) >>> 1) hib (by rw [← Array.length_toList, hibody] <;> rfl)
      hiterm.symm (by simp only [Lir.env_insert_get, ↓reduceIte]) (by omega)
    refine ⟨_, (Lir.star_of_step h1).trans ((by simpa using h2 : Sem.Star _ _ 0 _).trans h3),
      ?_, ?_, hreads⟩
    · intro y hy
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 1)))]
    · simp only [Lir.Arg.eval_v, Lir.env_insert_get, ↓reduceIte, ofNat_untag hlt]
  · have hev := hv.even
    have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
      (by rw [holds_tz_even hev] <;> rfl) rfl hcb (by simp [hcbp, Lir.bindParams])
    have hf1 : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hf1] at h1
    have hpos0 := hv.length_pos
    have hl0 := hv.elems 0 hpos0
    have hea : elemAddr wt (.packed .w64) 0 = wt + 24 := by
      simp [elemAddr, ElemKind.bytes, Rc.Array.arrayPayloadOffset]
    rw [hea] at hl0
    have hx : Lir.execList ρl mem ctx [.assign (st.fresh + 2) (.load .w64 .zero
        { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })] =
        some (ρl.insert (st.fresh + 2) limbs[0], mem) := by
      simp [lir_eval, ht, dispWord_payloadOffset, hl0]
    have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hcb
      (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx
    have h3 := hjoin (k := 2) (ρ := ρl.insert (st.fresh + 2) limbs[0]) limbs[0] hcb
      (by rw [← Array.length_toList, hcbody] <;> rfl) hcterm.symm
      (by simp only [Lir.env_insert_get, ↓reduceIte]) (by omega)
    refine ⟨_, (Lir.star_of_step h1).trans ((by simpa using h2 : Sem.Star _ _ 0 _).trans h3),
      ?_, ?_, hreads⟩
    · intro y hy
      rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
        Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 2)))]
    · simp only [Lir.Arg.eval_v, Lir.env_insert_get, ↓reduceIte, hv.low hpos0]

/-- `untagLow` grows the chunk and leaves its join open. -/
theorem mono_untagLow (t : VReg) : Mono (Rt.NatCells.untagLow t) := by
  intro st r st' h hl ho
  rw [untagLow_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hcur := hl.cur
  refine grows_closeOpen hl ho (.br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.le_add_right _ 3
  · exact Nat.le_add_right _ 3
  · simp only [lowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [↓reduceIte]
  · intro j hj hjc
    simp only [lowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]
  · intro j b hj
    simp only [lowSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · show st.next + 2 < st.next + 3; omega
  · simp only [Open, lowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    cases hq : st.done.get? (st.next + 2) with
    | none => rfl
    | some b => have := hl.done hq; omega

theorem fwd_untagLow (t : VReg) : Fwd (Rt.NatCells.untagLow t) := by
  intro st r st' h hl
  rw [untagLow_run] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have hcur := hl.cur
  refine ⟨⟨by simp only [lowSt]; omega, ?_⟩, by simp only [lowSt]; omega,
    Nat.le_add_right _ 3, .inr (by simp only [lowSt]; omega), ?_⟩
  · intro j b hj
    simp only [lowSt, NatMap.get?_insert] at hj ⊢
    repeat (split at hj; · omega)
    exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
  · intro j hj hjc
    simp only [lowSt, NatMap.get?_insert]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]

/-! ## `toRawLow`: an operand modulo `2^64` -/

/-- **`toRawLow` in the cell layout** (`Rt.NatCells.toRawLow`, the operands of `UInt*.ofNat`): on
an operand denoting `n` as `RawOperand` describes, the code reaches the continuation with the raw
word `UInt64.ofNat n` (`n` modulo `2^64`), with no clock step, the memory unchanged and the
registers below `st.fresh` kept. It never fails. -/
theorem toRawLow_star_cells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (Rt.NatCells.toRawLow f R a).run st = .ok (some la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hreads : ∀ y, a = .var y → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {n : Nat}
    (hop : RawOperand f R mem ρl a n) :
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ la.eval ρl' = some (UInt64.ofNat n) ∧
      ArgReads st'.fresh la := by
  cases a with
  | var y =>
    by_cases hc : ((R.varWidth f y).isNone && !R.immVar f y) = true
    · have hrun' := hrun
      simp only [Rt.NatCells.toRawLow, hc, ↓reduceIte] at hrun'
      obtain ⟨x, s₁, h1, h2⟩ := run_bind hrun'
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        Option.some.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hw : R.varWidth f y = none := by
        cases h : R.varWidth f y <;> simp_all
      obtain ⟨wt, hwt, hrep⟩ := hop.tagged y rfl hw
      exact untagLow_star hF hH h1 hC hl hwt hrep
    · have hc' : ((R.varWidth f y).isNone && !R.immVar f y) = false := by simpa using hc
      have heq : Rt.NatCells.toRawLow f R (.var y) = Rt.NatCells.toRaw f R (.var y) := by
        simp only [Rt.NatCells.toRawLow, Rt.NatCells.toRaw, hc', Bool.false_eq_true, ↓reduceIte]
      rw [heq] at hrun
      have hn : n < 2 ^ 64 := by
        cases hw : R.varWidth f y with
        | some w =>
          exact Nat.lt_of_lt_of_le (hop.raw y w rfl hw).1
            (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w)
        | none =>
          have him : R.immVar f y = true := by
            cases h : R.immVar f y <;> simp_all
          exact Nat.lt_trans (hop.imm y rfl hw him) (by decide)
      exact (toRaw_star_cells hF hH hrun hC hl ho hreads hop).1 hn
  | lit l =>
    cases l with
    | nat m =>
      have hm := hop.lit m rfl
      subst hm
      simp only [Rt.NatCells.toRawLow, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, ArgReads.imm _ _⟩
    | str s =>
      simp [Rt.NatCells.toRawLow, LowerRaw.toRaw, StateT.run, throw, throwThe,
        MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at hrun
  | erased =>
    simp [Rt.NatCells.toRawLow, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
      Except.pure] at hrun

theorem mono_toRawLow (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Mono (Rt.NatCells.toRawLow f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawLow]
    split
    · exact Mono.bind' (mono_untagLow y) fun _ => Mono.pure' _
    · exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables (.var y)
  | lit l =>
    cases l with
    | nat n => exact Mono.pure' _
    | str s =>
      simp only [Rt.NatCells.toRawLow]
      exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables _
  | erased => exact IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.mono_toRaw f R.toRawTables .erased

theorem fwd_toRawLow (f : Fir.FunId) (R : Rt.NatCells.CellTables) (a : Fir.Arg) :
    Fwd (Rt.NatCells.toRawLow f R a) := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRawLow]
    split
    · exact Fwd.bind' (fwd_untagLow y) fun _ => Fwd.pure' _
    · simp only [LowerRaw.toRaw]
      fwd
  | lit l =>
    cases l with
    | nat n => exact Fwd.pure' _
    | str s => simp only [Rt.NatCells.toRawLow, LowerRaw.toRaw]; fwd
  | erased => simp only [Rt.NatCells.toRawLow, LowerRaw.toRaw]; fwd

theorem mono_toRawLowArgs (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ as : List Fir.Arg, Mono (Rt.NatCells.toRawLowArgs f R as)
  | [] => Mono.pure' _
  | a :: as => by
    simp only [Rt.NatCells.toRawLowArgs]
    refine Mono.bind' (mono_toRawLow f R a) fun o => ?_
    cases o with
    | none => exact Mono.pure' _
    | some la =>
      refine Mono.bind' (mono_toRawLowArgs f R as) fun o' => ?_
      cases o' with
      | none => exact Mono.pure' _
      | some las => exact Mono.pure' _

theorem fwd_toRawLowArgs (f : Fir.FunId) (R : Rt.NatCells.CellTables) :
    ∀ as : List Fir.Arg, Fwd (Rt.NatCells.toRawLowArgs f R as)
  | [] => Fwd.pure' _
  | a :: as => by
    simp only [Rt.NatCells.toRawLowArgs]
    refine Fwd.bind' (fwd_toRawLow f R a) fun o => ?_
    cases o with
    | none => exact Fwd.pure' _
    | some la =>
      refine Fwd.bind' (fwd_toRawLowArgs f R as) fun o' => ?_
      cases o' with
      | none => exact Fwd.pure' _
      | some las => exact Fwd.pure' _

theorem rawOperands_agree {f : Fir.FunId} {R : Rt.NatCells.CellTables} {mem : Memory}
    {sup : Nat} {ρl ρ' : Lir.Env} (hag : ∀ y, y < sup → ρ'[y]? = ρl[y]?) :
    ∀ {as : List Fir.Arg} {ns : List Nat}, ListRel (RawOperand f R mem ρl) as ns →
      (∀ a ∈ as, ∀ y, a = .var y → y < sup) → ListRel (RawOperand f R mem ρ') as ns
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, hr =>
    .cons (h.agree fun y hy => hag y (hr _ List.mem_cons_self y hy))
      (rawOperands_agree hag hs fun a ha => hr a (List.mem_cons_of_mem _ ha))

/-- **`toRawLowArgs` in the cell layout**: on operands denoting `ns` as `RawOperand` describes,
the code reaches the continuation with the raw words `UInt64.ofNat` of `ns`, with no clock step,
the memory unchanged and the registers below `st.fresh` kept. -/
theorem toRawLowArgs_star {f : Fir.FunId} {R : Rt.NatCells.CellTables} {lp : Lir.Program}
    {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {mem : Memory} {rest : List Lir.Frame} :
    ∀ {as : List Fir.Arg} {ns : List Nat} {st st' : St} {las : List Lir.Arg} {ρl : Lir.Env},
    (Rt.NatCells.toRawLowArgs f R as).run st = .ok (some las, st') →
    Ext C st' → Labels st → Open st → (∀ a ∈ as, ∀ y, a = .var y → y < st.fresh) →
    ListRel (RawOperand f R mem ρl) as ns →
    ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      Lir.evalArgs ρl' las = some (ns.map UInt64.ofNat) ∧ ∀ la ∈ las, ArgReads st'.fresh la
  | [], ns, st, st', las, ρl, hrun, _, _, _, _, hrel => by
    cases hrel
    simp only [Rt.NatCells.toRawLowArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ρl, Sem.Star.refl _, fun _ _ => rfl, rfl, by simp⟩
  | a :: as, ns, st, st', las, ρl, hrun, hC, hl, ho, hr, hrel => by
    cases hrel with
    | cons hop hrel =>
    simp only [Rt.NatCells.toRawLowArgs] at hrun
    obtain ⟨o, s₁, h1, h2⟩ := run_bind hrun
    cases o with
    | none =>
      simp [StateT.run, pure, StateT.pure, Except.pure] at h2
    | some la =>
      obtain ⟨o', s₂, h3, h4⟩ := run_bind h2
      cases o' with
      | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h4
      | some las' =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
          Option.some.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        obtain ⟨hg1, hl1, ho1⟩ := mono_toRawLow f R a h1 hl ho
        obtain ⟨hg2, -, -⟩ := mono_toRawLowArgs f R as h3 hl1 ho1
        obtain ⟨ρ1, hs1, hk1, he1, hrd1⟩ := toRawLow_star_cells (ctx := ctx) (rest := rest) hF hH
          h1 (hg2.ext hC) hl ho (hr a List.mem_cons_self) hop
        have hrel' := rawOperands_agree hk1 hrel fun a' ha' => hr a' (List.mem_cons_of_mem _ ha')
        obtain ⟨ρ2, hs2, hk2, he2, hrd2⟩ := toRawLowArgs_star hF hH h3 hC hl1 ho1
          (fun a' ha' y hy => Nat.lt_of_lt_of_le (hr a' (List.mem_cons_of_mem _ ha') y hy)
            hg1.fresh) hrel'
        refine ⟨ρ2, hs1.trans hs2, fun y hy => (hk2 y (Nat.lt_of_lt_of_le hy hg1.fresh)).trans
          (hk1 y hy), ?_, ?_⟩
        · have he1' : la.eval ρ2 = la.eval ρ1 := arg_eval_agree hk2 hrd1
          simp only [Lir.evalArgs] at he2 ⊢
          simp [List.mapM_cons, he1', he1, he2]
        · intro la' hla'
          rcases List.mem_cons.mp hla' with rfl | hla'
          · intro y hy; exact Nat.lt_of_lt_of_le (hrd1 y hy) hg2.fresh
          · exact hrd2 la' hla'

/-! ## `checked64Cells`: a raw word delivered as a natural -/

/-- The lowering state after `checked64Cells (some alloc) x r`: the open block closed on the test
`r > 2^63 - 1`, the cold block placing `r` in a counted leaf cell `st.fresh` and the block
retagging `r` into `st.fresh + 1`, both jumping to the join, which is open with parameter `x`. -/
def c64St (st : St) (alloc : Nat) (x : VReg) (r : Lir.Arg) : St :=
  { done := ((st.done.insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (st.next + 1)) (loc st.next) }).insert
        (st.next + 1)
        { body := Rt.NatCells.leafCountedStmts alloc st.fresh [r]
          term := .jump ⟨.loc (st.next + 2), [.v st.fresh]⟩, cold := true }).insert st.next
        { params := [], body := [.assign (st.fresh + 1) (retag r)]
          term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 1)]⟩ }
    cur := st.next + 2, params := [x], acc := [], next := st.next + 3, fresh := st.fresh + 2 }

theorem checked64Cells_run (st : St) (alloc : Nat) (x : VReg) (r : Lir.Arg) :
    (Rt.NatCells.checked64Cells (some alloc) x r).run st = .ok ((), c64St st alloc x r) := by
  simp only [Rt.NatCells.checked64Cells]
  iterate 9 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

theorem retag_word {u : Word} (hu : u.toNat < 2 ^ 63) : u + u + 1 = UInt64.ofNat (2 * u.toNat + 1) := by
  apply UInt64.toNat_inj.mp
  rw [retag_toNat hu, toNat_ofNat_lt (by omega)]

/-- **`checked64Cells` with an allocator** (`Rt.NatCells.checked64Cells (some t.alloc) x r`, `t`
the `.packed .w64` array functions): on a raw word `u` in `r`, the run reaches the join with `x`
holding the word of the model's placement of `u.toNat` (`Own.Plain.placeNat`): below `2^63` the
immediate `2u + 1`, the heap and memory unchanged; from `2^63` on a fresh counted leaf cell of
one limb and one reference, owned by the caller, under the allocator invariant, with the
addresses of the live cells and the static cells kept. When the allocator has no room the run
stops with `.heap`. Every register below `st.fresh` other than `x` is kept. -/
theorem checked64Cells_counted_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : IxCC.Rt.Rc.Array.Ops.Fns} (hf : FnsOk lp t (.packed .w64))
    {x : VReg} {r : Lir.Arg} {st st' : St}
    (hrun : (Rt.NatCells.checked64Cells (some t.alloc) x r).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hr : ArgReads st.fresh r)
    {ρl : Lir.Env} {u : Word} (hu : r.eval ρl = some u)
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {S : StaticSet}
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem'' v H'' addresses'' bump'' slots'' lists'' S'' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      Own.Plain.placeNat H0 u.toNat = (v, H'') ∧
      SlowStep ok H0 addresses mem S H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump'' limit regionBytes slots'' lists'' S'' ∧
      valueWord addresses'' v = some uw ∧
      NatRep mem'' u.toNat uw ∧
      ((u.toNat < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * u.toNat + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs u.toNat)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  rw [checked64Cells_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (by
    simp only [c64St, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨sb, hsb, hsbp, hsbody, hsterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [c64St, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨bb, hbb, hbbp, hbbody, hbterm⟩ := blockAt hH (hC.done (j := st.next + 1) (by
    simp only [c64St, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    simp only [Open, c64St, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 2) with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm hsterm hbterm
  simp only at hsbp hbbp hsbody hbbody hjbp
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hmax : (0x7fffffffffffffff : Word).toNat = 2 ^ 63 - 1 := rfl
  have hjoin : ∀ {L : Nat} {B : Lir.Block} {ρ : Lir.Env} {pos k : Nat} {m : Memory} (v : Word),
      F.blocks[L]? = some B → pos = B.body.size →
      B.term = .jump ⟨off + (st.next + 2), [.v (st.fresh + k)]⟩ → ρ[st.fresh + k]? = some v →
      L < off + (st.next + 2) →
      Sem.Star (Lir.semStep lp) (Lir.atState m ctx fn L pos ρ rest) 0
        (Lir.atState m ctx fn (off + (st.next + 2)) 0 (ρ.insert x v) rest) := by
    intro L B ρ pos k m v hB hsz hjt hv hL
    have h := Lir.jump_at (p := lp) (mem := m) (ctx := ctx) (rest := rest) (ρ := ρ)
      (ρ' := ρ.insert x v) (vals := [v]) hF hB hsz hjt (by simp [hv]) hjlb
      (by simp [hjlbp, hjbp, c64St, Lir.bindParams])
    have hfwd : decide (off + (st.next + 2) ≤ L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h
    exact Lir.star_of_step h
  by_cases hge : 2 ^ 63 ≤ u.toNat
  · have hc : Lir.Cond.holds .ugt .w64 u (0x7fffffffffffffff : Word) = true := by
      rw [IxCC.Rt.Rc.Array.cond_ugt_w64]
      exact decide_eq_true (by omega)
    have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) hF hlb hpos hterm.symm hu rfl
      (by rw [hc] <;> rfl) rfl hbb (by simp [hbbp, Lir.bindParams])
    have hf1 : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hf1] at h1
    have hbody' : bb.body = (Rt.NatCells.leafCountedStmts t.alloc st.fresh [r]).toArray := by
      apply Array.toList_inj.mp
      simpa using hbbody
    have hca : ∀ y, r = .v y → y ≠ st.fresh := fun y hy => Nat.ne_of_lt (hr y hy)
    rcases leafCounted_spec (P := lp) (fn := fn) (lbl := off + (st.next + 1)) hF hbb hf hbody'
        hu hca hge inv.ready inv.ordered inv.statics inv.home with
      ⟨uc, mem', bump', slots', lists', c', hstar2, hpl, hready2, ⟨cls, cap, hleaf⟩, hS2,
        home2, hk2⟩ | hfail
    · have h3 := hjoin (k := 0) (ρ := ρl.insert st.fresh uc) (m := mem') uc hbb
        (by rw [hbody']; try rfl) hbterm.symm (by simp) (by omega)
      have hpc := placeNat_cells hpl
      have hstep : SlowStep ok H0 addresses mem S (H0.alloc .rc (Own.natBody u.toNat)).2
          (placeAddr addresses H0.size uc) mem'
          (fun k => ext k + Own.Rc.refsIn k [.loc H0.size]) ctx base bump' limit regionBytes
          slots' lists' S :=
        { inv :=
            { ready := hready2
              ordered := Own.Rc.heapOk_alloc inv.ordered ⟨rfl, Nat.zero_lt_one, fun k hk => by
                simp [Own.natBody] at hk⟩
              balance := balance_of_ready hready2
              bodies := fun ℓ rc m b hc => by
                by_cases hl : ℓ < H0.size
                · rw [hpc.2.1 ℓ hl] at hc
                  exact inv.bodies ℓ rc m b hc
                · rw [hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)]
                  exact hnat _
              extent := inv.extent
              statics := hS2
              home := home2
              packed := inv.packed.transfer inv.ready hk2 fun ℓ rc m b hc harr => by
                by_cases hl : ℓ < H0.size
                · rw [hpc.2.1 ℓ hl] at hc
                  exact ⟨rc, m, hc⟩
                · have hb := hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)
                  subst hb
                  simp [Own.natBody, Own.natInfo, Fir.arrInfo] at harr }
          addrs := fun k rc m b hk => by
            have hlt := Own.Proof.cell?_some hk
            simp [placeAddr, Nat.ne_of_lt hlt]
          kinds := hk2
          statics := fun _ _ h => h }
      refine .inl ⟨uc, mem', .loc H0.size, _, placeAddr addresses H0.size uc, bump', slots',
        lists', S, _, _, (Lir.star_of_step h1).trans ((hstar2 rest).trans h3),
        by simp, ?_, hpl, hstep, placeAddr_new _ _ _, .inr ⟨hge, _, NatLeafCell.view hleaf⟩,
        .inr ⟨_, _, _, hleaf⟩⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]
    · refine .inr ?_
      obtain ⟨c2, h2⟩ := hfail rest
      exact ⟨c2, fun clock => by simpa using Sem.Reaches.star (Lir.star_of_step h1) (h2 clock)⟩
  · have hlt : u.toNat < 2 ^ 63 := by omega
    have hc : Lir.Cond.holds .ugt .w64 u (0x7fffffffffffffff : Word) = false := by
      rw [IxCC.Rt.Rc.Array.cond_ugt_w64]
      exact decide_eq_false (by omega)
    have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + st.next, []⟩) (vals := []) hF hlb hpos hterm.symm hu rfl
      (by rw [hc] <;> rfl) rfl hsb (by simp [hsbp, Lir.bindParams])
    have hf1 : decide (off + st.next ≤ off + st.cur) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hf1] at h1
    have hsb' : sb.body = #[.assign (st.fresh + 1) (retag r)] :=
      Array.toList_inj.mp (by simpa using hsbody)
    have h3 := hjoin (k := 1) (ρ := ρl.insert (st.fresh + 1) (u + u + 1)) (m := mem) (u + u + 1)
      hsb (pos := 1) (by rw [hsb']; try rfl) hsterm.symm (by simp) (by omega)
    have h2 := IxCC.Rt.Rc.Array.star_assign (pos := 0) hF hsb (by simp [hsb'])
      (by simp [hsb'])
      (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.retag_eval (mem := mem) (ctx := ctx) hu) h3
    have hw := retag_word hlt
    have hext : (fun k => ext k + Own.Rc.refsIn k [.lit (.nat u.toNat)]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    refine .inl ⟨u + u + 1, mem, .lit (.nat u.toNat), H0, addresses, bump, slots, lists, S, _, 0,
      (Lir.star_of_step h1).trans h2,
      by simp, ?_, placeNat_small H0 hlt, hext ▸ SlowStep.refl inv,
      by simp [valueWord, natWord_of_lt hlt, hw], .inl ⟨hlt, hw⟩, .inl ⟨hlt, hw⟩⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
      Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 1)))]

theorem mono_checked64Cells (alloc? : Option Nat) (x : VReg) (r : Lir.Arg) :
    Mono (Rt.NatCells.checked64Cells alloc? x r) := by
  cases alloc? with
  | none => exact Mono.checked64' x r
  | some alloc =>
    intro st u st' h hl ho
    rw [checked64Cells_run] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hcur := hl.cur
    refine grows_closeOpen hl ho
      (.br .ugt r (.imm 0x7fffffffffffffff) (loc (st.next + 1)) (loc st.next)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact Nat.le_add_right _ 3
    · exact Nat.le_add_right _ 2
    · simp only [c64St, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [↓reduceIte]
    · intro j hj hjc
      simp only [c64St, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]
    · intro j b hj
      simp only [c64St, NatMap.get?_insert] at hj ⊢
      repeat (split at hj; · omega)
      exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
    · show st.next + 2 < st.next + 3; omega
    · simp only [Open, c64St, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      cases hq : st.done.get? (st.next + 2) with
      | none => rfl
      | some b => have := hl.done hq; omega

theorem fwd_checked64Cells (alloc? : Option Nat) (x : VReg) (r : Lir.Arg) :
    Fwd (Rt.NatCells.checked64Cells alloc? x r) := by
  cases alloc? with
  | none => exact fwd_checked64 x r
  | some alloc =>
    intro st u st' h hl
    rw [checked64Cells_run] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hcur := hl.cur
    refine ⟨⟨by simp only [c64St]; omega, ?_⟩, by simp only [c64St]; omega,
      Nat.le_add_right _ 2, .inr (by simp only [c64St]; omega), ?_⟩
    · intro j b hj
      simp only [c64St, NatMap.get?_insert] at hj ⊢
      repeat (split at hj; · omega)
      exact Nat.lt_of_lt_of_le (hl.done hj) (by omega)
    · intro j hj hjc
      simp only [c64St, NatMap.get?_insert]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hjc]

/-! ## `deliverCells` -/

/-- A 64-bit natural delivered tagged goes through `checked64Cells`. -/
theorem deliverCells_checked (alloc? : Option Nat) (x : VReg) (r : Lir.Arg) :
    Rt.NatCells.deliverCells alloc? x none .w64 r = Rt.NatCells.checked64Cells alloc? x r := by
  simp [Rt.NatCells.deliverCells]

/-- Every other delivery is `LowerRaw.deliverRaw`. -/
theorem deliverCells_raw {alloc? : Option Nat} {x : VReg} {want : Option Src.Width}
    {srcW : Src.Width} (r : Lir.Arg) (h : ¬(want = none ∧ srcW = .w64)) :
    Rt.NatCells.deliverCells alloc? x want srcW r = LowerRaw.deliverRaw x want srcW r := by
  unfold Rt.NatCells.deliverCells
  split
  · rename_i hc
    exact absurd (by cases want <;> cases srcW <;> simp_all) h
  · rfl

/-- **`deliverCells` other than a 64-bit natural delivered tagged**: `deliverRaw_run`, whose
failing case is exactly the excluded one. -/
theorem deliverCells_raw_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {alloc? : Option Nat} {st st' : St} {x : VReg} {want : Option Src.Width} {srcW : Src.Width}
    {r : Lir.Arg} (hrun : (Rt.NatCells.deliverCells alloc? x want srcW r).run st = .ok ((), st'))
    (hns : ¬(want = none ∧ srcW = .w64)) (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {addresses : AddressMap} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {u : Word} {n : Nat}
    (hr : r.eval ρl = some u) (hu : u.toNat = n) (hn : n < srcW.size)
    (hfit : ∀ w', want = some w' → n < w'.size) :
    ∃ ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some w ∧ SlotValW addresses want (.lit (.nat n)) w ∧
      ∀ y, y ≠ x → ρl'[y]? = ρl[y]? := by
  rw [deliverCells_raw r hns] at hrun
  rcases deliverRaw_run (addresses := addresses) (mem := mem) (ctx := ctx) (rest := rest) hF hH
      hrun hC hl ho hr hu hn hfit with h | ⟨h1, h2, -, -⟩
  · exact h
  · exact absurd ⟨h1, h2⟩ hns

theorem mono_deliverCells (alloc? : Option Nat) (x : VReg) (want : Option Src.Width)
    (srcW : Src.Width) (r : Lir.Arg) : Mono (Rt.NatCells.deliverCells alloc? x want srcW r) := by
  unfold Rt.NatCells.deliverCells
  split
  · exact mono_checked64Cells alloc? x r
  · exact mono_deliverRaw x want srcW r

end IxCC.Cfg.Rc.Proof.Array.Cells
