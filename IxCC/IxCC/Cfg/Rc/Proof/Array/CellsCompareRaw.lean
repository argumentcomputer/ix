import IxCC.Cfg.Rc.Proof.Array.CellsCompare
import IxCC.Rt.Proof.Switch

/-! # Comparisons read raw beside a possibly wide operand (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.compareWide` (a comparison bound to a register) and
`Rt.NatCells.fusedWideRaw` (a comparison fused into the `Bool` switch after it) when one operand
is a raw register and the other may denote a natural from `2^64` on (`CellTables.wideOperand`).
Such an operand is read by `untagW .w64` whose failing edge goes to a block that takes the
decision `wideDecision` directly: on an immediate it compares the words, on a cell of one limb
it compares with the limb, and on a cell of two or more limbs (a natural from `2^64` on, the
cell being canonical) the decision is a constant of the comparison and of the side. In each
case the decision is the model's (`Lam.Prim.sem`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Array (elemAddr ElemKind)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## `untagW .w64` with its failing edge to a given block -/

/-- The lowering state after `untagW .w64 t (pure big)`: the open block closed on the tag test,
the immediate, cell and one-limb blocks placed (the cell block's size test going to `big`), and
the join open with the result register as its parameter. -/
def untagToSt (st : St) (t : VReg) (big : Nat) : St :=
  { done := (((st.done.insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next) }).insert st.next
        { body := [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 1)]⟩ }).insert (st.next + 1)
        { body := [.assign (st.fresh + 2) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
          term := .br .ne (.v (st.fresh + 2)) (.imm 1) (loc big) (loc (st.next + 2))
          cold := true }).insert (st.next + 2)
        { body := [.assign (st.fresh + 3) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 3)]⟩
          cold := true }
    cur := st.next + 3, params := [st.fresh], acc := [], next := st.next + 4,
    fresh := st.fresh + 4 }

theorem untagW_w64_to_run (st : St) (t : VReg) (big : Nat) :
    (Rt.NatCells.untagW .w64 t (pure big)).run st = .ok (.v st.fresh, untagToSt st t big) := by
  simp only [Rt.NatCells.untagW, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  iterate 14 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

/-- **`untagW` at 64 bits with its failing edge to `big`** (`Rt.NatCells.untagW .w64 t (pure big)`,
`big` a placed block without parameters): on the word of a natural, the memory unchanged. Below
`2^64` it reaches the join with the natural's raw word, with no clock step; from `2^64` on (a cell
of two or more limbs) it reaches `big`. -/
theorem untagW_w64_to_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : VReg} {big : Nat} {st st' : St} {r : Lir.Arg}
    (hrun : (Rt.NatCells.untagW .w64 t (pure big)).run st = .ok (r, st'))
    (hC : Ext C st') (hl : Labels st) (htf : t < st.fresh)
    (hbig : ∃ b, C[big]? = some b ∧ b.params = [])
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) :
    (n < 2 ^ 64 → ∃ ρl' u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ r.eval ρl' = some u ∧ u.toNat = n ∧
      ArgReads st'.fresh r) ∧
    (2 ^ 64 ≤ n → ∃ ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + big) 0 ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?)) := by
  rw [untagW_w64_to_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (by
    simp only [untagToSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨ib, hib, hibp, hibody, hiterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [untagToSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨cb, hcb, hcbp, hcbody, hcterm⟩ := blockAt hH (hC.done (j := st.next + 1) (by
    simp only [untagToSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨ob, hob, hobp, hobody, hoterm⟩ := blockAt hH (hC.done (j := st.next + 2) (by
    simp only [untagToSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    simp only [Open, untagToSt, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 3) with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  obtain ⟨bb0, hbb0, hbb0p⟩ := hbig
  obtain ⟨bb, hbb, hbbp, -, -⟩ := blockAt hH hbb0
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm hiterm hcterm hoterm
  simp only at hibp hcbp hobp hibody hcbody hobody hjbp
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hjoin : ∀ {L : Nat} {B : Lir.Block} {ρ : Lir.Env} {k : Nat} (v : Word),
      F.blocks[L]? = some B → B.body.size = 1 →
      B.term = .jump ⟨off + (st.next + 3), [.v (st.fresh + k)]⟩ → ρ[st.fresh + k]? = some v →
      L < off + (st.next + 3) →
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 1 ρ rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 3)) 0 (ρ.insert st.fresh v) rest) := by
    intro L B ρ k v hB hsz hjt hv hL
    have h := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ)
      (ρ' := ρ.insert st.fresh v) (vals := [v]) hF hB hsz.symm hjt (by simp [hv]) hjlb
      (by simp [hjlbp, hjbp, untagToSt, Lir.bindParams])
    have hfwd : decide (off + (st.next + 3) ≤ L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h
    exact Lir.star_of_step h
  constructor
  · intro hn
    rcases hrep with ⟨hlt, rfl⟩ | ⟨hge, limbs, hv⟩
    · have hnat : natWord n = some (UInt64.ofNat (2 * n + 1)) := natWord_of_lt hlt
      have hodd : UInt64.ofNat (2 * n + 1) &&& 1 = 1 := IxCC.Rt.NatCells.natWord_low_bit hnat
      have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + st.next, []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
        (by rw [holds_tz_odd hodd] <;> rfl) rfl hib (by simp [hibp, Lir.bindParams])
      have hf1 : decide (off + st.next ≤ off + st.cur) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hf1] at h1
      have hx : Lir.execList ρl mem ctx [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))] =
          some (ρl.insert (st.fresh + 1) (UInt64.ofNat (2 * n + 1) >>> 1), mem) := by
        exact exec_shr ht
      have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hib
        (by simpa using hibody) (by simp [Lir.Stmt.isCall]) hx
      have h3 := hjoin (k := 1) (ρ := ρl.insert (st.fresh + 1) (UInt64.ofNat (2 * n + 1) >>> 1))
        (UInt64.ofNat (2 * n + 1) >>> 1) hib (by rw [← Array.length_toList, hibody] <;> rfl)
        hiterm.symm (by simp only [Lir.env_insert_get, ↓reduceIte]) (by omega)
      refine ⟨_, UInt64.ofNat (2 * n + 1) >>> 1,
        (Lir.star_of_step h1).trans ((by simpa using h2 : Sem.Star _ _ 0 _).trans h3),
        ?_, by simp only [Lir.Arg.eval_v, Lir.env_insert_get, ↓reduceIte], untag_toNat hnat, ?_⟩
      · intro y hy
        rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 1)))]
      · intro y hy; cases hy; show st.fresh < st.fresh + 4; exact Nat.lt_add_of_pos_right (by decide)
    · obtain ⟨l, rfl, hln⟩ := hv.one_limb hn
      have hev := hv.even
      have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + (st.next + 1), []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
        (by rw [holds_tz_even hev] <;> rfl) rfl hcb (by simp [hcbp, Lir.bindParams])
      have hf1 : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hf1] at h1
      have hsz := hv.size
      have hl0 := hv.elems 0 (by simp)
      have hea : elemAddr wt (.packed .w64) 0 = wt + 24 := by
        simp [elemAddr, ElemKind.bytes, Rc.Array.arrayPayloadOffset]
      rw [hea] at hl0
      have hx1 : Lir.execList ρl mem ctx [.assign (st.fresh + 2) (.load .w64 .zero
          { base := some (.v t), disp := Rc.Array.arraySizeOffset })] =
          some (ρl.insert (st.fresh + 2) 1, mem) := by
        simp [lir_eval, ht, dispWord_sizeOffset, hsz]
      have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hcb
        (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx1
      have h3 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
        (ρ := ρl.insert (st.fresh + 2) 1) (ρ' := ρl.insert (st.fresh + 2) 1) (va := 1)
        (e := ⟨off + (st.next + 2), []⟩) (vals := []) hF hcb
        (by rw [← Array.length_toList, hcbody] <;> rfl) hcterm.symm (by simp) rfl
        (by rw [holds_ne_self] <;> rfl) rfl hob (by simp [hobp, Lir.bindParams])
      have hf3 : decide (off + (st.next + 2) ≤ off + (st.next + 1)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hf3] at h3
      have ht2 : (ρl.insert (st.fresh + 2) (1 : Word))[t]? = some wt := by
        rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le htf (Nat.le_add_right _ _)))]
        exact ht
      have hx2 : Lir.execList (ρl.insert (st.fresh + 2) 1) mem ctx [.assign (st.fresh + 3)
          (.load .w64 .zero { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })] =
          some ((ρl.insert (st.fresh + 2) 1).insert (st.fresh + 3) l, mem) := by
        simp [lir_eval, ht2, dispWord_payloadOffset, hl0]
      have h4 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hob
        (by simpa using hobody) (by simp [Lir.Stmt.isCall]) hx2
      have h5 := hjoin (k := 3) (ρ := (ρl.insert (st.fresh + 2) 1).insert (st.fresh + 3) l) l hob
        (by rw [← Array.length_toList, hobody] <;> rfl) hoterm.symm
        (by simp only [Lir.env_insert_get, ↓reduceIte]) (by omega)
      refine ⟨_, l, (Lir.star_of_step h1).trans ((by simpa using h2 : Sem.Star _ _ 0 _).trans
        ((Lir.star_of_step h3).trans ((by simpa using h4 : Sem.Star _ _ 0 _).trans h5))),
        fun y hy => ?_, by simp only [Lir.Arg.eval_v, Lir.env_insert_get, ↓reduceIte], hln, ?_⟩
      · rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 3))),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 2)))]
      · intro y hy; cases hy; show st.fresh < st.fresh + 4; exact Nat.lt_add_of_pos_right (by decide)
  · intro hn
    rcases hrep with ⟨hlt, _⟩ | ⟨hge, limbs, hv⟩
    · omega
    · have hne1 : limbs.length ≠ 1 := by
        intro h1
        match limbs, hv, h1 with
        | [_], hv, _ => have := hv.lt_of_one; omega
      have hev := hv.even
      have h1 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
        (e := ⟨off + (st.next + 1), []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
        (by rw [holds_tz_even hev] <;> rfl) rfl hcb (by simp [hcbp, Lir.bindParams])
      have hsz := hv.size
      have hx1 : Lir.execList ρl mem ctx [.assign (st.fresh + 2) (.load .w64 .zero
          { base := some (.v t), disp := Rc.Array.arraySizeOffset })] =
          some (ρl.insert (st.fresh + 2) (UInt64.ofNat limbs.length), mem) := by
        simp [lir_eval, ht, dispWord_sizeOffset, hsz]
      have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hcb
        (by simpa using hcbody) (by simp [Lir.Stmt.isCall]) hx1
      have hlen := hv.small
      have hne : UInt64.ofNat limbs.length ≠ 1 := by
        intro h
        have := congrArg UInt64.toNat h
        rw [toNat_ofNat_lt (by omega)] at this
        exact hne1 this
      have h3 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
        (ρ := ρl.insert (st.fresh + 2) (UInt64.ofNat limbs.length))
        (ρ' := ρl.insert (st.fresh + 2) (UInt64.ofNat limbs.length))
        (va := UInt64.ofNat limbs.length)
        (e := ⟨off + big, []⟩) (vals := []) hF hcb
        (by rw [← Array.length_toList, hcbody] <;> rfl) hcterm.symm (by simp) rfl
        (by rw [holds_ne_one hne] <;> rfl) rfl hbb (by simp [hbbp, hbb0p, Lir.bindParams])
      refine ⟨_, _, (Lir.star_of_step h1).trans ((by simpa using h2 :
        Sem.Star _ _ 0 _).trans (Lir.star_of_step h3)), fun y hy => ?_⟩
      exact Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 2)))

/-! ## The bound form: `compareWide` on a wide register -/

/-- The lowering state after `compareWide` on a wide register `yw`: the join (`st.next`) and the
cold block jumping there with the decision word `k` (`st.next + 1`), the wide operand's
`untagW` (`untagToSt`), and its join closed on `rr := rhs` and a jump to the join with `rr`; the
join open with parameter `x`. -/
def cwSt (st : St) (yw : VReg) (k : Word) (rhs : Lir.Rhs) (x : VReg) : St :=
  let s3 := untagToSt { st with
    done := st.done.insert (st.next + 1) { term := .jump ⟨.loc st.next, [.imm k]⟩, cold := true },
    next := st.next + 2 } yw (st.next + 1)
  { s3 with
    done := s3.done.insert s3.cur
      { params := s3.params, body := [.assign s3.fresh rhs]
        term := .jump ⟨.loc st.next, [.v s3.fresh]⟩ }
    cur := st.next, params := [x], acc := [], fresh := s3.fresh + 1 }

theorem toRawOr_raw_run {f : Fir.FunId} {R : Rt.NatCells.CellTables} {big : Nat} {y : VReg}
    {w : Src.Width} (hw : R.varWidth f y = some w) (st : St) :
    (Rt.NatCells.toRawOr f R big (.var y)).run st = .ok (some (.v y), st) := by
  simp only [Rt.NatCells.toRawOr, Rt.NatCells.CellTables.wideOperand, hw, Option.isNone_some,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rt.NatCells.toRaw, LowerRaw.toRaw,
    Option.isSome_some, StateT.run, pure, StateT.pure, Except.pure]

theorem toRawOr_wide_run {f : Fir.FunId} {R : Rt.NatCells.CellTables} {big : Nat} {y : VReg}
    (hw : R.wideOperand f (.var y) = true) (st : St) :
    (Rt.NatCells.toRawOr f R big (.var y)).run st =
      .ok (some (.v st.fresh), untagToSt st y big) := by
  simp only [Rt.NatCells.toRawOr, hw, ↓reduceIte]
  exact run_bind_of (untagW_w64_to_run st y big) rfl

theorem compareWide_run_right {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {c : Lir.Cond} {ya yb : VReg} {w : Src.Width} {t e : Word}
    (hbools : R.base.bools = some (t, e)) (ha : R.varWidth f ya = some w)
    (hb : R.wideOperand f (.var yb) = true) (st : St) :
    (Rt.NatCells.compareWide f R x c (.var ya) (.var yb) false).run st =
      .ok (true, cwSt st yb (if Rt.NatCells.wideDecision c false then t else e)
        (.select c .w64 (.v ya) (.v st.fresh) (.imm t) (.imm e)) x) := by
  unfold Rt.NatCells.compareWide
  simp only [hbools, Rt.NatCells.isLit, Bool.false_eq_true, ↓reduceIte]
  refine run_bind_of (newLabel_run st) ?_
  refine run_bind_of (coldBlock_run _ _) ?_
  refine run_bind_of (toRawOr_raw_run ha _) ?_
  refine run_bind_of (toRawOr_wide_run hb _) ?_
  rfl

theorem compareWide_run_left {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {c : Lir.Cond} {ya yb : VReg} {w : Src.Width} {t e : Word}
    (hbools : R.base.bools = some (t, e)) (ha : R.wideOperand f (.var ya) = true)
    (hb : R.varWidth f yb = some w) (st : St) :
    (Rt.NatCells.compareWide f R x c (.var ya) (.var yb) true).run st =
      .ok (true, cwSt st ya (if Rt.NatCells.wideDecision c true then t else e)
        (.select c .w64 (.v st.fresh) (.v yb) (.imm t) (.imm e)) x) := by
  unfold Rt.NatCells.compareWide
  simp only [hbools, Rt.NatCells.isLit, Bool.false_eq_true, ↓reduceIte]
  refine run_bind_of (newLabel_run st) ?_
  refine run_bind_of (coldBlock_run _ _) ?_
  refine run_bind_of (toRawOr_wide_run ha _) ?_
  refine run_bind_of (toRawOr_raw_run hb _) ?_
  rfl

/-- **`compareWide` on a wide register, the code** (the state `cwSt`, reached by
`compareWide_run_left/right`): with the wide register `yw` holding the word of `n`, the run
reaches the join with `x` holding, below `2^64`, the value `rhs` takes once the untagged word
(register `st.fresh`) holds `n`'s raw word; from `2^64` on, the decision word `k`. The memory is
unchanged and every register below `st.fresh` other than `x` is kept. -/
theorem cw_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st : St} {yw x : VReg} {k : Word} {rhs : Lir.Rhs}
    (hC : Ext C (cwSt st yw k rhs x)) (hl : Labels st) (hyw : yw < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat} {vsel : Word}
    (ht : ρl[yw]? = some wt) (hrep : NatRep mem n wt)
    (hrhs : ∀ (ρ : Lir.Env) (u : Word), (∀ y, y < st.fresh → ρ[y]? = ρl[y]?) →
      ρ[st.fresh]? = some u → u.toNat = n → n < 2 ^ 64 → rhs.eval ρ mem ctx = some vsel) :
    ∃ ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + (cwSt st yw k rhs x).cur)
          (cwSt st yw k rhs x).acc.length ρl' rest) ∧
      ρl'[x]? = some (if n < 2 ^ 64 then vsel else k) ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  let s2 : St := { st with
    done := st.done.insert (st.next + 1) { term := .jump ⟨.loc st.next, [.imm k]⟩, cold := true },
    next := st.next + 2 }
  have hl2 : Labels s2 := by
    refine ⟨by show st.cur < st.next + 2; omega, ?_⟩
    intro j b hj
    show j < st.next + 2
    simp only [s2, NatMap.get?_insert] at hj
    split at hj
    · omega
    · have := hdone hj; omega
  -- the blocks of the final state
  have hfin : ∀ j, (cwSt st yw k rhs x).done.get? j =
      if j = st.next + 5 then some ({ params := [st.fresh], body := [.assign (st.fresh + 4) rhs], term := .jump ⟨.loc st.next, [.v (st.fresh + 4)]⟩ } : PBlock)
      else (untagToSt s2 yw (st.next + 1)).done.get? j := by
    intro j
    simp only [cwSt, untagToSt, s2, NatMap.get?_insert]
  have h3none : (untagToSt s2 yw (st.next + 1)).done.get? (st.next + 5) = none := by
    simp only [untagToSt, s2, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 5) with
    | none => rfl
    | some b => have := hdone h; omega
  have hgrow : Grows (untagToSt s2 yw (st.next + 1)) (cwSt st yw k rhs x) := {
    next := Nat.le_refl _
    fresh := Nat.le_succ _
    done := by
      intro j b hj
      rw [hfin]
      split
      · next hj' => subst hj'; rw [h3none] at hj; cases hj
      · exact hj
    cur := by
      intro _
      refine .inr ⟨({ params := [st.fresh], body := [.assign (st.fresh + 4) rhs], term := .jump ⟨.loc st.next, [.v (st.fresh + 4)]⟩ } : PBlock), ?_, rfl, ?_⟩
      · rw [hfin]; simp only [untagToSt, s2, ↓reduceIte]
      · simp [untagToSt] }
  have hC3 : Ext C (untagToSt s2 yw (st.next + 1)) := hgrow.ext hC
  -- the cold decision block and the join
  obtain ⟨bb, hbb, hbbp, hbbody, hbbterm⟩ := blockAt hH (hC.done (j := st.next + 1) (by
    rw [hfin, ite_eq_right (by omega)]
    simp only [untagToSt, s2, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    rfl))
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    show (cwSt st yw k rhs x).done.get? st.next = none
    rw [hfin, ite_eq_right (by omega)]
    simp only [untagToSt, s2, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  simp only [cwSt] at hjbp
  simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hbbterm
  simp only at hbbp hbbody
  have hspec := untagW_w64_to_star (ctx := ctx) (rest := rest) hF hH
    (untagW_w64_to_run s2 yw (st.next + 1)) hC3 hl2 hyw
    ⟨_, hC.done (j := st.next + 1) (by
      rw [hfin, ite_eq_right (by omega)]
      simp only [untagToSt, s2, NatMap.get?_insert]
      repeat rw [ite_eq_right (by omega)]
      rfl), rfl⟩ ht hrep
  by_cases hn : n < 2 ^ 64
  · obtain ⟨ρ1, u, hstar, hkeep, hu, hun, -⟩ := hspec.1 hn
    have hv := hrhs ρ1 u hkeep hu hun hn
    obtain ⟨sb, hsb, hsbp, hsbody, hsbterm⟩ := blockAt hH (hC.done (j := st.next + 5) (by
      rw [hfin, ite_eq_left rfl]))
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hsbterm
    simp only at hsbody
    have hx : Lir.execList ρ1 mem ctx [.assign (st.fresh + 4) rhs] =
        some (ρ1.insert (st.fresh + 4) vsel, mem) := by
      simp [Lir.execList, Lir.Stmt.exec, hv]
    have h2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := []) hF hsb
      (by simpa using hsbody) (by simp [Lir.Stmt.isCall]) hx
    have h3 := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (ρ := ρ1.insert (st.fresh + 4) vsel)
      (ρ' := (ρ1.insert (st.fresh + 4) vsel).insert x vsel) (vals := [vsel]) hF hsb
      (by rw [← Array.length_toList, hsbody]) hsbterm.symm (by simp) hjlb
      (by simp [hjlbp, hjbp, Lir.bindParams])
    have hstar5 : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 5)) 0 ρ1 rest) := hstar
    refine ⟨_, _, hstar5.trans ((by simpa using h2 : Sem.Star _ _ 0 _).trans
      (Lir.star_of_step h3)), by simp [hn], fun y hy hyx => ?_⟩
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
      Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 4)))]
    exact hkeep y hy
  · obtain ⟨ρ1, c1, hstar, hkeep⟩ := hspec.2 (Nat.le_of_not_lt hn)
    have h3 := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
      (ρ := ρ1) (ρ' := ρ1.insert x k) (vals := [k]) hF hbb
      (by rw [← Array.length_toList, hbbody]; rfl) hbbterm.symm (by simp) hjlb
      (by simp [hjlbp, hjbp, Lir.bindParams])
    refine ⟨_, _, hstar.trans (Lir.star_of_step h3), by simp [hn], fun y hy hyx => ?_⟩
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
    exact hkeep y hy

/-- A wide operand (`CellTables.wideOperand`) is a tagged register neither known immediate nor
certified below `2^64`, or a literal from `2^64` on. -/
theorem wideOperand_cases {R : Rt.NatCells.CellTables} {f : Fir.FunId} {a : Fir.Arg}
    (h : R.wideOperand f a = true) :
    (∃ y, a = .var y ∧ R.varWidth f y = none ∧ R.immVar f y = false ∧ R.below64 f y = false) ∨
      ∃ m, a = .lit (.nat m) ∧ 2 ^ 64 ≤ m := by
  cases a with
  | var y =>
    left
    simp only [Rt.NatCells.CellTables.wideOperand, Bool.and_eq_true, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at h
    exact ⟨y, rfl, h.1.1, h.1.2, h.2⟩
  | lit l =>
    cases l with
    | nat m =>
      right
      simp only [Rt.NatCells.CellTables.wideOperand, decide_eq_true_eq] at h
      exact ⟨m, rfl, h⟩
    | str s => simp [Rt.NatCells.CellTables.wideOperand] at h
  | erased => simp [Rt.NatCells.CellTables.wideOperand] at h

/-- A wide operand is neither a raw register nor bounded for `compareReadsRaw`, so a comparison
that reads it raw does so beside a raw register. -/
theorem compareReadsRaw_wide_left {R : Rt.NatCells.CellTables} {f : Fir.FunId} {a b : Fir.Arg}
    (hraw : R.rawCompare f a b = true) (hw : R.wideOperand f a = true) :
    ∃ y w, b = .var y ∧ R.varWidth f y = some w := by
  rcases wideOperand_cases hw with ⟨y, rfl, hy, -, hb⟩ | ⟨m, rfl, hm⟩
  · cases b with
    | var z =>
      cases hz : R.varWidth f z with
      | some w => exact ⟨z, w, rfl, hz⟩
      | none =>
        simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw, hy, hz, hb] at hraw
    | lit l =>
      cases l <;> simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw, hy, hb] at hraw
    | erased => simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw, hy, hb] at hraw
  · have hm' : ¬ m < 2 ^ 64 := Nat.not_lt.mpr hm
    cases b with
    | var z =>
      cases hz : R.varWidth f z with
      | some w => exact ⟨z, w, rfl, hz⟩
      | none =>
        simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw, hz, hm'] at hraw
    | lit l =>
      cases l <;> simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw, hm'] at hraw
    | erased => simp [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw] at hraw

theorem compareReadsRaw_wide_right {R : Rt.NatCells.CellTables} {f : Fir.FunId} {a b : Fir.Arg}
    (hraw : R.rawCompare f a b = true) (hw : R.wideOperand f b = true) :
    ∃ y w, a = .var y ∧ R.varWidth f y = some w := by
  have hcomm : R.rawCompare f b a = R.rawCompare f a b := by
    simp only [Rt.NatCells.CellTables.rawCompare]
    unfold Rt.NatCells.compareReadsRaw
    simp only [Bool.or_comm, Bool.or_assoc, Bool.and_comm]
  exact compareReadsRaw_wide_left (hcomm.trans hraw) hw

/-- The decision `wideDecision` is the model's comparison of a word below `2^64` with a natural
from `2^64` on, the latter on the right. -/
theorem wideDecision_right {op : Lam.Prim} {c : Lir.Cond} (hc : Rt.Lower.compareOf op = some c) :
    Rt.NatCells.wideDecision c false = (op != .natBeq) := by
  cases op <;> simp only [Rt.Lower.compareOf, reduceCtorEq, Option.some.injEq] at hc <;> subst hc <;>
    rfl

/-- The same, the natural from `2^64` on on the left: never. -/
theorem wideDecision_left (c : Lir.Cond) : Rt.NatCells.wideDecision c true = false := by
  simp [Rt.NatCells.wideDecision]

theorem compareWide_run_lit {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {c : Lir.Cond} {a b : Fir.Arg} {left : Bool} {t e : Word}
    (hbools : R.base.bools = some (t, e))
    (hlit : Rt.NatCells.isLit (if left then a else b) = true) (st : St) :
    (Rt.NatCells.compareWide f R x c a b left).run st =
      .ok (true, { st with acc := .assign x (.arg (.imm
        (if Rt.NatCells.wideDecision c left then t else e))) :: st.acc }) := by
  unfold Rt.NatCells.compareWide
  simp only [hbools, hlit, ↓reduceIte]
  rfl

/-- **The bound form of a comparison with a wide operand** (`Rt.NatCells.compareWide`, the
comparison `op` lowered to the condition `c`): with operands `a`, `b` denoting `na`, `nb` as the
layout promises (`RawOperand`), the run reaches its end with `x` holding `t` when the model's
comparison `op.sem [na, nb]` holds and `e` otherwise. On an immediate the words are compared, on
a cell of one limb its limb; a cell of two or more limbs or a literal from `2^64` on gives the
constant `wideDecision`. Never stops; the memory is unchanged and every register below
`st.fresh` other than `x` is kept. -/
theorem compareWide_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {x : VReg} {c : Lir.Cond} {op : Lam.Prim} {a b : Fir.Arg}
    {left : Bool} {t e : Word} {st st' : St} {ok : Bool}
    (hc : Rt.Lower.compareOf op = some c) (hraw : R.rawCompare f a b = true)
    (hside : R.wideSide f a b = some left) (hbools : R.base.bools = some (t, e))
    (hrun : (Rt.NatCells.compareWide f R x c a b left).run st = .ok (ok, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hreads : ∀ y, (a = .var y ∨ b = .var y) → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {na nb : Nat}
    (ha : RawOperand f R mem ρl a na) (hb : RawOperand f R mem ρl b nb) :
    ok = true ∧ ∃ ρl' r cl, op.sem [na, nb] = some (.bool r) ∧
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cl
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      ρl'[x]? = some (if r then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
  -- the raw operand denotes a natural below `2^64`
  have rawLt : ∀ {arg : Fir.Arg} {n : Nat} {y : VReg} {w : Src.Width},
      RawOperand f R mem ρl arg n → arg = .var y → R.varWidth f y = some w →
      n < 2 ^ 64 ∧ ρl[y]? = some (UInt64.ofNat n) := by
    intro arg n y w hop hy hw
    obtain ⟨hlt, hreg⟩ := hop.raw y w hy hw
    exact ⟨Nat.lt_of_lt_of_le hlt
      (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w), hreg⟩
  -- the literal case: one assignment of the decision
  have litCase : ∀ (m : Nat), (if left then a else b) = .lit (.nat m) → 2 ^ 64 ≤ m →
      (if left then na else nb) = m →
      (op.sem [na, nb] = some (.bool (Rt.NatCells.wideDecision c left))) →
      ok = true ∧ ∃ ρl' r cl, op.sem [na, nb] = some (.bool r) ∧
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) cl
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        ρl'[x]? = some (if r then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
    intro m hm _ _ hsem
    rw [compareWide_run_lit hbools (by rw [hm]; rfl)] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hC' : Ext C { st with
        acc := [Lir.Stmt.assign x (.arg (.imm (if Rt.NatCells.wideDecision c left then t else e)))].reverse
          ++ st.acc, fresh := st.fresh } := hC
    have hx : Lir.execList ρl mem ctx
        [.assign x (.arg (.imm (if Rt.NatCells.wideDecision c left then t else e)))] =
        some (ρl.insert x (if Rt.NatCells.wideDecision c left then t else e), mem) := by
      simp [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval]
    have hstar := straight_star (rest := rest) hF hH hC' ho (by simp [Lir.Stmt.isCall]) hx
    refine ⟨rfl, _, _, _, hsem, by simpa using hstar, by simp, fun y _ hyx => ?_⟩
    exact Lir.env_insert_ne _ _ (Ne.symm hyx)
  cases left with
  | false =>
    have hwa : R.wideOperand f a = false := by
      simp only [Rt.NatCells.CellTables.wideSide] at hside
      cases h : R.wideOperand f a <;> simp_all
    have hwb : R.wideOperand f b = true := by
      simp only [Rt.NatCells.CellTables.wideSide, hwa] at hside
      cases h : R.wideOperand f b <;> simp_all
    obtain ⟨ya, wa, rfl, hya⟩ := compareReadsRaw_wide_right hraw hwb
    obtain ⟨hna, hρa⟩ := rawLt ha rfl hya
    rcases wideOperand_cases hwb with ⟨yb, rfl, hyb, -, -⟩ | ⟨m, rfl, hm⟩
    · obtain ⟨wt, hwt, hrep⟩ := hb.tagged yb rfl hyb
      rw [compareWide_run_right hbools hya hwb] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hyaf := hreads ya (.inl rfl)
      obtain ⟨ρl', cl, hstar, hx, hkeep⟩ := cw_core (ctx := ctx) (rest := rest)
        (vsel := if c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb) then t else e)
        hF hH hC hl (hreads yb (.inr rfl)) hwt hrep (by
          intro ρ u hk hu hun hnb
          have hu' : u = UInt64.ofNat nb := by rw [← hun, UInt64.ofNat_toNat]
          subst hu'
          rw [Lir.Rhs.eval, Lir.Arg.eval_v, hk ya hyaf, hρa, Lir.Arg.eval_v, hu]
          rfl)
      refine ⟨rfl, ρl', if nb < 2 ^ 64 then c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb)
        else Rt.NatCells.wideDecision c false, cl, ?_, hstar, ?_, hkeep⟩
      · by_cases hnb : nb < 2 ^ 64
        · rw [ite_eq_left hnb]; exact compareOf_sem_ofNat hc hna hnb
        · rw [ite_eq_right hnb, wideDecision_right hc]; exact compare_big_right hc hna (Nat.le_of_not_lt hnb)
      · rw [hx]
        by_cases hnb : nb < 2 ^ 64 <;> simp only [hnb, ↓reduceIte]
    · have hmb := hb.lit m rfl
      subst hmb
      exact litCase _ rfl hm rfl (by
        rw [wideDecision_right hc]; exact compare_big_right hc hna hm)
  | true =>
    have hwa : R.wideOperand f a = true := by
      simp only [Rt.NatCells.CellTables.wideSide] at hside
      cases h : R.wideOperand f a <;> simp_all
    obtain ⟨yb, wb, rfl, hyb⟩ := compareReadsRaw_wide_left hraw hwa
    obtain ⟨hnb, hρb⟩ := rawLt hb rfl hyb
    rcases wideOperand_cases hwa with ⟨ya, rfl, hya, -, -⟩ | ⟨m, rfl, hm⟩
    · obtain ⟨wt, hwt, hrep⟩ := ha.tagged ya rfl hya
      rw [compareWide_run_left hbools hwa hyb] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have hybf := hreads yb (.inr rfl)
      obtain ⟨ρl', cl, hstar, hx, hkeep⟩ := cw_core (ctx := ctx) (rest := rest)
        (vsel := if c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb) then t else e)
        hF hH hC hl (hreads ya (.inl rfl)) hwt hrep (by
          intro ρ u hk hu hun hna
          have hu' : u = UInt64.ofNat na := by rw [← hun, UInt64.ofNat_toNat]
          subst hu'
          rw [Lir.Rhs.eval, Lir.Arg.eval_v, hu, Lir.Arg.eval_v, hk yb hybf, hρb]
          rfl)
      refine ⟨rfl, ρl', if na < 2 ^ 64 then c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb)
        else Rt.NatCells.wideDecision c true, cl, ?_, hstar, ?_, hkeep⟩
      · by_cases hna : na < 2 ^ 64
        · rw [ite_eq_left hna]; exact compareOf_sem_ofNat hc hna hnb
        · rw [ite_eq_right hna, wideDecision_left]; exact compare_big_left hc hnb (Nat.le_of_not_lt hna)
      · rw [hx]
        by_cases hna : na < 2 ^ 64 <;> simp only [hna, ↓reduceIte]
    · have hma := ha.lit m rfl
      subst hma
      exact litCase _ rfl hm rfl (by
        rw [wideDecision_left]; exact compare_big_left hc hnb hm)

/-- **The model's decision word.** At `Heap true` a comparison `op` whose operands hold the
naturals `na`, `nb` with `op.sem [na, nb] = some (.bool r)` leaves the heap unchanged and binds
the constructor whose word is `t` when `r` holds and `e` otherwise (`Rt.Lower.Tables.bools`). -/
theorem evalPrim_decision_word {T : Rt.Lower.Tables} (hT : BoolsOk T) {t e : Word}
    (hte : T.bools = some (t, e)) {H H' : Own.Heap true} {op : Lam.Prim} {vs : List Own.RVal}
    {na nb : Nat} {r : Bool} (hns : Own.Plain.natArgsIn H vs = some [na, nb])
    (hsem : op.sem [na, nb] = some (.bool r)) {v : Own.RVal}
    (hev : Own.Plain.evalPrim (ownTables T) H op vs = .ok (v, H'))
    (addresses : Rt.Rc.Procs.AddressMap) :
    H' = H ∧ Rt.Rc.Procs.valueWord addresses v = some (if r then t else e) := by
  simp only [Own.Plain.evalPrim, hns, hsem] at hev
  generalize hk : (if r then (ownTables T).known.boolTrue else (ownTables T).known.boolFalse) = ok
    at hev
  cases ok with
  | none => cases hev
  | some k =>
    cases h0 : Own.ctor0Of (ownTables T) k with
    | none => simp [h0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hev
    | some v0 =>
      simp only [h0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq,
        Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      have hrel := bool_rel (P := []) hT hte (b := r) (v := v0) (by
        show (match (if r then (ownTables T).known.boolTrue else (ownTables T).known.boolFalse) with
          | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
          | none => .stuck) = .ok v0
        rw [hk]
        show Sem.Result.ofOption (Own.ctor0Of (ownTables T) k) = .ok v0
        rw [h0]; rfl)
      refine ⟨rfl, ?_⟩
      unfold Own.ctor0Of at h0
      split at h0
      · split at h0
        · cases h0
          rename_i info _ hfl
          obtain ⟨hw, hcok, hz⟩ := hrel
          have arity : info.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using hz
          simp [Rt.Rc.Procs.valueWord, arity, hcok.tag, hw]
        · cases h0
      · cases h0

/-! ## The fused form: `fusedWideRaw` -/

/-- What the lowering of a `Bool` switch's edges (`Option.mapM (edgeRaw f R src)`) does to the
lowering state: it grows it, keeps the open block (its label, parameters and statements) and the
labels' bounds, and places new blocks only at labels it allocates. This is the cells instance of
the edge facts the plain lowering's proofs use (`dflt_run`); it is a premise here, owed by the
lowering's shared skeleton. -/
def EdgeMono (f : Fir.FunId) (R : Rt.NatCells.CellTables) (src : Nat) : Prop :=
  ∀ (o : Option Cfg.Edge) (s s' : St) (r : Option PEdge),
    (o.mapM (Rt.NatCells.edgeRaw f R src)).run s = .ok (r, s') → Labels s →
    Grows s s' ∧ Labels s' ∧ s'.cur = s.cur ∧ s'.acc = s.acc ∧ s'.params = s.params ∧
      (Open s → Open s') ∧ ∀ {j : Nat} {b : PBlock}, s'.done.get? j = some b →
        s.done.get? j = some b ∨ s.next ≤ j

/-- The edges of a fused `Bool` switch, as the lowering produced them: the `true` edge's lowering
run from some state, then the `false` edge's from the state it left. -/
def EdgesRan (f : Fir.FunId) (R : Rt.NatCells.CellTables) (src : Nat)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) (te fe : Option PEdge) : Prop :=
  ∃ s1 s2 s3, ((boolEdge alts d R.base.known.boolTrue).mapM (Rt.NatCells.edgeRaw f R src)).run s1 =
      .ok (te, s2) ∧
    ((boolEdge alts d R.base.known.boolFalse).mapM (Rt.NatCells.edgeRaw f R src)).run s2 =
      .ok (fe, s3)

/-- A run reaching an edge, preceded by a run of the machine. -/
theorem ReachesEdge.pre {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {mem : X86.Memory}
    {ctx : Word} {rest : List Lir.Frame} {low low' : Nat} {s s0 : Lir.State} {le : Lir.Edge}
    {ρl : Lir.Env} {c0 : Nat} (h0 : Sem.Star (Lir.semStep lp) s0 c0 s) (hlow : low' ≤ low)
    (h : ReachesEdge lp fn F mem ctx rest low s le ρl) :
    ReachesEdge lp fn F mem ctx rest low' s0 le ρl := by
  obtain ⟨c, L, pos, hL, hstar, hstep⟩ := h
  exact ⟨c0 + c, L, pos, Nat.le_trans hlow hL, h0.trans hstar, hstep⟩

/-- `put l b` on the state `s`. -/
def putSt (s : St) (l : Nat) (b : PBlock) : St := { s with done := s.done.insert l b }

/-- **`fusedWideRaw` on a wide register, the code**: the wide register `yw` holds the word of `n`.
Below `2^64` the run reaches the fused branch (`fusedClose` on `la`, `la'`), whose condition then
holds as `rsmall`; from `2^64` on it reaches the cold block of the decision `dec`. Either way it
reaches the edge `decidedTerm` takes on that decision. -/
theorem fw_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {src : Nat} (hem : EdgeMono f R src)
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {st s3 s4 st' : St} {yw : VReg} {c : Lir.Cond} {la la' : Lir.Arg} {dec rsmall : Bool}
    {te fe : Option PEdge}
    (hte : ((boolEdge alts d R.base.known.boolTrue).mapM (Rt.NatCells.edgeRaw f R src)).run
      (untagToSt { st with next := st.next + 1 } yw st.next) = .ok (te, s3))
    (hfe : ((boolEdge alts d R.base.known.boolFalse).mapM (Rt.NatCells.edgeRaw f R src)).run s3 =
      .ok (fe, s4))
    (hfc : (fusedClose c la la' te fe).run (putSt s4 st.next
      ({ term := Rt.NatCells.decidedTerm dec te fe, cold := true } : PBlock)) = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hyw : yw < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[yw]? = some wt) (hrep : NatRep mem n wt)
    (hcmp : ∀ (ρ : Lir.Env) (u : Word), (∀ y, y < st.fresh → ρ[y]? = ρl[y]?) →
      ρ[st.fresh]? = some u → u.toNat = n → n < 2 ^ 64 →
      ∃ va vb, la.eval ρ = some va ∧ la'.eval ρ = some vb ∧ c.holds .w64 va vb = rsmall) :
    ∃ ρl', (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      ∀ p, Rt.NatCells.decidedTerm (if n < 2 ^ 64 then rsmall else dec) te fe = .jump p →
        ∃ le, resolveEdge f off starts p = .ok le ∧
          ReachesEdge lp fn F mem ctx rest (off + st.cur)
            (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' := by
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  let s1 : St := { st with next := st.next + 1 }
  let s2 := untagToSt s1 yw st.next
  have hl1 : Labels s1 := ⟨by show st.cur < st.next + 1; omega,
    fun hj => Nat.lt_succ_of_lt (hdone hj)⟩
  have hl2 : Labels s2 := by
    refine ⟨by show st.next + 1 + 3 < st.next + 1 + 4; omega, ?_⟩
    intro j b hj
    show j < st.next + 1 + 4
    simp only [s2, s1, untagToSt, NatMap.get?_insert] at hj
    repeat' split at hj
    all_goals first | omega | (have := hdone hj; omega)
  have ho2 : Open s2 := by
    show s2.done.get? (st.next + 1 + 3) = none
    simp only [s2, s1, untagToSt, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 1 + 3) with
    | none => rfl
    | some b => have := hdone h; omega
  have hbig2 : s2.done.get? st.next = none := by
    simp only [s2, s1, untagToSt, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega
  obtain ⟨hg3, hl3, hc3, ha3, hp3, ho3, hnew3⟩ := hem _ _ _ _ hte hl2
  obtain ⟨hg4, hl4, hc4, ha4, hp4, ho4, hnew4⟩ := hem _ _ _ _ hfe hl3
  have hbig4 : s4.done.get? st.next = none := by
    cases h4 : s4.done.get? st.next with
    | none => rfl
    | some b =>
      rcases hnew4 h4 with h3 | h3
      · rcases hnew3 h3 with h2 | h2
        · rw [hbig2] at h2; cases h2
        · exact absurd h2 (by show ¬ (st.next + 1 + 4 ≤ st.next); omega)
      · have : s2.next ≤ s3.next := hg3.next
        exact absurd h3 (by show ¬ (s3.next ≤ st.next); simp only [s2, s1, untagToSt] at this; omega)
  let s5 : St := putSt s4 st.next
    ({ term := Rt.NatCells.decidedTerm dec te fe, cold := true } : PBlock)
  have hcur4 : s4.cur = st.next + 1 + 3 := hc4.trans hc3
  have ho5 : Open s5 := by
    show (s4.done.insert st.next _).get? s4.cur = none
    rw [NatMap.get?_insert, ite_eq_right (by omega)]
    exact ho4 (ho3 ho2)
  have hg45 : Grows s4 s5 := {
    next := Nat.le_refl _
    fresh := Nat.le_refl _
    done := by
      intro j b hj
      show (s4.done.insert st.next _).get? j = some b
      rw [NatMap.get?_insert, ite_eq_right]
      · exact hj
      · intro hjn; subst hjn; rw [hbig4] at hj; cases hj
    cur := fun _ => .inl ⟨rfl, ho5, rfl, List.prefix_refl _⟩ }
  obtain ⟨t, rfl, hbr, hjt, hjf⟩ := fusedClose_run hfc
  have hg5F : Grows s5 (closeSt s5 t) := grows_close ho5 t
  have hC2 : Ext C s2 := (hg3.trans (hg4.trans (hg45.trans hg5F))).ext hC
  have hbigC : C[st.next]? = some { term := Rt.NatCells.decidedTerm dec te fe, cold := true } := by
    refine hC.done ?_
    show ((s5.done.insert s5.cur _).get? st.next) = _
    rw [NatMap.get?_insert, ite_eq_right (by show ¬ (st.next = s4.cur); omega)]
    show (s4.done.insert st.next _).get? st.next = _
    rw [NatMap.get?_insert, ite_eq_left rfl]
  have hspec := untagW_w64_to_star (ctx := ctx) (rest := rest) hF hH
    (untagW_w64_to_run s1 yw st.next) hC2 hl1 hyw ⟨_, hbigC, rfl⟩ ht hrep
  by_cases hn : n < 2 ^ 64
  · obtain ⟨ρ1, u, hstar, hkeep, hu, hun, -⟩ := hspec.1 hn
    obtain ⟨va, vb, hva, hvb, hholds⟩ := hcmp ρ1 u hkeep hu hun hn
    refine ⟨ρ1, hkeep, fun p hp => ?_⟩
    simp only [hn, ↓reduceIte] at hp
    have hstar5 : Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + s5.cur) s5.acc.length ρ1 rest) := by
      have : s5.acc = [] := ha4.trans ha3
      rw [this, show s5.cur = s4.cur from rfl, hcur4]
      exact hstar
    have hlow : off + st.cur ≤ off + s5.cur := by
      show off + st.cur ≤ off + s4.cur; omega
    cases hte' : te with
    | none =>
      cases hfe' : fe with
      | none => rw [hte', hfe'] at hp; cases hp
      | some pf =>
        rw [hte', hfe'] at hp
        simp only [Rt.NatCells.decidedTerm, PTerm.jump.injEq] at hp
        subst hp
        have := hjf _ hte' hfe'
        subst this
        obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH
          (Grows.refl _) hC ρ1
        exact ⟨le, hle, ReachesEdge.pre hstar5 hlow hr⟩
    | some pt =>
      cases hfe' : fe with
      | none =>
        rw [hte', hfe'] at hp
        simp only [Rt.NatCells.decidedTerm, PTerm.jump.injEq] at hp
        subst hp
        have := hjt _ hte' hfe'
        subst this
        obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH
          (Grows.refl _) hC ρ1
        exact ⟨le, hle, ReachesEdge.pre hstar5 hlow hr⟩
      | some pf =>
        rw [hte', hfe'] at hp
        simp only [Rt.NatCells.decidedTerm, PTerm.jump.injEq] at hp
        have := hbr pt pf hte' hfe'
        subst this
        obtain ⟨lt, lf, hlt, hlf, hr⟩ := closed_br (mem := mem) (ctx := ctx) (rest := rest) hF hH
          (Grows.refl _) hC hva hvb
        rw [hholds] at hr
        cases rsmall with
        | true =>
          simp only [↓reduceIte] at hp hr
          subst hp
          exact ⟨lt, hlt, ReachesEdge.pre hstar5 hlow hr⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp hr
          subst hp
          exact ⟨lf, hlf, ReachesEdge.pre hstar5 hlow hr⟩
  · obtain ⟨ρ1, c1, hstar, hkeep⟩ := hspec.2 (Nat.le_of_not_lt hn)
    refine ⟨ρ1, hkeep, fun p hp => ?_⟩
    simp only [hn, ↓reduceIte] at hp
    obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH hbigC
    rw [hp] at hterm
    simp only [resolveTerm, bind, Except.bind] at hterm
    cases hle : resolveEdge f off starts p with
    | error err => rw [hle] at hterm; cases hterm
    | ok le =>
      rw [hle] at hterm
      simp only [pure, Except.pure, Except.ok.injEq] at hterm
      have hr := reachesEdge_jump (mem := mem) (ctx := ctx) (rest := rest) (ρl := ρ1) hF hlb
        hterm.symm
      have hsz : lb.body.size = 0 := by rw [← Array.length_toList, hbody]; rfl
      rw [hsz] at hr
      exact ⟨le, rfl, ReachesEdge.pre hstar (by omega) hr⟩

/-- The run of `fusedWideRaw` on a wide register: the label of the cold block, the two operands
read raw, the edges, the cold block placed and the fused branch. -/
theorem fusedWideRaw_run_reg {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {c : Lir.Cond} {a a' : Fir.Arg} {left : Bool} {alts : List (Key.CtorKey × Cfg.Edge)}
    {d : Option Cfg.Edge} {st st' : St} {yw : VReg} {la la' : Lir.Arg}
    (hlit : Rt.NatCells.isLit (if left then a else a') = false)
    (hla : ∀ s, (Rt.NatCells.toRawOr f R st.next a).run s =
      if left then .ok (some (.v s.fresh), untagToSt s yw st.next) else .ok (some la, s))
    (hla' : ∀ s, (Rt.NatCells.toRawOr f R st.next a').run s =
      if left then .ok (some la', s) else .ok (some (.v s.fresh), untagToSt s yw st.next))
    (hlav : left = true → la = .v st.fresh) (hla'v : left = false → la' = .v st.fresh)
    (hrun : (Rt.NatCells.fusedWideRaw f R src c a a' left alts d).run st = .ok ((), st')) :
    ∃ te fe s3 s4,
      ((boolEdge alts d R.base.known.boolTrue).mapM (Rt.NatCells.edgeRaw f R src)).run
        (untagToSt { st with next := st.next + 1 } yw st.next) = .ok (te, s3) ∧
      ((boolEdge alts d R.base.known.boolFalse).mapM (Rt.NatCells.edgeRaw f R src)).run s3 =
        .ok (fe, s4) ∧
      (fusedClose c la la' te fe).run (putSt s4 st.next
        ({ term := Rt.NatCells.decidedTerm (Rt.NatCells.wideDecision c left) te fe,
           cold := true } : PBlock)) = .ok ((), st') := by
  unfold Rt.NatCells.fusedWideRaw at hrun
  simp only [hlit, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨big, s1, h1, h2⟩ := run_bind hrun
  rw [newLabel_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨o1, s2, h3, h4⟩ := run_bind h2
  obtain ⟨o2, s3', h5, h6⟩ := run_bind h4
  cases left with
  | true =>
    rw [hla] at h3
    simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rw [hla'] at h5
    simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    have hv := hlav rfl
    subst hv
    obtain ⟨te, s4, h7, h8⟩ := run_bind h6
    obtain ⟨fe, s5, h9, h10⟩ := run_bind h8
    obtain ⟨u, s6, h11, h12⟩ := run_bind h10
    simp only [put, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
    obtain ⟨-, rfl⟩ := h11
    exact ⟨te, fe, s4, s5, h7, h9, h12⟩
  | false =>
    rw [hla] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rw [hla'] at h5
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    have hv := hla'v rfl
    subst hv
    obtain ⟨te, s4, h7, h8⟩ := run_bind h6
    obtain ⟨fe, s5, h9, h10⟩ := run_bind h8
    obtain ⟨u, s6, h11, h12⟩ := run_bind h10
    simp only [put, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h11
    obtain ⟨-, rfl⟩ := h11
    exact ⟨te, fe, s4, s5, h7, h9, h12⟩

theorem fusedWideRaw_run_lit {f : Fir.FunId} {R : Rt.NatCells.CellTables} {src : Nat}
    {c : Lir.Cond} {a a' : Fir.Arg} {left : Bool} {alts : List (Key.CtorKey × Cfg.Edge)}
    {d : Option Cfg.Edge} {st st' : St}
    (hlit : Rt.NatCells.isLit (if left then a else a') = true)
    (hrun : (Rt.NatCells.fusedWideRaw f R src c a a' left alts d).run st = .ok ((), st')) :
    ∃ te fe s3 s4,
      ((boolEdge alts d R.base.known.boolTrue).mapM (Rt.NatCells.edgeRaw f R src)).run st =
        .ok (te, s3) ∧
      ((boolEdge alts d R.base.known.boolFalse).mapM (Rt.NatCells.edgeRaw f R src)).run s3 =
        .ok (fe, s4) ∧
      st' = closeSt s4 (Rt.NatCells.decidedTerm (Rt.NatCells.wideDecision c left) te fe) := by
  unfold Rt.NatCells.fusedWideRaw at hrun
  simp only [hlit, ↓reduceIte] at hrun
  obtain ⟨te, s3, h1, h2⟩ := run_bind hrun
  obtain ⟨fe, s4, h3, h4⟩ := run_bind h2
  rw [close_run] at h4
  simp only [Except.ok.injEq, Prod.mk.injEq] at h4
  exact ⟨te, fe, s3, s4, h1, h3, h4.2.symm⟩

/-- **The fused form of a comparison with a wide operand** (`Rt.NatCells.fusedWideRaw`, the
comparison `op` lowered to `c`, switched on by `alts`/`d`): with operands denoting `na`, `nb`
(`RawOperand`), the run reaches the edge the fused branch takes on the model's decision `r`
(`decidedTerm r te fe`, of the edges `te`, `fe` the lowering made for the `Bool` alternatives).
The three cases are as in `compareWide_star`. Never stops; the memory is unchanged and every
register below `st.fresh` keeps its value at the branch. -/
theorem fusedWideRaw_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {src : Nat} (hem : EdgeMono f R src)
    {c : Lir.Cond} {op : Lam.Prim} {a b : Fir.Arg} {left : Bool}
    {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge} {st st' : St}
    (hc : Rt.Lower.compareOf op = some c) (hraw : R.rawCompare f a b = true)
    (hside : R.wideSide f a b = some left)
    (hrun : (Rt.NatCells.fusedWideRaw f R src c a b left alts d).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st)
    (hreads : ∀ y, (a = .var y ∨ b = .var y) → y < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {na nb : Nat}
    (ha : RawOperand f R mem ρl a na) (hb : RawOperand f R mem ρl b nb) :
    ∃ ρl' r, op.sem [na, nb] = some (.bool r) ∧ (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      ∃ te fe, EdgesRan f R src alts d te fe ∧
        ∀ p, Rt.NatCells.decidedTerm r te fe = .jump p →
          ∃ le, resolveEdge f off starts p = .ok le ∧
            ReachesEdge lp fn F mem ctx rest (off + st.cur)
              (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' := by
  have rawLt : ∀ {arg : Fir.Arg} {n : Nat} {y : VReg} {w : Src.Width},
      RawOperand f R mem ρl arg n → arg = .var y → R.varWidth f y = some w →
      n < 2 ^ 64 ∧ ρl[y]? = some (UInt64.ofNat n) := by
    intro arg n y w hop hy hw
    obtain ⟨hlt, hreg⟩ := hop.raw y w hy hw
    exact ⟨Nat.lt_of_lt_of_le hlt
      (IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW.width_size_le_u64 w), hreg⟩
  have litCase : (Rt.NatCells.isLit (if left then a else b) = true) →
      op.sem [na, nb] = some (.bool (Rt.NatCells.wideDecision c left)) →
      ∃ ρl' r, op.sem [na, nb] = some (.bool r) ∧ (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
        ∃ te fe, EdgesRan f R src alts d te fe ∧
          ∀ p, Rt.NatCells.decidedTerm r te fe = .jump p →
            ∃ le, resolveEdge f off starts p = .ok le ∧
              ReachesEdge lp fn F mem ctx rest (off + st.cur)
                (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) le ρl' := by
    intro hlit hsem
    obtain ⟨te, fe, s3, s4, h1, h2, rfl⟩ := fusedWideRaw_run_lit hlit hrun
    obtain ⟨-, hl3, hc3, ha3, -, ho3, -⟩ := hem _ _ _ _ h1 hl
    obtain ⟨-, -, hc4, ha4, -, -, -⟩ := hem _ _ _ _ h2 hl3
    refine ⟨ρl, _, hsem, fun _ _ => rfl, te, fe, ⟨_, _, _, h1, h2⟩, fun p hp => ?_⟩
    rw [hp] at hC
    obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH
      (Grows.refl _) hC ρl
    rw [hc4, hc3, ha4, ha3] at hr
    exact ⟨le, hle, hr⟩
  cases left with
  | false =>
    have hwa : R.wideOperand f a = false := by
      simp only [Rt.NatCells.CellTables.wideSide] at hside
      cases h : R.wideOperand f a <;> simp_all
    have hwb : R.wideOperand f b = true := by
      simp only [Rt.NatCells.CellTables.wideSide, hwa] at hside
      cases h : R.wideOperand f b <;> simp_all
    obtain ⟨ya, wa, rfl, hya⟩ := compareReadsRaw_wide_right hraw hwb
    obtain ⟨hna, hρa⟩ := rawLt ha rfl hya
    rcases wideOperand_cases hwb with ⟨yb, rfl, hyb, -, -⟩ | ⟨m, rfl, hm⟩
    · obtain ⟨wt, hwt, hrep⟩ := hb.tagged yb rfl hyb
      obtain ⟨te, fe, s3, s4, h1, h2, h3⟩ := fusedWideRaw_run_reg (yw := yb) (la := .v ya)
        (la' := .v st.fresh) (by rfl)
        (fun s => by simpa using toRawOr_raw_run hya s)
        (fun s => by simpa using toRawOr_wide_run hwb s)
        (by simp) (fun _ => rfl) hrun
      have hyaf := hreads ya (.inl rfl)
      obtain ⟨ρl', hkeep, hreach⟩ := fw_core (ctx := ctx) (rest := rest)
        (rsmall := c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb))
        hF hH hem h1 h2 h3 hC hl (hreads yb (.inr rfl)) hwt hrep (by
          intro ρ u hk hu hun _
          have hu' : u = UInt64.ofNat nb := by rw [← hun, UInt64.ofNat_toNat]
          subst hu'
          exact ⟨_, _, by rw [Lir.Arg.eval_v, hk ya hyaf, hρa], by rw [Lir.Arg.eval_v, hu], rfl⟩)
      refine ⟨ρl', if nb < 2 ^ 64 then c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb)
        else Rt.NatCells.wideDecision c false, ?_, hkeep, te, fe, ⟨_, _, _, h1, h2⟩, hreach⟩
      by_cases hnb : nb < 2 ^ 64
      · rw [ite_eq_left hnb]; exact compareOf_sem_ofNat hc hna hnb
      · rw [ite_eq_right hnb, wideDecision_right hc]
        exact compare_big_right hc hna (Nat.le_of_not_lt hnb)
    · have hmb := hb.lit m rfl
      subst hmb
      exact litCase rfl (by rw [wideDecision_right hc]; exact compare_big_right hc hna hm)
  | true =>
    have hwa : R.wideOperand f a = true := by
      simp only [Rt.NatCells.CellTables.wideSide] at hside
      cases h : R.wideOperand f a <;> simp_all
    obtain ⟨yb, wb, rfl, hyb⟩ := compareReadsRaw_wide_left hraw hwa
    obtain ⟨hnb, hρb⟩ := rawLt hb rfl hyb
    rcases wideOperand_cases hwa with ⟨ya, rfl, hya, -, -⟩ | ⟨m, rfl, hm⟩
    · obtain ⟨wt, hwt, hrep⟩ := ha.tagged ya rfl hya
      obtain ⟨te, fe, s3, s4, h1, h2, h3⟩ := fusedWideRaw_run_reg (yw := ya)
        (la := .v st.fresh) (la' := .v yb) (by rfl)
        (fun s => by simpa using toRawOr_wide_run hwa s)
        (fun s => by simpa using toRawOr_raw_run hyb s)
        (fun _ => rfl) (by simp) hrun
      have hybf := hreads yb (.inr rfl)
      obtain ⟨ρl', hkeep, hreach⟩ := fw_core (ctx := ctx) (rest := rest)
        (rsmall := c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb))
        hF hH hem h1 h2 h3 hC hl (hreads ya (.inl rfl)) hwt hrep (by
          intro ρ u hk hu hun _
          have hu' : u = UInt64.ofNat na := by rw [← hun, UInt64.ofNat_toNat]
          subst hu'
          exact ⟨_, _, by rw [Lir.Arg.eval_v, hu], by rw [Lir.Arg.eval_v, hk yb hybf, hρb], rfl⟩)
      refine ⟨ρl', if na < 2 ^ 64 then c.holds .w64 (UInt64.ofNat na) (UInt64.ofNat nb)
        else Rt.NatCells.wideDecision c true, ?_, hkeep, te, fe, ⟨_, _, _, h1, h2⟩, hreach⟩
      by_cases hna : na < 2 ^ 64
      · rw [ite_eq_left hna]; exact compareOf_sem_ofNat hc hna hnb
      · rw [ite_eq_right hna, wideDecision_left]
        exact compare_big_left hc hnb (Nat.le_of_not_lt hna)
    · have hma := ha.lit m rfl
      subst hma
      exact litCase rfl (by rw [wideDecision_left]; exact compare_big_left hc hnb hm)

end IxCC.Cfg.Rc.Proof.Array.Cells
