import IxCC.Cfg.Rc.Proof.Array.CellsValue

/-! # Code of the cell layout's tag test and untagging (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.tagTest` (the conjunction of the operands' low bits branches to the
slow path when one operand is a cell address) and of `Rt.NatCells.untagW` (the raw word of a
tagged natural: the immediate shifted below 64 bits; at 64 bits also the one limb of a leaf cell,
and a failure for a cell from `2^64` on), on the words `NatRep` describes. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Array (elemAddr ElemKind)
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW (width_size_le_u64)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)

/-! ## Code: the tag test -/

section code

open IxCC.Rt.Lower
open IxCC.Src (NatMap)

theorem and_one_cases (w : Word) : w &&& 1 = 0 ∨ w &&& 1 = 1 := by
  have h : (w &&& 1).toNat = w.toNat % 2 := by
    rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h0 | h1
  · exact .inl (UInt64.toNat_inj.mp (by rw [h, h0]; rfl))
  · exact .inr (UInt64.toNat_inj.mp (by rw [h, h1]; rfl))

theorem and_and_one (a b : Word) : (a &&& b) &&& 1 = (a &&& 1) &&& (b &&& 1) := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_and, Nat.testBit_and]
  cases (a.toNat.testBit i) <;> cases (b.toNat.testBit i) <;>
    cases ((1 : Word).toNat.testBit i) <;> rfl

theorem and_odd_iff (a b : Word) : (a &&& b) &&& 1 = 1 ↔ a &&& 1 = 1 ∧ b &&& 1 = 1 := by
  rw [and_and_one]
  rcases and_one_cases a with ha | ha <;> rcases and_one_cases b with hb | hb <;>
    rw [ha, hb] <;> decide

theorem foldl_and_odd_iff : ∀ (ws : List Word) (a : Word),
    (ws.foldl (· &&& ·) a) &&& 1 = 1 ↔ a &&& 1 = 1 ∧ ∀ w ∈ ws, w &&& 1 = 1
  | [], a => by simp
  | w :: ws, a => by
    rw [List.foldl_cons, foldl_and_odd_iff ws, and_odd_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- A block of the final chunk at the Lir function's matching label. -/
theorem blockAt {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {j : Nat} {b : PBlock} (hb : C[j]? = some b) :
    ∃ lb, F.blocks[off + j]? = some lb ∧ lb.params = b.params ∧ lb.body.toList = b.body ∧
      resolveTerm f off starts b.term = .ok lb.term := by
  obtain ⟨lb, hres, hF⟩ := hH hb
  obtain ⟨hp, hbody, ht⟩ := resolveBlock_ok hres
  exact ⟨lb, hF, hp, hbody, ht⟩

theorem evalArgs_temp {sup : Nat} : ∀ {as : List Lir.Arg}, (∀ a ∈ as, ArgReads sup a) →
    ∀ {ρl : Lir.Env} {t : Nat}, sup ≤ t → ∀ (u : Word),
      Lir.evalArgs (ρl.insert t u) as = Lir.evalArgs ρl as
  | [], _, _, _, _, _ => rfl
  | a :: as, h, ρl, t, ht, u => by
    simp only [Lir.evalArgs_cons, arg_eval_temp (h a (List.mem_cons_self ..)) ht u,
      evalArgs_temp (fun b hb => h b (List.mem_cons_of_mem _ hb)) ht u]

/-- The `and` chain of the tag test: `rest.length` straight-line statements leaving the
conjunction of the words in `t`. -/
theorem andFold_run : ∀ (rest : List Lir.Arg) (a : Lir.Arg) (st : St), ∃ ss t,
    (rest.foldlM (fun acc b => bin .and acc b) a).run st =
      .ok (t, { st with acc := ss.reverse ++ st.acc, fresh := st.fresh + rest.length }) ∧
    (∀ s ∈ ss, s.isCall = false) ∧
    ∀ {ρl : Lir.Env} {mem : Memory} {ctx : Word} {wa : Word} {ws : List Word},
      a.eval ρl = some wa → Lir.evalArgs ρl rest = some ws →
      (∀ b ∈ a :: rest, ArgReads st.fresh b) →
      ∃ ρl', Lir.execList ρl mem ctx ss = some (ρl', mem) ∧
        (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ t.eval ρl' = some (ws.foldl (· &&& ·) wa)
  | [], a, st => by
    refine ⟨[], a, rfl, by simp, ?_⟩
    intro ρl mem ctx wa ws ha hws _
    simp only [Lir.evalArgs_nil, Option.some.injEq] at hws
    subst hws
    exact ⟨ρl, rfl, fun _ _ => rfl, ha⟩
  | b :: rest, a, st => by
    obtain ⟨ss, t, hrun, hnc, hsem⟩ := andFold_run rest (.v st.fresh)
      { st with fresh := st.fresh + 1, acc := .assign st.fresh (.bin .and .w64 a b) :: st.acc }
    refine ⟨.assign st.fresh (.bin .and .w64 a b) :: ss, t, ?_, ?_, ?_⟩
    · rw [List.foldlM_cons]
      refine run_bind_of (bin_run st .and a b) ?_
      rw [hrun]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
        Nat.add_assoc, Nat.add_comm 1]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rfl
      · exact hnc s hs
    · intro ρl mem ctx wa ws ha hws hreads
      simp only [Lir.evalArgs_cons] at hws
      cases hb : b.eval ρl with
      | none => simp [hb] at hws
      | some wb =>
        cases hws' : Lir.evalArgs ρl rest with
        | none => simp [hb, hws'] at hws
        | some ws' =>
          simp only [hb, hws', Option.bind_some, Option.some.injEq,
            bind, pure] at hws
          subst hws
          have hrd : ∀ c ∈ rest, ArgReads st.fresh c := fun c hc =>
            hreads c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
          have hws1 : Lir.evalArgs (ρl.insert st.fresh (wa &&& wb)) rest = some ws' := by
            rw [← hws']; exact evalArgs_temp hrd (Nat.le_refl _) _
          obtain ⟨ρl', hx, hkeep, ht⟩ := hsem (ρl := ρl.insert st.fresh (wa &&& wb)) (mem := mem)
            (ctx := ctx) (wa := wa &&& wb) (by simp) hws1 (by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · intro y hy; cases hy; exact Nat.lt_succ_self _
              · intro y hy; exact Nat.lt_succ_of_lt (hrd c hc y hy))
          refine ⟨ρl', ?_, fun y hy => ?_, ht⟩
          · simp only [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, ha, hb, Lir.BinOp.eval,
              truncate_w64, bind, Option.bind]
            exact hx
          · rw [hkeep y (Nat.lt_succ_of_lt hy)]
            exact Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)

/-- **The tag test** of `ts` (`Rt.NatCells.tagTest`): no clock step, the memory unchanged and the
registers below `st.fresh` kept. If every word is odd it continues where the lowering continues
(the fast block); if one is even it reaches `slow`. -/
theorem tagTest_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {ts : List Lir.Arg} {slow : Nat}
    (hrun : (Rt.NatCells.tagTest ts slow).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hslow : st.cur < slow) (hslowC : ∃ b, C[slow]? = some b ∧ b.params = [])
    (hts : ∀ a ∈ ts, ArgReads st.fresh a)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {ws : List Word}
    (hws : Lir.evalArgs ρl ts = some ws) :
    ∃ ρl', (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧
      ((∀ w ∈ ws, w &&& 1 = 1) →
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest)) ∧
      ((∃ w ∈ ws, w &&& 1 = 0) →
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
          (Lir.atState mem ctx fn (off + slow) 0 ρl' rest)) := by
  cases ts with
  | nil =>
    have hst : st' = st := by
      simp only [Rt.NatCells.tagTest, StateT.run, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at hrun
      exact hrun.2.symm
    subst hst
    simp only [Lir.evalArgs_nil, Option.some.injEq] at hws
    subst hws
    refine ⟨ρl, fun _ _ => rfl, fun _ => Sem.Star.refl _, ?_⟩
    rintro ⟨w, hw, _⟩
    cases hw
  | cons a as =>
    simp only [Rt.NatCells.tagTest] at hrun
    obtain ⟨t, s₁, h1, hrest⟩ := run_bind hrun
    obtain ⟨ss, t', hfold, hnc, hsem⟩ := andFold_run as a st
    rw [hfold] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have htail : ∀ s : St,
        (do
          let fast ← newLabel
          close (.br .tz t' (.imm 1) (loc slow) (loc fast))
          openAt fast : M Unit).run s =
        .ok ((), { s with
          done := s.done.insert s.cur
            { params := s.params, body := s.acc.reverse,
              term := .br .tz t' (.imm 1) (loc slow) (loc s.next) },
          cur := s.next, params := [], acc := [], next := s.next + 1 }) := fun _ => rfl
    rw [htail] at hrest
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrest
    subst hrest
    have hcur := hl.cur
    -- the closed block
    obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (by
      simp only [NatMap.get?_insert, ↓reduceIte]; try rfl))
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    simp only [List.reverse_append, List.reverse_reverse] at hbody
    -- the fast block
    obtain ⟨fb, hfb, hfbp, -⟩ := hC.cur (by
      simp only [Open, NatMap.get?_insert]
      repeat rw [ite_eq_right (by omega)]
      cases h : st.done.get? st.next with
      | none => rfl
      | some b => have := hl.done h; omega)
    obtain ⟨flb, hflb, hflbp, -, -⟩ := blockAt hH hfb
    obtain ⟨sb, hsb, hsbp⟩ := hslowC
    obtain ⟨slb, hslb, hslbp, -, -⟩ := blockAt hH hsb
    -- the operands
    simp only [Lir.evalArgs_cons] at hws
    cases ha : a.eval ρl with
    | none => simp [ha] at hws
    | some wa =>
      cases has : Lir.evalArgs ρl as with
      | none => simp [ha, has] at hws
      | some ws' =>
        simp only [ha, has, Option.bind_some, Option.some.injEq,
          bind, pure] at hws
        subst hws
        obtain ⟨ρl', hx, hkeep, ht⟩ := hsem (mem := mem) (ctx := ctx) ha has hts
        have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse)
          (post := []) hF hlb (by simpa using hbody) hnc hx
        simp only [List.length_reverse] at h1
        have hpos : st.acc.length + ss.length = lb.body.size := by
          rw [← Array.length_toList, hbody]; simp
        refine ⟨ρl', hkeep, fun hodd => ?_, fun ⟨w, hw, hev⟩ => ?_⟩
        · have hto : (ws'.foldl (· &&& ·) wa) &&& 1 = 1 :=
            (foldl_and_odd_iff ws' wa).mpr ⟨hodd wa (List.mem_cons_self ..),
              fun w hw => hodd w (List.mem_cons_of_mem _ hw)⟩
          have hz : Lir.Cond.holds .tz .w64 (ws'.foldl (· &&& ·) wa) 1 = false := by
            simp [Lir.Cond.holds, hto]
          have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl')
            (ρ' := ρl') (e := ⟨off + st.next, []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
            (by simp [hz]) rfl hflb (by simp [hflbp, hfbp, Lir.bindParams])
          have hfwd : decide (off + st.next ≤ off + st.cur) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hfwd] at h2
          exact h1.trans (Lir.star_of_step h2)
        · have hnot : ¬ ((ws'.foldl (· &&& ·) wa) &&& 1 = 1) := by
            rw [foldl_and_odd_iff]
            rintro ⟨h0, hall⟩
            rcases List.mem_cons.mp hw with rfl | hw
            · rw [h0] at hev; cases hev
            · rw [hall w hw] at hev; cases hev
          have hto : (ws'.foldl (· &&& ·) wa) &&& 1 = 0 :=
            (and_one_cases _).resolve_right hnot
          have hz : Lir.Cond.holds .tz .w64 (ws'.foldl (· &&& ·) wa) 1 = true := by
            simp [Lir.Cond.holds, hto]
          have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl')
            (ρ' := ρl') (e := ⟨off + slow, []⟩) (vals := []) hF hlb hpos hterm.symm ht rfl
            (by simp [hz]) rfl hslb (by simp [hslbp, hsbp, Lir.bindParams])
          have hfwd : decide (off + slow ≤ off + st.cur) = false := by
            simp only [decide_eq_false_iff_not]; omega
          rw [hfwd] at h2
          exact h1.trans (Lir.star_of_step h2)

end code

/-! ## Code: untagging a tagged natural -/

section untag

open IxCC.Rt.Lower
open IxCC.Src (NatMap)

theorem toNat_singleton (l : Word) : IxCC.NatLib.toNat #[l] = l.toNat := by
  simp [IxCC.NatLib.toNat, IxCC.NatLib.toNatPrefix, IxCC.NatLib.getLimb]

/-- A canonical cell of a natural below `2^64` has one limb, and that limb is the natural. -/
theorem NatCellView.one_limb {mem : Memory} {addr : Word} {limbs : List Word} {n : Nat}
    (h : NatCellView mem addr limbs n) (hn : n < 2 ^ 64) :
    ∃ l, limbs = [l] ∧ l.toNat = n := by
  have hlt := IxCC.NatLib.toNat_lt limbs.toArray
  have hge := h.ge
  rw [h.val, List.size_toArray] at hlt
  unfold Own.natCellMin at hge
  match limbs, h, hlt with
  | [], _, hlt => simp at hlt; omega
  | [l], h, _ => exact ⟨l, rfl, by rw [← h.val, toNat_singleton]⟩
  | a :: b :: rest, h, _ =>
    have htop := IxCC.NatLib.toNat_ge_top _ h.wf (by simp)
    rw [h.val] at htop
    simp only [List.size_toArray, List.length_cons] at htop
    have : (2 ^ 64) ^ 1 ≤ (2 ^ 64) ^ (rest.length + 1 + 1 - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- A canonical cell of one limb holds a natural below `2^64`. -/
theorem NatCellView.lt_of_one {mem : Memory} {addr : Word} {l : Word} {n : Nat}
    (h : NatCellView mem addr [l] n) : n < 2 ^ 64 := by
  rw [← h.val, toNat_singleton]
  exact UInt64.toNat_lt _

theorem holds_tz_odd {x : Word} (hx : x &&& 1 = 1) : Lir.Cond.holds .tz .w64 x 1 = false := by
  simp [Lir.Cond.holds, hx]

theorem holds_tz_even {x : Word} (hx : x &&& 1 = 0) : Lir.Cond.holds .tz .w64 x 1 = true := by
  simp [Lir.Cond.holds, hx]

theorem holds_ne_one {x : Word} (hx : x ≠ 1) : Lir.Cond.holds .ne .w64 x 1 = true := by
  simp [Lir.Cond.holds, hx]

theorem holds_ne_self : Lir.Cond.holds .ne .w64 1 1 = false := by decide

theorem exec_shr {ρ : Lir.Env} {mem : Memory} {ctx : Word} {x t : VReg} {w : Word}
    (ht : ρ[t]? = some w) :
    Lir.execList ρ mem ctx [.assign x (.bin .shr .w64 (.v t) (.imm 1))] =
      some (ρ.insert x (w >>> 1), mem) := by
  simp [lir_eval, ht, Lir.BinOp.eval, Lir.shiftMask]

theorem dispWord_sizeOffset : Lir.dispWord (Rc.Array.arraySizeOffset : Int) = 8 := by decide

theorem dispWord_payloadOffset : Lir.dispWord (Rc.Array.arrayPayloadOffset : Int) = 24 := by
  decide

/-- **`untagW` below 64 bits** (`Rt.NatCells.untagW w t _`, `w ≠ .w64`): on the immediate of a
natural below `2^w`, one straight-line shift, no clock step, the memory unchanged; the result is
the natural's raw word. -/
theorem untagW_narrow_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {w : Src.Width} (hw : w ≠ .w64) {t : VReg} {fail : M Nat} {st st' : St} {r : Lir.Arg}
    (hrun : (Rt.NatCells.untagW w t fail).run st = .ok (r, st'))
    (hC : Ext C st') (ho : Open st)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) (hn : n < w.size) :
    ∃ ρl' u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ r.eval ρl' = some u ∧ u.toNat = n ∧
      ArgReads st'.fresh r := by
  have hlt63 : n < 2 ^ 63 := by
    have := width_size_le_u64 w
    cases w <;> simp [Src.Width.size, Src.Width.bits] at hn hw ⊢ <;> omega
  have hwt : wt = UInt64.ofNat (2 * n + 1) := by
    rcases hrep with ⟨_, h⟩ | ⟨hge, _⟩
    · exact h
    · omega
  have hnat : natWord n = some wt := by rw [hwt]; exact natWord_of_lt hlt63
  have hne : (w != .w64) = true := bne_iff_ne.mpr hw
  simp only [Rt.NatCells.untagW, hne, ↓reduceIte, bin_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hC' : Ext C { st with
      acc := [Lir.Stmt.assign st.fresh (.bin .shr .w64 (.v t) (.imm 1))].reverse ++ st.acc
      fresh := st.fresh + 1 } := hC
  have hx : Lir.execList ρl mem ctx [Lir.Stmt.assign st.fresh (.bin .shr .w64 (.v t) (.imm 1))] =
      some (ρl.insert st.fresh (wt >>> 1), mem) := by
    simp [lir_eval, ht, Lir.BinOp.eval, Lir.shiftMask]
  have hstar := straight_star (rest := rest) hF hH hC' ho (by simp [Lir.Stmt.isCall]) hx
  refine ⟨ρl.insert st.fresh (wt >>> 1), wt >>> 1, by simpa using hstar,
    fun y hy => Lir.env_insert_ne _ _ (Nat.ne_of_gt hy), by simp, untag_toNat hnat, ?_⟩
  intro y hy; cases hy; exact Nat.lt_succ_self _

/-- The lowering state after `untagW .w64 t (coldBlock (.fail res))`: the open block closed on
the tag test, the immediate, cell, one-limb and failure blocks placed, and the join open with the
result register as its parameter. -/
def untagSt (st : St) (t : VReg) (res : Sem.Resource) : St :=
  { done := ((((st.done.insert (st.next + 4) { term := .fail res, cold := true }).insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next) }).insert st.next
        { body := [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 1)]⟩ }).insert (st.next + 1)
        { body := [.assign (st.fresh + 2) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
          term := .br .ne (.v (st.fresh + 2)) (.imm 1) (loc (st.next + 4)) (loc (st.next + 2))
          cold := true }).insert (st.next + 2)
        { body := [.assign (st.fresh + 3) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 3)]⟩
          cold := true }
    cur := st.next + 3, params := [st.fresh], acc := [], next := st.next + 5,
    fresh := st.fresh + 4 }

theorem untagW_w64_run (st : St) (t : VReg) (res : Sem.Resource) :
    (Rt.NatCells.untagW .w64 t (coldBlock (.fail res))).run st =
      .ok (.v st.fresh, untagSt st t res) := by
  simp only [Rt.NatCells.untagW, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  iterate 14 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

/-- `untagSt` with any terminator `big` of the block a natural from `2^64` on reaches. -/
def untagStT (st : St) (t : VReg) (big : PTerm) : St :=
  { done := ((((st.done.insert (st.next + 4) { term := big, cold := true }).insert st.cur
        { params := st.params, body := st.acc.reverse,
          term := .br .tz (.v t) (.imm 1) (loc (st.next + 1)) (loc st.next) }).insert st.next
        { body := [.assign (st.fresh + 1) (.bin .shr .w64 (.v t) (.imm 1))]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 1)]⟩ }).insert (st.next + 1)
        { body := [.assign (st.fresh + 2) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
          term := .br .ne (.v (st.fresh + 2)) (.imm 1) (loc (st.next + 4)) (loc (st.next + 2))
          cold := true }).insert (st.next + 2)
        { body := [.assign (st.fresh + 3) (.load .w64 .zero
            { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
          term := .jump ⟨.loc (st.next + 3), [.v (st.fresh + 3)]⟩
          cold := true }
    cur := st.next + 3, params := [st.fresh], acc := [], next := st.next + 5,
    fresh := st.fresh + 4 }

theorem untagSt_eq (st : St) (t : VReg) (res : Sem.Resource) :
    untagSt st t res = untagStT st t (.fail res) :=
  rfl

theorem untagSat_run (st : St) (t : VReg) :
    (Rt.NatCells.untagSat t).run st =
      .ok (.v st.fresh,
        untagStT st t (.jump ⟨.loc (st.next + 3), [.imm Rt.NatCells.satWord]⟩)) := by
  simp only [Rt.NatCells.untagSat]
  iterate 14 (refine run_bind_of (by rfl) ?_; try dsimp only)
  rfl

/-- **The untagging blocks** (`untagStT`, whatever the terminator `big`): on the word of a natural
(an immediate or the address of a leaf cell), no clock step and the memory unchanged. Below `2^64`
they reach the join with the natural's raw word (an immediate shifted, the one limb of a cell) in
the result register `st.fresh`; from `2^64` on they reach the block of `big`. -/
theorem untagStT_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : VReg} {big : PTerm} {st : St}
    (hC : Ext C (untagStT st t big)) (hl : Labels st) (htf : t < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) :
    (n < 2 ^ 64 → ∃ ρl' u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 3)) 0 ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ (Lir.Arg.v st.fresh).eval ρl' = some u ∧
      u.toNat = n ∧ ArgReads (st.fresh + 4) (.v st.fresh)) ∧
    (2 ^ 64 ≤ n → ∃ ρl',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 4)) 0 ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?)) := by
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  -- the blocks
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (by
    simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨ib, hib, hibp, hibody, hiterm⟩ := blockAt hH (hC.done (j := st.next) (by
    simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨cb, hcb, hcbp, hcbody, hcterm⟩ := blockAt hH (hC.done (j := st.next + 1) (by
    simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨ob, hob, hobp, hobody, hoterm⟩ := blockAt hH (hC.done (j := st.next + 2) (by
    simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨fb, hfb, hfbp, -, -⟩ := blockAt hH (hC.done (j := st.next + 4) (by
    simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    simp only [Open, untagStT, NatMap.get?_insert]
    repeat rw [ite_eq_right (by omega)]
    cases h : st.done.get? (st.next + 3) with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm hiterm hcterm hoterm
  simp only at hibp hcbp hobp hibody hcbody hobody hjbp
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  -- a jump into the join
  have hjoin : ∀ {L : Nat} {B : Lir.Block} {ρ : Lir.Env} {k : Nat} (v : Word),
      F.blocks[L]? = some B → B.body.size = 1 →
      B.term = .jump ⟨off + (st.next + 3), [.v (st.fresh + k)]⟩ → ρ[st.fresh + k]? = some v →
      L < off + (st.next + 3) →
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 1 ρ rest) 0
        (Lir.atState mem ctx fn (off + (st.next + 3)) 0 (ρ.insert st.fresh v) rest) := by
    intro L B ρ k v hB hsz hjt hv hL
    have h := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ)
      (ρ' := ρ.insert st.fresh v) (vals := [v]) hF hB hsz.symm hjt (by simp [hv]) hjlb
      (by simp [hjlbp, hjbp, untagStT, Lir.bindParams])
    have hfwd : decide (off + (st.next + 3) ≤ L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [hfwd] at h
    exact Lir.star_of_step h
  constructor
  · intro hn
    rcases hrep with ⟨hlt, rfl⟩ | ⟨hge, limbs, hv⟩
    · -- an immediate
      have hnat : natWord n = some (UInt64.ofNat (2 * n + 1)) := natWord_of_lt hlt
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
      · intro y hy; cases hy; exact Nat.lt_add_of_pos_right (by decide)
    · -- a cell
      obtain ⟨l, rfl, hln⟩ := hv.one_limb hn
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
      · intro y hy; cases hy; exact Nat.lt_add_of_pos_right (by decide)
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
        (e := ⟨off + (st.next + 4), []⟩) (vals := []) hF hcb
        (by rw [← Array.length_toList, hcbody] <;> rfl) hcterm.symm (by simp) rfl
        (by rw [holds_ne_one hne] <;> rfl) rfl hfb (by simp [hfbp, Lir.bindParams])
      have hf1 : decide (off + (st.next + 1) ≤ off + st.cur) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hf1] at h1
      have hf3 : decide (off + (st.next + 4) ≤ off + (st.next + 1)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hf3] at h3
      exact ⟨_, (Lir.star_of_step h1).trans ((by simpa using h2 :
        Sem.Star _ _ 0 _).trans (Lir.star_of_step h3)),
        fun y hy =>
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ 2)))⟩

/-- **`untagW` at 64 bits** (`Rt.NatCells.untagW .w64 t (coldBlock (.fail res))`): on the word of
a natural (an immediate or the address of a leaf cell), no clock step and the memory unchanged.
Below `2^64` it reaches the join with the natural's raw word (an immediate shifted, the one limb
of a cell); from `2^64` on it fails. -/
theorem untagW_w64_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : VReg} {res : Sem.Resource} {st st' : St} {r : Lir.Arg}
    (hrun : (Rt.NatCells.untagW .w64 t (coldBlock (.fail res))).run st = .ok (r, st'))
    (hC : Ext C st') (hl : Labels st) (htf : t < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) :
    (n < 2 ^ 64 → ∃ ρl' u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ r.eval ρl' = some u ∧ u.toNat = n ∧
      ArgReads st'.fresh r) ∧
    (2 ^ 64 ≤ n → Sem.Fails (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)) := by
  rw [untagW_w64_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  have hgen := untagStT_star (ctx := ctx) (rest := rest) hF hH (big := .fail res) hC hl htf ht hrep
  refine ⟨hgen.1, fun hn => ?_⟩
  obtain ⟨ρl', hstar, -⟩ := hgen.2 hn
  obtain ⟨fb, hfb, -, hfbody, hfterm⟩ := blockAt hH (hC.done (j := st.next + 4) (by
    simp only [untagSt, NatMap.get?_insert, ↓reduceIte]
    repeat rw [ite_eq_right (by omega)]
    try rfl))
  simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at hfterm
  have h4 := Lir.fail_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 0)
    (ρ := ρl') (r := res) hF hfb (by rw [← Array.length_toList, hfbody]; rfl) hfterm.symm
  exact Lir.fails_of_star hstar h4

/-- **`untagSat`** (`Rt.NatCells.untagSat t`): on the word of a natural `n` (an immediate or the
address of a leaf cell), the memory unchanged, it reaches the join with the raw
word of `min n (2^64 - 1)`. -/
theorem untagSat_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {t : VReg} {st st' : St} {r : Lir.Arg}
    (hrun : (Rt.NatCells.untagSat t).run st = .ok (r, st'))
    (hC : Ext C st') (hl : Labels st) (htf : t < st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wt : Word} {n : Nat}
    (ht : ρl[t]? = some wt) (hrep : NatRep mem n wt) :
    ∃ c ρl' u,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ r.eval ρl' = some u ∧
      u.toNat = min n (2 ^ 64 - 1) ∧ ArgReads st'.fresh r := by
  rw [untagSat_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  have hgen := untagStT_star (ctx := ctx) (rest := rest) hF hH hC hl htf ht hrep
  by_cases hn : n < 2 ^ 64
  · obtain ⟨ρl', u, hstar, hkeep, hu, hun, hrd⟩ := hgen.1 hn
    exact ⟨0, ρl', u, hstar, hkeep, hu, by rw [hun]; omega, hrd⟩
  · obtain ⟨ρl', hstar, hkeep⟩ := hgen.2 (by omega)
    obtain ⟨fb, hfb, -, hfbody, hfterm⟩ := blockAt hH (hC.done (j := st.next + 4) (by
      simp only [untagStT, NatMap.get?_insert, ↓reduceIte]
      repeat rw [ite_eq_right (by omega)]
      try rfl))
    obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
      simp only [Open, untagStT, NatMap.get?_insert]
      repeat rw [ite_eq_right (by omega)]
      cases h : st.done.get? (st.next + 3) with
      | none => try rfl
      | some b => have := hdone h; omega)
    obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
    simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hfterm
    have h := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl')
      (ρ' := ρl'.insert st.fresh Rt.NatCells.satWord) (vals := [Rt.NatCells.satWord]) hF hfb
      (by rw [← Array.length_toList, hfbody]) hfterm.symm (by simp [Lir.evalArgs]) hjlb
      (by simp [hjlbp, hjbp, untagStT, Lir.bindParams])
    have hfwd : decide (off + (st.next + 3) ≤ off + (st.next + 4)) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [hfwd] at h
    refine ⟨_, _, Rt.NatCells.satWord, hstar.trans (Lir.star_of_step h), fun y hy => ?_,
      by simp only [Lir.Arg.eval_v, Lir.env_insert_get, ↓reduceIte], ?_, ?_⟩
    · rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]; exact hkeep y hy
    · rw [show Rt.NatCells.satWord.toNat = 2 ^ 64 - 1 from rfl]; omega
    · intro y hy; cases hy; show st.fresh < st.fresh + 4; exact Nat.lt_add_of_pos_right (by decide)

end untag

end IxCC.Cfg.Rc.Proof.Array.Cells
