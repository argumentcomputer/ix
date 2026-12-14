import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafRest
import IxCC.Cfg.Rc.Proof.Array.CellsGuardedDec

/-! # Fast leaves of the decisions (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`FastLeafDec` instances for the leaves `Rt.NatCells.primCells` hands to `guarded` for `natBeq`,
`natBle` and `natBlt`: `Lower.primitive` under `overflowTo`, one `select` of the words of `true`
and `false` (`Tables.bools`) on the comparison of the operands' words. The leaf places no block,
so `overflowTo` changes nothing and the slow block is never reached.

`natBle` and `natBlt` take immediate operands (`ImmArgs`). `natBeq` takes `BeqArgs`: words that
represent their naturals, one of them an immediate; the word compare decides equality there
(`beq_word_iff`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- **A decision leaf by one `select`**: the leaf sets `r` to `t` or `e` as `c` holds of the
operands' words. If the precondition gives words on which `c` is the model's decision, the leaf
satisfies `FastLeafDec`. -/
theorem fastLeafDec_select {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {a b : Lir.Arg} {t e : Word} {c : Lir.Cond}
    {pre : Lir.Env → Memory → List Nat → Prop} {fast : Option Nat → VReg → M Unit}
    (hrun : ∀ slow r s, (fast (some slow) r).run s =
      .ok ((), { s with acc := [.assign r (.select c .w64 a b (.imm t) (.imm e))].reverse ++ s.acc,
                        fresh := s.fresh }))
    (hdec : ∀ (ρl : Lir.Env) (mem : Memory) (ns : List Nat), pre ρl mem ns →
      ∃ wa wb, a.eval ρl = some wa ∧ b.eval ρl = some wb ∧
        op.sem ns = some (.bool (c.holds .w64 wa wb))) :
    FastLeafDec lp ctx fn off C op [a, b] t e pre fast := by
  intro slow r
  refine ⟨fun s u s' h hl ho => ?_, fun s u s' h hl => ?_,
    fun s s' h hC _ ho _ _ _ ρl mem rest ns hpre => ?_⟩
  · rw [hrun] at h
    cases h
    exact ⟨grows_acc _ _ (Nat.le_refl _), labels_acc _ _ hl, open_acc _ _ ho⟩
  · rw [hrun] at h
    cases h
    exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩
  · rw [hrun] at h
    cases h
    obtain ⟨wa, wb, ha, hb, hsem⟩ := hdec ρl mem ns hpre
    have hx : Lir.execList ρl mem ctx [.assign r (.select c .w64 a b (.imm t) (.imm e))] =
        some (ρl.insert r (if c.holds .w64 wa wb then t else e), mem) := by
      simp only [lir_eval, ha, hb]
    refine ⟨ρl.insert r (if c.holds .w64 wa wb then t else e), 0,
      fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), .inl ⟨_, hsem, by simp, ?_⟩⟩
    exact straight_star (ss := [.assign r (.select c .w64 a b (.imm t) (.imm e))]) (f' := s.fresh)
      hF hH hC ho (by simp [Lir.Stmt.isCall]) hx

/-- The run of a comparison's `primitive` under `overflowTo`: one `select`. -/
theorem overflowTo_cmp {f : Fir.FunId} {T : Tables} {t e : Word} (hbools : T.bools = some (t, e))
    {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c) (slow r : Nat) (a b : Lir.Arg)
    (s : St) : (Rt.NatCells.overflowTo slow (primitive f T r op [a, b])).run s =
      .ok ((), { s with acc := [.assign r (.select c .w64 a b (.imm t) (.imm e))].reverse ++ s.acc,
                        fresh := s.fresh }) := by
  refine overflowTo_straight ?_
  rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [primitive, hbools] <;> rfl

/-- **`natBle`'s and `natBlt`'s fast leaf**: on immediates the unsigned compare of the words is
the model's decision. -/
theorem fastLeafDec_cmp {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {t e : Word} (hbools : T.bools = some (t, e)) {op : Lam.Prim} {c : Lir.Cond}
    (hc : compareOf op = some c) {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r op [a, b])) :
    FastLeafDec lp ctx fn off C op [a, b] t e (fun ρ _ ns => ImmArgs ρ [a, b] ns) fast := by
  refine fastLeafDec_select hF hH (c := c)
    (fun slow r s => by rw [hfast]; exact overflowTo_cmp hbools hc slow r a b s) ?_
  intro ρl mem ns hargs
  match ns, hargs with
  | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
    exact ⟨_, _, ha, hb, cmp_sem hc (natWord_of_lt hp) (natWord_of_lt hq)⟩

/-- **`natBeq`'s fast leaf**: when the words represent their naturals and one is an immediate,
the words are equal exactly when the naturals are. -/
theorem fastLeafDec_natBeq {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {t e : Word} (hbools : T.bools = some (t, e)) {a b : Lir.Arg}
    {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natBeq [a, b])) :
    FastLeafDec lp ctx fn off C .natBeq [a, b] t e (BeqArgs [a, b]) fast := by
  refine fastLeafDec_select hF hH (c := .eq)
    (fun slow r s => by rw [hfast]; exact overflowTo_cmp hbools rfl slow r a b s) ?_
  intro ρl mem ns ⟨hrep, k, hk, hsmall⟩
  match ns, hrep with
  | [p, q], .cons ⟨wa, ha, hra⟩ (.cons ⟨wb, hb, hrb⟩ .nil) =>
    have hs : p < 2 ^ 63 ∨ q < 2 ^ 63 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact .inl hsmall
      · exact .inr hsmall
    refine ⟨wa, wb, ha, hb, ?_⟩
    have hiff := beq_word_iff hra hrb hs
    simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.holds_eq]
    by_cases hpq : p = q
    · simp [hpq, hiff.2 hpq]
    · simp [hpq, mt hiff.1 hpq]

end IxCC.Cfg.Rc.Proof.Array.Cells
