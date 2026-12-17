import IxCC.Cfg.Rc.Proof.Array.CellsFastLeafRest
import IxCC.Rt.Proof.OpsDiv
import IxCC.Rt.Proof.OpsCall

/-! # Fast leaves of `natDiv`, `natMod` and `natGcd` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`FastLeaf` instances for the leaves `Rt.NatCells.primCells` hands to `guarded` for `natDiv` and
`natMod`: `Lower.divMod` (through `Lower.primitive`) under `overflowTo`. Neither can overflow, and
neither reaches the slow block.

* An immediate divisor gives straight-line code (`fastLeaf_straight2`), one shape per divisor
  `0`, `1`, `2`, `4` and any other.
* A register divisor gives `Lower.divModVar`, which places blocks (`DivModVarSt`), none of them a
  `fail`, so `overflowTo` changes nothing (`overflowTo_run_noFail`); `divModVar_star` runs it.

`natGcd`'s leaf is one call of `rt_nat_gcd`, run to its return by `natGcd_returns`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## `overflowTo` around code that places no `natOverflow` failure -/

theorem foldl_fix {α β : Type} {F : β → α → β} {d : β} :
    ∀ {L : List α}, (∀ l ∈ L, F d l = d) → L.foldl F d = d
  | [], _ => rfl
  | l :: L, h => by
    rw [List.foldl_cons, h l List.mem_cons_self]
    exact foldl_fix fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- `overflowTo slow m` is `m` when no block `m` places from the starting `next` on fails with
`natOverflow`. -/
theorem overflowTo_run_noFail {slow : Nat} {m : M Unit} {s s1 : St} (h : m.run s = .ok ((), s1))
    (hnf : ∀ l b, s.next ≤ l → s1.done.get? l = some b → b.term ≠ .fail .natOverflow) :
    (Rt.NatCells.overflowTo slow m).run s = .ok ((), s1) := by
  have h' : m s = .ok ((), s1) := h
  simp only [Rt.NatCells.overflowTo, StateT.run, bind, StateT.bind, get, getThe, MonadState.get,
    MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, h']
  rw [foldl_fix]
  intro l hl
  have hl' : s.next ≤ l := (List.mem_range'_1.1 hl).1
  split
  · rename_i b hb
    split
    · rename_i hterm
      exact absurd hterm (hnf l b hl' hb)
    · rfl
  · rfl

/-! ## A register divisor -/

theorem divModVar_get {st : St} {x : Nat} {b : Lir.Arg} {nzBody : List Lir.Stmt} {nzTerm : PTerm}
    {fastBody slowBody : List Lir.Stmt} {fastArg slowArg zArg : Lir.Arg} {f' : Nat} (j : Nat) :
    (DivModVarSt st x b nzBody nzTerm fastBody slowBody fastArg slowArg zArg f').done.get? j =
      if j = st.next + 3 then some { term := .jump ⟨.loc (st.next + 4), [zArg]⟩, cold := true }
      else if j = st.next + 2 then
        some { body := slowBody, term := .jump ⟨.loc (st.next + 4), [slowArg]⟩, cold := true }
      else if j = st.next + 1 then
        some { body := fastBody, term := .jump ⟨.loc (st.next + 4), [fastArg]⟩ }
      else if j = st.next then some { body := nzBody, term := nzTerm }
      else if j = st.cur then
        some { params := st.params, body := st.acc.reverse,
               term := .br .eq b (.imm 1) (loc (st.next + 3)) (loc st.next) }
      else st.done.get? j := by
  simp only [DivModVarSt, NatMap.get?_insert]

/-- **A register divisor's leaf**: `divModVar` under `overflowTo`, given its run (`DivModVarSt`)
and, on immediates, the word `divModVar_star` delivers as the immediate of the model's result. -/
theorem fastLeaf_divModVar {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {o : Lir.BinOp} {zero : Lir.Arg → Lir.Arg} (ho_op : o = .udiv ∨ o = .urem)
    {a : Lir.Arg} {yb : VReg} {fast : Option Nat → VReg → M Unit}
    {nzB fB sB : Nat → List Lir.Stmt} {nzT : St → PTerm} {fA sA : Nat → Lir.Arg} {f' : Nat → Nat}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (divModVar r o zero a (.v yb)))
    (hst : ∀ r s, (divModVar r o zero a (.v yb)).run s = .ok ((), DivModVarSt s r (.v yb)
      (nzB s.fresh) (nzT s) (fB s.fresh) (sB s.fresh) (fA s.fresh) (sA s.fresh) (zero a)
      (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) (hnzT : ∀ s, nzT s ≠ .fail .natOverflow)
    (hval : ∀ (ρl : Lir.Env) (p q : Nat) (wa wb : Word), a.eval ρl = some wa →
      natWord p = some wa → natWord q = some wb →
      ∃ wz m, (zero a).eval ρl = some wz ∧ op.sem [p, q] = some (.nat m) ∧
        natWord m = some (if q = 0 then wz else
          let v := divModVal o (wa >>> 1) (wb >>> 1)
          v + v + 1)) :
    FastLeaf lp ctx fn off C op [a, .v yb] (fun _ => True) fast := by
  have hsame : ∀ slow r s, Labels s → (fast (some slow) r).run s =
      (divModVar r o zero a (.v yb)).run s := by
    intro slow r s hl
    rw [hfast, hst]
    refine overflowTo_run_noFail (hst r s) fun l b hl' hb => ?_
    have hcur := hl.cur
    rw [divModVar_get] at hb
    split at hb
    · cases hb; intro h; cases h
    split at hb
    · cases hb; intro h; cases h
    split at hb
    · cases hb; intro h; cases h
    split at hb
    · cases hb; exact hnzT s
    split at hb
    · omega
    · exact absurd (hl.done hb) (by omega)
  intro slow r
  refine ⟨fun s u s' h hl ho => ?_, fun s u s' h hl => ?_,
    fun s s' h hC hl ho _ _ hreads ρl mem rest ns hargs _ => ?_⟩
  · rw [hsame slow r s hl] at h
    exact Mono.divModVar' r o zero a (.v yb) h hl ho
  · rw [hsame slow r s hl, hst] at h
    cases h
    have hcur := hl.cur
    refine ⟨⟨show s.next + 4 < s.next + 5 by omega, fun {j} {b} hj => ?_⟩,
      show s.next ≤ s.next + 5 by omega, hf _, .inr (show s.next ≤ s.next + 4 by omega),
      fun j hj hjc => ?_⟩
    · show j < s.next + 5
      rw [divModVar_get] at hj
      split at hj
      · omega
      split at hj
      · omega
      split at hj
      · omega
      split at hj
      · omega
      split at hj
      · omega
      · have := hl.done hj; omega
    · rw [divModVar_get, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right hjc]
  · have hrun := h
    rw [hsame slow r s hl] at hrun
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      obtain ⟨wz, m, hz, hsem, hw⟩ := hval ρl p q _ _ ha hwa hwb
      have hyb : yb < s.fresh := hreads (.v yb) (by simp) yb rfl
      obtain ⟨c, ρl', hstar, hx, hag⟩ := divModVar_star (sup := s.fresh) (rest := rest) (mem := mem)
        hF hH ho_op hrun hC hl ho (Nat.le_refl _) ha hb hwa hwb (hreads a (by simp)) hyb hz
      obtain ⟨hm, hwm⟩ := natWord_some hw
      exact ⟨ρl', c, hag, .inl ⟨m, hsem, hm, by rw [hx, hwm], hstar⟩⟩

/-! ## `natDiv` -/

/-- The divisor-register run of `divModVar` with a register dividend. -/
abbrev nzBodyV (ya yb : VReg) (n : Nat) : List Lir.Stmt :=
  [.assign n (.bin .shr .w64 (.v ya) (.imm 1)), .assign (n + 1) (.bin .shr .w64 (.v yb) (.imm 1)),
   .assign (n + 2) (.bin .or .w64 (.v n) (.v (n + 1))),
   .assign (n + 3) (.bin .shr .w64 (.v (n + 2)) (.imm 32))]

/-- The divisor-register run of `divModVar` with an immediate dividend. -/
abbrev nzBodyI (wai : Word) (yb : VReg) (n : Nat) : List Lir.Stmt :=
  [.assign n (.bin .shr .w64 (.v yb) (.imm 1)),
   .assign (n + 1) (.bin .or .w64 (.imm (wai >>> 1)) (.v n)),
   .assign (n + 2) (.bin .shr .w64 (.v (n + 1)) (.imm 32))]

theorem divModVar_run_v (r : VReg) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (ya yb : VReg)
    (s : St) :
    (divModVar r o zero (.v ya) (.v yb)).run s = .ok ((), DivModVarSt s r (.v yb)
      (nzBodyV ya yb s.fresh)
      (.br .ne (.v (s.fresh + 3)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
      [.assign (s.fresh + 4) (.bin o .w32 (.v s.fresh) (.v (s.fresh + 1))),
       .assign (s.fresh + 5) (retag (.v (s.fresh + 4)))]
      [.assign (s.fresh + 6) (.bin o .w64 (.v s.fresh) (.v (s.fresh + 1))),
       .assign (s.fresh + 7) (retag (.v (s.fresh + 6)))]
      (.v (s.fresh + 5)) (.v (s.fresh + 7)) (zero (.v ya)) (s.fresh + 8)) := by
  simp only [divModVar, newLabel, close, openAt, untag, bin, temp, freshReg, assign, emit, put,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure]
  rfl

theorem divModVar_run_i (r : VReg) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg)
    (wai : Word) (yb : VReg)
    (s : St) :
    (divModVar r o zero (.imm wai) (.v yb)).run s = .ok ((), DivModVarSt s r (.v yb)
      (nzBodyI wai yb s.fresh)
      (.br .ne (.v (s.fresh + 2)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
      [.assign (s.fresh + 3) (.bin o .w32 (.imm (wai >>> 1)) (.v s.fresh)),
       .assign (s.fresh + 4) (retag (.v (s.fresh + 3)))]
      [.assign (s.fresh + 5) (.bin o .w64 (.imm (wai >>> 1)) (.v s.fresh)),
       .assign (s.fresh + 6) (retag (.v (s.fresh + 5)))]
      (.v (s.fresh + 4)) (.v (s.fresh + 6)) (zero (.imm wai)) (s.fresh + 7)) := by
  simp only [divModVar, newLabel, close, openAt, untag, bin, temp, freshReg, assign, emit, put,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure]
  rfl

theorem div_val {a : Lir.Arg} (ρl : Lir.Env) (p q : Nat) (wa wb : Word) (_ : a.eval ρl = some wa)
    (hwa : natWord p = some wa) (hwb : natWord q = some wb) :
    ∃ wz m, (Lir.Arg.imm 1).eval ρl = some wz ∧ Lam.Prim.sem .natDiv [p, q] = some (.nat m) ∧
      natWord m = some (if q = 0 then wz else
        let v := divModVal .udiv (wa >>> 1) (wb >>> 1)
        v + v + 1) := by
  refine ⟨1, _, rfl, sem_nat2 .natDiv (by decide) p q, ?_⟩
  by_cases hq : q = 0
  · subst hq
    exact (div_word0 (p := p)).trans (by simp)
  · simp only [hq, ↓reduceIte, divModVal]
    exact natDiv_word hwa hwb hq

theorem mod_val {a : Lir.Arg} (ρl : Lir.Env) (p q : Nat) (wa wb : Word) (ha : a.eval ρl = some wa)
    (hwa : natWord p = some wa) (hwb : natWord q = some wb) :
    ∃ wz m, (id a).eval ρl = some wz ∧ Lam.Prim.sem .natMod [p, q] = some (.nat m) ∧
      natWord m = some (if q = 0 then wz else
        let v := divModVal .urem (wa >>> 1) (wb >>> 1)
        v + v + 1) := by
  refine ⟨wa, _, ha, sem_nat2 .natMod (by decide) p q, ?_⟩
  by_cases hq : q = 0
  · subst hq
    exact (mod_word0 hwa).trans (by simp)
  · simp only [hq, ↓reduceIte, divModVal]
    exact natMod_word hwa hwb hq

/-- **`natDiv`'s fast leaf** (`Lower.divMod .udiv` under `overflowTo`): on immediates the
quotient's immediate, `n / 0 = 0`; the slow block is never reached. -/
theorem fastLeaf_natDiv {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natDiv [a, b])) :
    FastLeaf lp ctx fn off C .natDiv [a, b] (fun _ => True) fast := by
  have hsem := sem_nat2 .natDiv (by decide)
  cases b with
  | v yb =>
    cases a with
    | v ya =>
      exact fastLeaf_divModVar hF hH (.inl rfl) (zero := fun _ => .imm 1)
        (nzB := nzBodyV ya yb)
        (nzT := fun s => .br .ne (.v (s.fresh + 3)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
        (fB := fun n => [.assign (n + 4) (.bin .udiv .w32 (.v n) (.v (n + 1))),
          .assign (n + 5) (retag (.v (n + 4)))])
        (sB := fun n => [.assign (n + 6) (.bin .udiv .w64 (.v n) (.v (n + 1))),
          .assign (n + 7) (retag (.v (n + 6)))])
        (fA := fun n => .v (n + 5)) (sA := fun n => .v (n + 7)) (f' := fun n => n + 8)
        (fun slow r => (hfast slow r).trans rfl) (fun r s => divModVar_run_v r _ _ ya yb s)
        (fun n => by omega) (fun _ h => by cases h) div_val
    | imm wai =>
      exact fastLeaf_divModVar hF hH (.inl rfl) (zero := fun _ => .imm 1)
        (nzB := nzBodyI wai yb)
        (nzT := fun s => .br .ne (.v (s.fresh + 2)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
        (fB := fun n => [.assign (n + 3) (.bin .udiv .w32 (.imm (wai >>> 1)) (.v n)),
          .assign (n + 4) (retag (.v (n + 3)))])
        (sB := fun n => [.assign (n + 5) (.bin .udiv .w64 (.imm (wai >>> 1)) (.v n)),
          .assign (n + 6) (retag (.v (n + 5)))])
        (fA := fun n => .v (n + 4)) (sA := fun n => .v (n + 6)) (f' := fun n => n + 7)
        (fun slow r => (hfast slow r).trans rfl) (fun r s => divModVar_run_i r _ _ wai yb s)
        (fun n => by omega) (fun _ h => by cases h) div_val
  | imm wbi =>
    by_cases hw : wbi = 1
    · subst hw
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.arg (.imm 1))]) (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ _ hb _ hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq0 : q = 0 := (natWord_eq_one hwb).1 rfl
      subst hq0
      exact ⟨_, _, by (simp only [lir_eval]; try rfl), div_word0, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw' : (wbi == 1) = false := by simpa using hw
    by_cases hw3 : wbi = 3
    · subst hw3
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.arg a)]) (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq1 : q = 1 := (natWord_eq_three hwb).1 rfl
      subst hq1
      exact ⟨_, _, by (simp only [lir_eval, ha]; try rfl), div1_word hwa, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw3' : (wbi == 3) = false := by simpa using hw3
    by_cases hw5 : wbi = 5
    · subst hw5
      cases a with
      | v ya =>
        refine fastLeaf_straight2 hF hH
          (ss := fun r n => [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
            .assign r (.bin .or .w64 (.v n) (.imm 1))]) (f' := fun n => n + 1)
          (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_succ _)
          (by simp [Lir.Stmt.isCall]) _ hsem ?_
        intro r n ρl mem p q wa wb _ ha hb hwa hwb hra _
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        subst hb
        have hq2 : q = 2 := (natWord_eq_five hwb).1 rfl
        subst hq2
        have ha' : ρl[ya]? = some wa := ha
        have hya : ya < n := hra ya rfl
        exact ⟨_, _, by (simp (disch := omega) only [lir_eval, ha', ↓reduceIte]; try rfl),
          div2_word hwa, by simp,
          fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
      | imm wai =>
        refine fastLeaf_straight2 hF hH
          (ss := fun r _ => [.assign r (.bin .or .w64 (.imm (wai >>> 1)) (.imm 1))]) (f' := id)
          (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
          (by simp [Lir.Stmt.isCall]) _ hsem ?_
        intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha hb
        subst ha hb
        have hq2 : q = 2 := (natWord_eq_five hwb).1 rfl
        subst hq2
        exact ⟨_, _, by (simp (disch := omega) only [lir_eval]; try rfl), div2_word hwa, by simp,
          fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw5' : (wbi == 5) = false := by simpa using hw5
    by_cases hw9 : wbi = 9
    · subst hw9
      refine fastLeaf_straight2 hF hH (ss := fun r n => [.assign n (.bin .shr .w64 a (.imm 2)),
          .assign r (.bin .or .w64 (.v n) (.imm 1))]) (f' := fun n => n + 1)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_succ _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb hra _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq4 : q = 4 := (natWord_eq_nine hwb).1 rfl
      subst hq4
      exact ⟨_, _, by (simp (disch := omega) only [lir_eval, ha,
          show (2 &&& 63 : Word) = 2 from rfl, ↓reduceIte]; try rfl),
        div4_word hwa, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw9' : (wbi == 9) = false := by simpa using hw9
    cases a with
    | v ya =>
      refine fastLeaf_straight2 hF hH
        (ss := fun r n => [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
          .assign (n + 1) (.bin .udiv .w64 (.v n) (.imm (wbi >>> 1))),
          .assign r (.addr { base := some (.v (n + 1)), index := some (n + 1, .one), disp := 1 })])
        (f' := fun n => n + 1 + 1)
        (fun slow r s => by
          rw [hfast]
          refine overflowTo_straight ?_
          simp only [primitive, divMod, hw', hw3', hw5', hw9', Bool.false_eq_true, ↓reduceIte]
          rfl)
        (fun n => by omega) (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb hra _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq : q ≠ 0 := fun h => hw ((natWord_eq_one hwb).2 h)
      have ha' : ρl[ya]? = some wa := ha
      have hya : ya < n := hra ya rfl
      exact ⟨_, _, by (simp (disch := omega) only [lir_eval, ha', untag_ne_zero hwb hq,
          ↓reduceIte, UInt64.mul_one]; try rfl), div_word hwa hwb hq, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    | imm wai =>
      refine fastLeaf_straight2 hF hH
        (ss := fun r n => [.assign n (.bin .udiv .w64 (.imm (wai >>> 1)) (.imm (wbi >>> 1))),
          .assign r (.addr { base := some (.v n), index := some (n, .one), disp := 1 })])
        (f' := fun n => n + 1)
        (fun slow r s => by
          rw [hfast]
          refine overflowTo_straight ?_
          simp only [primitive, divMod, hw', hw3', hw5', hw9', Bool.false_eq_true, ↓reduceIte]
          rfl)
        (fun _ => Nat.le_succ _) (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha hb
      subst ha hb
      have hq : q ≠ 0 := fun h => hw ((natWord_eq_one hwb).2 h)
      exact ⟨_, _, by (simp (disch := omega) only [lir_eval, untag_ne_zero hwb hq, ↓reduceIte,
          UInt64.mul_one]; try rfl), div_word hwa hwb hq, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩

/-! ## `natMod` -/

/-- **`natMod`'s fast leaf** (`Lower.divMod .urem` under `overflowTo`): on immediates the
remainder's immediate, `n % 0 = n`; the slow block is never reached. -/
theorem fastLeaf_natMod {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natMod [a, b])) :
    FastLeaf lp ctx fn off C .natMod [a, b] (fun _ => True) fast := by
  have hsem := sem_nat2 .natMod (by decide)
  cases b with
  | v yb =>
    cases a with
    | v ya =>
      exact fastLeaf_divModVar hF hH (.inr rfl) (zero := id)
        (nzB := nzBodyV ya yb)
        (nzT := fun s => .br .ne (.v (s.fresh + 3)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
        (fB := fun n => [.assign (n + 4) (.bin .urem .w32 (.v n) (.v (n + 1))),
          .assign (n + 5) (retag (.v (n + 4)))])
        (sB := fun n => [.assign (n + 6) (.bin .urem .w64 (.v n) (.v (n + 1))),
          .assign (n + 7) (retag (.v (n + 6)))])
        (fA := fun n => .v (n + 5)) (sA := fun n => .v (n + 7)) (f' := fun n => n + 8)
        (fun slow r => (hfast slow r).trans rfl) (fun r s => divModVar_run_v r _ _ ya yb s)
        (fun n => by omega) (fun _ h => by cases h) mod_val
    | imm wai =>
      exact fastLeaf_divModVar hF hH (.inr rfl) (zero := id)
        (nzB := nzBodyI wai yb)
        (nzT := fun s => .br .ne (.v (s.fresh + 2)) (.imm 0) (loc (s.next + 2)) (loc (s.next + 1)))
        (fB := fun n => [.assign (n + 3) (.bin .urem .w32 (.imm (wai >>> 1)) (.v n)),
          .assign (n + 4) (retag (.v (n + 3)))])
        (sB := fun n => [.assign (n + 5) (.bin .urem .w64 (.imm (wai >>> 1)) (.v n)),
          .assign (n + 6) (retag (.v (n + 5)))])
        (fA := fun n => .v (n + 4)) (sA := fun n => .v (n + 6)) (f' := fun n => n + 7)
        (fun slow r => (hfast slow r).trans rfl) (fun r s => divModVar_run_i r _ _ wai yb s)
        (fun n => by omega) (fun _ h => by cases h) mod_val
  | imm wbi =>
    by_cases hw : wbi = 1
    · subst hw
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.arg a)]) (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq0 : q = 0 := (natWord_eq_one hwb).1 rfl
      subst hq0
      exact ⟨_, _, by (simp only [lir_eval, ha]; try rfl), mod_word0 hwa, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw' : (wbi == 1) = false := by simpa using hw
    by_cases hw3 : wbi = 3
    · subst hw3
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.arg (.imm 1))]) (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ _ hb _ hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq1 : q = 1 := (natWord_eq_three hwb).1 rfl
      subst hq1
      exact ⟨_, _, by (simp only [lir_eval]; try rfl), mod1_word, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw3' : (wbi == 3) = false := by simpa using hw3
    by_cases hw5 : wbi = 5
    · subst hw5
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.bin .and .w64 a (.imm 3))])
        (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq2 : q = 2 := (natWord_eq_five hwb).1 rfl
      subst hq2
      exact ⟨_, _, by (simp only [lir_eval, ha]; try rfl), mod2_word hwa, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw5' : (wbi == 5) = false := by simpa using hw5
    by_cases hw9 : wbi = 9
    · subst hw9
      refine fastLeaf_straight2 hF hH (ss := fun r _ => [.assign r (.bin .and .w64 a (.imm 7))])
        (f' := id)
        (fun slow r s => by rw [hfast]; exact overflowTo_straight rfl) (fun _ => Nat.le_refl _)
        (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq4 : q = 4 := (natWord_eq_nine hwb).1 rfl
      subst hq4
      exact ⟨_, _, by (simp only [lir_eval, ha]; try rfl), mod4_word hwa, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    have hw9' : (wbi == 9) = false := by simpa using hw9
    cases a with
    | v ya =>
      refine fastLeaf_straight2 hF hH
        (ss := fun r n => [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
          .assign (n + 1) (.bin .urem .w64 (.v n) (.imm (wbi >>> 1))),
          .assign r (.addr { base := some (.v (n + 1)), index := some (n + 1, .one), disp := 1 })])
        (f' := fun n => n + 1 + 1)
        (fun slow r s => by
          rw [hfast]
          refine overflowTo_straight ?_
          simp only [primitive, divMod, hw', hw3', hw5', hw9', Bool.false_eq_true, ↓reduceIte]
          rfl)
        (fun n => by omega) (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb hra _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      have hq : q ≠ 0 := fun h => hw ((natWord_eq_one hwb).2 h)
      have ha' : ρl[ya]? = some wa := ha
      have hya : ya < n := hra ya rfl
      exact ⟨_, _, by (simp (disch := omega) only [lir_eval, ha', untag_ne_zero hwb hq,
          ↓reduceIte, UInt64.mul_one]; try rfl), mod_word hwa hwb hq, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩
    | imm wai =>
      refine fastLeaf_straight2 hF hH
        (ss := fun r n => [.assign n (.bin .urem .w64 (.imm (wai >>> 1)) (.imm (wbi >>> 1))),
          .assign r (.addr { base := some (.v n), index := some (n, .one), disp := 1 })])
        (f' := fun n => n + 1)
        (fun slow r s => by
          rw [hfast]
          refine overflowTo_straight ?_
          simp only [primitive, divMod, hw', hw3', hw5', hw9', Bool.false_eq_true, ↓reduceIte]
          rfl)
        (fun _ => Nat.le_succ _) (by simp [Lir.Stmt.isCall]) _ hsem ?_
      intro r n ρl mem p q wa wb _ ha hb hwa hwb _ _
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha hb
      subst ha hb
      have hq : q ≠ 0 := fun h => hw ((natWord_eq_one hwb).2 h)
      exact ⟨_, _, by (simp (disch := omega) only [lir_eval, untag_ne_zero hwb hq, ↓reduceIte,
          UInt64.mul_one]; try rfl), mod_word hwa hwb hq, by simp,
        fun y hy hyx => by simp (disch := omega) only [Lir.env_insert_get, ite_eq_right]⟩

/-! ## `natGcd` -/

/-- **`natGcd`'s fast leaf**: one call of the runtime procedure `rt_nat_gcd`, which returns the
immediate of the gcd (`natGcd_returns`); the slow block is never reached. The call needs the
procedure at `T.natGcd` in the program. -/
theorem fastLeaf_natGcd {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hgcd : lp.funcs[T.natGcd]? = some Procs.natGcd)
    {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natGcd [a, b])) :
    FastLeaf lp ctx fn off C .natGcd [a, b] (fun _ => True) fast := by
  have hrun : ∀ slow r s, (fast (some slow) r).run s = .ok ((),
      { s with acc := [Lir.Stmt.call [r] T.natGcd [a, b]].reverse ++ s.acc, fresh := s.fresh }) :=
    fun slow r s => by
      rw [hfast]; exact overflowTo_straight rfl
  intro slow r
  refine ⟨fun s u s' h hl ho => ?_, fun s u s' h hl => ?_,
    fun s s' h hC _ ho hr _ hreads ρl mem rest ns hargs _ => ?_⟩
  · rw [hrun] at h
    cases h
    exact ⟨grows_acc _ _ (Nat.le_refl _), labels_acc _ _ hl, open_acc _ _ ho⟩
  · rw [hrun] at h
    cases h
    exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ _ _ => rfl⟩
  · rw [hrun] at h
    cases h
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      obtain ⟨lbk, post, hlb, -, hbody⟩ :=
        holds_open hH [Lir.Stmt.call [r] T.natGcd [a, b]] s.fresh hC ho
      have hpos : s.acc.length < lbk.body.size := by
        rw [← Array.length_toList, hbody]; simp
      have hcall : lbk.body[s.acc.length] = .call [r] T.natGcd [a, b] := by
        rw [← Array.getElem_toList (h := hpos)]
        simp only [hbody]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      have hargs' : Lir.evalArgs ρl [a, b] =
          some [UInt64.ofNat (2 * p + 1), UInt64.ofNat (2 * q + 1)] := by
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, ha, hb, Option.bind_eq_bind,
          Option.bind_some]
        rfl
      let cf : Lir.Frame := { fn, label := off + s.cur, pos := s.acc.length, env := ρl }
      have hstep := Lir.step_call (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (fr := cf)
        hF hlb hpos hcall hargs' (enter_proc hgcd natGcd_params _ _)
      obtain ⟨c, L, B, a', ρ', w, hB, hterm, hstar, hev, hw⟩ :=
        natGcd_returns (mem := mem) (ctx := ctx)
          (rest := { cf with pos := cf.pos + 1, dsts := [r] } :: rest) hgcd hwa hwb
      have hcp := call_proc (p := lp) (mem := mem) (ctx := ctx) (cf := cf) (rest := rest) (x := r)
        (w := w) (frEnd := { fn := T.natGcd, label := L, pos := B.body.size, env := ρ' })
        hstep hstar hgcd hB rfl hterm hev
      obtain ⟨hm, hwm⟩ := natWord_some hw
      refine ⟨ρl.insert r w, 1 + c + 0,
        fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), .inl ⟨Nat.gcd p q,
          (sem_nat2 .natGcd (by decide)) p q, hm, by rw [Lir.env_insert_self, hwm], ?_⟩⟩
      simpa [cf] using hcp

end IxCC.Cfg.Rc.Proof.Array.Cells
