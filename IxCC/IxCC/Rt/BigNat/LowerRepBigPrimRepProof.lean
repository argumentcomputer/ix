import IxCC.Rt.BigNat.LowerRepBigNatProof
import IxCC.Rt.Proof.OpsDiv

/-! # Phase 4 Rep-Aware Lowering (`lowerRepBig`) Primitive Refinement
(`IxCC.Rt.BigNat.LowerRepBigPrimRepProof`)

Proves:
* `TablesBoolsOk`: links `T.bools = some (tWord, fWord)` to `Own.boolVal` and `RepValBig`.
* `divMod_core_sim`: heap-free simulation of `Lower.divMod` for `.udiv`/`.urem` on tagged words.
* `wordBig_narrow_sim`: full narrow (`w ≠ .w64`) `wordBig` simulation (`.ofNat` on arbitrary
  precision `Nat`, `div`/`mod`/`land`/`lor`/`xor`, and `Rt.Proof.word_core` for all remaining ops).
* `primitiveRepBig_sim`: unified simulation covering **EVERY arm** of `primitiveRepBig`
  (`.word .w64`, widening `.convert .w64`, narrow `.word`, strict 64-bit `cmpIsStrictWord64`,
  and all 16 arbitrary-precision `Nat` ops via `primitiveBig_safe_sim`) with ZERO `.natOverflow`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Rt.Proof.LowerRep
  (BoxedAt ObjWordRep PrimCoreRaw wordRaw64_core rawCmp_sound)
open IxCC.Src (NatMap Width WordOp)
open IxCC.X86 (Memory)

/-! ## Section 1: Boolean Constructor Table Invariant -/

/-- When `BoolsOk T` and `T.bools = some (tWord, fWord)`, `BoolVal tWord fWord bv w` represents
the boolean constructor value at `.tobj`. -/
theorem boolVal_to_repValBig {T : Tables} {Pw : List Word} {ctx b lim : Word} {m : Memory}
    {tWord fWord : Word}
    (hT : BoolsOk T) (hbool : T.bools = some (tWord, fWord))
    {bv : Bool} {v : Own.RVal} {w : Word}
    (hval : (match (if bv then T.known.boolTrue else T.known.boolFalse) with
      | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
      | none => .stuck) = .ok v)
    (hw : BoolVal tWord fWord bv w) :
    RepValBig T Pw ctx b lim m .tobj v w := by
  have hrel := Rt.Proof.bool_rel hT hbool (P := Pw) hval
  simp only [BoolVal] at hw
  rw [← hw] at hrel
  cases v with
  | ctor0 c => exact hrel
  | lit _ =>
    obtain ⟨⟨kt, ct, hkt, hct, _⟩, ⟨kf, cf, hkf, hcf, _⟩⟩ := hT tWord fWord hbool
    cases bv <;> simp only [Bool.false_eq_true, ↓reduceIte, hkt, hkf, Own.ctor0Of, ownTables, hct, hcf] at hval <;>
      split at hval <;> simp [Sem.Result.ofOption] at hval
  | loc _ =>
    obtain ⟨⟨kt, ct, hkt, hct, _⟩, ⟨kf, cf, hkf, hcf, _⟩⟩ := hT tWord fWord hbool
    cases bv <;> simp only [Bool.false_eq_true, ↓reduceIte, hkt, hkf, Own.ctor0Of, ownTables, hct, hcf] at hval <;>
      split at hval <;> simp [Sem.Result.ofOption] at hval
  | erased =>
    obtain ⟨⟨kt, ct, hkt, hct, _⟩, ⟨kf, cf, hkf, hcf, _⟩⟩ := hT tWord fWord hbool
    cases bv <;> simp only [Bool.false_eq_true, ↓reduceIte, hkt, hkf, Own.ctor0Of, ownTables, hct, hcf] at hval <;>
      split at hval <;> simp [Sem.Result.ofOption] at hval

private theorem natWord_inj_s {a b : Nat} {w : Word}
    (ha : Rt.natWord a = some w) (hb : Rt.natWord b = some w) : a = b :=
  (natWord_eq_iff ha hb).mp rfl

theorem repValBig_of_tobj_rep {T : Tables} {Pw : List Word} {ctx b lim : Word} {m : Memory}
    {r : Fir.Rep} {v : Own.RVal} {w : Word}
    (hr : r = .tobj ∨ r = .obj ∨ r = .erased)
    (hv : RepValBig T Pw ctx b lim m .tobj v w) :
    RepValBig T Pw ctx b lim m r v w := by
  rcases hr with rfl | rfl | rfl
  · exact hv
  · exact hv.tobj_to_obj
  · trivial

/-! ## Section 2: `Lower.divMod` Core Simulation (for Narrow `.div` / `.mod`) -/

private theorem untag_exec {ρl : Lir.Env} {mem : Memory} {ctx : Word} {st st' : St}
    {sup fn : Nat} {f : FunId} {lp : Lir.Program} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {la u : Lir.Arg} (hrun : (Lower.untag la).run st = .ok (u, st'))
    (hC : Ext C st') (ho : Open st) (hsup : sup ≤ st.fresh)
    {rest : List Lir.Frame} {wa : Word} (ha : la.eval ρl = some wa) :
    ∃ ρl', Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      u.eval ρl' = some (wa >>> 1) ∧ ArgReads st'.fresh u ∧
      ∀ z, z < sup → ρl'[z]? = ρl[z]? := by
  cases la with
  | imm w0 =>
    rw [untag_imm_run] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Lir.Arg.eval, Option.some.injEq] at ha; subst ha
    exact ⟨ρl, .refl _, rfl, (fun _ h => by cases h), fun _ _ => rfl⟩
  | v y =>
    rw [untag_v_run] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))] (st.fresh + 1) hC ho
    have hxe : Lir.execList ρl mem ctx [.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))] =
        some (ρl.insert st.fresh (wa >>> 1), mem) := by simp [lir_eval, ha]
    have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
      (pre := st.acc.reverse) (post := post) hF hB
      (by simpa [List.reverse_cons, List.append_assoc] using hbody)
      (by simp [Lir.Stmt.isCall]) hxe
    simp only [List.length_reverse] at hst
    exact ⟨ρl.insert st.fresh (wa >>> 1), by simpa [List.length_cons] using hst,
      by simp [Lir.Arg.eval], fun z hz => by cases hz; exact Nat.lt_succ_self _,
      fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz hsup))⟩

private theorem divMod_core_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {dst : VReg} {o : Lir.BinOp} {zero : Lir.Arg → Lir.Arg}
    {la lb : Lir.Arg} {evalF : Nat → Nat → Nat}
    (hoOp : (o = .udiv ∧ zero = (fun _ => .imm 1) ∧ evalF = (fun p q => if q = 0 then 0 else p / q)) ∨
            (o = .urem ∧ zero = id ∧ evalF = (fun p q => if q = 0 then p else p % q)))
    (hrun : (Lower.divMod dst o zero la lb).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {p q : Nat} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hbl : lb.eval ρl = some wb)
    (hwa : Rt.natWord p = some wa) (hwb : Rt.natWord q = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup lb) :
    ∃ c ρl' wRes,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Rt.natWord (evalF p q) = some wRes ∧ ρl'[dst]? = some wRes ∧
      ∀ z, z < sup → z ≠ dst → ρl'[z]? = ρl[z]? := by
  cases lb with
  | v yb =>
    unfold Lower.divMod at hrun; dsimp only at hrun
    simp only [Lir.Arg.eval] at hbl
    have hyb : yb < sup := hrb yb rfl
    rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · obtain ⟨c, ρl', hstar, hrx, hfr⟩ :=
        divModVar_star hF hH (Or.inl rfl) hrun hC hl ho hsup ha hbl hwa hwb hra hyb rfl
      refine ⟨c, ρl', _, hstar, ?_, hrx, hfr⟩
      by_cases hq : q = 0
      · subst hq; simp only [↓reduceIte]; exact div_word0 (p := p)
      · simp only [hq, ↓reduceIte, divModVal]; exact natDiv_word hwa hwb hq
    · obtain ⟨c, ρl', hstar, hrx, hfr⟩ :=
        divModVar_star hF hH (Or.inr rfl) hrun hC hl ho hsup ha hbl hwa hwb hra hyb ha
      refine ⟨c, ρl', _, hstar, ?_, hrx, hfr⟩
      by_cases hq : q = 0
      · subst hq; simp only [↓reduceIte]; exact mod_word0 hwa
      · simp only [hq, ↓reduceIte, divModVal]; exact natMod_word hwa hwb hq
  | imm wbi =>
    simp only [Lir.Arg.eval, Option.some.injEq] at hbl; subst hbl
    unfold Lower.divMod at hrun; dsimp only at hrun
    by_cases hw1 : wbi = 1
    · subst hw1
      have hq0 : q = 0 := (natWord_eq_one hwb).1 rfl; subst hq0
      simp only [beq_self_eq_true, ↓reduceIte] at hrun
      rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
      obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.arg (zero la))] st.fresh hC ho
      rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hxe : Lir.execList ρl mem ctx [.assign dst (.arg (.imm 1))] = some (ρl.insert dst 1, mem) := by simp [lir_eval]
        have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
          hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
        simp only [List.length_reverse] at hst
        exact ⟨0, ρl.insert dst 1, 1, by simpa [List.length_cons] using hst, div_word0, by simp,
          fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
      · have hxe : Lir.execList ρl mem ctx [.assign dst (.arg la)] = some (ρl.insert dst wa, mem) := by simp [lir_eval, ha]
        have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
          hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
        simp only [List.length_reverse] at hst
        exact ⟨0, ρl.insert dst wa, wa, by simpa [List.length_cons] using hst, mod_word0 hwa, by simp,
          fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
    · have hw1b : (wbi == 1) = false := beq_false_of_ne hw1
      simp only [hw1b, Bool.false_eq_true, ↓reduceIte] at hrun
      have hqnz : q ≠ 0 := fun h => hw1 ((natWord_eq_one hwb).2 h)
      by_cases hw3 : wbi = 3
      · subst hw3
        have hq1 : q = 1 := natWord_inj_s hwb (natWord_of_lt (by omega))
        subst hq1
        simp only [beq_self_eq_true, ↓reduceIte] at hrun
        rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.arg la)] st.fresh hC ho
          have hxe : Lir.execList ρl mem ctx [.assign dst (.arg la)] = some (ρl.insert dst wa, mem) := by simp [lir_eval, ha]
          have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
            hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
          simp only [List.length_reverse] at hst
          exact ⟨0, ρl.insert dst wa, wa, by simpa [List.length_cons] using hst, by simpa using div1_word hwa,
            by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
        · rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.arg (.imm 1))] st.fresh hC ho
          have hxe : Lir.execList ρl mem ctx [.assign dst (.arg (.imm 1))] = some (ρl.insert dst 1, mem) := by simp [lir_eval]
          have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
            hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
          simp only [List.length_reverse] at hst
          exact ⟨0, ρl.insert dst 1, 1, by simpa [List.length_cons] using hst, by simpa using mod1_word (p := p),
            by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
      · have hw3b : (wbi == 3) = false := beq_false_of_ne hw3
        simp only [hw3b, Bool.false_eq_true, ↓reduceIte] at hrun
        by_cases hw5 : wbi = 5
        · subst hw5
          have hq2 : q = 2 := natWord_inj_s hwb (natWord_of_lt (by omega))
          subst hq2
          simp only [beq_self_eq_true, ↓reduceIte] at hrun
          rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · obtain ⟨u, st1, hu, hass⟩ := run_bind hrun
            rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
            obtain ⟨hgu, hl1, ho1⟩ := SafeM.untag_safe la hu hl ho
            have hC1 : Ext C st1 := (SafeM.assign_safe dst (.bin .or .w64 u (.imm 1)) (assign_run _ _ _) hl1 ho1).1.ext hC
            obtain ⟨ρl1, hst1, hu1, -, hfr1⟩ := untag_exec hF hH hu hC1 ho hsup ha
            obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.bin .or .w64 u (.imm 1))] st1.fresh hC ho1
            have hxe : Lir.execList ρl1 mem ctx [.assign dst (.bin .or .w64 u (.imm 1))] =
                some (ρl1.insert dst ((wa >>> 1) ||| 1), mem) := by simp [lir_eval, hu1]
            have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
              hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
            simp only [List.length_reverse] at hst2
            exact ⟨0, ρl1.insert dst ((wa >>> 1) ||| 1), (wa >>> 1) ||| 1,
              hst1.trans (by simpa [List.length_cons] using hst2), by simpa using div2_word hwa, by simp,
              fun z hz hzd => by rw [Lir.env_insert_ne _ _ (Ne.symm hzd)]; exact hfr1 z hz⟩
          · rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
            obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.bin .and .w64 la (.imm 3))] st.fresh hC ho
            have hxe : Lir.execList ρl mem ctx [.assign dst (.bin .and .w64 la (.imm 3))] =
                some (ρl.insert dst (wa &&& 3), mem) := by simp [lir_eval, ha]
            have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
              hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
            simp only [List.length_reverse] at hst
            exact ⟨0, ρl.insert dst (wa &&& 3), wa &&& 3, by simpa [List.length_cons] using hst,
              by simpa using mod2_word hwa, by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
        · have hw5b : (wbi == 5) = false := beq_false_of_ne hw5
          simp only [hw5b, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases hw9 : wbi = 9
          · subst hw9
            have hq4 : q = 4 := natWord_inj_s hwb (natWord_of_lt (by omega))
            subst hq4
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · obtain ⟨u, st1, hbin, hass⟩ := run_bind hrun
              rw [bin_run] at hbin; simp only [Except.ok.injEq, Prod.mk.injEq] at hbin; obtain ⟨rfl, rfl⟩ := hbin
              rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
              let ss : List Lir.Stmt :=
                [.assign st.fresh (.bin .shr .w64 la (.imm 2)),
                 .assign dst (.bin .or .w64 (.v st.fresh) (.imm 1))]
              obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st.fresh + 1) (by simpa [ss] using hC) ho
              have hxe : Lir.execList ρl mem ctx ss =
                  some ((ρl.insert st.fresh (wa >>> 2)).insert dst ((wa >>> 2) ||| 1), mem) := by
                have h2 : (2 &&& 63 : Word) = 2 := by decide
                simp [ss, lir_eval, ha, h2]
              have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody)
                (by simp [ss, Lir.Stmt.isCall]) hxe
              simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst
              exact ⟨0, (ρl.insert st.fresh (wa >>> 2)).insert dst ((wa >>> 2) ||| 1), (wa >>> 2) ||| 1,
                by simpa [Nat.add_assoc] using hst, by simpa using div4_word hwa, by simp,
                fun z hz hzd => by rw [Lir.env_insert_ne _ _ (Ne.symm hzd),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz hsup))]⟩
            · rw [assign_run] at hrun; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun; subst hrun
              obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.bin .and .w64 la (.imm 7))] st.fresh hC ho
              have hxe : Lir.execList ρl mem ctx [.assign dst (.bin .and .w64 la (.imm 7))] =
                  some (ρl.insert dst (wa &&& 7), mem) := by simp [lir_eval, ha]
              have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
              simp only [List.length_reverse] at hst
              exact ⟨0, ρl.insert dst (wa &&& 7), wa &&& 7, by simpa [List.length_cons] using hst,
                by simpa using mod4_word hwa, by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
          · have hw9b : (wbi == 9) = false := beq_false_of_ne hw9
            simp only [hw9b, Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨u, st1, hu, hrest1⟩ := run_bind hrun
            obtain ⟨qv, st2, hbin, hass⟩ := run_bind hrest1
            rw [bin_run] at hbin; simp only [Except.ok.injEq, Prod.mk.injEq] at hbin; obtain ⟨rfl, rfl⟩ := hbin
            rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
            obtain ⟨hgu, hl1, ho1⟩ := SafeM.untag_safe la hu hl ho
            have hg2 := (SafeM.bin_safe o u (.imm (wbi >>> 1)) (bin_run st1 o u (.imm (wbi >>> 1))) hl1 ho1).1
            have hg3 := (SafeM.assign_safe dst (retag (.v st1.fresh)) (assign_run _ _ _)
              (SafeM.bin_safe o u (.imm (wbi >>> 1)) (bin_run st1 o u (.imm (wbi >>> 1))) hl1 ho1).2.1
              (SafeM.bin_safe o u (.imm (wbi >>> 1)) (bin_run st1 o u (.imm (wbi >>> 1))) hl1 ho1).2.2).1
            have hC1 : Ext C st1 := (hg2.trans hg3).ext hC
            obtain ⟨ρl1, hst1, hu1, -, hfr1⟩ := untag_exec hF hH hu hC1 ho hsup ha
            have hne0 : wbi >>> (1 : Word) ≠ 0 := untag_ne_zero hwb hqnz
            let qVal : Word := divModVal o (wa >>> 1) (wbi >>> 1)
            let wRes : Word := qVal + qVal + 1
            let ss : List Lir.Stmt :=
              [.assign st1.fresh (.bin o .w64 u (.imm (wbi >>> 1))),
               .assign dst (retag (.v st1.fresh))]
            obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st1.fresh + 1) (by simpa [ss] using hC) ho1
            have hxe : Lir.execList ρl1 mem ctx ss = some ((ρl1.insert st1.fresh qVal).insert dst wRes, mem) := by
              rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              · simp [ss, divModVal, retag, lir_eval, hu1, hne0, qVal, wRes, UInt64.mul_one]
            have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
              hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody)
              (by simp [ss, Lir.Stmt.isCall]) hxe
            simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst2
            have hnw : Rt.natWord (evalF p q) = some wRes := by
              rcases hoOp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · simp only [hqnz, ↓reduceIte, wRes, qVal, divModVal]; exact natDiv_word hwa hwb hqnz
              · simp only [hqnz, ↓reduceIte, wRes, qVal, divModVal]; exact natMod_word hwa hwb hqnz
            exact ⟨0, (ρl1.insert st1.fresh qVal).insert dst wRes, wRes,
              hst1.trans (by simpa [Nat.add_assoc] using hst2), hnw, by simp,
              fun z hz hzd => by
                rw [Lir.env_insert_ne _ _ (Ne.symm hzd),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hgu.fresh))]
                exact hfr1 z hz⟩

/-! ## Section 3: Narrow `wordBig` Simulation (`w ≠ .w64`) -/

private theorem width_size_le_2_32 {w : Width} (hw : w ≠ .w64) : w.size ≤ 2 ^ 32 := by
  cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw

private theorem width_size_dvd_2_63 {w : Width} (hw : w ≠ .w64) : w.size ∣ 2 ^ 63 := by
  cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw

private theorem width_size_dvd_2_64 {w : Width} (hw : w ≠ .w64) : w.size ∣ 2 ^ 64 := by
  cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw

private theorem retag_and_tagMask {w : Width} (hw : w ≠ .w64) {u : Word} {p : Nat}
    (hmod : u.toNat % w.size = p % w.size) :
    let t := u + u * X86.Scale.one.word + Lir.dispWord 1
    Rt.natWord (p % w.size) = some (t &&& Lower.tagMask w) := by
  have hszLt : w.size ≤ 2 ^ 32 := width_size_le_2_32 hw
  have hpos : 0 < w.size := by cases w <;> decide
  have hlt : p % w.size < Rt.natLimit := by
    have := Nat.mod_lt p hpos; unfold Rt.natLimit; omega
  rw [natWord_of_lt hlt]; congr 1; apply UInt64.toNat_inj.mp
  have ht : u + u * X86.Scale.one.word + Lir.dispWord 1 = UInt64.ofNat (2 * u.toNat + 1) := by
    apply UInt64.toNat_inj.mp
    rw [show X86.Scale.one.word = 1 from rfl, show Lir.dispWord 1 = 1 from rfl, UInt64.mul_one,
      UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : Word).toNat = 1 from rfl,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  rw [ht, UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  have htm : (Lower.tagMask w).toNat = 2 ^ (w.bits + 1) - 1 := by
    cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw
  have h2sz : 2 ^ (w.bits + 1) = 2 * w.size := by
    cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw
  have hdvd : 2 * w.size ∣ 2 ^ 64 := by
    cases w with | w8 => decide | w16 => decide | w32 => decide | w64 => exact absurd rfl hw
  rw [htm, Nat.and_two_pow_sub_one_eq_mod, h2sz, Nat.mod_mod_of_dvd _ hdvd]
  rw [Nat.mod_eq_of_lt (show 2 * (p % w.size) + 1 < 2 ^ 64 by have := Nat.mod_lt p hpos; omega)]
  have h2u : (2 * u.toNat + 1) % (2 * w.size) = 2 * (u.toNat % w.size) + 1 := by
    have hdiv := Nat.div_add_mod u.toNat w.size
    have hrem := Nat.mod_lt u.toNat hpos
    have : 2 * u.toNat + 1 = (2 * w.size) * (u.toNat / w.size) + (2 * (u.toNat % w.size) + 1) := by
      rw [Nat.mul_assoc]; omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h2u, hmod]

/-- **Complete simulation of `wordBig f dst w wo las` for narrow widths `w ≠ .w64`**,
returning a small tagged `SafeNatVal` with memory unchanged (or `FailsNoOvf`). -/
theorem wordBig_narrow_sim {f : FunId} {lp : Lir.Program} {ctx : Word}
    (hnoOvf : LirProgramNoOvf lp)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {dst : VReg} {w : Width} (hw : w ≠ .w64) {wo : WordOp} {las : List Lir.Arg}
    (hrun : (wordBig f dst w wo las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame) {b lim : Word}
    {ns : List Nat} {ws : List Word} {n : Nat}
    (hws : Lir.evalArgs ρl las = some ws)
    (hrel : ListRel (NarrowArgVal ctx b lim mem) ns ws)
    (hreads : ∀ la ∈ las, ArgReads sup la)
    (hnoImmBig : ∀ (i : Nat) w0 k, las[i]? = some (Lir.Arg.imm w0) → ns[i]? = some k → k < Rt.natLimit)
    (hsem : (Lam.Prim.word w wo).sem ns = some (.nat n)) :
    (∃ c ρl' wRes,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        SafeNatVal ctx b lim mem n wRes ∧ Rt.natWord n = some wRes ∧
        ρl'[dst]? = some wRes ∧
        ∀ z, z < sup → z ≠ dst → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hbeq : (w == .w64) = false := beq_false_of_ne hw
  unfold wordBig at hrun
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrun
  by_cases hof : wo = .ofNat
  · subst hof
    rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
    · simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
    · simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
      cases ha : la.eval ρl with
      | none => simp [ha] at hws
      | some wa =>
        simp [ha] at hws; subst hws
        cases hrel with
        | @cons p _ _ _ hpa hnil =>
          cases hnil
          simp only [Lam.Prim.sem] at hsem
          obtain ⟨_, _, _, rfl⟩ := Lam.wordSem_one hsem
          simp only [WordOp.eval, Src.WordResult.val]
          obtain ⟨u, st1, hfr, hrest1⟩ := run_bind hrun
          rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
          obtain ⟨_, st2, hnl, hrest2⟩ := run_bind hrest1
          obtain ⟨t, st3, htmp, hass⟩ := run_bind hrest2
          rw [temp_run] at htmp; simp only [Except.ok.injEq, Prod.mk.injEq] at htmp; obtain ⟨rfl, rfl⟩ := htmp
          rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
          have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
          obtain ⟨hgnl, hl2, ho2⟩ := SafeM.natValLow64_safe st.fresh la hnl hl1 ho
          have hgtmp := SafeM.temp_safe (retag (.v st.fresh)) (temp_run st2 _) hl2 ho2
          have hgass := (SafeM.assign_safe dst (.bin .and .w64 (.v st2.fresh) (.imm (tagMask w))) (assign_run _ _ _) hgtmp.2.1 hgtmp.2.2).1
          have hC2 : Ext C st2 := (hgtmp.1.trans hgass).ext hC
          have hreadLa : ArgReads (st.fresh + 1) la :=
            fun z hz => Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (hreads la (by simp) z hz) hsup)
          have hnlStep : ∃ c1 ρl1 wu,
              Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c1
                (Lir.atState mem ctx fn (off + st2.cur) st2.acc.length ρl1 rest) ∧
              ρl1[st.fresh]? = some wu ∧ wu.toNat % w.size = p % w.size ∧
              ∀ z, z < st.fresh → ρl1[z]? = ρl[z]? := by
            cases la with
            | imm w0 =>
              simp only [Lir.Arg.eval, Option.some.injEq] at ha; subst ha
              have hpLt : p < Rt.natLimit := hnoImmBig 0 w0 p rfl rfl
              have hnw : Rt.natWord p = some w0 := hpa.of_lt_limit hpLt
              simp only [natValLow64] at hnl
              rw [assign_run] at hnl; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hnl; subst hnl
              obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (.arg (.imm (w0 >>> 1)))] (st.fresh + 1) hC2 ho
              have hxe : Lir.execList ρl mem ctx [.assign st.fresh (.arg (.imm (w0 >>> 1)))] =
                  some (ρl.insert st.fresh (w0 >>> 1), mem) := by simp [lir_eval]
              have hst1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
                hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
              simp only [List.length_reverse] at hst1
              have hshr : (w0 >>> 1).toNat = p := by
                rw [natWord_of_lt hpLt, Option.some.injEq] at hnw; subst hnw
                rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', show (1 : Word).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftRight_eq_div_pow, Nat.pow_one,
                  Nat.mod_eq_of_lt (by unfold Rt.natLimit at hpLt; omega)]
                omega
              exact ⟨0, ρl.insert st.fresh (w0 >>> 1), w0 >>> 1, by simpa [List.length_cons] using hst1,
                by simp, by rw [hshr], fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)⟩
            | v y =>
              simp only [Lir.Arg.eval] at ha
              have hyLt : y < st.fresh + 1 := hreadLa y rfl
              rcases hpa with hnv | ⟨hodd, hshr⟩
              · obtain ⟨c1, ρl1, hst1, hru1, hfr1⟩ :=
                  natValLow64_full_sim (sup := st.fresh + 1) hF hH hnl hC2 hl1 (Nat.le_refl _)
                    ρl mem rest ha hnv.toNatVal
                have hmod : (UInt64.ofNat (p % 2 ^ 64)).toNat % w.size = p % w.size := by
                  rw [UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64),
                    Nat.mod_mod_of_dvd _ (width_size_dvd_2_64 hw)]
                exact ⟨c1, ρl1, UInt64.ofNat (p % 2 ^ 64), hst1, hru1, hmod,
                  fun z hz => hfr1 z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
              · have hcur : st.cur < st.next := hl.cur
                simp only [natValLow64, newLabel, close, openAt, freshReg, put, loc, StateT.run,
                  bind, StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet,
                  StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
                  Except.ok.injEq, Prod.mk.injEq, true_and] at hnl
                subst hnl
                let n0 := st.next; let rFast := st.fresh + 1
                let bCur : PBlock := {
                  params := st.params, body := st.acc.reverse,
                  term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }
                let bFast : PBlock := {
                  body := [.assign rFast (.bin .shr .w64 (.v y) (.imm 1))],
                  term := .jump ⟨.loc (n0 + 2), [.v rFast]⟩ }
                obtain ⟨lbk, hresCur, hlb⟩ := hH (hC2.done (j := st.cur) (b := bCur) (by
                  simp only [NatMap.get?_insert]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp [bCur, n0, loc]))
                obtain ⟨-, hlbody, hlterm⟩ := resolveBlock_ok hresCur
                simp only [bCur, resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind,
                  pure, Except.pure, Except.ok.injEq] at hlterm
                obtain ⟨fb, hresF, hfb⟩ := hH (hC2.done (j := n0) (b := bFast) (by
                  simp only [NatMap.get?_insert]; rw [ite_eq_right (by omega)]; simp [bFast, n0, rFast]))
                obtain ⟨hfp, hfbody, hfterm⟩ := resolveBlock_ok hresF
                simp only [bFast, resolveTerm, resolveEdge, resolveTgt, bind, Except.bind,
                  pure, Except.pure, Except.ok.injEq] at hfterm
                obtain ⟨jb0, hjb0, hjp0, -⟩ := hC2.cur ho2
                obtain ⟨jb, hresJ, hjb⟩ := hH hjb0
                obtain ⟨hjp, -, -⟩ := resolveBlock_ok hresJ
                have hjparams : jb.params = [st.fresh] := hjp.trans hjp0
                have hlpos : st.acc.length = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp [bCur]
                have htz : Lir.Cond.holds .tz .w64 wa 1 = false := by simp [Lir.Cond.holds, hodd]
                have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
                  (e := ⟨off + n0, []⟩) (vals := []) (va := wa) (vb := 1)
                  hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval, ha]) rfl (by simp [htz]) rfl
                  hfb (by simp [hfp, bFast, Lir.bindParams])
                have hxf : Lir.execList ρl mem ctx bFast.body = some (ρl.insert rFast (wa >>> 1), mem) := by
                  simp [bFast, lir_eval, ha]
                have hsf := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
                  hF hfb (by simpa [bFast] using hfbody) (by simp [bFast, Lir.Stmt.isCall]) hxf
                simp only [List.length_nil, Nat.zero_add] at hsf
                have hfpos : 1 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp [bFast]
                have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
                  (ρ := ρl.insert rFast (wa >>> 1)) (e := ⟨off + (n0 + 2), [.v rFast]⟩)
                  (vals := [wa >>> 1]) (ρ' := (ρl.insert rFast (wa >>> 1)).insert st.fresh (wa >>> 1))
                  hF hfb hfpos hfterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb
                  (by simp [hjparams, Lir.bindParams])
                refine ⟨_, (ρl.insert rFast (wa >>> 1)).insert st.fresh (wa >>> 1), wa >>> 1,
                  (Lir.star_of_step hbr).trans (hsf.trans (Lir.star_of_step hjmp)), by simp,
                  by rw [hshr, Nat.mod_mod_of_dvd _ (width_size_dvd_2_63 hw)], ?_⟩
                intro z hz
                rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hz),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hz))]
          obtain ⟨c1, ρl1, wu, hst1, hru1, hmod, hfr1⟩ := hnlStep
          let tv : Word := wu + wu * X86.Scale.one.word + Lir.dispWord 1
          let wRes : Word := tv &&& Lower.tagMask w
          let ss : List Lir.Stmt :=
            [.assign st2.fresh (retag (.v st.fresh)),
             .assign dst (.bin .and .w64 (.v st2.fresh) (.imm (Lower.tagMask w)))]
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st2.fresh + 1) (by simpa [ss] using hC) ho2
          have hxs : Lir.execList ρl1 mem ctx ss = some ((ρl1.insert st2.fresh tv).insert dst wRes, mem) := by
            simp [ss, lir_eval, retag, hru1, tv, wRes]
          have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st2.acc.reverse) (post := post)
            hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody) (by simp [ss, Lir.Stmt.isCall]) hxs
          simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst2
          have hnw : Rt.natWord (p % w.size) = some wRes := retag_and_tagMask hw hmod
          left
          refine ⟨c1 + 0, (ρl1.insert st2.fresh tv).insert dst wRes, wRes,
            hst1.trans (by simpa [Nat.add_assoc] using hst2), .small hnw, hnw, by simp, ?_⟩
          intro z hz hzd
          rw [Lir.env_insert_ne _ _ (Ne.symm hzd),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hz hsup)) hgnl.fresh))]
          exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
    · simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
  · -- Non-`ofNat`: every operand in `ns` is `< w.size ≤ 2^32 < Rt.natLimit`, so `NarrowArgVal` → `Rt.natWord`!
    have hrunW : (Lower.word f dst w wo las).run st = .ok ((), st') := by
      cases wo <;> first | exact absurd rfl hof | exact hrun
    have hnatRel : ListRel (fun k wd => Rt.natWord k = some wd) ns ws := by
      have hbd : ∀ k ∈ ns, k < Rt.natLimit := by
        have hsz : w.size ≤ 2 ^ 32 := width_size_le_2_32 hw
        unfold Rt.natLimit
        rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩
        · intro _ h; cases h
        · obtain ⟨_, _, hcase, _⟩ := Lam.wordSem_one hsem
          rcases hcase with heq | hlt
          · exact absurd heq hof
          · intro k hk; simp at hk; subst hk; omega
        · simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, h1, h2, _⟩ := Lam.wordSem_two hsem
          intro k hk; simp at hk; rcases hk with rfl | rfl <;> omega
        · simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, h1, h2, h3, _⟩ := Lam.wordSem_three hsem
          intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> omega
        · simp [Lam.Prim.sem, Lam.wordSem] at hsem
      clear hws hrun hrunW hsem hnoImmBig
      induction hrel with
      | nil => exact .nil
      | @cons k wd ks wds hkd _ ih =>
        exact .cons (hkd.of_lt_limit (hbd k (by simp))) (ih fun m hm => hbd m (by simp [hm]))
    by_cases hcode : natCodeOp wo = false
    · let emptyT : Tables := { ctors := [], known := {}, bools := none, natPow := 0, natGcd := 0 }
      have hrunP : (Lower.primitive f emptyT dst (.word w wo) las).run st = .ok ((), st') := hrunW
      have hcore := word_core (ctx := ctx) hF hH hrunP hC hl ho hsup hcode
      rcases hcore ρl mem rest ns ws n hws hnatRel hreads hsem with
        ⟨c, ρl', wRes, hstar, hnw, hrx, hfr⟩ | hfail
      · exact Or.inl ⟨c, ρl', wRes, hstar, .small hnw, hnw, hrx, hfr⟩
      · exact Or.inr (failsNoOvf_of_noNatOverflow hnoOvf hfail)
    · -- 5 `natCodeOp = true` ops: `div`, `mod`, `land`, `lor`, `xor`
      cases wo with
      | div =>
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
        all_goals try (simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrunW)
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
        cases ha : la.eval ρl with | none => simp [ha] at hws | some wa =>
        cases hbl : lb.eval ρl with | none => simp [ha, hbl] at hws | some wb =>
        simp [ha, hbl] at hws; subst hws
        cases hnatRel; rename_i p _ hwa h1; cases h1; rename_i q _ hwb h2; cases h2
        simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, _, rfl⟩ := Lam.wordSem_two hsem
        have hEq : (WordOp.div.eval w p q).val = (if q = 0 then 0 else p / q) := by
          by_cases hq : q = 0 <;> simp [WordOp.eval, Src.WordResult.val, hq]
        rw [hEq]
        obtain ⟨c, ρl', wRes, hstar, hnw, hrx, hfr⟩ :=
          divMod_core_sim hF hH (Or.inl ⟨rfl, rfl, rfl⟩) hrunW hC hl ho hsup ha hbl hwa hwb
            (hreads la (by simp)) (hreads lb (by simp))
        exact Or.inl ⟨c, ρl', wRes, hstar, .small hnw, hnw, hrx, hfr⟩
      | mod =>
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
        all_goals try (simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrunW)
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
        cases ha : la.eval ρl with | none => simp [ha] at hws | some wa =>
        cases hbl : lb.eval ρl with | none => simp [ha, hbl] at hws | some wb =>
        simp [ha, hbl] at hws; subst hws
        cases hnatRel; rename_i p _ hwa h1; cases h1; rename_i q _ hwb h2; cases h2
        simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, _, rfl⟩ := Lam.wordSem_two hsem
        have hEq : (WordOp.mod.eval w p q).val = (if q = 0 then p else p % q) := by
          by_cases hq : q = 0 <;> simp [WordOp.eval, Src.WordResult.val, hq]
        rw [hEq]
        obtain ⟨c, ρl', wRes, hstar, hnw, hrx, hfr⟩ :=
          divMod_core_sim hF hH (Or.inr ⟨rfl, rfl, rfl⟩) hrunW hC hl ho hsup ha hbl hwa hwb
            (hreads la (by simp)) (hreads lb (by simp))
        exact Or.inl ⟨c, ρl', wRes, hstar, .small hnw, hnw, hrx, hfr⟩
      | land =>
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
        all_goals try (simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrunW)
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
        cases ha : la.eval ρl with | none => simp [ha] at hws | some wa =>
        cases hbl : lb.eval ρl with | none => simp [ha, hbl] at hws | some wb =>
        simp [ha, hbl] at hws; subst hws
        cases hnatRel; rename_i p _ hwa h1; cases h1; rename_i q _ hwb h2; cases h2
        simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, _, rfl⟩ := Lam.wordSem_two hsem
        change (assign dst _).run st = .ok ((), st') at hrunW; rw [assign_run] at hrunW
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrunW; subst hrunW
        obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.bin .and .w64 la lb)] st.fresh hC ho
        have hxe : Lir.execList ρl mem ctx [.assign dst (.bin .and .w64 la lb)] = some (ρl.insert dst (wa &&& wb), mem) := by
          simp [lir_eval, ha, hbl]
        have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
          hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
        simp only [List.length_reverse] at hst
        have hnw : Rt.natWord (WordOp.land.eval w p q).val = some (wa &&& wb) := natLand_word hwa hwb
        exact Or.inl ⟨0, ρl.insert dst (wa &&& wb), wa &&& wb, by simpa [List.length_cons] using hst,
          .small hnw, hnw, by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
      | lor =>
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
        all_goals try (simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrunW)
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
        cases ha : la.eval ρl with | none => simp [ha] at hws | some wa =>
        cases hbl : lb.eval ρl with | none => simp [ha, hbl] at hws | some wb =>
        simp [ha, hbl] at hws; subst hws
        cases hnatRel; rename_i p _ hwa h1; cases h1; rename_i q _ hwb h2; cases h2
        simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, _, rfl⟩ := Lam.wordSem_two hsem
        change (assign dst _).run st = .ok ((), st') at hrunW; rw [assign_run] at hrunW
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrunW; subst hrunW
        obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign dst (.bin .or .w64 la lb)] st.fresh hC ho
        have hxe : Lir.execList ρl mem ctx [.assign dst (.bin .or .w64 la lb)] = some (ρl.insert dst (wa ||| wb), mem) := by
          simp [lir_eval, ha, hbl]
        have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
          hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
        simp only [List.length_reverse] at hst
        have hnw : Rt.natWord (WordOp.lor.eval w p q).val = some (wa ||| wb) := natLor_word hwa hwb
        exact Or.inl ⟨0, ρl.insert dst (wa ||| wb), wa ||| wb, by simpa [List.length_cons] using hst,
          .small hnw, hnw, by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd)⟩
      | xor =>
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩
        all_goals try (simp [Lower.word, Lower.wordNarrow, hw, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrunW)
        simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
        cases ha : la.eval ρl with | none => simp [ha] at hws | some wa =>
        cases hbl : lb.eval ρl with | none => simp [ha, hbl] at hws | some wb =>
        simp [ha, hbl] at hws; subst hws
        cases hnatRel; rename_i p _ hwa h1; cases h1; rename_i q _ hwb h2; cases h2
        simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, _, rfl⟩ := Lam.wordSem_two hsem
        obtain ⟨d, st1, hbin, hass⟩ := run_bind hrunW
        rw [bin_run] at hbin; simp only [Except.ok.injEq, Prod.mk.injEq] at hbin; obtain ⟨rfl, rfl⟩ := hbin
        rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
        let ss : List Lir.Stmt :=
          [.assign st.fresh (.bin .xor .w64 la lb),
           .assign dst (.bin .or .w64 (.v st.fresh) (.imm 1))]
        obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st.fresh + 1) (by simpa [ss] using hC) ho
        have hxe : Lir.execList ρl mem ctx ss =
            some ((ρl.insert st.fresh (wa ^^^ wb)).insert dst ((wa ^^^ wb) ||| 1), mem) := by
          simp [ss, lir_eval, ha, hbl]
        have hst := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse) (post := post)
          hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody) (by simp [ss, Lir.Stmt.isCall]) hxe
        simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst
        have hnw : Rt.natWord (WordOp.xor.eval w p q).val = some ((wa ^^^ wb) ||| 1) := natXor_word hwa hwb
        exact Or.inl ⟨0, (ρl.insert st.fresh (wa ^^^ wb)).insert dst ((wa ^^^ wb) ||| 1), (wa ^^^ wb) ||| 1,
          by simpa [Nat.add_assoc] using hst, .small hnw, hnw, by simp,
          fun z hz hzd => by rw [Lir.env_insert_ne _ _ (Ne.symm hzd),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hz hsup))]⟩
      | _ => simp [natCodeOp] at hcode

/-! ## Section 4: Complete `primitiveRepBig_sim` (ALL Arms, Zero `.natOverflow`) -/

private theorem primitiveRepBig_nonWord (f : FunId) (T : Tables) (procs : BigNatProcs) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (x : VReg) (op : Lam.Prim) (as : List Fir.Arg)
    (hnonW : ∀ w wo, op ≠ .word w wo) :
    primitiveRepBig f T procs fc sc bc x op as =
    (match compareOf op, as with
     | some cond, [a, b] =>
       if cmpIsStrictWord64 fc a b then do
         let [la, lb] ← operandsRaw64Big f fc [a, b] | throw (Error.prim f op)
         let some (t, e) := T.bools | throw (Error.noBool f)
         assign x (.select cond .w64 la lb (.imm t) (.imm e))
       else do
         let las ← operandsNatValBig f fc sc bc [a, b]
         primitiveBig f { bools := T.bools, procs } x op las
     | _, _ => do
       let las ← operandsNatValBig f fc sc bc as
       primitiveBig f { bools := T.bools, procs } x op las) := by
  cases op with
  | word w wo => exact absurd rfl (hnonW w wo)
  | _ => rfl

/-- Helper: `Own.natArgs vs = some ns` implies `vs = ns.map (fun n => .lit (.nat n))`. -/
theorem natArgs_eq_map : ∀ {vs : List Own.RVal} {ns : List Nat},
    Own.natArgs vs = some ns → vs = ns.map (fun n => Own.RVal.lit (.nat n))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Own.natArgs] at h
  | .lit (.nat k) :: vs, ns, h => by
    simp only [Own.natArgs] at h
    cases hrest : Own.natArgs vs with
    | none => simp [hrest] at h
    | some ns' =>
      simp only [hrest, Option.map_some, Option.some.injEq] at h
      subst h
      simp [natArgs_eq_map hrest]
  | .lit (.str _) :: _, _, h => by simp [Own.natArgs] at h
  | .ctor0 _ :: _, _, h => by simp [Own.natArgs] at h
  | .loc _ :: _, _, h => by simp [Own.natArgs] at h
  | .erased :: _, _, h => by simp [Own.natArgs] at h

/-- **Unified Phase 4 Rep-Aware Primitive Simulation (`primitiveRepBig_sim`)**:
Covers **EVERY arm** of `Rt.BigNat.primitiveRepBig` (`.word .w64`, widening `.convert .w64`,
narrow `.word w`, strict 64-bit `cmpIsStrictWord64` comparisons, and ALL 16 arbitrary-precision
`Nat` primitives) under `BigNatRuntimeEnv`, `BumpAt`, `BigHeapExt`, `RepEnvRel`, and `FailsNoOvf`! -/
theorem primitiveRepBig_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (hnoOvf : LirProgramNoOvf lp)
    (hT : BoolsOk T)
    (hbool : T.bools = some (tWord, fWord))
    (hnoRodata : bc.rodataAddrs = [])
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hrun : (primitiveRepBig f T procs fc sc bc x op as).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh) (hx : x < sup)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {H H' : Own.Heap} {v : Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (hr : Own.evalRhs .immortal (ownTables T) ρ H (.fir (.prim op as)) = .ok (v, H'))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hretRep : (∀ w wo, op ≠ .word w wo) → fc.varRep x = .tobj ∨ fc.varRep x = .obj ∨ fc.varRep x = .erased) :
    H' = H ∧
    ((∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        RepValBig T Pw ctx b' lim mem' (fc.varRep x) v w ∧
        ρl'[x]? = some w ∧
        ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
      FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)) := by
  obtain ⟨rfl, vs, hvs, hpres⟩ := evalRhs_prim hr
  refine ⟨rfl, ?_⟩
  simp only [Own.primResult] at hpres
  cases hna : Own.natArgs vs with
  | none => simp [hna] at hpres
  | some ns =>
    have hvsMap : vs = ns.map (fun n => Own.RVal.lit (.nat n)) := natArgs_eq_map hna
    rw [hvsMap] at hvs
    simp only [hna] at hpres
    cases hsem : op.sem ns with
    | none => simp [hsem] at hpres
    | some pr =>
      simp only [hsem] at hpres
      by_cases hword : ∃ w wo, op = .word w wo
      · rcases hword with ⟨w, wo, rfl⟩
        cases pr with
        | bool bv => exact absurd hsem (Lam.wordSem_ne_bool w wo ns bv)
        | nat n =>
          simp only [Sem.Result.ok.injEq] at hpres; subst hpres
          by_cases hw64 : w = .w64
          · subst hw64
            unfold primitiveRepBig at hrun; dsimp only at hrun
            by_cases htoNat : wo = .toNat
            · subst htoNat
              rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
              · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
              · cases ns with
                | nil =>
                  simp only [List.map_nil, Own.evalArgs] at hvs
                  cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                | cons p ns' =>
                  cases ns' with
                  | cons _ _ =>
                    simp only [List.map_cons, Own.evalArgs] at hvs
                    cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                  | nil =>
                    simp only [List.map_cons, List.map_nil, Own.evalArgs] at hvs
                    cases ha : Own.evalArg ρ a with
                    | none => simp [ha] at hvs
                    | some va =>
                      simp only [ha, Option.some.injEq, List.cons.injEq, and_true] at hvs; subst hvs
                      simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, hcase, hnEq⟩ := Lam.wordSem_one hsem
                      have hpLt : p < 2 ^ 64 := by
                        rcases hcase with h | h
                        · cases h
                        · simpa [Width.size, Width.bits] using h
                      simp only [WordOp.eval, Src.WordResult.val] at hnEq; subst hnEq
                      obtain ⟨la, st1, hop, hfin⟩ := run_bind hrun
                      obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandRaw64Big_safe f fc a hop hl ho
                      have hC1 : Ext C st1 := (SafeM.finishRaw64Big_safe x (fc.varRep x) la hfin hl1 ho1).1.ext hC
                      obtain ⟨c1, ρl1, w1, hst1, hla1, hread1, hw1, -, hfr1⟩ :=
                        operandRaw64Big_full_sim hF hH hop hC1 hl hsup hρ ha (hvars a (by simp)) (.inl ⟨n, rfl⟩)
                      have hw1Eq : w1 = UInt64.ofNat n := by rw [hw1 n rfl, Nat.mod_eq_of_lt hpLt]
                      subst hw1Eq
                      rcases finishRaw64Big_full_sim (sup := st1.fresh) hF hH hfin hC hl1 ho1 (Nat.le_refl _)
                          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh) hread1 ρl1 mem rest hb hla1 with
                        ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hv2, hrx2, hfr2⟩ | hfail2
                      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpLt] at hv2
                        left
                        refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext2, hb2, hble2, hv2, hrx2, ?_⟩
                        intro z hz hzx
                        rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                        exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                      · exact Or.inr (hfail2.prepend hst1)
              · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
            · by_cases hconv : ∃ w', wo = .convert w'
              · rcases hconv with ⟨w', rfl⟩
                by_cases hw' : w' = .w64
                · subst hw'
                  simp only [BEq.rfl, ↓reduceIte] at hrun
                  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
                  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
                  · cases ns with
                    | nil =>
                      simp only [List.map_nil, Own.evalArgs] at hvs
                      cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                    | cons p ns' =>
                      cases ns' with
                      | cons _ _ =>
                        simp only [List.map_cons, Own.evalArgs] at hvs
                        cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                      | nil =>
                        simp only [List.map_cons, List.map_nil, Own.evalArgs] at hvs
                        cases ha : Own.evalArg ρ a with
                        | none => simp [ha] at hvs
                        | some va =>
                          simp only [ha, Option.some.injEq, List.cons.injEq, and_true] at hvs; subst hvs
                          simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, hcase, hnEq⟩ := Lam.wordSem_one hsem
                          have hpLt : p < 2 ^ 64 := by
                            rcases hcase with h | h
                            · cases h
                            · simpa [Width.size, Width.bits] using h
                          simp only [WordOp.eval, Src.WordResult.val] at hnEq; subst hnEq
                          obtain ⟨la, st1, hop, hfin⟩ := run_bind hrun
                          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandRaw64Big_safe f fc a hop hl ho
                          have hC1 : Ext C st1 := (SafeM.finishRaw64Big_safe x (fc.varRep x) la hfin hl1 ho1).1.ext hC
                          obtain ⟨c1, ρl1, w1, hst1, hla1, hread1, hw1, -, hfr1⟩ :=
                            operandRaw64Big_full_sim hF hH hop hC1 hl hsup hρ ha (hvars a (by simp)) (.inl ⟨n, rfl⟩)
                          have hw1Eq : w1 = UInt64.ofNat n := by rw [hw1 n rfl, Nat.mod_eq_of_lt hpLt]
                          subst hw1Eq
                          rcases finishRaw64Big_full_sim (sup := st1.fresh) hF hH hfin hC hl1 ho1 (Nat.le_refl _)
                              (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh) hread1 ρl1 mem rest hb hla1 with
                            ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hv2, hrx2, hfr2⟩ | hfail2
                          · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpLt] at hv2
                            left
                            refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext2, hb2, hble2, hv2, hrx2, ?_⟩
                            intro z hz hzx
                            rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                            exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                          · exact Or.inr (hfail2.prepend hst1)
                  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
                · have hbeq' : (w' == .w64) = false := beq_false_of_ne hw'
                  simp only [hbeq', Bool.false_eq_true, ↓reduceIte] at hrun
                  rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩
                  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
                  · cases ns with
                    | nil =>
                      simp only [List.map_nil, Own.evalArgs] at hvs
                      cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                    | cons p ns' =>
                      cases ns' with
                      | cons _ _ =>
                        simp only [List.map_cons, Own.evalArgs] at hvs
                        cases h1 : Own.evalArg ρ a <;> simp [h1] at hvs
                      | nil =>
                        simp only [List.map_cons, List.map_nil, Own.evalArgs] at hvs
                        cases ha : Own.evalArg ρ a with
                        | none => simp [ha] at hvs
                        | some va =>
                          simp only [ha, Option.some.injEq, List.cons.injEq, and_true] at hvs; subst hvs
                          simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, hcase, hnEq⟩ := Lam.wordSem_one hsem
                          have hpLt : p < 2 ^ 64 := by
                            rcases hcase with h | h
                            · cases h
                            · simpa [Width.size, Width.bits] using h
                          have hnotLe : ¬ (Width.w64.bits ≤ w'.bits) := by
                            cases w' with | w64 => exact absurd rfl hw' | w8 | w16 | w32 => decide
                          simp only [WordOp.eval, Src.WordResult.val, hnotLe, ↓reduceIte] at hnEq; subst hnEq
                          obtain ⟨la, st1, hop, hrest1⟩ := run_bind hrun
                          obtain ⟨mReg, st2, hbin, hass⟩ := run_bind hrest1
                          rw [bin_run] at hbin; simp only [Except.ok.injEq, Prod.mk.injEq] at hbin; obtain ⟨rfl, rfl⟩ := hbin
                          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandRaw64Big_safe f fc a hop hl ho
                          have hgBin := SafeM.bin_safe .and la (.imm (UInt64.ofNat (w'.size - 1))) (bin_run st1 _ _ _) hl1 ho1
                          have hgAss : Grows { st1 with fresh := st1.fresh + 1, acc := .assign st1.fresh (.bin .and .w64 la (.imm (UInt64.ofNat (w'.size - 1)))) :: st1.acc } st' := by
                            cases hrx' : fc.varRep x <;> rw [hrx'] at hass <;> exact (SafeM.assign_safe _ _ hass hgBin.2.1 hgBin.2.2).1
                          have hC1 : Ext C st1 := (hgBin.1.trans hgAss).ext hC
                          obtain ⟨c1, ρl1, w1, hst1, hla1, -, hw1, -, hfr1⟩ :=
                            operandRaw64Big_full_sim hF hH hop hC1 hl hsup hρ ha (hvars a (by simp)) (.inl ⟨p, rfl⟩)
                          have hw1Eq : w1 = UInt64.ofNat p := by rw [hw1 p rfl, Nat.mod_eq_of_lt hpLt]
                          subst hw1Eq
                          have hpos' : 0 < w'.size := by cases w' <;> decide
                          have hszLe : w'.size ≤ 2 ^ 32 := width_size_le_2_32 hw'
                          have hmv : UInt64.ofNat p &&& UInt64.ofNat (w'.size - 1) = UInt64.ofNat (p % w'.size) := by
                            apply UInt64.toNat_inj.mp
                            rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
                              Nat.mod_eq_of_lt hpLt, Nat.mod_eq_of_lt (by omega),
                              Nat.mod_eq_of_lt (by have := Nat.mod_lt p hpos'; omega)]
                            have hpow : w'.size = 2 ^ w'.bits := by cases w' <;> decide
                            rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
                          have hmodLtLim : p % w'.size < Rt.natLimit := by
                            have := Nat.mod_lt p hpos'; unfold Rt.natLimit; omega
                          have hmodLt64 : p % w'.size < 2 ^ 64 := by unfold Rt.natLimit at hmodLtLim; omega
                          have hretag : UInt64.ofNat (p % w'.size) + UInt64.ofNat (p % w'.size) + 1 =
                              UInt64.ofNat (2 * (p % w'.size) + 1) := by
                            apply UInt64.toNat_inj.mp
                            have h2a : p % w'.size + p % w'.size < 2 ^ 64 := by unfold Rt.natLimit at hmodLtLim; omega
                            have h2a1 : 2 * (p % w'.size) + 1 < 2 ^ 64 := by unfold Rt.natLimit at hmodLtLim; omega
                            simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : Word).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt hmodLt64, Nat.mod_eq_of_lt h2a, Nat.mod_eq_of_lt h2a1]
                            rw [Nat.mod_eq_of_lt (by omega)]
                            omega
                          cases hrx : fc.varRep x <;> rw [hrx] at hass <;>
                          · rw [assign_run] at hass; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hass; subst hass
                            first
                            | (let ss : List Lir.Stmt :=
                                [.assign st1.fresh (.bin .and .w64 la (.imm (UInt64.ofNat (w'.size - 1)))),
                                 .assign x (.arg (.v st1.fresh))]
                               obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st1.fresh + 1) (by simpa [ss] using hC) ho1
                               have hxe : Lir.execList ρl1 mem ctx ss =
                                   some ((ρl1.insert st1.fresh (UInt64.ofNat (p % w'.size))).insert x (UInt64.ofNat (p % w'.size)), mem) := by
                                 simp [ss, lir_eval, hla1, hmv]
                               have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
                                 hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody) (by simp [ss, Lir.Stmt.isCall]) hxe
                               simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst2
                               exact Or.inl ⟨c1 + 0, (ρl1.insert st1.fresh (UInt64.ofNat (p % w'.size))).insert x (UInt64.ofNat (p % w'.size)),
                                 mem, b, UInt64.ofNat (p % w'.size), hst1.trans (by simpa [Nat.add_assoc] using hst2),
                                 .refl ctx mem, hb, Nat.le_refl _, (by first | exact ⟨hmodLt64, rfl⟩ | trivial), by simp,
                                 fun z hz hzx => by
                                   rw [Lir.env_insert_ne _ _ (Ne.symm hzx),
                                     Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh))]
                                   exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)⟩)
                            | (let ss : List Lir.Stmt :=
                                [.assign st1.fresh (.bin .and .w64 la (.imm (UInt64.ofNat (w'.size - 1)))),
                                 .assign x (retag (.v st1.fresh))]
                               obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH ss (st1.fresh + 1) (by simpa [ss] using hC) ho1
                               let wT : Word := UInt64.ofNat (2 * (p % w'.size) + 1)
                               have hxe : Lir.execList ρl1 mem ctx ss =
                                   some ((ρl1.insert st1.fresh (UInt64.ofNat (p % w'.size))).insert x wT, mem) := by
                                 simp only [ss, lir_eval, retag, hla1, hmv, wT]
                                 simp [hretag]
                               have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
                                 hF hB (by simpa [ss, List.reverse_cons, List.append_assoc] using hbody) (by simp [ss, Lir.Stmt.isCall]) hxe
                               simp only [List.length_reverse, ss, List.length_cons, List.length_nil] at hst2
                               have hnv : SafeNatVal ctx b lim mem (p % w'.size) wT := .small (natWord_of_lt hmodLtLim)
                               exact Or.inl ⟨c1 + 0, (ρl1.insert st1.fresh (UInt64.ofNat (p % w'.size))).insert x wT,
                                 mem, b, wT, hst1.trans (by simpa [Nat.add_assoc] using hst2),
                                 .refl ctx mem, hb, Nat.le_refl _, (by first | exact hnv | exact Or.inl hnv), by simp,
                                 fun z hz hzx => by
                                   rw [Lir.env_insert_ne _ _ (Ne.symm hzx),
                                     Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh))]
                                   exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)⟩)
                  · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
              · by_cases hofNat : wo = .ofNat
                · subst hofNat
                  obtain ⟨las, st1, hops, hrest⟩ := run_bind hrun
                  obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc as hops hl ho
                  have hC1 : Ext C st1 := by
                    by_cases hrx : fc.varRep x = .word
                    · simp only [hrx, BEq.rfl, ↓reduceIte] at hrest
                      exact (SafeM.wordRaw64_safe f x .ofNat las hrest hl1 ho1).1.ext hC
                    · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                      simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                      obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                      obtain ⟨_, st3, hw64, hfin⟩ := run_bind hrest2
                      obtain ⟨hgf, hl2, ho2⟩ := SafeM.freshReg_safe hfr hl1 ho1
                      obtain ⟨hgw, hl3, ho3⟩ := SafeM.wordRaw64_safe f tmp .ofNat las hw64 hl2 ho2
                      obtain ⟨hgfin, -, -⟩ := SafeM.finishRaw64Big_safe x (fc.varRep x) (.v tmp) hfin hl3 ho3
                      exact (hgf.trans (hgw.trans hgfin)).ext hC
                  obtain ⟨c1, ρl1, ws1, hst1, hlas1, hread1, hrel1, hfr1⟩ :=
                    operandsRaw64Big_full_sim hF hH hops hC1 hl ho hsup hρ hvs hvars
                  cases hrel1 with
                  | nil => simp [Lam.Prim.sem, Lam.wordSem] at hsem
                  | @cons p w1 ns' ws' hw1 hnil =>
                    cases hnil with
                    | @cons _ _ l _ _ _ =>
                      rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [Lam.Prim.sem, Lam.wordSem, WordOp.arity] at hsem
                    | nil =>
                      simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, _, rfl⟩ := Lam.wordSem_one hsem
                      simp only [WordOp.eval, Src.WordResult.val]
                      rcases las with _ | ⟨la, _ | ⟨la2, restL⟩⟩
                      · simp [Lir.evalArgs] at hlas1
                      · simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
                        cases hla : la.eval ρl1 with
                        | none => simp [hla] at hlas1
                        | some w1' =>
                          simp [hla] at hlas1
                          subst hlas1; subst hw1
                          have hmodLt64 : p % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt p (by decide)
                          by_cases hrx : fc.varRep x = .word
                          · simp only [hrx, BEq.rfl, ↓reduceIte, wordRaw64] at hrest
                            rw [assign_run] at hrest; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrest; subst hrest
                            obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.arg la)] st1.fresh hC ho1
                            have hxe : Lir.execList ρl1 mem ctx [.assign x (.arg la)] =
                                some (ρl1.insert x (UInt64.ofNat (p % 2 ^ 64)), mem) := by simp [lir_eval, hla]
                            have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
                              hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
                            simp only [List.length_reverse, List.length_cons, List.length_nil] at hst2
                            left
                            refine ⟨c1 + 0, ρl1.insert x (UInt64.ofNat (p % 2 ^ 64)), mem, b, UInt64.ofNat (p % 2 ^ 64),
                              hst1.trans (by simpa [Nat.add_assoc] using hst2), .refl ctx mem, hb, Nat.le_refl _,
                              by rw [hrx]; exact ⟨hmodLt64, rfl⟩, by simp, fun z hz hzx => by
                                rw [Lir.env_insert_ne _ _ (Ne.symm hzx)]; exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)⟩
                          · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                            simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                            obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                            rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
                            obtain ⟨_, st3, hw64, hfin⟩ := run_bind hrest2
                            simp only [wordRaw64] at hw64
                            rw [assign_run] at hw64; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hw64; subst hw64
                            have hl3 : Labels { st1 with fresh := st1.fresh + 1, acc := .assign st1.fresh (.arg la) :: st1.acc } :=
                              ⟨hl1.cur, hl1.done⟩
                            have hC3 : Ext C { st1 with fresh := st1.fresh + 1, acc := .assign st1.fresh (.arg la) :: st1.acc } :=
                              (SafeM.finishRaw64Big_safe x (fc.varRep x) (.v st1.fresh) hfin hl3 ho1).1.ext hC
                            obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st1.fresh (.arg la)] (st1.fresh + 1) hC3 ho1
                            have hxe : Lir.execList ρl1 mem ctx [.assign st1.fresh (.arg la)] =
                                some (ρl1.insert st1.fresh (UInt64.ofNat (p % 2 ^ 64)), mem) := by simp [lir_eval, hla]
                            have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
                              hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
                            simp only [List.length_reverse, List.length_cons, List.length_nil] at hst2
                            rcases finishRaw64Big_full_sim (sup := st1.fresh + 1) hF hH hfin hC hl3 ho1 (Nat.le_refl _)
                                (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh))
                                (fun z hz => by cases hz; exact Nat.lt_succ_self _)
                                (ρl1.insert st1.fresh (UInt64.ofNat (p % 2 ^ 64))) mem rest hb
                                (by simp [Lir.Arg.eval] : (Lir.Arg.v st1.fresh).eval (ρl1.insert st1.fresh (UInt64.ofNat (p % 2 ^ 64))) = some (UInt64.ofNat (p % 2 ^ 64))) with
                              ⟨c3, ρl3, mem3, b3, w3, hst3, hext3, hb3, hble3, hv3, hrx3, hfr3⟩ | hfail3
                            · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmodLt64] at hv3
                              left
                              refine ⟨c1 + 0 + c3, ρl3, mem3, b3, w3,
                                (hst1.trans (by simpa [Nat.add_assoc] using hst2)).trans hst3,
                                hext3, hb3, hble3, hv3, hrx3, ?_⟩
                              intro z hz hzx
                              rw [hfr3 z (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh)) hzx,
                                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh))]
                              exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                            · exact Or.inr (hfail3.prepend (hst1.trans (by simpa [Nat.add_assoc] using hst2)))
                      · simp only [Lir.evalArgs_cons, Option.bind_eq_bind] at hlas1
                        cases hla1 : la.eval ρl1 with | none => simp [hla1] at hlas1 | some _ =>
                        cases hla2 : la2.eval ρl1 with | none => simp [hla1, hla2] at hlas1 | some _ =>
                        cases hrl : Lir.evalArgs ρl1 restL <;> simp [hla1, hla2, hrl] at hlas1
                · -- All other `.word .w64 wo`: `operandsRaw64Big` + `wordRaw64` (+ `finishRaw64Big`)
                  have hrunW : (do
                      let las ← operandsRaw64Big f fc as
                      if fc.varRep x == Fir.Rep.word then wordRaw64 f x wo las
                      else do
                        let tmp ← freshReg
                        wordRaw64 f tmp wo las
                        finishRaw64Big x (fc.varRep x) (.v tmp)).run st = .ok ((), st') := by
                    cases wo with
                    | toNat => exact absurd rfl htoNat
                    | convert w' => exact absurd ⟨w', rfl⟩ hconv
                    | ofNat => exact absurd rfl hofNat
                    | _ => exact hrun
                  obtain ⟨las, st1, hops, hrest⟩ := run_bind hrunW
                  obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc as hops hl ho
                  have hC1 : Ext C st1 := by
                    by_cases hrx : fc.varRep x = .word
                    · simp only [hrx, BEq.rfl, ↓reduceIte] at hrest
                      exact (SafeM.wordRaw64_safe f x _ las hrest hl1 ho1).1.ext hC
                    · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                      simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                      obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                      obtain ⟨_, st3, hw64, hfin⟩ := run_bind hrest2
                      obtain ⟨hgf, hl2, ho2⟩ := SafeM.freshReg_safe hfr hl1 ho1
                      obtain ⟨hgw, hl3, ho3⟩ := SafeM.wordRaw64_safe f tmp _ las hw64 hl2 ho2
                      obtain ⟨hgfin, -, -⟩ := SafeM.finishRaw64Big_safe x (fc.varRep x) (.v tmp) hfin hl3 ho3
                      exact (hgf.trans (hgw.trans hgfin)).ext hC
                  obtain ⟨c1, ρl1, ws1, hst1, hlas1, hread1, hrel1, hfr1⟩ :=
                    operandsRaw64Big_full_sim (rest := rest) hF hH hops hC1 hl ho hsup hρ hvs hvars
                  have hrawRel : ListRel (fun k wd => wd.toNat = k) ns ws1 := by
                    have hbd : ∀ k ∈ ns, k < 2 ^ 64 := by
                      rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨_, _⟩⟩⟩⟩
                      · intro _ h; cases h
                      · simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, hcase, _⟩ := Lam.wordSem_one hsem
                        rcases hcase with hof | hlt
                        · exact absurd hof hofNat
                        · intro k hk; simp at hk; subst hk; exact hlt
                      · simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, h1, h2, _⟩ := Lam.wordSem_two hsem
                        intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption
                      · simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, h1, h2, h3, _⟩ := Lam.wordSem_three hsem
                        intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption
                      · simp [Lam.Prim.sem, Lam.wordSem] at hsem
                    clear hvs hops hrest hst1 hlas1 hread1 hfr1 hsem hna hvsMap
                    revert hbd
                    induction hrel1 with
                    | nil => intro _; exact .nil
                    | @cons k wd ks wds hkd _ ih =>
                      intro hbd
                      have hlt := hbd k (by simp)
                      exact .cons (by rw [hkd, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt])
                        (ih fun m hm => hbd m (by simp [hm]))
                  by_cases hrx : fc.varRep x = .word
                  · simp only [hrx, BEq.rfl, ↓reduceIte] at hrest
                    have hcore := wordRaw64_core (ctx := ctx) hF hH hrest hC hl1 ho1 (Nat.le_refl _)
                    obtain ⟨c2, ρl2, w2, hst2, hw2, hrx2, hfr2⟩ :=
                      hcore (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh) ρl1 mem rest ns ws1 n hlas1 hrawRel hread1 hsem
                    left
                    refine ⟨c1 + c2, ρl2, mem, b, w2, hst1.trans hst2, .refl ctx mem, hb, Nat.le_refl _, ?_, hrx2, ?_⟩
                    · rw [hrx]; exact ⟨by rw [← hw2]; exact w2.toBitVec.isLt, by rw [← hw2]; simp⟩
                    · intro z hz hzx
                      rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                      exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                  · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                    simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                    obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                    rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
                    obtain ⟨_, st3, hw64, hfin⟩ := run_bind hrest2
                    have hl2 : Labels { st1 with fresh := st1.fresh + 1 } := ⟨hl1.cur, hl1.done⟩
                    obtain ⟨hgw, hl3, ho3⟩ := SafeM.wordRaw64_safe f st1.fresh _ las hw64 hl2 ho1
                    have hC3 : Ext C st3 := (SafeM.finishRaw64Big_safe x (fc.varRep x) (.v st1.fresh) hfin hl3 ho3).1.ext hC
                    have hcore := wordRaw64_core (ctx := ctx) hF hH hw64 hC3 hl2 ho1 (Nat.le_refl _)
                    obtain ⟨c2, ρl2, w2, hst2, hw2, htmp2, hfr2⟩ :=
                      hcore (Nat.lt_succ_self _) ρl1 mem rest ns ws1 n hlas1 hrawRel
                        (fun la hla z hz => Nat.lt_succ_of_lt (hread1 la hla z hz)) hsem
                    rcases finishRaw64Big_full_sim (sup := st3.fresh) hF hH hfin hC hl3 ho3 (Nat.le_refl _)
                        (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh)) hgw.fresh)
                        (fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hgw.fresh)
                        ρl2 mem rest hb (by simp [Lir.Arg.eval, htmp2] : (Lir.Arg.v st1.fresh).eval ρl2 = some w2) with
                      ⟨c3, ρl3, mem3, b3, w3, hst3, hext3, hb3, hble3, hv3, hrx3, hfr3⟩ | hfail3
                    · rw [hw2] at hv3
                      left
                      refine ⟨c1 + c2 + c3, ρl3, mem3, b3, w3, (hst1.trans hst2).trans hst3,
                        hext3, hb3, hble3, hv3, hrx3, ?_⟩
                      intro z hz hzx
                      have hz1 : z < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh
                      rw [hfr3 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz1) hgw.fresh) hzx,
                        hfr2 z (Nat.lt_succ_of_lt hz1) (Nat.ne_of_lt hz1)]
                      exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                    · exact Or.inr (hfail3.prepend (hst1.trans hst2))
          · -- Narrow width `w ≠ .w64`!
            have hwNe : w ≠ .w64 := hw64
            unfold primitiveRepBig at hrun; dsimp only at hrun
            -- Check widening `.convert .w64` vs general narrow `wordBig`
            by_cases hwid : wo = .convert .w64
            · subst hwid
              have hrunW : ((do
                  match ← operandsRaw64Big f fc as with
                  | [a] => finishRaw64Big x (fc.varRep x) a
                  | _ => throw (Error.prim f (.word w (.convert .w64)))) : M Unit).run st = .ok ((), st') := by
                cases w with
                | w64 => exact absurd rfl hw64
                | w8 | w16 | w32 => exact hrun
              obtain ⟨las, st1, hops, hrest⟩ := run_bind hrunW
              obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc as hops hl ho
              rcases las with _ | ⟨la, _ | ⟨_, _⟩⟩
              · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
              · have hC1 : Ext C st1 := (SafeM.finishRaw64Big_safe x (fc.varRep x) la hrest hl1 ho1).1.ext hC
                obtain ⟨c1, ρl1, ws1, hst1, hlas1, hread1, hrel1, hfr1⟩ :=
                  operandsRaw64Big_full_sim hF hH hops hC1 hl ho hsup hρ hvs hvars
                simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
                cases hla1 : la.eval ρl1 with | none => simp [hla1] at hlas1 | some w1 =>
                simp [hla1] at hlas1; subst hlas1
                cases hrel1; rename_i p _ hw1 hnil; cases hnil
                simp only [Lam.Prim.sem] at hsem; obtain ⟨_, _, hcase, hnEq⟩ := Lam.wordSem_one hsem
                have hpLtW : p < w.size := by
                  rcases hcase with h | h
                  · cases h
                  · exact h
                have hpLt64 : p < 2 ^ 64 := by have := width_size_le_2_32 hwNe; omega
                have hleW : w.bits ≤ Width.w64.bits := by cases w <;> decide
                simp only [WordOp.eval, Src.WordResult.val, hleW, ↓reduceIte] at hnEq; subst hnEq
                rw [Nat.mod_eq_of_lt hpLt64] at hw1; subst hw1
                rcases finishRaw64Big_full_sim (sup := st1.fresh) hF hH hrest hC hl1 ho1 (Nat.le_refl _)
                    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh)
                    (hread1 la (by simp)) ρl1 mem rest hb hla1 with
                  ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hv2, hrx2, hfr2⟩ | hfail2
                · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpLt64] at hv2
                  left
                  refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext2, hb2, hble2, hv2, hrx2, ?_⟩
                  intro z hz hzx
                  rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                  exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                · exact Or.inr (hfail2.prepend hst1)
              · simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest
            · -- General narrow `wordBig` (`wo ≠ .convert .w64`)
              have hrunN : ((do
                  let las ← operandsNarrowRepBig f fc sc bc as
                  if fc.varRep x == Fir.Rep.word then
                    let tmp ← freshReg
                    wordBig f tmp w wo las
                    natValLow64 x (.v tmp)
                  else
                    wordBig f x w wo las) : M Unit).run st = .ok ((), st') := by
                cases w with
                | w64 => exact absurd rfl hw64
                | w8 | w16 | w32 =>
                  cases wo with
                  | convert w' =>
                    cases w' with
                    | w64 => exact absurd rfl hwid
                    | w8 | w16 | w32 => exact hrun
                  | _ => exact hrun
              obtain ⟨las, st1, hops, hrest⟩ := run_bind hrunN
              obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsNarrowRepBig_safe f fc sc bc as hops hl ho
              have hC1 : Ext C st1 := by
                by_cases hrx : fc.varRep x = .word
                · simp only [hrx, BEq.rfl, ↓reduceIte] at hrest
                  obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                  obtain ⟨_, st3, hwb, hnl⟩ := run_bind hrest2
                  obtain ⟨hgf, hl2, ho2⟩ := SafeM.freshReg_safe hfr hl1 ho1
                  obtain ⟨hgw, hl3, ho3⟩ := SafeM.wordBig_narrow_safe f tmp w hwNe wo las hwb hl2 ho2
                  obtain ⟨hgn, -, -⟩ := SafeM.natValLow64_safe x (.v tmp) hnl hl3 ho3
                  exact (hgf.trans (hgw.trans hgn)).ext hC
                · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                  simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                  exact (SafeM.wordBig_narrow_safe f x w hwNe wo las hrest hl1 ho1).1.ext hC
              rcases operandsNarrowRepBig_full_sim henv hF hH hops hC1 hl ho hsup hb hρ hvs hvars with
                ⟨c1, ρl1, mem1, b1, ws1, hst1, hext1, hb1, hble1, hlas1, hread1, hrel1, hfr1⟩ | hfail1
              · -- Because `bc.rodataAddrs = []`, any `.imm` produced by `operandsNarrowRepBig` is small `< Rt.natLimit`!
                have hnoImm : ∀ (i : Nat) w0 k, las[i]? = some (Lir.Arg.imm w0) → ns[i]? = some k → k < Rt.natLimit := by
                  have haux : ∀ (as' : List Fir.Arg) (las' : List Lir.Arg) (stA stB : St) (ns' : List Nat) (i : Nat) (w0 : Word) (k : Nat),
                      (operandsNarrowRepBig f fc sc bc as').run stA = .ok (las', stB) →
                      Own.evalArgs ρ as' = some (ns'.map (fun n => .lit (.nat n))) →
                      las'[i]? = some (Lir.Arg.imm w0) → ns'[i]? = some k → k < Rt.natLimit := by
                    intro as'
                    induction as' with
                    | nil =>
                      intro las' stA stB ns' i w0 k h1 _ hli _
                      unfold operandsNarrowRepBig at h1
                      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
                      obtain ⟨rfl, _⟩ := h1; simp at hli
                    | cons a restAs ih =>
                      intro las' stA stB ns' i w0 k h1 h2 hli hni
                      cases ns' with
                      | nil =>
                        simp only [List.map_nil, Own.evalArgs] at h2
                        cases ha1 : Own.evalArg ρ a <;> cases ha2 : Own.evalArgs ρ restAs <;> simp [ha1, ha2] at h2
                      | cons m restNs =>
                        simp only [List.map_cons, Own.evalArgs] at h2
                        cases ha : Own.evalArg ρ a with | none => simp [ha] at h2 | some va =>
                        cases hrA : Own.evalArgs ρ restAs with | none => simp [ha, hrA] at h2 | some vsR =>
                        simp only [ha, hrA, Option.some.injEq, List.cons.injEq] at h2
                        obtain ⟨rfl, rfl⟩ := h2
                        unfold operandsNarrowRepBig at h1
                        obtain ⟨la0, stM, hr1, hrRest⟩ := run_bind h1
                        obtain ⟨las0, stM2, hr2, hpure⟩ := run_bind hrRest
                        simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
                        obtain ⟨rfl, rfl⟩ := hpure
                        cases i with
                        | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hli hni
                          subst hli; subst hni
                          cases a with
                          | var y =>
                            unfold operandNarrowRepBig at hr1; dsimp only at hr1
                            cases hry : fc.varRep y with
                            | word => simp only [hry] at hr1; rw [temp_run] at hr1; simp at hr1
                            | tobj | erased =>
                              simp only [hry, Pure.pure, StateT.pure, StateT.run, Except.pure] at hr1
                              cases hr1
                            | obj =>
                              simp only [hry] at hr1
                              obtain ⟨u, _, _, hrr⟩ := run_bind hr1
                              obtain ⟨_, _, _, htmp⟩ := run_bind hrr
                              rw [temp_run] at htmp; simp at htmp
                          | erased => simp [Own.evalArg] at ha
                          | lit l =>
                            cases l with
                            | str _ => simp [Own.evalArg] at ha
                            | nat m' =>
                              simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at ha; subst ha
                              unfold operandNarrowRepBig operandBig at hr1; dsimp only at hr1
                              split at hr1
                              · assumption
                              · rw [hnoRodata] at hr1; simp only [List.lookup_nil] at hr1
                                cases hfn : bc.litFns.lookup m' with
                                | none => simp [hfn, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hr1
                                | some fnId =>
                                  simp [hfn, freshReg, emit, bind, StateT.bind, pure, StateT.pure,
                                    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, StateT.run,
                                    Except.bind, Except.pure] at hr1
                        | succ j =>
                          simp only [List.getElem?_cons_succ] at hli hni
                          exact ih las0 stM stM2 restNs j w0 k hr2 hrA hli hni
                  intro i w0 k hli hni
                  exact haux as las st st1 ns i w0 k hops hvs hli hni
                by_cases hrx : fc.varRep x = .word
                · simp only [hrx, BEq.rfl, ↓reduceIte] at hrest
                  obtain ⟨tmp, st2, hfr, hrest2⟩ := run_bind hrest
                  rw [freshReg_run] at hfr; simp only [Except.ok.injEq, Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
                  obtain ⟨_, st3, hwb, hnl⟩ := run_bind hrest2
                  have hl2 : Labels { st1 with fresh := st1.fresh + 1 } := ⟨hl1.cur, hl1.done⟩
                  obtain ⟨hgw, hl3, ho3⟩ := SafeM.wordBig_narrow_safe f st1.fresh w hwNe wo las hwb hl2 ho1
                  have hC3 : Ext C st3 := (SafeM.natValLow64_safe x (.v st1.fresh) hnl hl3 ho3).1.ext hC
                  rcases wordBig_narrow_sim hnoOvf hF hH hwNe hwb hC3 hl2 ho1 (Nat.le_refl _)
                      ρl1 mem1 rest hlas1 hrel1 (fun la hla z hz => Nat.lt_succ_of_lt (hread1 la hla z hz)) hnoImm hsem with
                    ⟨c2, ρl2, w2, hst2, hnv2, hnw2, htmp2, hfr2⟩ | hfail2
                  · obtain ⟨c3, ρl3, hst3, hrx3, hfr3⟩ :=
                      natValLow64_full_sim (sup := st3.fresh) hF hH hnl hC hl3 (Nat.le_refl _)
                        ρl2 mem1 rest htmp2 hnv2.toNatVal
                    have hnLt : n < 2 ^ 64 := by have := natWord_lt hnw2; unfold Rt.natLimit at this; omega
                    left
                    refine ⟨c1 + c2 + c3, ρl3, mem1, b1, UInt64.ofNat (n % 2 ^ 64),
                      (hst1.trans hst2).trans hst3, hext1, hb1, hble1, ?_, hrx3, ?_⟩
                    · rw [hrx]; exact ⟨hnLt, by rw [Nat.mod_eq_of_lt hnLt]⟩
                    · intro z hz hzx
                      have hz1 : z < st1.fresh := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh
                      rw [hfr3 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz1) hgw.fresh) hzx,
                        hfr2 z (Nat.lt_succ_of_lt hz1) (Nat.ne_of_lt hz1)]
                      exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                  · exact Or.inr (hfail2.prepend hst1)
                · have hrxB : (fc.varRep x == .word) = false := beq_false_of_ne hrx
                  simp only [hrxB, Bool.false_eq_true, ↓reduceIte] at hrest
                  rcases wordBig_narrow_sim hnoOvf hF hH hwNe hrest hC hl1 ho1 (Nat.le_refl _)
                      ρl1 mem1 rest hlas1 hrel1 hread1 hnoImm hsem with
                    ⟨c2, ρl2, w2, hst2, hnv2, -, hrx2, hfr2⟩ | hfail2
                  · left
                    refine ⟨c1 + c2, ρl2, mem1, b1, w2, hst1.trans hst2, hext1, hb1, hble1, ?_, hrx2, ?_⟩
                    · cases hrep : fc.varRep x with
                      | word => exact absurd hrep hrx
                      | tobj => exact hnv2
                      | obj => exact Or.inl hnv2
                      | erased => trivial
                    · intro z hz hzx
                      rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                      exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
                  · exact Or.inr (hfail2.prepend hst1)
              · exact Or.inr hfail1
      · -- Non-word op: all 16 arbitrary-precision `Nat` ops (including strict 64-bit `cmpIsStrictWord64`!)
        have hnonW : ∀ w wo, op ≠ .word w wo := fun w wo h => hword ⟨w, wo, h⟩
        have hret := hretRep hnonW
        rw [primitiveRepBig_nonWord f T procs fc sc bc x op as hnonW] at hrun
        -- Helper: common `operandsNatValBig` + `primitiveBig_safe_sim` path
        have runNatPath :
            (do let las ← operandsNatValBig f fc sc bc as
                primitiveBig f { bools := T.bools, procs } x op las).run st = .ok ((), st') →
            (∃ c ρl' mem' b' w,
              Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
                (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
              BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
              RepValBig T Pw ctx b' lim mem' (fc.varRep x) v w ∧
              ρl'[x]? = some w ∧
              ∀ z, z < sup → z ≠ x → ρl'[z]? = ρl[z]?) ∨
            FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
          intro hrunNat
          obtain ⟨las, st1, hops, hprim⟩ := run_bind hrunNat
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsNatValBig_safe f fc sc bc as hops hl ho
          have hC1 : Ext C st1 := (SafeM.primitiveBig_safe f { bools := T.bools, procs } x _ las hprim hl1 ho1).1.ext hC
          rcases operandsNatValBig_full_sim henv hF hH hops hC1 hl ho hsup hb hρ hvs hvars with
            ⟨c1, ρl1, mem1, b1, ws1, hst1, hext1, hb1, hble1, hlas1, hread1, hrel1, hfr1⟩ | hfail1
          · rw [hbool] at hprim
            have ⟨hNatCore, hBoolCore⟩ := primitiveBig_safe_sim henv hF hH hprim hC hl1 ho1 (Nat.le_refl _)
            cases pr with
            | nat n =>
              simp only [Sem.Result.ok.injEq] at hpres; subst hpres
              rcases hNatCore ρl1 mem1 rest b1 lim ns ws1 n hb1 hlas1 hrel1 hread1 hsem with
                ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hnv2, hrx2, hfr2⟩ | hfail2
              · left
                refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext1.trans hext2,
                  hb2, Nat.le_trans hble1 hble2, repValBig_of_tobj_rep hret hnv2, hrx2, ?_⟩
                intro z hz hzx
                rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
              · exact Or.inr (hfail2.prepend hst1)
            | bool bv =>
              rcases hBoolCore ρl1 mem1 rest b1 lim ns ws1 bv hb1 hlas1 hrel1 hread1 hsem with
                ⟨c2, ρl2, mem2, b2, w2, hst2, hext2, hb2, hble2, hbv2, hrx2, hfr2⟩ | hfail2
              · left
                refine ⟨c1 + c2, ρl2, mem2, b2, w2, hst1.trans hst2, hext1.trans hext2,
                  hb2, Nat.le_trans hble1 hble2,
                  repValBig_of_tobj_rep hret (boolVal_to_repValBig hT hbool hpres hbv2), hrx2, ?_⟩
                intro z hz hzx
                rw [hfr2 z (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz hsup) hg1.fresh) hzx]
                exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
              · exact Or.inr (hfail2.prepend hst1)
          · exact Or.inr hfail1
        -- Match on `compareOf op, as`
        cases hcmp : compareOf op with
        | none =>
          simp only [hcmp] at hrun
          exact runNatPath hrun
        | some cond =>
          simp only [hcmp] at hrun
          rcases as with _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩
          · exact runNatPath hrun
          · exact runNatPath hrun
          · by_cases hstr : cmpIsStrictWord64 fc a1 a2 = true
            · simp only [hstr, ↓reduceIte] at hrun
              obtain ⟨las, st1, hops, hrest⟩ := run_bind hrun
              rcases las with _ | ⟨la1, _ | ⟨la2, _ | ⟨_, _⟩⟩⟩
              all_goals try (simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrest)
              rw [hbool] at hrest; dsimp only at hrest
              change (assign x _).run st1 = .ok ((), st') at hrest
              rw [assign_run] at hrest; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrest; subst hrest
              obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsRaw64Big_safe f fc [a1, a2] hops hl ho
              have hC1 : Ext C st1 := (SafeM.assign_safe x (.select cond .w64 la1 la2 (.imm tWord) (.imm fWord)) (assign_run _ _ _) hl1 ho1).1.ext hC
              obtain ⟨c1, ρl1, ws1, hst1, hlas1, -, hrel1, hfr1⟩ :=
                operandsRaw64Big_full_sim (rest := rest) hF hH hops hC1 hl ho hsup hρ hvs hvars
              simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hlas1
              cases hla1 : la1.eval ρl1 with | none => simp [hla1] at hlas1 | some wa1 =>
              cases hla2 : la2.eval ρl1 with | none => simp [hla1, hla2] at hlas1 | some wa2 =>
              simp [hla1, hla2] at hlas1; subst hlas1
              cases hrel1; rename_i p _ hwa1 h1; cases h1; rename_i q _ hwa2 h2; cases h2
              -- Both `p < 2^64` and `q < 2^64` follow strictly from `cmpIsStrictWord64 fc a1 a2 = true`!
              simp only [cmpIsStrictWord64, Bool.and_eq_true] at hstr
              have hpqLt : p < 2 ^ 64 ∧ q < 2 ^ 64 := by
                simp only [List.map_cons, List.map_nil, Own.evalArgs] at hvs
                cases ha1 : Own.evalArg ρ a1 with | none => simp [ha1] at hvs | some v1 =>
                cases ha2 : Own.evalArg ρ a2 with | none => simp [ha1, ha2] at hvs | some v2 =>
                simp only [ha1, ha2, Option.some.injEq, List.cons.injEq, and_true] at hvs
                obtain ⟨rfl, rfl⟩ := hvs
                have getLt : ∀ a k, isStrictWord64Arg fc a = true → Own.evalArg ρ a = some (.lit (.nat k)) →
                    (∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) → k < 2 ^ 64 := by
                  intro a k his ha hv
                  cases a with
                  | var y =>
                    simp only [isStrictWord64Arg, beq_iff_eq] at his
                    obtain ⟨_, _, hvy⟩ := hρ.val ha (hv y rfl).1
                    rw [his] at hvy; exact hvy.1
                  | lit l =>
                    cases l with
                    | nat k' =>
                      simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at ha; subst ha
                      simpa [isStrictWord64Arg] using his
                    | str _ => simp [isStrictWord64Arg] at his
                  | erased => simp [isStrictWord64Arg] at his
                exact ⟨getLt a1 p hstr.1 ha1 (hvars a1 (by simp)), getLt a2 q hstr.2 ha2 (hvars a2 (by simp))⟩
              have hwa1To : wa1.toNat = p := by rw [hwa1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpqLt.1, Nat.mod_eq_of_lt hpqLt.1]
              have hwa2To : wa2.toNat = q := by rw [hwa2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hpqLt.2, Nat.mod_eq_of_lt hpqLt.2]
              obtain ⟨heqC, huleC, hultC⟩ := rawCmp_sound hwa1To hwa2To
              -- Match `compareOf op = some cond` to `op.sem [p, q]`
              have hbvRes : ∃ bv, pr = .bool bv ∧ Lir.Cond.holds cond .w64 wa1 wa2 = bv := by
                cases op <;> simp [compareOf] at hcmp
                · subst hcmp; simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq] at hsem
                  exact ⟨p == q, hsem.symm, heqC⟩
                · subst hcmp; simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Option.some.injEq] at hsem
                  exact ⟨decide (p ≤ q), hsem.symm, huleC⟩
                · subst hcmp; simp only [Lam.Prim.sem, Option.some.injEq] at hsem
                  exact ⟨decide (p < q), hsem.symm, hultC⟩
              obtain ⟨bv, rfl, hcondEq⟩ := hbvRes
              let wRes : Word := if bv then tWord else fWord
              obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign x (.select cond .w64 la1 la2 (.imm tWord) (.imm fWord))] st1.fresh hC ho1
              have hxe : Lir.execList ρl1 mem ctx [.assign x (.select cond .w64 la1 la2 (.imm tWord) (.imm fWord))] =
                  some (ρl1.insert x wRes, mem) := by
                simp [lir_eval, hla1, hla2, hcondEq, wRes]
              have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st1.acc.reverse) (post := post)
                hF hB (by simpa [List.reverse_cons, List.append_assoc] using hbody) (by simp [Lir.Stmt.isCall]) hxe
              simp only [List.length_reverse] at hst2
              left
              refine ⟨c1 + 0, ρl1.insert x wRes, mem, b, wRes,
                hst1.trans (by simpa [List.length_cons] using hst2), .refl ctx mem, hb, Nat.le_refl _,
                repValBig_of_tobj_rep hret (boolVal_to_repValBig hT hbool hpres rfl), by simp, ?_⟩
              intro z hz hzx
              rw [Lir.env_insert_ne _ _ (Ne.symm hzx)]
              exact hfr1 z (Nat.lt_of_lt_of_le hz hsup)
            · simp only [hstr, Bool.false_eq_true, ↓reduceIte] at hrun
              exact runNatPath hrun
          · exact runNatPath hrun

end IxCC.Rt.BigNat
