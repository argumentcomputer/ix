import IxCC.Cfg.Rc.Proof.Physical.Bridge.NatChunk
import IxCC.Rt.BigNat.Proof

/-! # Lir execution of the arbitrary-precision `Nat` shapes (obligation O3 of lane nat-rc)

Each shape of `Rt.Lower.natSlowCode` runs, from where its code starts, either the fixnum fast path
(both operands tagged and the result below `2^63`: memory unchanged) or the cold call of the slow
path, under the slow path's contract (`Rt.BigNat.SlowNatBinSpec`, `SlowNatUnSpec`,
`SlowNatCmpSpec`, over `Rt.BigNat.NatVal` and a memory relation `MemStep`). It reaches the join
with the result in the destination register, every other register below the supply unchanged, or
fails with a resource other than `natOverflow` (`FailsNoOvf`). The statements are
`Rt.BigNat.PrimCoreBig`/`PrimCoreBigBool`, the per-primitive family the slow-path interface
(lane nat-link) instantiates.

This module: the blocks a `splice` puts in the Lir function (`splice_code`) and the generic run of
a shape whose fast path cannot overflow (`natSafe2_exec`). -/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.Lir (Word)
open IxCC.Rt.Lower
open IxCC.Rt.BigNat
open IxCC.Src (NatMap)

/-! ## Operands -/

theorem natSlow_vals_two {mem : X86.Memory} {ρl : Lir.Env} {la lb : Lir.Arg}
    {ns : List Nat} {ws : List Word}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws) :
    ∃ p q wa wb, ns = [p, q] ∧ la.eval ρl = some wa ∧ lb.eval ρl = some wb ∧
      NatVal mem p wa ∧ NatVal mem q wb := by
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
    cases hb : lb.eval ρl with
    | none => simp [ha, hb] at hws
    | some wb =>
      simp [ha, hb] at hws
      subst hws
      cases hrel with
      | @cons p _ _ _ hpa hrel1 =>
        cases hrel1 with
        | @cons q _ _ _ hqb hnil => cases hnil; exact ⟨p, q, wa, wb, rfl, rfl, rfl, hpa, hqb⟩

theorem natSlow_evalArgs_two {ρl : Lir.Env} {la lb : Lir.Arg} {wa wb : Word}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb) :
    Lir.evalArgs ρl [la, lb] = some [wa, wb] := by
  simp [Lir.evalArgs, ha, hb]

/-! ## The blocks of a `splice` in the Lir function -/

/-- **What a `splice` puts in the Lir function**: the closed block (its parameters and body so far,
its terminator resolved), each new block at `off + (next + i)`, and the join after them with its
parameters. -/
theorem splice_code {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st : St} {mk : Nat → PTerm × List PBlock}
    {ps : List Lir.VReg} (hC : Ext C (spliceSt st mk ps)) (hl : Labels st) :
    (∃ lb, F.blocks[off + st.cur]? = some lb ∧ lb.params = st.params ∧
      lb.body.toList = st.acc.reverse ∧ resolveTerm f off starts (mk st.next).1 = .ok lb.term) ∧
    (∀ i (hi : i < (mk st.next).2.length), ∃ lb, F.blocks[off + (st.next + i)]? = some lb ∧
      lb.params = ((mk st.next).2[i]).params ∧ lb.body.toList = ((mk st.next).2[i]).body ∧
      resolveTerm f off starts ((mk st.next).2[i]).term = .ok lb.term) ∧
    ∃ jb, F.blocks[off + (st.next + (mk st.next).2.length)]? = some jb ∧ jb.params = ps := by
  obtain ⟨hcur, hblocks, ⟨jb0, hjb0, hjp0⟩⟩ := ext_splice hC hl
  refine ⟨?_, fun i hi => ?_, ?_⟩
  · obtain ⟨lb, hres, hlb⟩ := hH hcur
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    exact ⟨lb, hlb, hp, hbody, hterm⟩
  · have hget := hblocks i hi
    rw [List.getElem?_eq_getElem hi] at hget
    obtain ⟨lb, hres, hlb⟩ := hH hget
    obtain ⟨hp, hbody, hterm⟩ := resolveBlock_ok hres
    exact ⟨lb, hlb, hp, hbody, hterm⟩
  · obtain ⟨jb, hres, hjb⟩ := hH hjb0
    obtain ⟨hjp, -, -⟩ := resolveBlock_ok hres
    exact ⟨jb, hjb, hjp.trans hjp0⟩

/-! ## A shape whose fast path cannot overflow (`natSafe2`) -/

/-- **The run of `natSafe2`**: the tag test `t := a &&& b`; with both operands tagged, `body` and the
jump to the join with `res`, memory unchanged; otherwise the cold call of `s` under its contract,
then the jump to the join with the call's result. -/
theorem natSafe2_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {MemStep : X86.Memory → X86.Memory → Prop} (hrefl : ∀ m, MemStep m m)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {s : Lir.FunId} {x : Nat} {la lb : Lir.Arg}
    {body : Lir.Arg → List Lir.Stmt} {res : Lir.Arg → Lir.Arg}
    (hrun : (natSafe2 s x la lb body res).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hnc : ∀ stmt ∈ body (.v st.fresh), stmt.isCall = false)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {p q : Nat} {wa wb : Word} {Post : X86.Memory → Word → Prop}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup lb)
    (hpa : NatVal mem p wa) (hqb : NatVal mem q wb)
    (hfast : Rt.natWord p = some wa → Rt.natWord q = some wb →
      ∃ ρf w,
        Lir.execList (ρl.insert st.fresh (wa &&& wb)) mem ctx (body (.v st.fresh)) =
          some (ρf, mem) ∧
        (res (.v st.fresh)).eval ρf = some w ∧ Post mem w ∧
        ∀ y, y < sup → ρf[y]? = ρl[y]?)
    (hslow : ProcSpec lp s ctx [wa, wb] mem (fun mem' w => MemStep mem mem' ∧ Post mem' w)) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        MemStep mem mem' ∧ Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rw [natSafe2_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  obtain ⟨⟨lbk, hlb, -, hlbody, hlterm⟩, hblocks, ⟨jb, hjb, hjp⟩⟩ :=
    splice_code hH hC ⟨hl.cur, hl.done⟩
  dsimp only at hlb hlbody hlterm hblocks hjb
  obtain ⟨fb, hfb, hfp, hfbody, hfterm⟩ := hblocks 0 (by simp)
  obtain ⟨sb, hsb, hsp, hsbody, hsterm⟩ := hblocks 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, slowBlock] at hfp hfbody hfterm hsp hsbody hsterm
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm hfterm hsterm
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hjb
  simp only [List.reverse_cons] at hlbody
  have hx1 : Lir.execList ρl mem ctx [.assign st.fresh (.bin .and .w64 la lb)] =
      some (ρl.insert st.fresh (wa &&& wb), mem) := by
    simp [lir_eval, ha, hb]
  have hstar1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := st.acc.reverse)
    (post := []) hF hlb (by simpa using hlbody) (by simp [Lir.Stmt.isCall]) hx1
  simp only [List.length_reverse, List.length_singleton] at hstar1
  have hlpos : st.acc.length + 1 = lbk.body.size := by
    rw [← Array.length_toList, hlbody]; simp
  have ha1 : la.eval (ρl.insert st.fresh (wa &&& wb)) = some wa := by
    rw [arg_eval_temp hra (t := st.fresh) hsup]; exact ha
  have hb1 : lb.eval (ρl.insert st.fresh (wa &&& wb)) = some wb := by
    rw [arg_eval_temp hrb (t := st.fresh) hsup]; exact hb
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa hqb).mp htz
    obtain ⟨ρf, w, hxf, hres, hpost, hframe⟩ := hfast hwa hwb
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (ρ := ρl.insert st.fresh (wa &&& wb)) (ρ' := ρl.insert st.fresh (wa &&& wb))
      (e := ⟨off + (st.next + 0), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [htz]) rfl hfb (by simp [hfp, Lir.bindParams])
    have hstarf := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) hnc hxf
    simp only [List.length_nil, Nat.zero_add] at hstarf
    have hfpos : (body (.v st.fresh)).length = fb.body.size := by
      rw [← Array.length_toList, hfbody]
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (pos := (body (.v st.fresh)).length) (ρ := ρf)
      (e := ⟨off + (st.next + 2), [res (.v st.fresh)]⟩)
      (vals := [w]) (ρ' := ρf.insert x w) hF hfb hfpos hfterm.symm
      (by simp [Lir.evalArgs, hres]) hjb (by simp [hjp, Lir.bindParams])
    left
    refine ⟨_, ρf.insert x w, mem, w,
      hstar1.trans ((Lir.star_of_step hbr).trans (hstarf.trans (Lir.star_of_step hjmp))),
      hrefl mem, hpost, by simp, ?_⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
    exact hframe y hy
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (ρ := ρl.insert st.fresh (wa &&& wb)) (ρ' := ρl.insert st.fresh (wa &&& wb))
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [htz]) rfl hsb (by simp [hsp, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    have hsb_pos : 0 < sb.body.size := by rw [← Array.length_toList, hsbody]; simp
    have hsb_call : sb.body[0] = .call [st.fresh + 1] s [la, lb] := by
      rw [← Array.getElem_toList (h := hsb_pos)]
      simp [hsbody]
    rcases call_procSpec (rest := rest) hF hsb hsb_pos hsb_call
        (natSlow_evalArgs_two ha1 hb1) hslow with
      ⟨c, mem', w, hcall, hmstep, hpost⟩ | hfail
    · have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp
      have hjmp := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest) (pos := 1)
        (ρ := (ρl.insert st.fresh (wa &&& wb)).insert (st.fresh + 1) w) (e := ⟨off + (st.next + 2), [.v (st.fresh + 1)]⟩)
        (vals := [w]) (ρ' := ((ρl.insert st.fresh (wa &&& wb)).insert (st.fresh + 1) w).insert x w) hF hsb hspos
        hsterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjp, Lir.bindParams])
      left
      refine ⟨_, ((ρl.insert st.fresh (wa &&& wb)).insert (st.fresh + 1) w).insert x w, mem', w,
        hpre.trans (hcall.trans (Lir.star_of_step hjmp)), hmstep, hpost, by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
        Lir.env_insert_ne _ _ (by omega)]
    · right
      exact hfail.prepend hpre

/-! ## The primitives whose fast path cannot overflow -/

theorem natSlow_frame_temp {ρl : Lir.Env} {sup t : Nat} (ht : sup ≤ t) (v : Word) :
    ∀ y, y < sup → (ρl.insert t v)[y]? = ρl[y]? := by
  intro y hy
  exact Lir.env_insert_ne _ _ (by omega)

section
variable {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
  {MemStep : X86.Memory → X86.Memory → Prop}
  {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
  {T : Tables} {s : Lir.FunId} {st st' : St} {x : Nat} {la lb : Lir.Arg}

/-- **`natSub` with a slow path.** -/
theorem natSub_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· - ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natSub [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natSub [la, lb] := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb
      (fun _ => [.assign f0 (.bin .sub .w64 la lb), .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1)),
        .assign (f0 + 2) (.select .ult .w64 la lb (.imm 1) (.v (f0 + 1)))]) (fun _ => .v (f0 + 2))).run
      { st with fresh := st.fresh + 1 + 1 + 1 } = .ok ((), st') := hrun
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p - q := by
    have := sem_nat2 .natSub (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec hrefl hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 3) (wa &&& wb)
  let w := if wa < wb then (1 : Word) else (wa - wb) ||| 1
  let ρf := ((ρ₁.insert f0 (wa - wb)).insert (f0 + 1) ((wa - wb) ||| 1)).insert (f0 + 2) w
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 3) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 3) (by omega)]; exact hb
  have ha2 : la.eval ((ρ₁.insert f0 (wa - wb)).insert (f0 + 1) ((wa - wb) ||| 1)) = some wa := by
    rw [arg_eval_temp hra (t := f0 + 1) (by omega), arg_eval_temp hra (t := f0) hsup]; exact ha1
  have hb2 : lb.eval ((ρ₁.insert f0 (wa - wb)).insert (f0 + 1) ((wa - wb) ||| 1)) = some wb := by
    rw [arg_eval_temp hrb (t := f0 + 1) (by omega), arg_eval_temp hrb (t := f0) hsup]; exact hb1
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], .small (natSub_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp only [lir_eval, ha1, hb1, ha2, hb2, ↓reduceIte, ρf, w]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

/-- **`natLand` with a slow path**: the tag test's word is the result. -/
theorem natLand_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· &&& ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLand [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natLand [la, lb] := by
  have hrun' : (natSafe2 s x la lb (fun _ => []) id).run st = .ok ((), st') := hrun
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p &&& q := by
    have := sem_nat2 .natLand (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec hrefl hF hH hrun' hC hl hsup (by simp) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  exact ⟨ρl.insert st.fresh (wa &&& wb), wa &&& wb, rfl,
    by simp [Lir.Arg.eval], .small (natLand_word hwa hwb), natSlow_frame_temp hsup _⟩

/-- **`natLor` with a slow path.** -/
theorem natLor_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· ||| ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natLor [la, lb] := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .or .w64 la lb)]) (fun _ => .v f0)).run
      { st with fresh := st.fresh + 1 } = .ok ((), st') := hrun
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p ||| q := by
    have := sem_nat2 .natLor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec hrefl hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 1) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 1) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 1) (by omega)]; exact hb
  refine ⟨ρ₁.insert f0 (wa ||| wb), wa ||| wb, ?_,
    by simp [Lir.Arg.eval], .small (natLor_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

/-- **`natXor` with a slow path.** -/
theorem natXor_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· ^^^ ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natXor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natXor [la, lb] := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .xor .w64 la lb),
      .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1))]) (fun _ => .v (f0 + 1))).run
      { st with fresh := st.fresh + 1 + 1 } = .ok ((), st') := hrun
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p ^^^ q := by
    have := sem_nat2 .natXor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec hrefl hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 2) (wa &&& wb)
  let ρf := (ρ₁.insert f0 (wa ^^^ wb)).insert (f0 + 1) ((wa ^^^ wb) ||| 1)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 2) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 2) (by omega)]; exact hb
  refine ⟨ρf, (wa ^^^ wb) ||| 1, ?_,
    by simp [Lir.Arg.eval, ρf], .small (natXor_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, ρf]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]

/-- **`natShr` with a slow path** (a count above 63 gives 0). -/
theorem natShr_slow_core (hrefl : ∀ m, MemStep m m)
    (hslow : SlowNatBinSpec lp ctx MemStep s (fun a b => a / 2 ^ b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natShr [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natShr [la, lb] := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .shr .w64 lb (.imm 1)),
      .assign (f0 + 1) (.bin .shr .w64 la (.v f0)),
      .assign (f0 + 2) (.bin .or .w64 (.v (f0 + 1)) (.imm 1)),
      .assign (f0 + 3) (.select .ugt .w64 (.v f0) (.imm 63) (.imm 1) (.v (f0 + 2)))])
      (fun _ => .v (f0 + 3))).run { st with fresh := st.fresh + 1 + 1 + 1 + 1 } = .ok ((), st') := hrun
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p / 2 ^ q := by
    have := sem_nat2 .natShr (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec hrefl hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 4) (wa &&& wb)
  let y := wb >>> (1 : Word)
  let sh := wa >>> (y &&& 63)
  let r := sh ||| 1
  let w := if (63 : Word) < y then (1 : Word) else r
  let ρf := (((ρ₁.insert f0 y).insert (f0 + 1) sh).insert (f0 + 2) r).insert (f0 + 3) w
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 4) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 4) (by omega)]; exact hb
  have ha2 : la.eval (ρ₁.insert f0 y) = some wa := by
    rw [arg_eval_temp hra (t := f0) hsup]; exact ha1
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], .small (natShr_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    have h1 : f0 + 2 ≠ f0 := by omega
    have h2 : f0 + 1 ≠ f0 := by omega
    simp only [lir_eval, hb1, ha2, h1, h2, ↓reduceIte, ρf, w, r, sh, y]
  · intro z hz
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]

/-- A comparison with a slow path, given the condition the fast path selects on. -/
theorem natCmp_slow_aux (hrefl : ∀ m, MemStep m m) {tWord fWord : Word}
    {op : Lam.Prim} {cmpSpec : Nat → Nat → Bool}
    (hsemEq : ∀ p q, op.sem [p, q] = some (.bool (cmpSpec p q)))
    (hcond : ∀ {p q : Nat} {wa wb : Word}, Rt.natWord p = some wa → Rt.natWord q = some wb →
      ((compareOf op).getD .eq).holds .w64 wa wb = cmpSpec p q)
    (hslow : SlowNatCmpSpec lp ctx MemStep tWord fWord s cmpSpec)
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun' : (natSafe2 s x la lb
      (fun _ => [.assign st.fresh (.select ((compareOf op).getD .eq) .w64 la lb (.imm tWord) (.imm fWord))])
      (fun _ => .v st.fresh)).run { st with fresh := st.fresh + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x op [la, lb] := by
  intro ρl mem rest ns ws b hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  rw [hsemEq] at hsem
  cases hsem
  refine natSafe2_exec hrefl hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ (hslow mem p q wa wb hpa hqb)
  intro hwa hwb
  let ρ₁ := ρl.insert (st.fresh + 1) (wa &&& wb)
  let w := if cmpSpec p q then tWord else fWord
  let ρf := ρ₁.insert st.fresh w
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := st.fresh + 1) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := st.fresh + 1) (by omega)]; exact hb
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], rfl, ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, hcond hwa hwb, ρf, w]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

/-- **`natBeq` with a slow path.** -/
theorem natBeq_slow_core (hrefl : ∀ m, MemStep m m) {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hslow : SlowNatCmpSpec lp ctx MemStep tWord fWord s (fun a b => a == b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBeq [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x .natBeq [la, lb] := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_aux hrefl (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
    (fun hwa hwb => by
      show Lir.Cond.holds .eq .w64 _ _ = _
      rw [Lir.holds_eq]
      apply Bool.eq_iff_iff.mpr
      simp [natWord_eq_iff hwa hwb])
    hslow hF hH hrun hC hl hsup

/-- **`natBle` with a slow path.** -/
theorem natBle_slow_core (hrefl : ∀ m, MemStep m m) {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hslow : SlowNatCmpSpec lp ctx MemStep tWord fWord s (fun a b => decide (a ≤ b)))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBle [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x .natBle [la, lb] := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_aux hrefl (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
    (fun hwa hwb => by
      show Lir.Cond.holds .ule .w64 _ _ = _
      rw [Lir.holds_ule]; simp [natWord_le_iff hwa hwb])
    hslow hF hH hrun hC hl hsup

/-- **`natBlt` with a slow path.** -/
theorem natBlt_slow_core (hrefl : ∀ m, MemStep m m) {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hslow : SlowNatCmpSpec lp ctx MemStep tWord fWord s (fun a b => decide (a < b)))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBlt [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x .natBlt [la, lb] := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_aux hrefl (fun p q => by simp [Lam.Prim.sem])
    (fun hwa hwb => by
      show Lir.Cond.holds .ult .w64 _ _ = _
      rw [Lir.holds_ult]; simp [natWord_lt_iff hwa hwb])
    hslow hF hH hrun hC hl hsup

end

end IxCC.Rt.Proof
