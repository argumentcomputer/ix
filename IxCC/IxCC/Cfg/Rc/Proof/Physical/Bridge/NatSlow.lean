import IxCC.Cfg.Rc.Proof.Physical.Bridge.NatChunk
import IxCC.Rt.BigNat.Proof
import IxCC.Cfg.Rc.NatLower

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

/-- Single-call, arbitrary-postcondition `natSafe2` execution (without a separate `MemStep`). -/
theorem natSafe2_exec_post {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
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
    (hslow : ProcSpec lp s ctx [wa, wb] mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rcases natSafe2_exec (MemStep := fun _ _ => True) (fun _ => trivial) hF hH hrun hC hl hsup hnc
      ha hb hra hrb hpa hqb hfast (hslow.mono fun _ _ h => ⟨trivial, h⟩) with
    ⟨c, ρl', mem', w, hstar, -, hpost, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hpost, hx, hfr⟩
  · exact .inr hfail

/-! ## The primitives whose fast path cannot overflow -/

theorem natSlow_frame_temp {ρl : Lir.Env} {sup t : Nat} (ht : sup ≤ t) (v : Word) :
    ∀ y, y < sup → (ρl.insert t v)[y]? = ρl[y]? := by
  intro y hy
  exact Lir.env_insert_ne _ _ (by omega)

theorem arg_eval_of_frame' {ρ ρ' : Lir.Env} {sup : Nat} {a : Lir.Arg} {w : Word}
    (hr : ArgReads sup a) (hfr : ∀ z, z < sup → ρ'[z]? = ρ[z]?) (he : a.eval ρ = some w) :
    a.eval ρ' = some w := by
  cases a with
  | imm _ => exact he
  | v y => simp only [Lir.Arg.eval] at he ⊢; rw [hfr y (hr y rfl)]; exact he

section
variable {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
  {MemStep : X86.Memory → X86.Memory → Prop}
  {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
  {T : Tables} {s : Lir.FunId} {st st' : St} {x : Nat} {la lb : Lir.Arg}

/-- Single-call, arbitrary-postcondition execution of `natSub` with a slow path. -/
theorem natSub_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natSub [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natSub).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb
      (fun _ => [.assign f0 (.bin .sub .w64 la lb), .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1)),
        .assign (f0 + 2) (.select .ult .w64 la lb (.imm 1) (.v (f0 + 1)))]) (fun _ => .v (f0 + 2))).run
      { st with fresh := st.fresh + 1 + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p - q := by
    have := sem_nat2 .natSub (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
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
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], hfast w (natSub_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp only [lir_eval, ha1, hb1, ha2, hb2, ↓reduceIte, ρf, w]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

/-- **`natSub` with a slow path.** -/
theorem natSub_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· - ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natSub [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natSub [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p - q := by
    have := sem_nat2 .natSub (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natSub_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natLand` with a slow path. -/
theorem natLand_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLand [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natLand).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hrun' : (natSafe2 s x la lb (fun _ => []) id).run st = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p &&& q := by
    have := sem_nat2 .natLand (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC hl hsup (by simp) ha hb hra hrb hpa hqb ?_ hslow
  intro hwa hwb
  exact ⟨ρl.insert st.fresh (wa &&& wb), wa &&& wb, rfl,
    by simp [Lir.Arg.eval], hfast (wa &&& wb) (natLand_word hwa hwb), natSlow_frame_temp hsup _⟩

/-- **`natLand` with a slow path**: the tag test's word is the result. -/
theorem natLand_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· &&& ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLand [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natLand [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p &&& q := by
    have := sem_nat2 .natLand (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natLand_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natLor` with a slow path. -/
theorem natLor_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natLor).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .or .w64 la lb)]) (fun _ => .v f0)).run
      { st with fresh := st.fresh + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p ||| q := by
    have := sem_nat2 .natLor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 1) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 1) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 1) (by omega)]; exact hb
  refine ⟨ρ₁.insert f0 (wa ||| wb), wa ||| wb, ?_,
    by simp [Lir.Arg.eval], hfast (wa ||| wb) (natLor_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

/-- **`natLor` with a slow path.** -/
theorem natLor_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· ||| ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natLor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natLor [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p ||| q := by
    have := sem_nat2 .natLor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natLor_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natXor` with a slow path. -/
theorem natXor_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natXor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natXor).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .xor .w64 la lb),
      .assign (f0 + 1) (.bin .or .w64 (.v f0) (.imm 1))]) (fun _ => .v (f0 + 1))).run
      { st with fresh := st.fresh + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p ^^^ q := by
    have := sem_nat2 .natXor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 2) (wa &&& wb)
  let ρf := (ρ₁.insert f0 (wa ^^^ wb)).insert (f0 + 1) ((wa ^^^ wb) ||| 1)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 2) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 2) (by omega)]; exact hb
  refine ⟨ρf, (wa ^^^ wb) ||| 1, ?_,
    by simp [Lir.Arg.eval, ρf], hfast ((wa ^^^ wb) ||| 1) (natXor_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, ρf]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]

/-- **`natXor` with a slow path.** -/
theorem natXor_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· ^^^ ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natXor [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natXor [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p ^^^ q := by
    have := sem_nat2 .natXor (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natXor_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natShr` with a slow path. -/
theorem natShr_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natShr [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natShr).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .shr .w64 lb (.imm 1)),
      .assign (f0 + 1) (.bin .shr .w64 la (.v f0)),
      .assign (f0 + 2) (.bin .or .w64 (.v (f0 + 1)) (.imm 1)),
      .assign (f0 + 3) (.select .ugt .w64 (.v f0) (.imm 63) (.imm 1) (.v (f0 + 2)))])
      (fun _ => .v (f0 + 3))).run { st with fresh := st.fresh + 1 + 1 + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p / 2 ^ q := by
    have := sem_nat2 .natShr (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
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
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], hfast w (natShr_word hwa hwb), ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    have h1 : f0 + 2 ≠ f0 := by omega
    have h2 : f0 + 1 ≠ f0 := by omega
    simp only [lir_eval, hb1, ha2, h1, h2, ↓reduceIte, ρf, w, r, sh, y]
  · intro z hz
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]

/-- **`natShr` with a slow path** (a count above 63 gives 0). -/
theorem natShr_slow_core (hrefl : ∀ m, MemStep m m)
    (hslow : SlowNatBinSpec lp ctx MemStep s (fun a b => a / 2 ^ b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natShr [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natShr [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p / 2 ^ q := by
    have := sem_nat2 .natShr (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natShr_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition comparison with a slow path. -/
theorem natCmp_slow_exec_aux {tWord fWord : Word}
    {op : Lam.Prim} {cmpSpec : Nat → Nat → Bool}
    (hsemEq : ∀ p q, op.sem [p, q] = some (.bool (cmpSpec p q)))
    (hcond : ∀ {p q : Nat} {wa wb : Word}, Rt.natWord p = some wa → Rt.natWord q = some wb →
      ((compareOf op).getD .eq).holds .w64 wa wb = cmpSpec p q)
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun' : (natSafe2 s x la lb
      (fun _ => [.assign st.fresh (.select ((compareOf op).getD .eq) .w64 la lb (.imm tWord) (.imm fWord))])
      (fun _ => .v st.fresh)).run { st with fresh := st.fresh + 1 } = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {b : Bool} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : op.sem ns = some (.bool b))
    (hfast : ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  rw [hsemEq] at hsem
  cases hsem
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
  intro hwa hwb
  let ρ₁ := ρl.insert (st.fresh + 1) (wa &&& wb)
  let w := if cmpSpec p q then tWord else fWord
  let ρf := ρ₁.insert st.fresh w
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := st.fresh + 1) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := st.fresh + 1) (by omega)]; exact hb
  refine ⟨ρf, w, ?_, by simp [Lir.Arg.eval, ρf], hfast w rfl, ?_⟩
  · change Lir.execList ρ₁ mem ctx _ = _
    simp [lir_eval, ha1, hb1, hcond hwa hwb, ρf, w]
  · intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]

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
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  rw [hsemEq] at hsem
  cases hsem
  rcases natCmp_slow_exec_aux hsemEq hcond hF hH hrun' hC hl hsup hws hrel hreads (hsemEq p q)
      (fun _ hw => ⟨hrefl mem, hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hbv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hbv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natBeq` with a slow path. -/
theorem natBeq_slow_exec {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBeq [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {b : Bool} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natBeq).sem ns = some (.bool b))
    (hfast : ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_exec_aux (cmpSpec := fun a b => a == b)
    (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
    (fun hwa hwb => by
      show Lir.Cond.holds .eq .w64 _ _ = _
      rw [Lir.holds_eq]
      apply Bool.eq_iff_iff.mpr
      simp [natWord_eq_iff hwa hwb])
    hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow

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

/-- Single-call, arbitrary-postcondition execution of `natBle` with a slow path. -/
theorem natBle_slow_exec {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBle [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {b : Bool} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natBle).sem ns = some (.bool b))
    (hfast : ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_exec_aux (cmpSpec := fun a b => decide (a ≤ b))
    (fun p q => by simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2])
    (fun hwa hwb => by
      show Lir.Cond.holds .ule .w64 _ _ = _
      rw [Lir.holds_ule]; simp [natWord_le_iff hwa hwb])
    hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow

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

/-- Single-call, arbitrary-postcondition execution of `natBlt` with a slow path. -/
theorem natBlt_slow_exec {tWord fWord : Word}
    (hbools : T.bools = some (tWord, fWord))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natBlt [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {b : Bool} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natBlt).sem ns = some (.bool b))
    (hfast : ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  simp only [natSlowCode, hbools] at hrun
  exact natCmp_slow_exec_aux (cmpSpec := fun a b => decide (a < b))
    (fun p q => by simp [Lam.Prim.sem])
    (fun hwa hwb => by
      show Lir.Cond.holds .ult .w64 _ _ = _
      rw [Lir.holds_ult]; simp [natWord_lt_iff hwa hwb])
    hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow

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

/-! ## The slow block, and a shape whose fast path may overflow (`natOvf2`) -/

/-- The slow block from its start: the call of `s` under its contract, then the jump to the join. -/
theorem natSlowBlock_exec {lp : Lir.Program} {ctx : Word} {mem : X86.Memory}
    {MemStep : X86.Memory → X86.Memory → Prop}
    {sup fn Lslow Ljoin x q : Nat} {F : Lir.Func} {sb jb : Lir.Block}
    {s : Lir.FunId} {args : List Lir.Arg} {ρ0 ρs : Lir.Env} {rest : List Lir.Frame}
    {ws : List Word} {Post : X86.Memory → Word → Prop}
    (hF : lp.funcs[fn]? = some F) (hsb : F.blocks[Lslow]? = some sb)
    (hsbody : sb.body.toList = [.call [q] s args])
    (hsterm : sb.term = .jump ⟨Ljoin, [.v q]⟩)
    (hjb : F.blocks[Ljoin]? = some jb) (hjp : jb.params = [x])
    (hqs : sup ≤ q) (hframe : ∀ y, y < sup → ρs[y]? = ρ0[y]?)
    (hargs : Lir.evalArgs ρs args = some ws)
    (hslow : ProcSpec lp s ctx ws mem (fun mem' w => MemStep mem mem' ∧ Post mem' w)) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn Lslow 0 ρs rest) c
          (Lir.atState mem' ctx fn Ljoin 0 ρl' rest) ∧
        MemStep mem mem' ∧ Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρ0[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn Lslow 0 ρs rest) := by
  have hsb_pos : 0 < sb.body.size := by rw [← Array.length_toList, hsbody]; simp
  have hsb_call : sb.body[0] = .call [q] s args := by
    rw [← Array.getElem_toList (h := hsb_pos)]; simp [hsbody]
  rcases call_procSpec (rest := rest) hF hsb hsb_pos hsb_call hargs hslow with
    ⟨c, mem', w, hcall, hmstep, hpost⟩ | hfail
  · have hspos : 1 = sb.body.size := by rw [← Array.length_toList, hsbody]; simp
    have hjmp := Lir.jump_at (p := lp) (mem := mem') (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρs.insert q w) (e := ⟨Ljoin, [.v q]⟩)
      (vals := [w]) (ρ' := (ρs.insert q w).insert x w) hF hsb hspos hsterm
      (by simp [Lir.evalArgs, Lir.Arg.eval]) hjb (by simp [hjp, Lir.bindParams])
    left
    refine ⟨_, (ρs.insert q w).insert x w, mem', w,
      hcall.trans (Lir.star_of_step hjmp), hmstep, hpost, by simp, ?_⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega)]
    exact hframe y hy
  · exact Or.inr hfail

/-- **The run of `natOvf2`**, given how its fast block ends: on both operands tagged, the fast block
reaches the ok block (whose `fin` gives the result) or, on an overflow, the slow block. -/
theorem natOvf2_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {MemStep : X86.Memory → X86.Memory → Prop} (hrefl : ∀ m, MemStep m m)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {s : Lir.FunId} {x : Nat} {la lb : Lir.Arg}
    {body : List Lir.Stmt} {test : PEdge → PEdge → PTerm} {fin : List Lir.Stmt} {res : Lir.Arg}
    (hrun : (natOvf2 s x la lb body test fin res).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hfinNc : ∀ stmt ∈ fin, stmt.isCall = false)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {p q : Nat} {wa wb : Word} {Post : X86.Memory → Word → Prop}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup lb)
    (hpa : NatVal mem p wa) (hqb : NatVal mem q wb)
    (hfast : Rt.natWord p = some wa → Rt.natWord q = some wb →
      ∀ fb sb okb : Lir.Block, F.blocks[off + (st.next + 0)]? = some fb → fb.params = [] →
        fb.body.toList = body →
        resolveTerm f off starts (test (loc (st.next + 2)) (loc (st.next + 1))) = .ok fb.term →
        F.blocks[off + (st.next + 1)]? = some sb → sb.params = [] →
        F.blocks[off + (st.next + 2)]? = some okb → okb.params = [] →
        ∃ c ρ₂, (∀ y, y < sup → ρ₂[y]? = ρl[y]?) ∧
          ((Sem.Star (Lir.semStep lp)
              (Lir.atState mem ctx fn (off + (st.next + 0)) 0 (ρl.insert st.fresh (wa &&& wb)) rest) c
              (Lir.atState mem ctx fn (off + (st.next + 2)) 0 ρ₂ rest) ∧
            ∃ ρf w, Lir.execList ρ₂ mem ctx fin = some (ρf, mem) ∧ res.eval ρf = some w ∧
              Post mem w ∧ ∀ y, y < sup → ρf[y]? = ρl[y]?) ∨
           Sem.Star (Lir.semStep lp)
              (Lir.atState mem ctx fn (off + (st.next + 0)) 0 (ρl.insert st.fresh (wa &&& wb)) rest) c
              (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρ₂ rest)))
    (hslow : ProcSpec lp s ctx [wa, wb] mem (fun mem' w => MemStep mem mem' ∧ Post mem' w)) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        MemStep mem mem' ∧ Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rw [natOvf2_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  obtain ⟨⟨lbk, hlb, -, hlbody, hlterm⟩, hblocks, ⟨jb, hjb, hjp⟩⟩ :=
    splice_code hH hC ⟨hl.cur, hl.done⟩
  dsimp only at hlb hlbody hlterm hblocks hjb
  obtain ⟨fb, hfb, hfp, hfbody, hfterm⟩ := hblocks 0 (by simp)
  obtain ⟨sb, hsb, hsp, hsbody, hsterm⟩ := hblocks 1 (by simp)
  obtain ⟨okb, hokb, hokp, hokbody, hokterm⟩ := hblocks 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, slowBlock] at hfp hfbody hfterm hsp hsbody hsterm hokp hokbody hokterm
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm hsterm hokterm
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
  have hslowFrom : ∀ ρs : Lir.Env, (∀ y, y < sup → ρs[y]? = ρl[y]?) →
      (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρs rest) c
          (Lir.atState mem' ctx fn (off + (st.next + 3)) 0 ρl' rest) ∧
        MemStep mem mem' ∧ Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
      FailsNoOvf lp (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρs rest) := fun ρs hfr =>
    natSlowBlock_exec hF hsb hsbody hsterm.symm hjb hjp (by omega) hfr
      (natSlow_evalArgs_two (arg_eval_of_frame' hra hfr ha) (arg_eval_of_frame' hrb hfr hb)) hslow
  cases htz : Lir.Cond.holds .tz .w64 (wa &&& wb) 1 with
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (ρ := ρl.insert st.fresh (wa &&& wb)) (ρ' := ρl.insert st.fresh (wa &&& wb))
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [htz]) rfl hsb (by simp [hsp, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    rcases hslowFrom _ (natSlow_frame_temp hsup _) with
      ⟨c, ρl', mem', w, hrunS, hm, hpost, hrx, hfr⟩ | hfail
    · exact Or.inl ⟨_, ρl', mem', w, hpre.trans hrunS, hm, hpost, hrx, hfr⟩
    · exact Or.inr (hfail.prepend hpre)
  | false =>
    obtain ⟨hwa, hwb⟩ := (NatVal.and_tz_one_false_iff hpa hqb).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
      (ρ := ρl.insert st.fresh (wa &&& wb)) (ρ' := ρl.insert st.fresh (wa &&& wb))
      (e := ⟨off + (st.next + 0), []⟩) (vals := []) (va := wa &&& wb) (vb := 1)
      hF hlb hlpos hlterm.symm (by simp [Lir.Arg.eval]) rfl
      (by simp [htz]) rfl hfb (by simp [hfp, Lir.bindParams])
    have hpre := hstar1.trans (Lir.star_of_step hbr)
    obtain ⟨c, ρ₂, hfr2, hok | hovf⟩ := hfast hwa hwb fb sb okb hfb hfp hfbody hfterm hsb hsp hokb hokp
    · obtain ⟨hstarF, ρf, w, hxfin, hres, hpost, hfrf⟩ := hok
      have hstarOk := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
        hF hokb (by simpa using hokbody) hfinNc hxfin
      simp only [List.length_nil, Nat.zero_add] at hstarOk
      have hokpos : fin.length = okb.body.size := by rw [← Array.length_toList, hokbody]
      have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
        (pos := fin.length) (ρ := ρf) (e := ⟨off + (st.next + 3), [res]⟩) (vals := [w])
        (ρ' := ρf.insert x w) hF hokb hokpos hokterm.symm
        (by simp [Lir.evalArgs, hres]) hjb (by simp [hjp, Lir.bindParams])
      left
      refine ⟨_, ρf.insert x w, mem, w,
        hpre.trans (hstarF.trans (hstarOk.trans (Lir.star_of_step hjmp))),
        hrefl mem, hpost, by simp, ?_⟩
      intro y hy hyx
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
      exact hfrf y hy
    · rcases hslowFrom ρ₂ hfr2 with
        ⟨c', ρl', mem', w, hrunS, hm, hpost, hrx, hfr⟩ | hfail
      · exact Or.inl ⟨_, ρl', mem', w, hpre.trans (hovf.trans hrunS), hm, hpost, hrx, hfr⟩
      · exact Or.inr ((hfail.prepend hovf).prepend hpre)

/-- Single-call, arbitrary-postcondition `natSlowBlock` execution. -/
theorem natSlowBlock_exec_post {lp : Lir.Program} {ctx : Word} {mem : X86.Memory}
    {sup fn Lslow Ljoin x q : Nat} {F : Lir.Func} {sb jb : Lir.Block}
    {s : Lir.FunId} {args : List Lir.Arg} {ρ0 ρs : Lir.Env} {rest : List Lir.Frame}
    {ws : List Word} {Post : X86.Memory → Word → Prop}
    (hF : lp.funcs[fn]? = some F) (hsb : F.blocks[Lslow]? = some sb)
    (hsbody : sb.body.toList = [.call [q] s args])
    (hsterm : sb.term = .jump ⟨Ljoin, [.v q]⟩)
    (hjb : F.blocks[Ljoin]? = some jb) (hjp : jb.params = [x])
    (hqs : sup ≤ q) (hframe : ∀ y, y < sup → ρs[y]? = ρ0[y]?)
    (hargs : Lir.evalArgs ρs args = some ws)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn Lslow 0 ρs rest) c
          (Lir.atState mem' ctx fn Ljoin 0 ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρ0[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn Lslow 0 ρs rest) := by
  rcases natSlowBlock_exec (MemStep := fun _ _ => True) hF hsb hsbody hsterm hjb hjp hqs hframe
      hargs (hslow.mono fun _ _ h => ⟨trivial, h⟩) with
    ⟨c, ρl', mem', w, hstar, -, hpost, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hpost, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition `natOvf2` execution (without a separate `MemStep`). -/
theorem natOvf2_exec_post {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {s : Lir.FunId} {x : Nat} {la lb : Lir.Arg}
    {body : List Lir.Stmt} {test : PEdge → PEdge → PTerm} {fin : List Lir.Stmt} {res : Lir.Arg}
    (hrun : (natOvf2 s x la lb body test fin res).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    (hfinNc : ∀ stmt ∈ fin, stmt.isCall = false)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {p q : Nat} {wa wb : Word} {Post : X86.Memory → Word → Prop}
    (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb)
    (hra : ArgReads sup la) (hrb : ArgReads sup lb)
    (hpa : NatVal mem p wa) (hqb : NatVal mem q wb)
    (hfast : Rt.natWord p = some wa → Rt.natWord q = some wb →
      ∀ fb sb okb : Lir.Block, F.blocks[off + (st.next + 0)]? = some fb → fb.params = [] →
        fb.body.toList = body →
        resolveTerm f off starts (test (loc (st.next + 2)) (loc (st.next + 1))) = .ok fb.term →
        F.blocks[off + (st.next + 1)]? = some sb → sb.params = [] →
        F.blocks[off + (st.next + 2)]? = some okb → okb.params = [] →
        ∃ c ρ₂, (∀ y, y < sup → ρ₂[y]? = ρl[y]?) ∧
          ((Sem.Star (Lir.semStep lp)
              (Lir.atState mem ctx fn (off + (st.next + 0)) 0 (ρl.insert st.fresh (wa &&& wb)) rest) c
              (Lir.atState mem ctx fn (off + (st.next + 2)) 0 ρ₂ rest) ∧
            ∃ ρf w, Lir.execList ρ₂ mem ctx fin = some (ρf, mem) ∧ res.eval ρf = some w ∧
              Post mem w ∧ ∀ y, y < sup → ρf[y]? = ρl[y]?) ∨
           Sem.Star (Lir.semStep lp)
              (Lir.atState mem ctx fn (off + (st.next + 0)) 0 (ρl.insert st.fresh (wa &&& wb)) rest) c
              (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρ₂ rest)))
    (hslow : ProcSpec lp s ctx [wa, wb] mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rcases natOvf2_exec (MemStep := fun _ _ => True) (fun _ => trivial) hF hH hrun hC hl hsup hfinNc
      ha hb hra hrb hpa hqb hfast (hslow.mono fun _ _ h => ⟨trivial, h⟩) with
    ⟨c, ρl', mem', w, hstar, -, hpost, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hpost, hx, hfr⟩
  · exact .inr hfail

/-! ## The primitives whose fast path may overflow -/

section
variable {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
  {MemStep : X86.Memory → X86.Memory → Prop}
  {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
  {T : Tables} {s : Lir.FunId} {st st' : St} {x : Nat} {la lb : Lir.Arg}

/-- Single-call, arbitrary-postcondition execution of `natAdd` with a slow path. -/
theorem natAdd_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natAdd [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natAdd).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natOvf2 s x la lb [.assign f0 (.bin .sub .w64 lb (.imm 1))]
      (fun ok ovf => .brOvf .addC (f0 + 1) la (.v f0) ok ovf) [] (.v (f0 + 1))).run
      { st with fresh := st.fresh + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p + q := by
    have := sem_nat2 .natAdd (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natOvf2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 by omega) (by simp) ha hb hra hrb hpa hqb ?_ hslow
  intro hwa hwb fb sb okb hfb hfp hfbody hfterm hsb hsp hokb hokp
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  let ρ₁ := ρl.insert (f0 + 2) (wa &&& wb)
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 2) (by omega)]; exact hb
  let ρ₂ := ρ₁.insert f0 (wb - 1)
  have hx2 : Lir.execList ρ₁ mem ctx [.assign f0 (.bin .sub .w64 lb (.imm 1))] = some (ρ₂, mem) := by
    simp [lir_eval, hb1, ρ₂]
  have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
    hF hfb (by simpa using hfbody) (by simp [Lir.Stmt.isCall]) hx2
  simp only [List.length_nil, Nat.zero_add, List.length_singleton] at hstar2
  have hfpos : 1 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp
  have ha2 : la.eval ρ₂ = some wa := by
    rw [arg_eval_temp hra (t := f0) hsup, arg_eval_temp hra (t := f0 + 2) (by omega)]; exact ha
  let ρ₃ := ρ₂.insert (f0 + 1) (wa + (wb - 1))
  have hfr3 : ∀ y, y < sup → ρ₃[y]? = ρl[y]? := by
    intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]
  by_cases hcar : wa + (wb - 1) < wa
  · have hovf := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 1), []⟩) (vals := [])
      (va := wa) (vb := wb - 1) hF hfb hfpos hfterm.symm ha2 (by simp [Lir.Arg.eval, ρ₂])
      (by simp [Lir.Ovf.eval, hcar]) rfl hsb (by simp [Lir.Ovf.eval, hsp, Lir.bindParams, ρ₃])
    exact ⟨_, ρ₃, hfr3, .inr (hstar2.trans (Lir.star_of_step hovf))⟩
  · have hok := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 1)
      (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 2), []⟩) (vals := [])
      (va := wa) (vb := wb - 1) hF hfb hfpos hfterm.symm ha2 (by simp [Lir.Arg.eval, ρ₂])
      (by simp [Lir.Ovf.eval, hcar]) rfl hokb (by simp [Lir.Ovf.eval, hokp, Lir.bindParams, ρ₃])
    exact ⟨_, ρ₃, hfr3, .inl ⟨hstar2.trans (Lir.star_of_step hok), ρ₃, wa + (wb - 1), rfl,
      by simp [Lir.Arg.eval, ρ₃], hfast _ (natAdd_word (natAdd_operands hwa hwb).2 hcar), hfr3⟩⟩

/-- **`natAdd` with a slow path**: `(2p+1) + 2q` with the carry to the slow block. -/
theorem natAdd_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· + ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natAdd [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natAdd [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p + q := by
    have := sem_nat2 .natAdd (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natAdd_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natMul` with a slow path. -/
theorem natMul_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natMul [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natMul).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natOvf2 s x la lb
      [.assign f0 (.bin .shr .w64 la (.imm 1)), .assign (f0 + 1) (.bin .sub .w64 lb (.imm 1))]
      (fun ok ovf => .brOvf .mulOvf (f0 + 2) (.v f0) (.v (f0 + 1)) ok ovf)
      [.assign (f0 + 3) (.bin .or .w64 (.v (f0 + 2)) (.imm 1))] (.v (f0 + 3))).run
      { st with fresh := st.fresh + 1 + 1 + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p * q := by
    have := sem_nat2 .natMul (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natOvf2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb
    ?_ hslow
  intro hwa hwb fb sb okb hfb hfp hfbody hfterm hsb hsp hokb hokp
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  let ρ₁ := ρl.insert (f0 + 4) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 4) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 4) (by omega)]; exact hb
  let u := wa >>> (1 : Word)
  let t := wb - 1
  let ρ₂ := (ρ₁.insert f0 u).insert (f0 + 1) t
  have hb_ins : lb.eval (ρ₁.insert f0 u) = some wb := by
    rw [arg_eval_temp hrb (t := f0) hsup]; exact hb1
  have hx2 : Lir.execList ρ₁ mem ctx
      [.assign f0 (.bin .shr .w64 la (.imm 1)), .assign (f0 + 1) (.bin .sub .w64 lb (.imm 1))] =
      some (ρ₂, mem) := by
    simp [lir_eval, ha1, hb_ins, ρ₂, u, t]
  have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
    hF hfb (by simpa using hfbody) (by simp [Lir.Stmt.isCall]) hx2
  simp only [List.length_nil, Nat.zero_add, List.length_cons, Nat.reduceAdd] at hstar2
  have hfpos : 2 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp
  have hu2 : (Lir.Arg.v f0).eval ρ₂ = some u := by
    simp only [Lir.Arg.eval, ρ₂, Lir.env_insert_get]
    rw [ite_eq_right (by omega)]
    simp
  let ρ₃ := ρ₂.insert (f0 + 2) (u * t)
  have hfr3 : ∀ y, y < sup → ρ₃[y]? = ρl[y]? := by
    intro y hy
    rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (by omega)]
  by_cases hovf : 2 ^ 64 ≤ u.toNat * t.toNat
  · have hbrO := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
      (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 1), []⟩) (vals := [])
      (va := u) (vb := t) hF hfb hfpos hfterm.symm hu2 (by simp [Lir.Arg.eval, ρ₂])
      (by simp [Lir.Ovf.eval, hovf]) rfl hsb (by simp [Lir.Ovf.eval, hsp, Lir.bindParams, ρ₃])
    exact ⟨_, ρ₃, hfr3, .inr (hstar2.trans (Lir.star_of_step hbrO))⟩
  · have hbrO := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
      (ρ := ρ₂) (ρ' := ρ₃) (e := ⟨off + (st.next + 2), []⟩) (vals := [])
      (va := u) (vb := t) hF hfb hfpos hfterm.symm hu2 (by simp [Lir.Arg.eval, ρ₂])
      (by simp [Lir.Ovf.eval, hovf]) rfl hokb (by simp [Lir.Ovf.eval, hokp, Lir.bindParams, ρ₃])
    let w := (u * t) ||| 1
    refine ⟨_, ρ₃, hfr3, .inl ⟨hstar2.trans (Lir.star_of_step hbrO), ρ₃.insert (f0 + 3) w, w, ?_,
      by simp [Lir.Arg.eval], hfast w (natMul_ovf_word hwa hwb hovf), ?_⟩⟩
    · simp [lir_eval, ρ₃, w]
    · intro y hy
      rw [Lir.env_insert_ne _ _ (by omega)]
      exact hfr3 y hy

/-- **`natMul` with a slow path**: `p · 2q` by the widening multiply, the overflow to the slow
block. -/
theorem natMul_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatBinSpec lp ctx MemStep s (· * ·))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natMul [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natMul [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p * q := by
    have := sem_nat2 .natMul (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natMul_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

theorem natSlow_shl_check_zero {back t y : Word}
    (h : (((if back ≠ t then (1 : Word) else 0) ||| (if (63 : Word) < y then (1 : Word) else 0)) &&&
          (if t ≠ 0 then (1 : Word) else 0)) = 0) :
    (back = t ∧ ¬ (y > 63)) ∨ t = 0 := by
  by_cases ht : t = 0
  · exact Or.inr ht
  · left
    by_cases h1 : back = t <;> by_cases h2 : (63 : Word) < y <;>
      simp [ht, h1, h2] at h ⊢

/-- Single-call, arbitrary-postcondition execution of `natShl` with a slow path. -/
theorem natShl_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natShl [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natShl).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  let fastBody : List Lir.Stmt :=
    [ .assign f0 (.bin .shr .w64 lb (.imm 1))
    , .assign (f0 + 1) (.bin .sub .w64 la (.imm 1))
    , .assign (f0 + 2) (.bin .shl .w64 (.v (f0 + 1)) (.v f0))
    , .assign (f0 + 3) (.bin .shr .w64 (.v (f0 + 2)) (.v f0))
    , .assign (f0 + 4) (.test .ne .w64 (.v (f0 + 3)) (.v (f0 + 1)))
    , .assign (f0 + 5) (.test .ugt .w64 (.v f0) (.imm 63))
    , .assign (f0 + 6) (.bin .or .w64 (.v (f0 + 4)) (.v (f0 + 5)))
    , .assign (f0 + 7) (.test .ne .w64 (.v (f0 + 1)) (.imm 0))
    , .assign (f0 + 8) (.bin .and .w64 (.v (f0 + 6)) (.v (f0 + 7))) ]
  have hrun' : (natOvf2 s x la lb fastBody
      (fun ok ovf => .br .ne (.v (f0 + 8)) (.imm 0) ovf ok)
      [.assign (f0 + 9) (.bin .or .w64 (.v (f0 + 2)) (.imm 1))] (.v (f0 + 9))).run
      { st with fresh := st.fresh + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 } = .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p * 2 ^ q := by
    have := sem_nat2 .natShl (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  refine natOvf2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega)
    (by simp [Lir.Stmt.isCall]) ha hb hra hrb hpa hqb ?_ hslow
  intro hwa hwb fb sb okb hfb hfp hfbody hfterm hsb hsp hokb hokp
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hfterm
  let ρ₁ := ρl.insert (f0 + 10) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 10) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 10) (by omega)]; exact hb
  let yv := wb >>> (1 : Word)
  let tv := wa - 1
  let sv := tv <<< (yv &&& 63)
  let backv := sv >>> (yv &&& 63)
  let c1v : Word := if backv ≠ tv then 1 else 0
  let c2v : Word := if (63 : Word) < yv then 1 else 0
  let c3v := c1v ||| c2v
  let c4v : Word := if tv ≠ 0 then 1 else 0
  let cv := c3v &&& c4v
  let ρ₂ :=
    ((((((((ρ₁.insert f0 yv).insert (f0 + 1) tv).insert (f0 + 2) sv).insert (f0 + 3) backv).insert
      (f0 + 4) c1v).insert (f0 + 5) c2v).insert (f0 + 6) c3v).insert (f0 + 7) c4v).insert (f0 + 8) cv
  have ha_ins : la.eval (ρ₁.insert f0 yv) = some wa := by
    rw [arg_eval_temp hra (t := f0) hsup]; exact ha1
  have hx2 : Lir.execList ρ₁ mem ctx fastBody = some (ρ₂, mem) := by
    simp (disch := omega) only [fastBody, lir_eval, hb1, ha_ins, ite_eq_right, ↓reduceIte,
      ρ₂, yv, tv, sv, backv, c1v, c2v, c3v, c4v, cv]
  have hstar2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
    hF hfb (by simpa using hfbody) (by simp [fastBody, Lir.Stmt.isCall]) hx2
  simp only [fastBody, List.length_nil, Nat.zero_add, List.length_cons, Nat.reduceAdd] at hstar2
  have hfpos : 9 = fb.body.size := by rw [← Array.length_toList, hfbody]; rfl
  have hfr2 : ∀ z, z < sup → ρ₂[z]? = ρl[z]? := by
    intro z hz
    simp only [ρ₂, ρ₁]
    repeat rw [Lir.env_insert_ne _ _ (by omega)]
  by_cases hcv : cv = 0
  · have hbrO := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 9)
      (ρ := ρ₂) (ρ' := ρ₂) (e := ⟨off + (st.next + 2), []⟩) (vals := []) (va := cv) (vb := 0)
      hF hfb hfpos hfterm.symm (by simp [Lir.Arg.eval, ρ₂]) rfl
      (by simp [lir_eval, hcv]) rfl hokb (by simp [hokp, Lir.bindParams])
    have hs3 : (Lir.Arg.v (f0 + 2)).eval ρ₂ = some sv := by
      simp (disch := omega) only [Lir.Arg.eval, ρ₂, Lir.env_insert_get, ite_eq_right, ↓reduceIte]
    let w := sv ||| 1
    have hok := natSlow_shl_check_zero hcv
    refine ⟨_, ρ₂, hfr2, .inl ⟨hstar2.trans (Lir.star_of_step hbrO), ρ₂.insert (f0 + 9) w, w, ?_,
      by simp [Lir.Arg.eval], hfast w (natShl_word hwa hwb hok), ?_⟩⟩
    · simp [lir_eval, hs3, w]
    · intro z hz
      rw [Lir.env_insert_ne _ _ (by omega)]
      exact hfr2 z hz
  · have hbrO := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 9)
      (ρ := ρ₂) (ρ' := ρ₂) (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := cv) (vb := 0)
      hF hfb hfpos hfterm.symm (by simp [Lir.Arg.eval, ρ₂]) rfl
      (by simp [lir_eval, hcv]) rfl hsb (by simp [hsp, Lir.bindParams])
    exact ⟨_, ρ₂, hfr2, .inr (hstar2.trans (Lir.star_of_step hbrO))⟩

/-- **`natShl` with a slow path**: the shift-and-check fast path, a lost bit to the slow block. -/
theorem natShl_slow_core (hrefl : ∀ m, MemStep m m)
    (hslow : SlowNatBinSpec lp ctx MemStep s (fun a b => a * 2 ^ b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natShl [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natShl [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p * 2 ^ q := by
    have := sem_nat2 .natShl (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  rcases natShl_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p q wa wb hpa hqb) with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natPred` with a slow path. -/
theorem natPred_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natPred [la]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la], ArgReads sup la')
    (hsem : (Lam.Prim.natPred).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  rw [natPred_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  let f0 : Nat := st.fresh
  obtain ⟨⟨lbk, hlb, -, hlbody, hlterm⟩, hblocks, ⟨jb, hjb, hjp⟩⟩ :=
    splice_code hH hC ⟨hl.cur, hl.done⟩
  dsimp only at hlb hlbody hlterm hblocks hjb
  obtain ⟨fb, hfb, hfp, hfbody, hfterm⟩ := hblocks 0 (by simp)
  obtain ⟨sb, hsb, hsp, hsbody, hsterm⟩ := hblocks 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, slowBlock] at hfp hfbody hfterm hsp hsbody hsterm
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hlterm hfterm hsterm
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hjb
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws
  cases ha : la.eval ρl with
  | none => simp [ha] at hws
  | some wa =>
  simp [ha] at hws
  subst hws
  cases hrel with
  | @cons p _ _ _ hpa hnil =>
  cases hnil
  have hra := hreads la (by simp)
  have hns : n = p - 1 := by
    simp [Lam.Prim.sem, Src.PrimOp.eval2] at hsem; exact hsem.symm
  subst hns
  have hlpos : st.acc.length = lbk.body.size := by rw [← Array.length_toList, hlbody]; simp
  cases htz : Lir.Cond.holds .tz .w64 wa 1 with
  | false =>
    have hwa : Rt.natWord p = some wa := (NatVal.tz_one_false_iff hpa).mp htz
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 0), []⟩) (vals := []) (va := wa) (vb := 1)
      hF hlb hlpos hlterm.symm ha rfl (by simp [htz]) rfl hfb (by simp [hfp, Lir.bindParams])
    let w := if wa = 1 then (1 : Word) else wa - 2
    let ρf := (ρl.insert f0 (wa - 2)).insert (f0 + 1) w
    have ha1 : la.eval (ρl.insert f0 (wa - 2)) = some wa := by
      rw [arg_eval_temp hra (t := f0) hsup]; exact ha
    have hxf : Lir.execList ρl mem ctx
        [ .assign f0 (.bin .sub .w64 la (.imm 2))
        , .assign (f0 + 1) (.select .eq .w64 la (.imm 1) (.imm 1) (.v f0)) ] = some (ρf, mem) := by
      simp [lir_eval, ha, ha1, ρf, w]
    have hstarf := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := [])
      hF hfb (by simpa using hfbody) (by simp [Lir.Stmt.isCall]) hxf
    simp only [List.length_nil, Nat.zero_add, List.length_cons, Nat.reduceAdd] at hstarf
    have hfpos : 2 = fb.body.size := by rw [← Array.length_toList, hfbody]; simp
    have hjmp := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (pos := 2)
      (ρ := ρf) (e := ⟨off + (st.next + 2), [.v (f0 + 1)]⟩) (vals := [w]) (ρ' := ρf.insert x w)
      hF hfb hfpos hfterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, ρf]) hjb
      (by simp [hjp, Lir.bindParams])
    left
    refine ⟨_, ρf.insert x w, mem, w,
      (Lir.star_of_step hbr).trans (hstarf.trans (Lir.star_of_step hjmp)),
      hfast w (natPred_word hwa), by simp, ?_⟩
    intro y hy hyx
    rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega)]
  | true =>
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl) (ρ' := ρl)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wa) (vb := 1)
      hF hlb hlpos hlterm.symm ha rfl (by simp [htz]) rfl hsb (by simp [hsp, Lir.bindParams])
    rcases natSlowBlock_exec_post (ρ0 := ρl) hF hsb hsbody hsterm.symm hjb hjp
        (show sup ≤ st.fresh + 1 + 1 by omega)
        (fun _ _ => rfl) (by simp [Lir.evalArgs, ha]) hslow with
      ⟨c, ρl', mem', w, hrunS, hpost, hrx, hfr⟩ | hfail
    · exact Or.inl ⟨_, ρl', mem', w, (Lir.star_of_step hbr).trans hrunS, hpost, hrx, hfr⟩
    · exact Or.inr (hfail.prepend (Lir.star_of_step hbr))

/-- **`natPred` with a slow path**: the operand's tag test, `a − 2` with the zero guard, else the
slow call. -/
theorem natPred_slow_core (hrefl : ∀ m, MemStep m m) (hslow : SlowNatUnSpec lp ctx MemStep s (· - 1))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natPred [la]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natPred [la] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  have hws0 := hws
  simp only [Lir.evalArgs_cons, Lir.evalArgs_nil, Option.bind_eq_bind] at hws0
  cases ha : la.eval ρl with
  | none => simp [ha] at hws0
  | some wa =>
    simp [ha] at hws0
    subst hws0
    cases hrel with
    | @cons p _ _ _ hpa hnil =>
      cases hnil
      have hns : n = p - 1 := by simp [Lam.Prim.sem, Src.PrimOp.eval2] at hsem; exact hsem.symm
      subst hns
      rcases natPred_slow_exec hF hH hrun hC hl hsup hws (.cons hpa .nil) hreads hsem
          (fun _ hw => ⟨hrefl mem, .small hw⟩) (hslow mem p wa hpa) with
        ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
      · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
      · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natDiv` with a slow path. -/
theorem natDiv_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natDiv [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natDiv).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .shr .w64 la (.imm 1)),
      .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
      .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
      .assign (f0 + 3) (.bin .udiv .w64 (.v f0) (.v (f0 + 2))), .assign (f0 + 4) (retag (.v (f0 + 3))),
      .assign (f0 + 5) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 4)))])
      (fun _ => .v (f0 + 5))).run { st with fresh := st.fresh + 1 + 1 + 1 + 1 + 1 + 1 } =
      .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p / q := by
    have := sem_nat2 .natDiv (by decide) p q
    rw [this] at hsem; cases hsem; by_cases hq : q = 0 <;> simp [hq]
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall, retag])
    ha hb hra hrb hpa hqb ?_ hslow
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 6) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 6) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 6) (by omega)]; exact hb
  let u := wa >>> (1 : Word)
  let yv := wb >>> (1 : Word)
  have hb_ins : lb.eval (ρ₁.insert f0 u) = some wb := by
    rw [arg_eval_temp hrb (t := f0) hsup]; exact hb1
  have h10 : f0 + 1 ≠ f0 := by omega
  have h20 : f0 + 2 ≠ f0 := by omega
  have h21 : f0 + 2 ≠ f0 + 1 := by omega
  have h30 : f0 + 3 ≠ f0 := by omega
  have h31 : f0 + 3 ≠ f0 + 1 := by omega
  have h32 : f0 + 3 ≠ f0 + 2 := by omega
  have h41 : f0 + 4 ≠ f0 + 1 := by omega
  have h42 : f0 + 4 ≠ f0 + 2 := by omega
  have h43 : f0 + 4 ≠ f0 + 3 := by omega
  have h1z : (1 : Word) ≠ 0 := by decide
  by_cases hq0 : q = 0
  · subst hq0
    have hyz : yv = 0 := by
      apply UInt64.toNat_inj.mp; rw [untag_toNat hwb]; rfl
    let qv := u / 1
    let rv := qv + qv + 1
    let ρf := (((((ρ₁.insert f0 u).insert (f0 + 1) yv).insert (f0 + 2) 1).insert (f0 + 3) qv).insert
      (f0 + 4) rv).insert (f0 + 5) 1
    refine ⟨ρf, 1, ?_, by simp [Lir.Arg.eval, ρf], hfast 1 ?_, ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _
      simp only [retag, lir_eval, ha1, hb_ins, h10, h20, h21, h31, h41, hyz,
        ↓reduceIte, UInt64.mul_one, h1z, ρf, rv, qv, u, yv]
    · show Rt.natWord (p / 0) = some 1
      rw [Nat.div_zero]; rfl
    · intro y hy
      simp only [ρf]
      repeat rw [Lir.env_insert_ne _ _ (by omega)]
  · have hy0 : yv ≠ 0 := untag_ne_zero hwb hq0
    let qv := u / yv
    let rv := qv + qv + 1
    let ρf := (((((ρ₁.insert f0 u).insert (f0 + 1) yv).insert (f0 + 2) yv).insert (f0 + 3) qv).insert
      (f0 + 4) rv).insert (f0 + 5) rv
    refine ⟨ρf, rv, ?_, by simp [Lir.Arg.eval, ρf], hfast rv (natDiv_word hwa hwb hq0), ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _
      simp only [retag, lir_eval, ha1, hb_ins, h10, h20, h21, h31, h41, hy0,
        ↓reduceIte, UInt64.mul_one, ρf, rv, qv, u, yv]
    · intro y hy
      simp only [ρf]
      repeat rw [Lir.env_insert_ne _ _ (by omega)]

/-- **`natDiv` with a slow path**: branch-free, dividing by 1 when the divisor is 0 and selecting
`n / 0 = 0`. -/
theorem natDiv_slow_core (hrefl : ∀ m, MemStep m m)
    (hslow : SlowNatBinSpec lp ctx MemStep s (fun a b => if b = 0 then 0 else a / b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natDiv [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natDiv [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p / q := by
    have := sem_nat2 .natDiv (by decide) p q
    rw [this] at hsem; cases hsem; by_cases hq : q = 0 <;> simp [hq]
  subst hns
  have hspec : ProcSpec lp s ctx [wa, wb] mem (fun mem' w => MemStep mem mem' ∧ NatVal mem' (p / q) w) := by
    have := hslow mem p q wa wb hpa hqb
    by_cases hq : q = 0
    · subst hq; simpa using this
    · simpa [hq] using this
  rcases natDiv_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) hspec with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

/-- Single-call, arbitrary-postcondition execution of `natMod` with a slow path. -/
theorem natMod_slow_exec
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natMod [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la' ∈ [la, lb], ArgReads sup la')
    (hsem : (Lam.Prim.natMod).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  let f0 : Nat := st.fresh
  have hrun' : (natSafe2 s x la lb (fun _ => [.assign f0 (.bin .shr .w64 la (.imm 1)),
      .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
      .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
      .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))), .assign (f0 + 4) (retag (.v (f0 + 3))),
      .assign (f0 + 5) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) la (.v (f0 + 4)))])
      (fun _ => .v (f0 + 5))).run { st with fresh := st.fresh + 1 + 1 + 1 + 1 + 1 + 1 } =
      .ok ((), st') := hrun
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hra := hreads la (by simp)
  have hrb := hreads lb (by simp)
  have hns : n = p % q := by
    have := sem_nat2 .natMod (by decide) p q
    rw [this] at hsem; cases hsem; by_cases hq : q = 0 <;> simp [hq]
  subst hns
  refine natSafe2_exec_post hF hH hrun' hC ⟨hl.cur, hl.done⟩
    (show sup ≤ st.fresh + 1 + 1 + 1 + 1 + 1 + 1 by omega) (by simp [Lir.Stmt.isCall, retag])
    ha hb hra hrb hpa hqb ?_ hslow
  intro hwa hwb
  let ρ₁ := ρl.insert (f0 + 6) (wa &&& wb)
  have ha1 : la.eval ρ₁ = some wa := by rw [arg_eval_temp hra (t := f0 + 6) (by omega)]; exact ha
  have hb1 : lb.eval ρ₁ = some wb := by rw [arg_eval_temp hrb (t := f0 + 6) (by omega)]; exact hb
  let u := wa >>> (1 : Word)
  let yv := wb >>> (1 : Word)
  have hb_ins : lb.eval (ρ₁.insert f0 u) = some wb := by
    rw [arg_eval_temp hrb (t := f0) hsup]; exact hb1
  have h10 : f0 + 1 ≠ f0 := by omega
  have h20 : f0 + 2 ≠ f0 := by omega
  have h21 : f0 + 2 ≠ f0 + 1 := by omega
  have h30 : f0 + 3 ≠ f0 := by omega
  have h31 : f0 + 3 ≠ f0 + 1 := by omega
  have h32 : f0 + 3 ≠ f0 + 2 := by omega
  have h41 : f0 + 4 ≠ f0 + 1 := by omega
  have h42 : f0 + 4 ≠ f0 + 2 := by omega
  have h43 : f0 + 4 ≠ f0 + 3 := by omega
  have h1z : (1 : Word) ≠ 0 := by decide
  have hsplit :
      Lir.execList ρ₁ mem ctx [.assign f0 (.bin .shr .w64 la (.imm 1)),
        .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
        .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
        .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))), .assign (f0 + 4) (retag (.v (f0 + 3))),
        .assign (f0 + 5) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) la (.v (f0 + 4)))] =
        (Lir.execList ρ₁ mem ctx [.assign f0 (.bin .shr .w64 la (.imm 1)),
          .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
          .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
          .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))),
          .assign (f0 + 4) (retag (.v (f0 + 3)))]).bind fun pr =>
          Lir.execList pr.1 pr.2 ctx [.assign (f0 + 5) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) la (.v (f0 + 4)))] :=
    execList_append ρ₁ mem ctx [.assign f0 (.bin .shr .w64 la (.imm 1)),
          .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
          .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
          .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))),
          .assign (f0 + 4) (retag (.v (f0 + 3)))]
      [.assign (f0 + 5) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) la (.v (f0 + 4)))]
  by_cases hq0 : q = 0
  · subst hq0
    have hyz : yv = 0 := by
      apply UInt64.toNat_inj.mp; rw [untag_toNat hwb]; rfl
    let qv := u % 1
    let rv := qv + qv + 1
    let E5 := ((((ρ₁.insert f0 u).insert (f0 + 1) yv).insert (f0 + 2) 1).insert (f0 + 3) qv).insert
      (f0 + 4) rv
    have hx5 : Lir.execList ρ₁ mem ctx [.assign f0 (.bin .shr .w64 la (.imm 1)),
        .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
        .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
        .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))),
        .assign (f0 + 4) (retag (.v (f0 + 3)))] = some (E5, mem) := by
      simp only [retag, lir_eval, ha1, hb_ins, h10, h20, hyz,
        ↓reduceIte, UInt64.mul_one, h1z, E5, rv, qv, u, yv]
    have hlaE : la.eval E5 = some wa := by
      rw [arg_eval_temp hra (t := f0 + 4) (by omega), arg_eval_temp hra (t := f0 + 3) (by omega),
        arg_eval_temp hra (t := f0 + 2) (by omega), arg_eval_temp hra (t := f0 + 1) (by omega),
        arg_eval_temp hra (t := f0) hsup]
      exact ha1
    have hyE : E5[f0 + 1]? = some yv := by
      simp only [E5, Lir.env_insert_get, h41, h31, h21, ↓reduceIte]
    have hrE : E5[f0 + 4]? = some rv := by
      simp only [E5, Lir.env_insert_get, ↓reduceIte]
    refine ⟨E5.insert (f0 + 5) wa, wa, ?_, by simp [Lir.Arg.eval], hfast wa ?_, ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _
      rw [hsplit, hx5]
      simp only [Option.bind_some, lir_eval, hyE, hlaE, hrE, hyz, ↓reduceIte]
    · show Rt.natWord (p % 0) = some wa
      rw [Nat.mod_zero]; exact hwa
    · intro y hy
      simp only [E5]
      repeat rw [Lir.env_insert_ne _ _ (by omega)]
  · have hy0 : yv ≠ 0 := untag_ne_zero hwb hq0
    let qv := u % yv
    let rv := qv + qv + 1
    let E5 := ((((ρ₁.insert f0 u).insert (f0 + 1) yv).insert (f0 + 2) yv).insert (f0 + 3) qv).insert
      (f0 + 4) rv
    have hx5 : Lir.execList ρ₁ mem ctx [.assign f0 (.bin .shr .w64 la (.imm 1)),
        .assign (f0 + 1) (.bin .shr .w64 lb (.imm 1)),
        .assign (f0 + 2) (.select .eq .w64 (.v (f0 + 1)) (.imm 0) (.imm 1) (.v (f0 + 1))),
        .assign (f0 + 3) (.bin .urem .w64 (.v f0) (.v (f0 + 2))),
        .assign (f0 + 4) (retag (.v (f0 + 3)))] = some (E5, mem) := by
      simp only [retag, lir_eval, ha1, hb_ins, h10, h20, hy0,
        ↓reduceIte, UInt64.mul_one, E5, rv, qv, u, yv]
    have hlaE : la.eval E5 = some wa := by
      rw [arg_eval_temp hra (t := f0 + 4) (by omega), arg_eval_temp hra (t := f0 + 3) (by omega),
        arg_eval_temp hra (t := f0 + 2) (by omega), arg_eval_temp hra (t := f0 + 1) (by omega),
        arg_eval_temp hra (t := f0) hsup]
      exact ha1
    have hyE : E5[f0 + 1]? = some yv := by
      simp only [E5, Lir.env_insert_get, h41, h31, h21, ↓reduceIte]
    have hrE : E5[f0 + 4]? = some rv := by
      simp only [E5, Lir.env_insert_get, ↓reduceIte]
    refine ⟨E5.insert (f0 + 5) rv, rv, ?_, by simp [Lir.Arg.eval], hfast rv (natMod_word hwa hwb hq0), ?_⟩
    · change Lir.execList ρ₁ mem ctx _ = _
      rw [hsplit, hx5]
      simp only [Option.bind_some, lir_eval, hyE, hlaE, hrE, hy0, ↓reduceIte]
    · intro y hy
      simp only [E5]
      repeat rw [Lir.env_insert_ne _ _ (by omega)]

/-- **`natMod` with a slow path**: branch-free, dividing by 1 when the divisor is 0 and selecting
`n % 0 = n`. -/
theorem natMod_slow_core (hrefl : ∀ m, MemStep m m)
    (hslow : SlowNatBinSpec lp ctx MemStep s (fun a b => if b = 0 then a else a % b))
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hrun : (natSlowCode f T s x .natMod [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natMod [la, lb] := by
  intro ρl mem rest ns ws n hws hrel hreads hsem
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p % q := by
    have := sem_nat2 .natMod (by decide) p q
    rw [this] at hsem; cases hsem; by_cases hq : q = 0 <;> simp [hq]
  subst hns
  have hspec : ProcSpec lp s ctx [wa, wb] mem (fun mem' w => MemStep mem mem' ∧ NatVal mem' (p % q) w) := by
    have := hslow mem p q wa wb hpa hqb
    by_cases hq : q = 0
    · subst hq; simpa using this
    · simpa [hq] using this
  rcases natMod_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem
      (fun _ hw => ⟨hrefl mem, .small hw⟩) hspec with
    ⟨c, ρl', mem', w, hstar, ⟨hm, hnv⟩, hx, hfr⟩ | hfail
  · exact .inl ⟨c, ρl', mem', w, hstar, hm, hnv, hx, hfr⟩
  · exact .inr hfail

end

/-! ## Single-call `Post`-parameterized execution for all 16 arbitrary-precision `Nat` primitives -/

/-- **All 14 inline `natSlowCode` shapes under a single-call `ProcSpec` into an arbitrary `Post`**
(matching `SlowCallRc`'s per-call contract over allocator-ready states). -/
theorem natSlowCode_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {E : Rt.BigNat.BigNatProcs} {tWord fWord : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hbools : T.bools = some (tWord, fWord))
    {st st' : St} {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {las : List Lir.Arg}
    (hs : Cfg.Rc.NatLower.slowOf E op = some s)
    (hrun : (natSlowCode f T s x op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {r : Src.PrimResult}
    {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl las = some ws)
    (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la ∈ las, ArgReads sup la)
    (hsem : op.sem ns = some r)
    (hfast : match r with
      | .nat n => ∀ w, Rt.natWord n = some w → Post mem w
      | .bool b => ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases op <;> simp only [Cfg.Rc.NatLower.slowOf, Option.some.injEq, reduceCtorEq] at hs <;>
    (try subst hs) <;> (rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩) <;>
    try (simp only [natSlowCode, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun
         cases hrun; done)
  case natAdd.cons.cons.nil =>
    cases r with
    | nat n => exact natAdd_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natAdd (by decide) ns b)
  case natSub.cons.cons.nil =>
    cases r with
    | nat n => exact natSub_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natSub (by decide) ns b)
  case natPred.cons.nil =>
    cases r with
    | nat n => exact natPred_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natPred (by decide) ns b)
  case natMul.cons.cons.nil =>
    cases r with
    | nat n => exact natMul_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natMul (by decide) ns b)
  case natDiv.cons.cons.nil =>
    cases r with
    | nat n => exact natDiv_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natDiv (by decide) ns b)
  case natMod.cons.cons.nil =>
    cases r with
    | nat n => exact natMod_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natMod (by decide) ns b)
  case natBeq.cons.cons.nil =>
    cases r with
    | bool b => exact natBeq_slow_exec hbools hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | nat n =>
      exfalso
      cases ns with
      | nil => simp [Lam.Prim.sem] at hsem
      | cons a ns => cases ns with
        | nil => simp [Lam.Prim.sem] at hsem
        | cons b ns => cases ns <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
  case natBle.cons.cons.nil =>
    cases r with
    | bool b => exact natBle_slow_exec hbools hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | nat n =>
      exfalso
      cases ns with
      | nil => simp [Lam.Prim.sem] at hsem
      | cons a ns => cases ns with
        | nil => simp [Lam.Prim.sem] at hsem
        | cons b ns => cases ns <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at hsem
  case natBlt.cons.cons.nil =>
    cases r with
    | bool b => exact natBlt_slow_exec hbools hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | nat n =>
      exfalso
      cases ns with
      | nil => simp [Lam.Prim.sem] at hsem
      | cons a ns => cases ns with
        | nil => simp [Lam.Prim.sem] at hsem
        | cons b ns => cases ns <;> simp [Lam.Prim.sem] at hsem
  case natLand.cons.cons.nil =>
    cases r with
    | nat n => exact natLand_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natLand (by decide) ns b)
  case natLor.cons.cons.nil =>
    cases r with
    | nat n => exact natLor_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natLor (by decide) ns b)
  case natXor.cons.cons.nil =>
    cases r with
    | nat n => exact natXor_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natXor (by decide) ns b)
  case natShl.cons.cons.nil =>
    cases r with
    | nat n => exact natShl_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natShl (by decide) ns b)
  case natShr.cons.cons.nil =>
    cases r with
    | nat n => exact natShr_slow_exec hF hH hrun hC hl hsup hws hrel hreads hsem hfast hslow
    | bool b => exact absurd hsem (sem_not_bool .natShr (by decide) ns b)

/-- Single-call, arbitrary-postcondition execution of `natPow` on the linked route
(`rt_nat_pow_big slowPow`). -/
theorem natPow_linked_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {slowPow : Lir.FunId}
    (hpow : lp.funcs[T.natPow]? = some (Rt.Procs.natPowBig slowPow))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (primitive f T x .natPow [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hsem : (Lam.Prim.natPow).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp slowPow ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hst : st' = { st with acc := .call [x] T.natPow [la, lb] :: st.acc } := by
    simpa [primitive, emit, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      StateT.run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using hrun.symm
  subst hst
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = p ^ q := by
    have := sem_nat2 .natPow (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  obtain ⟨lbk, post, hlb, -, hbody⟩ := holds_open hH [.call [x] T.natPow [la, lb]] st.fresh hC ho
  have hpos : st.acc.length < lbk.body.size := by rw [← Array.length_toList, hbody]; simp
  have hcall : lbk.body[st.acc.length] = .call [x] T.natPow [la, lb] := by
    rw [← Array.getElem_toList (h := hpos)]
    simp only [hbody]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  have hspec := natPowBig_proc_spec_post hpow hpa hqb hfast hslow
  rcases call_procSpec (rest := rest) hF hlb hpos hcall (natSlow_evalArgs_two ha hb) hspec with
    ⟨c, mem', w, hstar, hpost⟩ | hfail
  · left
    refine ⟨c, ρl.insert x w, mem', w, hstar, hpost, by simp, ?_⟩
    intro y _ hyx
    exact Lir.env_insert_ne _ _ (Ne.symm hyx)
  · exact Or.inr hfail

/-- Single-call, arbitrary-postcondition execution of `natGcd` on the linked route
(`rt_nat_gcd_big slowGcd`). -/
theorem natGcd_linked_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {T : Tables} {slowGcd : Lir.FunId}
    (hgcd : lp.funcs[T.natGcd]? = some (Rt.Procs.natGcdBig slowGcd))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (primitive f T x .natGcd [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {n : Nat} {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl [la, lb] = some ws) (hrel : ListRel (NatVal mem) ns ws)
    (hsem : (Lam.Prim.natGcd).sem ns = some (.nat n))
    (hfast : ∀ w, Rt.natWord n = some w → Post mem w)
    (hslow : ProcSpec lp slowGcd ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hst : st' = { st with acc := .call [x] T.natGcd [la, lb] :: st.acc } := by
    simpa [primitive, emit, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      StateT.run, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using hrun.symm
  subst hst
  obtain ⟨p, q, wa, wb, rfl, ha, hb, hpa, hqb⟩ := natSlow_vals_two hws hrel
  have hweq : ws = [wa, wb] := Option.some.inj (hws.symm.trans (natSlow_evalArgs_two ha hb))
  subst hweq
  have hns : n = Nat.gcd p q := by
    have := sem_nat2 .natGcd (by decide) p q
    rw [this] at hsem; cases hsem; rfl
  subst hns
  obtain ⟨lbk, post, hlb, -, hbody⟩ := holds_open hH [.call [x] T.natGcd [la, lb]] st.fresh hC ho
  have hpos : st.acc.length < lbk.body.size := by rw [← Array.length_toList, hbody]; simp
  have hcall : lbk.body[st.acc.length] = .call [x] T.natGcd [la, lb] := by
    rw [← Array.getElem_toList (h := hpos)]
    simp only [hbody]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  have hspec := natGcdBig_proc_spec_post hgcd hpa hqb hfast hslow
  rcases call_procSpec (rest := rest) hF hlb hpos hcall (natSlow_evalArgs_two ha hb) hspec with
    ⟨c, mem', w, hstar, hpost⟩ | hfail
  · left
    refine ⟨c, ρl.insert x w, mem', w, hstar, hpost, by simp, ?_⟩
    intro y _ hyx
    exact Lir.env_insert_ne _ _ (Ne.symm hyx)
  · exact Or.inr hfail

/-- **Unified single-call execution of ALL 16 arbitrary-precision `Nat` primitives** through
`primCode` when `T.natSlow = Cfg.Rc.NatLower.slowOf E` and `rt_nat_pow_big`/`rt_nat_gcd_big`
are installed at `T.natPow`/`T.natGcd`. Zero `.natOverflow` failure disjunct. -/
theorem primCode_nat_exec {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {E : Rt.BigNat.BigNatProcs} {tWord fWord : Word}
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hbools : T.bools = some (tWord, fWord))
    (hslowTab : T.natSlow = Cfg.Rc.NatLower.slowOf E)
    (hpow : lp.funcs[T.natPow]? = some (Rt.Procs.natPowBig E.pow))
    (hgcd : lp.funcs[T.natGcd]? = some (Rt.Procs.natGcdBig E.gcd))
    {st st' : St} {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {las : List Lir.Arg}
    (hentry : Cfg.Rc.NatLower.entryOf E op = some s)
    (hrun : (primCode f T x op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {ρl : Lir.Env} {mem : X86.Memory} {rest : List Lir.Frame}
    {ns : List Nat} {ws : List Word} {r : Src.PrimResult}
    {Post : X86.Memory → Word → Prop}
    (hws : Lir.evalArgs ρl las = some ws)
    (hrel : ListRel (NatVal mem) ns ws)
    (hreads : ∀ la ∈ las, ArgReads sup la)
    (hsem : op.sem ns = some r)
    (hfast : match r with
      | .nat n => ∀ w, Rt.natWord n = some w → Post mem w
      | .bool b => ∀ w, BoolVal tWord fWord b w → Post mem w)
    (hslow : ProcSpec lp s ctx ws mem Post) :
    (∃ c ρl' mem' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        Post mem' w ∧ ρl'[x]? = some w ∧
        ∀ y, y < sup → y ≠ x → ρl'[y]? = ρl[y]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases hso : Cfg.Rc.NatLower.slowOf E op with
  | some s' =>
    have hsEq : s' = s := by
      cases op <;> simp [Cfg.Rc.NatLower.slowOf, Cfg.Rc.NatLower.entryOf] at hso hentry
      all_goals (rw [← hso, ← hentry])
    subst hsEq
    have hrun' : (natSlowCode f T s' x op las).run st = .ok ((), st') := by
      simpa [primCode, hslowTab, hso] using hrun
    exact natSlowCode_exec hF hH hbools hso hrun' hC hl hsup hws hrel hreads hsem hfast hslow
  | none =>
    have hrun' : (primitive f T x op las).run st = .ok ((), st') := by
      simpa [primCode, hslowTab, hso] using hrun
    cases op with
    | natPow =>
      simp only [Cfg.Rc.NatLower.entryOf, Option.some.injEq] at hentry
      subst hentry
      rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
      · cases r with
        | nat n => exact natPow_linked_exec hpow hF hH hrun' hC ho hws hrel hsem hfast hslow
        | bool b => exact absurd hsem (sem_not_bool .natPow (by decide) ns b)
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
    | natGcd =>
      simp only [Cfg.Rc.NatLower.entryOf, Option.some.injEq] at hentry
      subst hentry
      rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
      · cases r with
        | nat n => exact natGcd_linked_exec hgcd hF hH hrun' hC ho hws hrel hsem hfast hslow
        | bool b => exact absurd hsem (sem_not_bool .natGcd (by decide) ns b)
      · simp [primitive, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun'
    | _ => simp [Cfg.Rc.NatLower.slowOf, Cfg.Rc.NatLower.entryOf] at hso hentry
/-! ## Every primitive with a slow path -/

/-- **Every `Nat` primitive the linked route gives a slow path** (`Cfg.Rc.NatLower.slowOf E`)
simulates `Lam.Prim.sem` exactly over `NatVal`/`BoolVal` words under the slow-path contracts
(`Rt.BigNat.SlowPathEnv` for the entries `E`), with no `natOverflow`. (`natPow` and `natGcd` have
no inline slow path: they call `rt_nat_pow_big`/`rt_nat_gcd_big`, `Rt.BigNat.natPowBig_core_of_proc`.) -/
theorem natSlowCode_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {MemStep : X86.Memory → X86.Memory → Prop}
    {E : Rt.BigNat.BigNatProcs} {tWord fWord : Word}
    (henv : SlowPathEnv lp ctx MemStep E tWord fWord)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hbools : T.bools = some (tWord, fWord))
    {st st' : St} {x : Nat} {op : Lam.Prim} {s : Lir.FunId} {las : List Lir.Arg}
    (hs : Cfg.Rc.NatLower.slowOf E op = some s)
    (hrun : (natSlowCode f T s x op las).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x op las ∧
    PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
      (off + st'.cur) st'.acc.length x op las := by
  have noBool : ∀ (hnb : ∀ ns b, op.sem ns ≠ some (.bool b)),
      PrimCoreBigBool lp ctx MemStep tWord fWord sup fn (off + st.cur) st.acc.length
        (off + st'.cur) st'.acc.length x op las := fun hnb _ _ _ ns _ b _ _ _ hs =>
    absurd hs (hnb ns b)
  have noNat : ∀ (hnn : ∀ ns n, op.sem ns ≠ some (.nat n)),
      PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
        x op las := fun hnn _ _ _ ns _ n _ _ _ hs =>
    absurd hs (hnn ns n)
  have hrefl := henv.mem_refl
  cases op <;> simp only [Cfg.Rc.NatLower.slowOf, Option.some.injEq, reduceCtorEq] at hs <;>
    (try subst hs) <;> (rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨lc, las⟩⟩⟩) <;>
    try (simp only [natSlowCode, throw, throwThe, MonadExceptOf.throw, StateT.run] at hrun
         cases hrun; done)
  case natAdd.cons.cons.nil =>
    exact ⟨natAdd_slow_core hrefl henv.add hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natAdd (by decide))⟩
  case natSub.cons.cons.nil =>
    exact ⟨natSub_slow_core hrefl henv.sub hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natSub (by decide))⟩
  case natPred.cons.nil =>
    exact ⟨natPred_slow_core hrefl henv.pred hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natPred (by decide))⟩
  case natMul.cons.cons.nil =>
    exact ⟨natMul_slow_core hrefl henv.mul hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natMul (by decide))⟩
  case natDiv.cons.cons.nil =>
    exact ⟨natDiv_slow_core hrefl henv.div hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natDiv (by decide))⟩
  case natMod.cons.cons.nil =>
    exact ⟨natMod_slow_core hrefl henv.mod hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natMod (by decide))⟩
  case natBeq.cons.cons.nil =>
    exact ⟨noNat (fun ns n h => by
        cases ns with
        | nil => simp [Lam.Prim.sem] at h
        | cons a ns => cases ns with
          | nil => simp [Lam.Prim.sem] at h
          | cons b ns => cases ns <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h),
      natBeq_slow_core hrefl hbools henv.beq hF hH hrun hC hl hsup⟩
  case natBle.cons.cons.nil =>
    exact ⟨noNat (fun ns n h => by
        cases ns with
        | nil => simp [Lam.Prim.sem] at h
        | cons a ns => cases ns with
          | nil => simp [Lam.Prim.sem] at h
          | cons b ns => cases ns <;> simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h),
      natBle_slow_core hrefl hbools henv.ble hF hH hrun hC hl hsup⟩
  case natBlt.cons.cons.nil =>
    exact ⟨noNat (fun ns n h => by
        cases ns with
        | nil => simp [Lam.Prim.sem] at h
        | cons a ns => cases ns with
          | nil => simp [Lam.Prim.sem] at h
          | cons b ns => cases ns <;> simp [Lam.Prim.sem] at h),
      natBlt_slow_core hrefl hbools henv.blt hF hH hrun hC hl hsup⟩
  case natLand.cons.cons.nil =>
    exact ⟨natLand_slow_core hrefl henv.land hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natLand (by decide))⟩
  case natLor.cons.cons.nil =>
    exact ⟨natLor_slow_core hrefl henv.lor hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natLor (by decide))⟩
  case natXor.cons.cons.nil =>
    exact ⟨natXor_slow_core hrefl henv.xor hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natXor (by decide))⟩
  case natShl.cons.cons.nil =>
    exact ⟨natShl_slow_core hrefl henv.shl hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natShl (by decide))⟩
  case natShr.cons.cons.nil =>
    exact ⟨natShr_slow_core hrefl henv.shr hF hH hrun hC hl hsup,
      noBool (sem_not_bool .natShr (by decide))⟩

/-! ## `natPow` and `natGcd` on the linked route (O10) -/

/-- **`natPow` on the linked route**: `primitive`'s call of the procedure at `T.natPow`, which the
linked route makes `rt_nat_pow_big E.pow` (`Cfg.Rc.NatLower.powProc`). -/
theorem natPow_linked_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {MemStep : X86.Memory → X86.Memory → Prop} (hrefl : ∀ m, MemStep m m)
    {T : Tables} {slowPow : Lir.FunId}
    (hpow : lp.funcs[T.natPow]? = some (Rt.Procs.natPowBig slowPow))
    (hslow : SlowNatBinSpec lp ctx MemStep slowPow (· ^ ·))
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (primitive f T x .natPow [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natPow [la, lb] :=
  have hrun' : (natPowBig { (default : Rt.BigNat.BigNatProcs) with pow := T.natPow } x la lb).run st =
      .ok ((), st') := hrun
  natPowBig_core_of_proc hrefl hpow hslow hF hH hrun' hC ho

/-- **`natGcd` on the linked route**: the procedure at `T.natGcd` is `rt_nat_gcd_big E.gcd`. -/
theorem natGcd_linked_core {f : Fir.FunId} {lp : Lir.Program} {ctx : Word}
    {MemStep : X86.Memory → X86.Memory → Prop} (hrefl : ∀ m, MemStep m m)
    {T : Tables} {slowGcd : Lir.FunId}
    (hgcd : lp.funcs[T.natGcd]? = some (Rt.Procs.natGcdBig slowGcd))
    (hslow : SlowNatBinSpec lp ctx MemStep slowGcd Nat.gcd)
    {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {x : Nat} {la lb : Lir.Arg}
    (hrun : (primitive f T x .natGcd [la, lb]).run st = .ok ((), st'))
    (hC : Ext C st') (ho : Open st) :
    PrimCoreBig lp ctx MemStep sup fn (off + st.cur) st.acc.length (off + st'.cur) st'.acc.length
      x .natGcd [la, lb] :=
  have hrun' : (natGcdBig { (default : Rt.BigNat.BigNatProcs) with gcd := T.natGcd } x la lb).run st =
      .ok ((), st') := hrun
  natGcdBig_core_of_proc hrefl hgcd hslow hF hH hrun' hC ho

end IxCC.Rt.Proof
