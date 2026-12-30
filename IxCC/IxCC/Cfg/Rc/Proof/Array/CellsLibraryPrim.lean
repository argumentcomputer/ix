import IxCC.Cfg.Rc.Proof.Array.CellsLibraryAct
import IxCC.Cfg.Rc.Proof.Array.CellsStepPrim
import IxCC.Cfg.Rc.Proof.Array.CellsStepProj
import IxCC.Cfg.Rc.Proof.Array.CellsCtlFused
import IxCC.Rt.Proof.OpsCheck
import IxCC.Rt.Proof.OpsDiv

/-! # Library-specific steps of the cell lowering

In a library function (`libTablesOf F P pairs slow`), every `slow.entry` is `none`, so the three
guarded forms take their `none` branch with `failHere` (`fail .natOverflow`), which `LibStopped`
(`cellsStage_libStopped`) maps to `.heap` (`FailsHeap lp`):

* `lib_tagTest_failHere_star`: the optional `bad ← failHere; tagTest ts bad` prefix shared by
  `projCells`, `primCells`, and `fusedEndRaw`.
* `lib_primitive_dec_star`, `lib_primitive_nat_star`, `lib_primCells_dec_star`,
  `lib_primCells_nat_star`, `instrRaw_prim_sim_lib`, `CellsCursor.step_prim_lib`: natural
  primitives with `op ≠ .natPow` and `op ≠ .natGcd` (`NatCells.PrimOk`).
* `lib_projCells_succ_star`, `CellsCursor.step_proj_lib`: projections including the tagged
  `Nat.succ` peel.
* `CellsCursor.fused_step_lib`: fused comparisons in `case` terminators. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Src (NatMap)

/-! ## Shared tag test to `failHere` -/

/-- `failHere` followed by `tagTest ts bad`, gated on `!ts.isEmpty`. -/
def libTagGuard (ts : List Lir.Arg) : M Unit :=
  if !ts.isEmpty then do
    let bad ← Rt.NatCells.failHere
    Rt.NatCells.tagTest ts bad
  else pure ()

theorem coldBlock_run (t : PTerm) (st : St) :
    (coldBlock t).run st = .ok (st.next,
      { st with done := st.done.insert st.next { term := t, cold := true },
                next := st.next + 1 }) :=
  rfl

theorem mono_coldBlock (t : PTerm) : Mono (coldBlock t) := by
  intro st u st' h hl ho
  rw [coldBlock_run] at h
  cases h
  have hcur := hl.cur
  refine ⟨⟨Nat.le_succ _, Nat.le_refl _, fun {j} {b} hj => ?_, fun _ => .inl ⟨rfl, ?_, rfl,
      List.prefix_refl _⟩⟩,
    ⟨Nat.lt_succ_of_lt hcur, fun {j} {b} hj => ?_⟩, ?_⟩
  · have hne : j ≠ st.next := Nat.ne_of_lt (hl.done hj)
    simp only [NatMap.get?_insert, ite_eq_right hne, hj]
  · show (st.done.insert st.next _).get? st.cur = none
    rw [NatMap.get?_insert_ne _ _ (Nat.ne_of_lt hcur)]
    exact ho
  · simp only [NatMap.get?_insert] at hj
    split at hj
    · rename_i e; subst e; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hl.done hj)
  · show (st.done.insert st.next _).get? st.cur = none
    rw [NatMap.get?_insert_ne _ _ (Nat.ne_of_lt hcur)]
    exact ho

theorem mono_libTagGuard (ts : List Lir.Arg) : Mono (libTagGuard ts) := by
  unfold libTagGuard
  split
  · exact Mono.bind' (mono_coldBlock (.fail .natOverflow)) fun bad => (tagTest_mono_fwd ts bad).1
  · exact Mono.pure' ()

/-- Running `libTagGuard ts` in a library function of `lp'`: either all tested words are odd and
execution reaches `st₁` in `lp'` keeping registers below `st.fresh`, or some tested word is even
and `lp` stops with `.heap`. -/
theorem lib_tagTest_failHere_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {ts : List Lir.Arg} {st st₁ : St}
    (hrun : (libTagGuard ts).run st = .ok ((), st₁)) (hC : Ext C st₁) (hl : Labels st)
    (ho : Open st) (htsr : ∀ a ∈ ts, ArgReads st.fresh a) {ρ : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {tws : List Word} (htsw : Lir.evalArgs ρ ts = some tws) :
    (∃ ρ₁, (∀ y, y < st.fresh → ρ₁[y]? = ρ[y]?) ∧ (∀ w ∈ tws, w &&& 1 = 1) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) 0
        (Lir.atState mem ctx fn (off + st₁.cur) st₁.acc.length ρ₁ rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  cases ts with
  | nil =>
    simp only [libTagGuard, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    simp only [Lir.evalArgs_nil, Option.some.injEq] at htsw
    subst htsw
    exact .inl ⟨ρ, fun _ _ => rfl, (fun _ h => nomatch h), .refl _⟩
  | cons a ts' =>
    simp only [libTagGuard, List.isEmpty_cons, Bool.not_false, ↓reduceIte] at hrun
    obtain ⟨bad, sb, hbadRun, htag⟩ := run_bind hrun
    rw [Rt.NatCells.failHere, coldBlock_run] at hbadRun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hbadRun
    obtain ⟨rfl, rfl⟩ := hbadRun
    obtain ⟨_, hlb, hob⟩ := mono_coldBlock (.fail .natOverflow) (coldBlock_run _ st) hl ho
    have hcur := hl.cur
    have hbadDone :
        (st.done.insert st.next { term := .fail .natOverflow, cold := true }).get? st.next =
          some { term := .fail .natOverflow, cold := true } := by
      simp [NatMap.get?_insert]
    obtain ⟨hgt, -, -⟩ := (tagTest_mono_fwd (a :: ts') st.next).1 htag hlb hob
    have hbadC : C[st.next]? = some { term := .fail .natOverflow, cold := true } :=
      hC.done (hgt.done hbadDone)
    obtain ⟨ρ₁, hkeep, hodd, heven⟩ := tagTest_star (ctx := ctx) (rest := rest) hF hH htag hC
      hlb hob hcur ⟨_, hbadC, rfl⟩ htsr htsw
    by_cases hall : ∀ w ∈ tws, w &&& 1 = 1
    · exact .inl ⟨ρ₁, hkeep, hall, hodd hall⟩
    · have hex : ∃ w ∈ tws, w &&& 1 = 0 := by
        apply Classical.byContradiction
        intro hne
        apply hall
        intro w hw
        rcases and_one_cases w with h0 | h1
        · exact absurd ⟨w, hw, h0⟩ hne
        · exact h1
      exact .inr (libOverflow_pblock_failsHeap hLS hF hlib hH hbadC rfl (heven hex))

/-! ## `Lower.primitive` inside a library function -/

/-- A comparison primitive (`natBeq`, `natBle`, `natBlt`) lowered by `Lower.primitive`. -/
theorem lib_primitive_dec_star {f : Fir.FunId} {lp' : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp'.funcs[fn]? = some F) (hH : Holds f F off starts C) {T : Tables} {t e : Word}
    (hte : T.bools = some (t, e)) {x : VReg} {op : Lam.Prim} {c : Lir.Cond}
    (hc : compareOf op = some c) {a b : Lir.Arg} {st st' : St}
    (hrun : (primitive f T x op [a, b]).run st = .ok ((), st')) (hC : Ext C st') (ho : Open st)
    {ρ : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {ns : List Nat} {wa wb : Word}
    (ha : a.eval ρ = some wa) (hb : b.eval ρ = some wb)
    (hsem : op.sem ns = some (.bool (c.holds .w64 wa wb))) :
    ∃ ρ', (∀ y, y < st.fresh → y ≠ x → ρ'[y]? = ρ[y]?) ∧
      ρ'[x]? = some (if c.holds .w64 wa wb then t else e) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) 0
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρ' rest) := by
  have hst : st' = { st with
      acc := [.assign x (.select c .w64 a b (.imm t) (.imm e))].reverse ++ st.acc } := by
    rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [primitive, hte, assign, emit, StateT.run, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, pure,
          Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.symm
  subst hst
  have hx : Lir.execList ρ mem ctx [.assign x (.select c .w64 a b (.imm t) (.imm e))] =
      some (ρ.insert x (if c.holds .w64 wa wb then t else e), mem) := by
    simp only [lir_eval, ha, hb]
  exact ⟨_, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), by simp,
    straight_star (ss := [.assign x (.select c .w64 a b (.imm t) (.imm e))]) (f' := st.fresh)
      hF hH hC ho (by simp [Lir.Stmt.isCall]) hx⟩

/-- Helper for straight-line `Lower.primitive` cases inside a library function. -/
private theorem lib_prim_straight {f : Fir.FunId} {lp' lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp'.funcs[fn]? = some F) (hH : Holds f F off starts C) {st st' : St}
    {ss : List Lir.Stmt} {f' : Nat} {x : VReg} {op : Lam.Prim} {ns : List Nat} {m : Nat}
    (hst : st' = { st with acc := ss.reverse ++ st.acc, fresh := f' }) (hC : Ext C st')
    (ho : Open st) (hnc : ∀ s ∈ ss, s.isCall = false) {ρ ρ' : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} {w : Word}
    (hx : Lir.execList ρ mem ctx ss = some (ρ', mem))
    (hkeep : ∀ y, y < st.fresh → y ≠ x → ρ'[y]? = ρ[y]?) (hres : ρ'[x]? = some w)
    (_hsem : op.sem ns = some (.nat m)) (hw : natWord m = some w) :
    (∃ ρl' c, (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρ[y]?) ∧ m < 2 ^ 63 ∧
      ρl'[x]? = some (UInt64.ofNat (2 * m + 1)) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  subst hst
  obtain ⟨hm, hwm⟩ := natWord_some hw
  exact .inl ⟨ρ', 0, hkeep, hm, by rw [hres, hwm], straight_star hF hH hC ho hnc hx⟩

/-- Helper for `divMod` (`natDiv` / `natMod`) inside a library function. -/
private theorem lib_prim_divMod {f : Fir.FunId} {lp' lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp'.funcs[fn]? = some F) (hH : Holds f F off starts C) {x : VReg} {o : Lir.BinOp}
    (ho_op : o = .udiv ∨ o = .urem) {zero : Lir.Arg → Lir.Arg} {a b : Lir.Arg} {st st' : St}
    {op : Lam.Prim} (hrun : (divModVar x o zero a b).run st = .ok ((), st')) (hC : Ext C st')
    (hl : Labels st) (ho : Open st) {ρ : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {p q m : Nat} {wa wb wz : Word} (ha : a.eval ρ = some wa) (hb : b.eval ρ = some wb)
    (hwa : natWord p = some wa) (hwb : natWord q = some wb) (hra : ArgReads st.fresh a)
    {yb : VReg} (hbv : b = .v yb) (hyb : yb < st.fresh) (hz : (zero a).eval ρ = some wz)
    (_hsem : op.sem [p, q] = some (.nat m))
    (hw : natWord m = some (if q = 0 then wz else
      let v := divModVal o (wa >>> 1) (wb >>> 1)
      v + v + 1)) :
    (∃ ρl' c, (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρ[y]?) ∧ m < 2 ^ 63 ∧
      ρl'[x]? = some (UInt64.ofNat (2 * m + 1)) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  subst hbv
  obtain ⟨c, ρ', hstar, hrx, hkeep⟩ := divModVar_star (sup := st.fresh) (rest := rest) (mem := mem)
    hF hH ho_op hrun hC hl ho (Nat.le_refl _) ha hb hwa hwb hra hyb hz
  obtain ⟨hm, hwm⟩ := natWord_some hw
  exact .inl ⟨ρ', c, hkeep, hm, by rw [hrx, hwm], hstar⟩

/-- Every non-comparison, non-procedure `Nat` primitive (`op ≠ .natPow`, `op ≠ .natGcd`) lowered
by `Lower.primitive` on immediate operands either reaches `st'` in `lp'` with `x` holding the
immediate of `m` (`m < 2^63`), or stops with `.heap` in `lp`. -/
theorem lib_primitive_nat_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {T : Tables} {x : VReg} {op : Lam.Prim}
    {las : List Lir.Arg} {st st' : St}
    (hrun : (primitive f T x op las).run st = .ok ((), st')) (hC : Ext C st') (hl : Labels st)
    (ho : Open st) (hop : Rt.NatCells.isNatPrim op = true) (hcmp : compareOf op = none)
    (hpow : op ≠ .natPow) (hgcd : op ≠ .natGcd) (_hx : x < st.fresh)
    (hreads : ∀ a ∈ las, ArgReads st.fresh a) {ρ : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {ns : List Nat} {m : Nat} (hargs : ImmArgs ρ las ns) (hsem : op.sem ns = some (.nat m)) :
    (∃ ρl' c, (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρ[y]?) ∧ m < 2 ^ 63 ∧
      ρl'[x]? = some (UInt64.ofNat (2 * m + 1)) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  cases op with
  | word _ _ | arr _ => simp [Rt.NatCells.isNatPrim] at hop
  | natBeq | natBle | natBlt => simp [compareOf] at hcmp
  | natPow => exact absurd rfl hpow
  | natGcd => exact absurd rfl hgcd
  | natPred =>
    obtain ⟨p, rfl⟩ := sem_pred hsem
    obtain ⟨a, rfl⟩ := listRel_one hargs
    match hargs with
    | .cons ⟨hp, ha⟩ .nil =>
      have hm : p - 1 = m := by simpa [Lam.Prim.sem, Src.PrimOp.eval2] using hsem
      subst hm
      have hra : ArgReads st.fresh a := hreads a (by simp)
      have hst : st' = { st with
          acc := ([.assign st.fresh (.bin .sub .w64 a (.imm 2)),
            .assign x (.select .eq .w64 a (.imm 1) (.imm 1) (.v st.fresh))]).reverse ++ st.acc,
          fresh := st.fresh + 1 } := by
        lower_run at hrun; exact hrun.symm
      exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
        (by simp only [lir_eval, ha, arg_eval_temp hra (t := st.fresh) (Nat.le_refl _),
          ↓reduceIte]; rfl)
        (fun y hy hyx => by
          rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
        (by simp) hsem (natPred_word (natWord_of_lt hp))
  | natSub =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p - q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hra : ArgReads st.fresh a := hreads a (by simp)
      have hrb : ArgReads st.fresh b := hreads b (by simp)
      have hst : st' = { st with
          acc := (subStmts st.fresh x a b).reverse ++ st.acc,
          fresh := st.fresh + 1 + 1 } := by
        rw [sub_run] at hrun; cases hrun; rfl
      exact lib_prim_straight hF hH hst hC ho (by simp [subStmts, Lir.Stmt.isCall])
        (by simp only [subStmts, lir_eval, ha, hb,
          arg_eval_temp hra (t := st.fresh) (Nat.le_refl _),
          arg_eval_temp hrb (t := st.fresh) (Nat.le_refl _),
          arg_eval_temp hra (t := st.fresh + 1) (Nat.le_succ _),
          arg_eval_temp hrb (t := st.fresh + 1) (Nat.le_succ _), ↓reduceIte]; rfl)
        (fun y hy hyx => by
          rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
            Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
        (by simp) hsem (natSub_word (natWord_of_lt hp) (natWord_of_lt hq))
  | natLand =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p &&& q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hst : st' = { st with
          acc := [.assign x (.bin .and .w64 a b)].reverse ++ st.acc,
          fresh := st.fresh } := by
        lower_run at hrun; exact hrun.symm
      exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
        (by simp only [lir_eval, ha, hb]; rfl)
        (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx))
        (by simp) hsem (natLand_word (natWord_of_lt hp) (natWord_of_lt hq))
  | natLor =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p ||| q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hst : st' = { st with
          acc := [.assign x (.bin .or .w64 a b)].reverse ++ st.acc,
          fresh := st.fresh } := by
        lower_run at hrun; exact hrun.symm
      exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
        (by simp only [lir_eval, ha, hb]; rfl)
        (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx))
        (by simp) hsem (natLor_word (natWord_of_lt hp) (natWord_of_lt hq))
  | natXor =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p ^^^ q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hst : st' = { st with
          acc := ([.assign st.fresh (.bin .xor .w64 a b),
            .assign x (.bin .or .w64 (.v st.fresh) (.imm 1))]).reverse ++ st.acc,
          fresh := st.fresh + 1 } := by
        lower_run at hrun; exact hrun.symm
      exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
        (by simp only [lir_eval, ha, hb, ↓reduceIte]; rfl)
        (fun y hy hyx => by
          rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
        (by simp) hsem (natXor_word (natWord_of_lt hp) (natWord_of_lt hq))
  | natShr =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p / 2 ^ q = m := by
        have h := sem_nat2 .natShr (by decide) p q
        rw [h] at hsem; cases hsem; rfl
      subst hm
      have hra : ArgReads st.fresh a := hreads a (by simp)
      cases b with
      | v yb =>
        have hb' : ρ[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
        have hst : st' = { st with
            acc := ([.assign st.fresh (.bin .shr .w64 (.v yb) (.imm 1)),
              .assign (st.fresh + 1) (.bin .shr .w64 a (.v st.fresh)),
              .assign (st.fresh + 1 + 1) (.bin .or .w64 (.v (st.fresh + 1)) (.imm 1)),
              .assign x (.select .ugt .w64 (.v st.fresh) (.imm 63) (.imm 1)
                (.v (st.fresh + 1 + 1)))]).reverse ++ st.acc,
            fresh := st.fresh + 1 + 1 + 1 } := by
          lower_run at hrun; exact hrun.symm
        exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
          (by simp (disch := omega) only [lir_eval, hb', ha,
            arg_eval_temp hra (t := st.fresh) (Nat.le_refl _), ↓reduceIte, ite_eq_right]; rfl)
          (fun y hy hyx => by
            rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hy))),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
          (by simp) hsem (natShr_word (natWord_of_lt hp) (natWord_of_lt hq))
      | imm wbi =>
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        subst hb
        have hst : st' = { st with
            acc := ([.assign st.fresh (.bin .shr .w64 a (.imm (UInt64.ofNat (2 * q + 1) >>> 1))),
              .assign (st.fresh + 1) (.bin .or .w64 (.v st.fresh) (.imm 1)),
              .assign x (.select .ugt .w64 (.imm (UInt64.ofNat (2 * q + 1) >>> 1)) (.imm 63)
                (.imm 1) (.v (st.fresh + 1)))]).reverse ++ st.acc,
            fresh := st.fresh + 1 + 1 } := by
          lower_run at hrun; exact hrun.symm
        exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
          (by simp (disch := omega) only [lir_eval, ha, ↓reduceIte]; rfl)
          (fun y hy hyx => by
            rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
          (by simp) hsem (natShr_word (natWord_of_lt hp) (natWord_of_lt hq))
  | natDiv =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : (if q = 0 then 0 else p / q) = m := by
        have h := sem_nat2 .natDiv (by decide) p q
        rw [h] at hsem; cases hsem; rfl
      subst hm
      have hra : ArgReads st.fresh a := hreads a (by simp)
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      cases b with
      | v yb =>
        have hyb : yb < st.fresh := hreads (.v yb) (by simp) yb rfl
        obtain ⟨wz, m', hz, hsem', hwm'⟩ := div_val ρ p q _ _ ha hwa hwb
        have hmEq : m' = (if q = 0 then 0 else p / q) := by
          have := Option.some.inj (hsem'.symm.trans hsem); cases this; rfl
        subst hmEq
        change (divModVar x .udiv (fun _ => .imm 1) a (.v yb)).run st = .ok ((), st') at hrun
        exact lib_prim_divMod hF hH (.inl rfl) hrun hC hl ho ha hb hwa hwb hra rfl hyb hz hsem'
          hwm'
      | imm wbi =>
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        have hwb' : natWord q = some wbi := hb ▸ hwb
        by_cases hw1 : wbi = 1
        · subst hw1
          have hq0 : q = 0 := (natWord_eq_one hwb').1 rfl
          subst hq0
          have hst : st' = { st with acc := [.assign x (.arg (.imm 1))].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem div_word0
        have hw1' : (wbi == 1) = false := by simpa using hw1
        by_cases hw3 : wbi = 3
        · subst hw3
          have hq1 : q = 1 := (natWord_eq_three hwb').1 rfl
          subst hq1
          have hst : st' = { st with acc := [.assign x (.arg a)].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [hw1', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval, ha]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem (div1_word hwa)
        have hw3' : (wbi == 3) = false := by simpa using hw3
        by_cases hw5 : wbi = 5
        · subst hw5
          have hq2 : q = 2 := (natWord_eq_five hwb').1 rfl
          subst hq2
          cases a with
          | v ya =>
            have ha' : ρ[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
            have hst : st' = { st with
                acc := ([.assign st.fresh (.bin .shr .w64 (.v ya) (.imm 1)),
                  .assign x (.bin .or .w64 (.v st.fresh) (.imm 1))]).reverse ++ st.acc,
                fresh := st.fresh + 1 } := by
              lower_run at hrun
              simp only [hw1', hw3', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
              lower_run at hrun; exact hrun.symm
            exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
              (by simp (disch := omega) only [lir_eval, ha', ↓reduceIte]; rfl)
              (fun y hy hyx => by
                rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
              (by simp) hsem (div2_word hwa)
          | imm wai =>
            simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
            have hwa' : natWord p = some wai := ha ▸ hwa
            have hst : st' = { st with
                acc := [.assign x (.bin .or .w64 (.imm (wai >>> 1)) (.imm 1))].reverse ++
                  st.acc } := by
              lower_run at hrun
              simp only [hw1', hw3', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
              lower_run at hrun; exact hrun.symm
            exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
              (by simp only [lir_eval]; rfl)
              (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem (div2_word hwa')
        have hw5' : (wbi == 5) = false := by simpa using hw5
        by_cases hw9 : wbi = 9
        · subst hw9
          have hq4 : q = 4 := (natWord_eq_nine hwb').1 rfl
          subst hq4
          have hst : st' = { st with
              acc := ([.assign st.fresh (.bin .shr .w64 a (.imm 2)),
                .assign x (.bin .or .w64 (.v st.fresh) (.imm 1))]).reverse ++ st.acc,
              fresh := st.fresh + 1 } := by
            lower_run at hrun
            simp only [hw1', hw3', hw5', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, ha,
              show (2 &&& 63 : Word) = 2 from rfl, ↓reduceIte]; rfl)
            (fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
            (by simp) hsem (div4_word hwa)
        have hw9' : (wbi == 9) = false := by simpa using hw9
        have hqne : q ≠ 0 := fun h => hw1 ((natWord_eq_one hwb').2 h)
        cases a with
        | v ya =>
          have ha' : ρ[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
          have hst : st' = { st with
              acc := ([.assign st.fresh (.bin .shr .w64 (.v ya) (.imm 1)),
                .assign (st.fresh + 1) (.bin .udiv .w64 (.v st.fresh) (.imm (wbi >>> 1))),
                .assign x (.addr ⟨some (.v (st.fresh + 1)),
                  some (st.fresh + 1, .one), 1⟩)]).reverse ++ st.acc,
              fresh := st.fresh + 1 + 1 } := by
            simp only [primitive, divMod, hw1', hw3', hw5', hw9', Bool.false_eq_true,
              ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, ha', untag_ne_zero hwb' hqne, ↓reduceIte,
              UInt64.mul_one]; rfl)
            (fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
            (by simp) hsem (div_word hwa hwb' hqne)
        | imm wai =>
          simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
          have hwa' : natWord p = some wai := ha ▸ hwa
          have hst : st' = { st with
              acc := ([.assign st.fresh (.bin .udiv .w64 (.imm (wai >>> 1)) (.imm (wbi >>> 1))),
                .assign x (.addr ⟨some (.v st.fresh), some (st.fresh, .one),
                  1⟩)]).reverse ++ st.acc,
              fresh := st.fresh + 1 } := by
            simp only [primitive, divMod, hw1', hw3', hw5', hw9', Bool.false_eq_true,
              ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, untag_ne_zero hwb' hqne, ↓reduceIte,
              UInt64.mul_one]; rfl)
            (fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
            (by simp) hsem (div_word hwa' hwb' hqne)
  | natMod =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : (if q = 0 then p else p % q) = m := by
        have h := sem_nat2 .natMod (by decide) p q
        rw [h] at hsem; cases hsem; rfl
      subst hm
      have hra : ArgReads st.fresh a := hreads a (by simp)
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      cases b with
      | v yb =>
        have hyb : yb < st.fresh := hreads (.v yb) (by simp) yb rfl
        obtain ⟨wz, m', hz, hsem', hwm'⟩ := mod_val ρ p q _ _ ha hwa hwb
        have hmEq : m' = (if q = 0 then p else p % q) := by
          have := Option.some.inj (hsem'.symm.trans hsem); cases this; rfl
        subst hmEq
        change (divModVar x .urem id a (.v yb)).run st = .ok ((), st') at hrun
        exact lib_prim_divMod hF hH (.inr rfl) hrun hC hl ho ha hb hwa hwb hra rfl hyb hz hsem'
          hwm'
      | imm wbi =>
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        have hwb' : natWord q = some wbi := hb ▸ hwb
        by_cases hw1 : wbi = 1
        · subst hw1
          have hq0 : q = 0 := (natWord_eq_one hwb').1 rfl
          subst hq0
          have hst : st' = { st with acc := [.assign x (.arg a)].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval, ha]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem (mod_word0 hwa)
        have hw1' : (wbi == 1) = false := by simpa using hw1
        by_cases hw3 : wbi = 3
        · subst hw3
          have hq1 : q = 1 := (natWord_eq_three hwb').1 rfl
          subst hq1
          have hst : st' = { st with acc := [.assign x (.arg (.imm 1))].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [hw1', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem mod1_word
        have hw3' : (wbi == 3) = false := by simpa using hw3
        by_cases hw5 : wbi = 5
        · subst hw5
          have hq2 : q = 2 := (natWord_eq_five hwb').1 rfl
          subst hq2
          have hst : st' = { st with
              acc := [.assign x (.bin .and .w64 a (.imm 3))].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [hw1', hw3', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval, ha]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem (mod2_word hwa)
        have hw5' : (wbi == 5) = false := by simpa using hw5
        by_cases hw9 : wbi = 9
        · subst hw9
          have hq4 : q = 4 := (natWord_eq_nine hwb').1 rfl
          subst hq4
          have hst : st' = { st with
              acc := [.assign x (.bin .and .w64 a (.imm 7))].reverse ++ st.acc } := by
            lower_run at hrun
            simp only [hw1', hw3', hw5', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp only [lir_eval, ha]; rfl)
            (fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)) (by simp) hsem (mod4_word hwa)
        have hw9' : (wbi == 9) = false := by simpa using hw9
        have hqne : q ≠ 0 := fun h => hw1 ((natWord_eq_one hwb').2 h)
        cases a with
        | v ya =>
          have ha' : ρ[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
          have hst : st' = { st with
              acc := ([.assign st.fresh (.bin .shr .w64 (.v ya) (.imm 1)),
                .assign (st.fresh + 1) (.bin .urem .w64 (.v st.fresh) (.imm (wbi >>> 1))),
                .assign x (.addr ⟨some (.v (st.fresh + 1)),
                  some (st.fresh + 1, .one), 1⟩)]).reverse ++ st.acc,
              fresh := st.fresh + 1 + 1 } := by
            simp only [primitive, divMod, hw1', hw3', hw5', hw9', Bool.false_eq_true,
              ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, ha', untag_ne_zero hwb' hqne, ↓reduceIte,
              UInt64.mul_one]; rfl)
            (fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
            (by simp) hsem (mod_word hwa hwb' hqne)
        | imm wai =>
          simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
          have hwa' : natWord p = some wai := ha ▸ hwa
          have hst : st' = { st with
              acc := ([.assign st.fresh (.bin .urem .w64 (.imm (wai >>> 1)) (.imm (wbi >>> 1))),
                .assign x (.addr ⟨some (.v st.fresh), some (st.fresh, .one),
                  1⟩)]).reverse ++ st.acc,
              fresh := st.fresh + 1 } := by
            simp only [primitive, divMod, hw1', hw3', hw5', hw9', Bool.false_eq_true,
              ↓reduceIte] at hrun
            lower_run at hrun; exact hrun.symm
          exact lib_prim_straight hF hH hst hC ho (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, untag_ne_zero hwb' hqne, ↓reduceIte,
              UInt64.mul_one]; rfl)
            (fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)])
            (by simp) hsem (mod_word hwa' hwb' hqne)
  | natAdd =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p + q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      cases b with
      | imm wbi =>
        lower_run at hrun; subst hrun
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        have hwb' : natWord q = some wbi := hb ▸ hwb
        rcases lib_check_ovf_star (ss1 := []) (ss2 := []) hLS hF hlib hH hC hl ho (by simp)
            (by simp) (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) ha
            (rfl : (Lir.Arg.imm (wbi - 1)).eval ρ = some (wbi - 1))
            (fun _ => ⟨_, rfl⟩) with ⟨ρ', c, hovf, hx2, hstar⟩ | hfail
        · simp only [Lir.execList, Option.some.injEq, Prod.mk.injEq] at hx2
          obtain ⟨rfl, -⟩ := hx2
          have hnc : ¬ (UInt64.ofNat (2 * p + 1) + (wbi - 1) < UInt64.ofNat (2 * p + 1)) := by
            simpa [Lir.Ovf.eval] using hovf
          obtain ⟨hm', hwm⟩ := natWord_some (natAdd_word (natAdd_operands hwa hwb').2 hnc)
          exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
            by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
        · exact .inr hfail
      | v yb =>
        cases a with
        | imm wai =>
          lower_run at hrun; subst hrun
          simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
          subst ha
          rcases lib_check_ovf_star (ss1 := []) (ss2 := []) hLS hF hlib hH hC hl ho (by simp)
              (by simp) (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) hb
              (rfl : (Lir.Arg.imm (UInt64.ofNat (2 * p + 1) - 1)).eval ρ =
                some (UInt64.ofNat (2 * p + 1) - 1))
              (fun _ => ⟨_, rfl⟩) with ⟨ρ', c, hovf, hx2, hstar⟩ | hfail
          · simp only [Lir.execList, Option.some.injEq, Prod.mk.injEq] at hx2
            obtain ⟨rfl, -⟩ := hx2
            have hnc : ¬ (UInt64.ofNat (2 * q + 1) + (UInt64.ofNat (2 * p + 1) - 1) <
                UInt64.ofNat (2 * q + 1)) := by
              simpa [Lir.Ovf.eval] using hovf
            have hsum := (natAdd_operands hwa hwb).1
            obtain ⟨hm', hwm⟩ := natWord_some (natAdd_word (Nat.add_comm _ _ ▸ hsum) hnc)
            exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
              by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
          · exact .inr hfail
        | v ya =>
          lower_run at hrun; subst hrun
          have ha' : ρ[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
          have hb' : ρ[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
          have hya : ya < st.fresh := hreads (.v ya) (by simp) ya rfl
          have hya' : st.fresh ≠ ya := Nat.ne_of_gt hya
          rcases lib_check_ovf_star (ρl := ρ) (mem := mem)
              (ss1 := [.assign st.fresh (.bin .sub .w64 (.v yb) (.imm 1))])
              (ss2 := []) hLS hF hlib hH hC hl ho (by simp [Lir.Stmt.isCall]) (by simp)
              (by simp only [lir_eval, hb']; rfl)
              (by simp only [Lir.Arg.eval_v, Lir.env_insert_get, ite_eq_right hya', ha']; rfl)
              (by simp only [Lir.Arg.eval_v, Lir.env_insert_self]; rfl)
              (fun _ => ⟨_, rfl⟩) with ⟨ρ', c, hovf, hx2, hstar⟩ | hfail
          · simp only [Lir.execList, Option.some.injEq, Prod.mk.injEq] at hx2
            obtain ⟨rfl, -⟩ := hx2
            have hnc : ¬ (UInt64.ofNat (2 * p + 1) + (UInt64.ofNat (2 * q + 1) - 1) <
                UInt64.ofNat (2 * p + 1)) := by
              simpa [Lir.Ovf.eval] using hovf
            obtain ⟨hm', hwm⟩ := natWord_some (natAdd_word (natAdd_operands hwa hwb).2 hnc)
            exact .inl ⟨_, c, fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
              hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
          · exact .inr hfail
  | natMul =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p * q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      have hrb : ArgReads st.fresh b := hreads b (by simp)
      cases a with
      | v ya =>
        have hya : ya < st.fresh := hreads (.v ya) (by simp) ya rfl
        have ha' : ρ[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
        have hgen : (do
            let u ← untag (.v ya)
            let t ← bin .sub b (.imm 1)
            let p0 ← freshReg
            Lower.check .natOverflow fun ok bad => .brOvf .mulOvf p0 u t ok bad
            assign x (.bin .or .w64 (.v p0) (.imm 1))).run st = .ok ((), st') →
            (∃ ρl' c, (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρ[y]?) ∧ p * q < 2 ^ 63 ∧
              ρl'[x]? = some (UInt64.ofNat (2 * (p * q) + 1)) ∧
              Sem.Star (Lir.semStep lp')
                (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest)
                c (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest)) ∨
            FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
          intro hgr
          lower_run at hgr; subst hgr
          let f0 := st.fresh
          rcases lib_check_ovf_star (ρl := ρ) (mem := mem)
              (ss1 := [.assign f0 (.bin .shr .w64 (.v ya) (.imm 1)),
                .assign (f0 + 1) (.bin .sub .w64 b (.imm 1))])
              (ss2 := [.assign x (.bin .or .w64 (.v (f0 + 1 + 1)) (.imm 1))])
              hLS hF hlib hH hC hl ho (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall])
              (by simp (disch := omega) only [lir_eval, ha',
                arg_eval_temp hrb (t := st.fresh) (Nat.le_refl _), hb, f0]; rfl)
              (by simp (disch := omega) only [lir_eval, ↓reduceIte, ite_eq_right]; rfl)
              (by simp (disch := omega) only [lir_eval, ↓reduceIte]; rfl)
              (fun _ => ⟨_, by simp (disch := omega) only [lir_eval, ↓reduceIte, f0]; rfl⟩) with
            ⟨ρ', c, hovf, hx2, hstar⟩ | hfail
          · simp (disch := omega) only [lir_eval, ↓reduceIte, f0, Option.some.injEq,
              Prod.mk.injEq] at hx2
            obtain ⟨rfl, -⟩ := hx2
            have hno : ¬ (2 ^ 64 ≤ (UInt64.ofNat (2 * p + 1) >>> 1).toNat *
                (UInt64.ofNat (2 * q + 1) - 1).toNat) := by
              simpa [Lir.Ovf.eval] using hovf
            obtain ⟨hm', hwm⟩ := natWord_some (natMul_ovf_word hwa hwb hno)
            exact .inl ⟨_, c, fun y hy hyx => by
              rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hy))),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
                Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
              hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
          · exact .inr hfail
        cases b with
        | imm wbi => exact hgen hrun
        | v yb =>
          by_cases hy : ya = yb
          · subst hy
            lower_run at hrun
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; subst hrun
            let f0 := st.fresh
            have hya' : st.fresh ≠ ya := Nat.ne_of_gt hya
            have hb' : ρ[ya]? = some (UInt64.ofNat (2 * q + 1)) := hb
            have hwab : UInt64.ofNat (2 * p + 1) = UInt64.ofNat (2 * q + 1) :=
              Option.some.inj (ha'.symm.trans hb')
            rcases lib_check_br_star (ss1 := [])
                (ss2 := [.assign f0 (.bin .shr .w64 (.v ya) (.imm 1)),
                  .assign (f0 + 1) (.bin .sub .w64 (.v ya) (.imm 1)),
                  .assign (f0 + 1 + 1) (.bin .mul .w64 (.v f0) (.v (f0 + 1))),
                  .assign x (.bin .or .w64 (.v (f0 + 1 + 1)) (.imm 1))])
                hLS hF hlib hH hC hl ho (by simp) (by simp [Lir.Stmt.isCall])
                (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) ha rfl
                (fun _ => ⟨_, by simp (disch := omega) only [lir_eval, ha', ↓reduceIte,
                  ite_eq_right hya', ite_eq_right, f0]; rfl⟩) with
              ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
            · simp (disch := omega) only [lir_eval, ha', ↓reduceIte, ite_eq_right hya',
                ite_eq_right, f0, Option.some.injEq, Prod.mk.injEq] at hx2
              obtain ⟨rfl, -⟩ := hx2
              simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hfl
              obtain ⟨hm', hwm⟩ := natWord_some (natMulSq_word hwa hwb hwab hfl)
              exact .inl ⟨_, c, fun y hy hyx => by
                rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hy))),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
                hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
            · exact .inr hfail
          · have hbeq : (ya == yb) = false := beq_eq_false_iff_ne.mpr hy
            lower_run at hrun
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrun
            exact hgen hrun
      | imm wai =>
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
        have hwa' : natWord p = some wai := ha ▸ hwa
        by_cases hw5 : wai = 5
        · subst hw5
          have hp2 : p = 2 := (natWord_eq_five hwa').1 rfl
          subst hp2
          cases b with
          | v yb =>
            lower_run at hrun
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; subst hrun
            have hb' : ρ[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
            rcases lib_check_br_star (ss1 := [])
                (ss2 := [.assign x (.addr ⟨some (.v yb), some (yb, .one), -1⟩)])
                hLS hF hlib hH hC hl ho (by simp) (by simp [Lir.Stmt.isCall])
                (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) hb rfl
                (fun _ => ⟨_, by simp only [lir_eval, hb']; rfl⟩) with
              ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
            · simp only [lir_eval, hb', Option.some.injEq, Prod.mk.injEq] at hx2
              obtain ⟨rfl, -⟩ := hx2
              simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hfl
              obtain ⟨hm', hwm⟩ := natWord_some (natMul2_addr_word hwb hfl)
              exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
                by rw [Lir.env_insert_self]; exact congrArg some (by
                  simpa only [X86.Scale.word] using hwm), hstar⟩
            · exact .inr hfail
          | imm wbi =>
            lower_run at hrun
            simp only [beq_self_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; subst hrun
            simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
            have hwb' : natWord q = some wbi := hb ▸ hwb
            rcases lib_check_br_star (ss1 := [])
                (ss2 := [.assign x (.arg (.imm (2 * wbi - 1)))])
                hLS hF hlib hH hC hl ho (by simp) (by simp [Lir.Stmt.isCall])
                (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) rfl rfl
                (fun _ => ⟨_, by simp only [lir_eval]; rfl⟩) with
              ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
            · simp only [lir_eval, Option.some.injEq, Prod.mk.injEq] at hx2
              obtain ⟨rfl, -⟩ := hx2
              simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hfl
              obtain ⟨hm', hwm⟩ := natWord_some (natMul2_word hwb' hfl)
              exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
                by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
            · exact .inr hfail
        · have hw5' : (wai == 5) = false := by simpa using hw5
          by_cases hw7 : wai = 7
          · subst hw7
            have hp3 : p = 3 := (natWord_eq_seven hwa').1 rfl
            subst hp3
            cases b with
            | v yb =>
              lower_run at hrun
              simp only [hw5', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
              lower_run at hrun; subst hrun
              have hb' : ρ[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
              rcases lib_check_br_star (ss1 := [])
                  (ss2 := [.assign x (.addr ⟨some (.v yb), some (yb, .two), -2⟩)])
                  hLS hF hlib hH hC hl ho (by simp) (by simp [Lir.Stmt.isCall])
                  (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) hb rfl
                  (fun _ => ⟨_, by simp only [lir_eval, hb']; rfl⟩) with
                ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
              · simp only [lir_eval, hb', Option.some.injEq, Prod.mk.injEq] at hx2
                obtain ⟨rfl, -⟩ := hx2
                simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hfl
                obtain ⟨hm', hwm⟩ := natWord_some (natMul3_addr_word hwb hfl)
                exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
                  by rw [Lir.env_insert_self]; exact congrArg some (by
                    simpa only [X86.Scale.word] using hwm), hstar⟩
              · exact .inr hfail
            | imm wbi =>
              lower_run at hrun
              simp only [hw5', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrun
              lower_run at hrun; subst hrun
              simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
              have hwb' : natWord q = some wbi := hb ▸ hwb
              rcases lib_check_br_star (ss1 := [])
                  (ss2 := [.assign x (.arg (.imm (3 * wbi - 2)))])
                  hLS hF hlib hH hC hl ho (by simp) (by simp [Lir.Stmt.isCall])
                  (rfl : Lir.execList ρ mem ctx [] = some (ρ, mem)) rfl rfl
                  (fun _ => ⟨_, by simp only [lir_eval]; rfl⟩) with
                ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
              · simp only [lir_eval, Option.some.injEq, Prod.mk.injEq] at hx2
                obtain ⟨rfl, -⟩ := hx2
                simp only [Lir.holds_ugt, decide_eq_false_iff_not] at hfl
                obtain ⟨hm', hwm⟩ := natWord_some (natMul3_word hwb' hfl)
                exact .inl ⟨_, c, fun y _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx), hm',
                  by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
              · exact .inr hfail
          · have hw7' : (wai == 7) = false := by simpa using hw7
            lower_run at hrun
            simp only [hw5', hw7', Bool.false_eq_true, ↓reduceIte] at hrun
            lower_run at hrun; subst hrun
            let f0 := st.fresh
            rcases lib_check_ovf_star (ρl := ρ) (mem := mem)
                (ss1 := [.assign f0 (.bin .sub .w64 b (.imm 1))])
                (ss2 := [.assign x (.bin .or .w64 (.v (f0 + 1)) (.imm 1))])
                hLS hF hlib hH hC hl ho (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall])
                (by simp (disch := omega) only [lir_eval, hb, f0]; rfl) rfl
                (by simp (disch := omega) only [lir_eval, ↓reduceIte]; rfl)
                (fun _ => ⟨_, by simp (disch := omega) only [lir_eval, ↓reduceIte, f0]; rfl⟩) with
              ⟨ρ', c, hovf, hx2, hstar⟩ | hfail
            · simp (disch := omega) only [lir_eval, ↓reduceIte, f0, Option.some.injEq,
                Prod.mk.injEq] at hx2
              obtain ⟨rfl, -⟩ := hx2
              have hno : ¬ (2 ^ 64 ≤ (wai >>> 1).toNat * (UInt64.ofNat (2 * q + 1) - 1).toNat) := by
                simpa [Lir.Ovf.eval] using hovf
              obtain ⟨hm', hwm⟩ := natWord_some (natMul_ovf_word hwa' hwb hno)
              exact .inl ⟨_, c, fun y hy hyx => by
                rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hy)),
                  Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
                hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
            · exact .inr hfail
  | natShl =>
    obtain ⟨p, q, rfl⟩ := sem_binary rfl (by decide) hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hargs
    match hargs with
    | .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hm : p * 2 ^ q = m := by
        simpa [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] using hsem
      subst hm
      have hwa := natWord_of_lt hp
      have hwb := natWord_of_lt hq
      have hra : ArgReads st.fresh a := hreads a (by simp)
      cases b with
      | v yb =>
        lower_run at hrun; subst hrun
        let f0 := st.fresh
        have hb' : ρ[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
        rcases lib_check_br_star (ρl := ρ) (mem := mem)
            (ss1 := [.assign f0 (.bin .shr .w64 (.v yb) (.imm 1)),
              .assign (f0 + 1) (.bin .sub .w64 a (.imm 1)),
              .assign (f0 + 1 + 1) (.bin .shl .w64 (.v (f0 + 1)) (.v f0)),
              .assign (f0 + 1 + 1 + 1) (.bin .shr .w64 (.v (f0 + 1 + 1)) (.v f0)),
              .assign (f0 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (f0 + 1 + 1 + 1)) (.v (f0 + 1))),
              .assign (f0 + 1 + 1 + 1 + 1 + 1) (.test .ugt .w64 (.v f0) (.imm 63)),
              .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1)
                (.bin .or .w64 (.v (f0 + 1 + 1 + 1 + 1)) (.v (f0 + 1 + 1 + 1 + 1 + 1))),
              .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (f0 + 1)) (.imm 0)),
              .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
                (.bin .and .w64 (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1))
                  (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))])
            (ss2 := [.assign x (.bin .or .w64 (.v (f0 + 1 + 1)) (.imm 1))])
            hLS hF hlib hH hC hl ho (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall])
            (by
              simp (disch := omega) only [lir_eval, hb',
                arg_eval_temp hra (t := st.fresh) (Nat.le_refl _), ha, ↓reduceIte, ite_eq_right, f0]
              rfl)
            (by simp (disch := omega) only [lir_eval, ↓reduceIte]; rfl) rfl
            (fun _ => ⟨_, by simp (disch := omega) only [lir_eval, ↓reduceIte,
              ite_eq_right, f0]; rfl⟩) with
          ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
        · simp (disch := omega) only [lir_eval, ↓reduceIte, ite_eq_right, f0, Option.some.injEq,
            Prod.mk.injEq] at hx2
          obtain ⟨rfl, -⟩ := hx2
          simp only [Lir.holds_ne, decide_eq_false_iff_not, Decidable.not_not] at hfl
          have hw := natShl_word hwa hwb (shl_flag.1 hfl)
          obtain ⟨hm', hwm⟩ := natWord_some hw
          exact .inl ⟨_, c, fun y hy hyx => by
            have h1 := Nat.lt_succ_of_lt hy
            have h2 := Nat.lt_succ_of_lt h1
            have h3 := Nat.lt_succ_of_lt h2
            have h4 := Nat.lt_succ_of_lt h3
            have h5 := Nat.lt_succ_of_lt h4
            have h6 := Nat.lt_succ_of_lt h5
            have h7 := Nat.lt_succ_of_lt h6
            have h8 := Nat.lt_succ_of_lt h7
            rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h8), Lir.env_insert_ne _ _ (Nat.ne_of_gt h7),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h6), Lir.env_insert_ne _ _ (Nat.ne_of_gt h5),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h4), Lir.env_insert_ne _ _ (Nat.ne_of_gt h3),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h2), Lir.env_insert_ne _ _ (Nat.ne_of_gt h1),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
            hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
        · exact .inr hfail
      | imm wbi =>
        lower_run at hrun; subst hrun
        let f0 := st.fresh
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
        have hwb' : natWord q = some wbi := hb ▸ hwb
        rcases lib_check_br_star (ρl := ρ) (mem := mem)
            (ss1 := [.assign f0 (.bin .sub .w64 a (.imm 1)),
              .assign (f0 + 1) (.bin .shl .w64 (.v f0) (.imm (wbi >>> 1))),
              .assign (f0 + 1 + 1) (.bin .shr .w64 (.v (f0 + 1)) (.imm (wbi >>> 1))),
              .assign (f0 + 1 + 1 + 1) (.test .ne .w64 (.v (f0 + 1 + 1)) (.v f0)),
              .assign (f0 + 1 + 1 + 1 + 1) (.test .ugt .w64 (.imm (wbi >>> 1)) (.imm 63)),
              .assign (f0 + 1 + 1 + 1 + 1 + 1)
                (.bin .or .w64 (.v (f0 + 1 + 1 + 1)) (.v (f0 + 1 + 1 + 1 + 1))),
              .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v f0) (.imm 0)),
              .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
                (.bin .and .w64 (.v (f0 + 1 + 1 + 1 + 1 + 1))
                  (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1)))])
            (ss2 := [.assign x (.bin .or .w64 (.v (f0 + 1)) (.imm 1))])
            hLS hF hlib hH hC hl ho (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall])
            (by simp (disch := omega) only [lir_eval, ha, ↓reduceIte, ite_eq_right, f0]; rfl)
            (by simp (disch := omega) only [lir_eval, ↓reduceIte]; rfl) rfl
            (fun _ => ⟨_, by simp (disch := omega) only [lir_eval, ↓reduceIte,
              ite_eq_right, f0]; rfl⟩) with
          ⟨ρ', c, hfl, hx2, hstar⟩ | hfail
        · simp (disch := omega) only [lir_eval, ↓reduceIte, ite_eq_right, f0, Option.some.injEq,
            Prod.mk.injEq] at hx2
          obtain ⟨rfl, -⟩ := hx2
          simp only [Lir.holds_ne, decide_eq_false_iff_not, Decidable.not_not] at hfl
          have hw := natShl_word hwa hwb' (shl_flag.1 hfl)
          obtain ⟨hm', hwm⟩ := natWord_some hw
          exact .inl ⟨_, c, fun y hy hyx => by
            have h1 := Nat.lt_succ_of_lt hy
            have h2 := Nat.lt_succ_of_lt h1
            have h3 := Nat.lt_succ_of_lt h2
            have h4 := Nat.lt_succ_of_lt h3
            have h5 := Nat.lt_succ_of_lt h4
            have h6 := Nat.lt_succ_of_lt h5
            have h7 := Nat.lt_succ_of_lt h6
            rw [Lir.env_insert_ne _ _ (Ne.symm hyx),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h7), Lir.env_insert_ne _ _ (Nat.ne_of_gt h6),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h5), Lir.env_insert_ne _ _ (Nat.ne_of_gt h4),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h3), Lir.env_insert_ne _ _ (Nat.ne_of_gt h2),
              Lir.env_insert_ne _ _ (Nat.ne_of_gt h1), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
            hm', by rw [Lir.env_insert_self]; exact congrArg some hwm, hstar⟩
        · exact .inr hfail

/-! ## `primCells` under `libraryTables` -/

theorem primCells_lib_eq {f : Fir.FunId} {T : Tables} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true) (las : List Lir.Arg)
    (known : List Bool) :
    Rt.NatCells.primCells f T (libraryTables R).slow Rt.NatCells.failHere x op las known =
      (do libTagGuard (Rt.NatCells.untested op las known); primitive f T x op las) := by
  unfold Rt.NatCells.primCells
  have hpow : (op == .natPow && ((libraryTables R).slow.entry op).isSome) = false :=
    primCells_pow_library R op
  simp only [hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpow]
  rw [guarded_library]
  cases h : (Rt.NatCells.untested op las known).isEmpty with
  | true =>
    simp only [libTagGuard, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
  | false =>
    simp only [libTagGuard, h, Bool.not_false, ↓reduceIte, bind_assoc]

/-- `primCells` under `libraryTables` for a comparison (`natBeq`, `natBle`, `natBlt`). -/
theorem lib_primCells_dec_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {R : Rt.NatCells.CellTables}
    (hT : BoolsOk R.base) {t e : Word} (hte : R.base.bools = some (t, e)) {x : VReg}
    {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c) {las : List Lir.Arg}
    {known : List Bool} {st st' : St}
    (hrun : (Rt.NatCells.primCells f R.base (libraryTables R).slow Rt.NatCells.failHere x op las
      known).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ρ : Lir.Env} {H0 H' : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {vs : List Own.RVal} {ns : List Nat} {b : Bool} {v : Own.RVal}
    (hreads : ∀ a ∈ las, ArgReads st.fresh a) (hrep : RepArgs ρ mem las ns)
    (hk : KnownArgs las known ns) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.bool b))
    (heval : Own.Plain.evalPrim (ownTables R.base) H0 op vs = .ok (v, H'))
    {rest : List Lir.Frame} :
    (∃ ρj, Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest)
        0 (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some (if b then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      H' = H0 ∧ valueWord addresses v = some (if b then t else e)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  have hop := isNatPrim_of_compareOf_some hc
  rw [primCells_lib_eq hop] at hrun
  obtain ⟨⟨⟩, s1, hguard, hprim⟩ := run_bind hrun
  obtain ⟨hg1, hl1, ho1⟩ := mono_libTagGuard _ hguard hl ho
  obtain ⟨hg2, -, -⟩ := (MF.primitive' f R.base x op las).mono hprim hl1 ho1
  have hC1 : Ext C s1 := hg2.ext hC
  obtain ⟨tws, htsw⟩ := untested_eval (op := op) (known := known) hrep
  have htsr : ∀ z ∈ Rt.NatCells.untested op las known, ArgReads st.fresh z :=
    fun z hz => hreads z (mem_untested hz)
  rcases lib_tagTest_failHere_star hLS hF hlib hH hguard hC1 hl ho htsr htsw with
    ⟨ρ₁, hkeep1, hall, hstar1⟩ | hfail
  · have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
    obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
    obtain ⟨a, b', rfl⟩ := listRel_two hrep
    have hwa_wb : ∃ wa wb, a.eval ρ₁ = some wa ∧ b'.eval ρ₁ = some wb ∧
        op.sem [na, nb] = some (.bool (c.holds .w64 wa wb)) := by
      by_cases hbeq : op = .natBeq
      · subst hbeq
        have hce : c = .eq := by simp [compareOf] at hc; exact hc.symm
        subst hce
        obtain ⟨hrep1, k, hkMem, hsmall⟩ :=
          untested_beq_pre (by simp) hreads hrep hk htsw hall ρ₁ hkeep1
        match hrep1 with
        | .cons ⟨wa, ha, hra⟩ (.cons ⟨wb, hb, hrb⟩ .nil) =>
          have hs : na < 2 ^ 63 ∨ nb < 2 ^ 63 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkMem
            rcases hkMem with rfl | rfl
            · exact .inl hsmall
            · exact .inr hsmall
          have hiff := beq_word_iff hra hrb hs
          refine ⟨wa, wb, ha, hb, ?_⟩
          simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.holds_eq]
          by_cases heq : na = nb
          · simp [heq, hiff.2 heq]
          · simp [heq, mt hiff.1 heq]
      · have himm1 := untested_imm_pre hbeq hreads hrep hk htsw hall ρ₁ hkeep1
        match himm1 with
        | .cons ⟨hna, ha⟩ (.cons ⟨hnb, hb⟩ .nil) =>
          exact ⟨_, _, ha, hb, cmp_sem hc (natWord_of_lt hna) (natWord_of_lt hnb)⟩
    obtain ⟨wa, wb, ha, hb, hsem'⟩ := hwa_wb
    have hbEq : c.holds .w64 wa wb = b := by
      have := Option.some.inj (hsem'.symm.trans hsem); cases this; rfl
    obtain ⟨ρ₂, hkeep2, hrx, hstar2⟩ := lib_primitive_dec_star hF hH hte hc hprim hC ho1 ha hb hsem'
    rw [hbEq] at hrx
    obtain ⟨hH', hvw⟩ := evalPrim_decision_word hT hte hns hsem heval addresses
    exact .inl ⟨ρ₂, hstar1.trans hstar2, hrx,
      fun y hy hyx => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy),
      hH', hvw⟩
  · exact .inr hfail

/-- `primCells` under `libraryTables` for a value `Nat` primitive (`op ∉ [.natPow, .natGcd]`). -/
theorem lib_primCells_nat_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {R : Rt.NatCells.CellTables}
    {x : VReg} {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true) (hcmp : compareOf op = none)
    (hpow : op ≠ .natPow) (hgcd : op ≠ .natGcd) {las : List Lir.Arg} {known : List Bool}
    {st st' : St}
    (hrun : (Rt.NatCells.primCells f R.base (libraryTables R).slow Rt.NatCells.failHere x op las
      known).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hx : x < st.fresh)
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ns : List Nat} {m : Nat} (hreads : ∀ a ∈ las, ArgReads st.fresh a)
    (hrep : RepArgs ρ mem las ns) (hk : KnownArgs las known ns)
    (hsem : op.sem ns = some (.nat m)) {rest : List Lir.Frame} :
    (∃ ρj c, Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest)
        c (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      m < 2 ^ 63 ∧ ρj[x]? = some (UInt64.ofNat (2 * m + 1)) ∧
      (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      Own.Plain.placeNat H0 m = (.lit (.nat m), H0) ∧
      valueWord addresses (.lit (.nat m)) = some (UInt64.ofNat (2 * m + 1))) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) := by
  rw [primCells_lib_eq hop] at hrun
  obtain ⟨⟨⟩, s1, hguard, hprim⟩ := run_bind hrun
  obtain ⟨hg1, hl1, ho1⟩ := mono_libTagGuard _ hguard hl ho
  obtain ⟨hg2, -, -⟩ := (MF.primitive' f R.base x op las).mono hprim hl1 ho1
  have hC1 : Ext C s1 := hg2.ext hC
  obtain ⟨tws, htsw⟩ := untested_eval (op := op) (known := known) hrep
  have htsr : ∀ z ∈ Rt.NatCells.untested op las known, ArgReads st.fresh z :=
    fun z hz => hreads z (mem_untested hz)
  rcases lib_tagTest_failHere_star hLS hF hlib hH hguard hC1 hl ho htsr htsw with
    ⟨ρ₁, hkeep1, hall, hstar1⟩ | hfail
  · have hbeq : op ≠ .natBeq := by rintro rfl; simp [compareOf] at hcmp
    have himm0 : ImmArgs ρ las ns := untested_sound htsw hall hrep (untested_cover hbeq hk)
    have himm1 : ImmArgs ρ₁ las ns := immArgs_agree hkeep1 hreads himm0
    have hreads1 : ∀ a ∈ las, ArgReads s1.fresh a :=
      fun a ha y hy => Nat.lt_of_lt_of_le (hreads a ha y hy) hg1.fresh
    rcases lib_primitive_nat_star hLS hF hlib hH hprim hC hl1 ho1 hop hcmp hpow hgcd
        (Nat.lt_of_lt_of_le hx hg1.fresh) hreads1 himm1 hsem with
      ⟨ρ₂, c, hkeep2, hm, hrx, hstar2⟩ | hfail2
    · exact .inl ⟨ρ₂, c, by simpa using hstar1.trans hstar2, hm, hrx,
        fun y hy hyx => (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy),
        placeNat_small' hm, by simp [valueWord, natWord_of_lt hm]⟩
    · exact .inr (FailsHeap.prefix (Star.libStopped hLS hstar1) hfail2)
  · exact .inr hfail

/-! ## `instrRaw` and `CellsCursor.step_prim_lib` for library functions -/

/-- `instrRaw` of a `Nat` primitive (`op ≠ .natPow`, `op ≠ .natGcd`) under `libraryTables R`. -/
theorem instrRaw_prim_sim_lib {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {R0 : Rt.NatCells.CellTables}
    {W : WordDefs.WordDefs} {fd : Cfg.Fun} {P : Cfg.Program} {lay : Native.Layout}
    {L : Raw.ArrLayout} (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup) {blk : Cfg.Block} (hb : blk ∈ fd.blocks)
    {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) (hpow : op ≠ .natPow) (hgcd : op ≠ .natGcd)
    {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f (libraryTables R0) (.bind x (.fir (.prim op as)))).run st =
      .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hT : BoolsOk R0.base)
    (hbools : (compareOf op).isSome = true → ∃ te ee : Word, R0.base.bools = some (te, ee))
    {ok : Own.Body → Prop} (hnat : ∀ m, Own.natCellMin ≤ m → ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp' ta (.packed .w64)) (halloc : R0.leafAlloc = some ta.alloc)
    {addresses : AddressMap} {fr : Cfg.Frame} {ρl : Lir.Env} {H H' : Own.Heap true}
    {mem : Memory} {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} (hfn : fr.fn = f)
    (rel : CellsEnvRel (libraryTables R0) W fd addresses bound fr ρl)
    (himmT : ∀ y, R0.immVar f y = (Rt.NatCells.immVarsOf (R0.varWidth f) fd R0.wrapSizeId).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R0.base fd) a) {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R0.base) fr.env H (.prim op as) = .ok (v, H'))
    (hbnd : Own.Plain.EnvBounded H.size fr.env)
    (htag64 : R0.rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true → R0.rawCompare f a b = false) →
      ∀ y u, .var y ∈ as → R0.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hcmpx : (compareOf op).isSome = true → R0.varWidth f x = none)
    (hb64 : ∀ y u k, .var y ∈ as → R0.below64 f y = true → fr.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    (hfit : ∀ w, R0.varWidth f x = some w → ∀ k, v.natIn H' = some k → k < w.size ∧ k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' ρl' c,
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' ∧
      (∀ rs, CellsEnvRel (libraryTables R0) W fd addresses' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      (R0.varWidth f x = none → ∃ w, ρl'[x]? = some w ∧ CellWord addresses' v w)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  subst f
  let R := libraryTables R0
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd R.wrapSizeId) (fr.env.insert x v) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨vs, H', hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  cases hc : compareOf op with
  | some cnd =>
    obtain ⟨te, ee, hte⟩ := hbools (by simp [hc])
    have hxw := hcmpx (by simp [hc])
    have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
    obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
    have hlen := natArgs_length hvs hns
    obtain ⟨a, b, rfl⟩ : ∃ a b, as = [a, b] := by
      match as, hlen with | [a, b], _ => exact ⟨a, b, rfl⟩
    cases hraw : R.rawCompare fr.fn a b with
    | true =>
      obtain ⟨-, ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ := instrRaw_cmpRaw_sim hF hH hfun
        hdefs hb hi hc hraw hxw hrun hC hl ho hsup hx hT hte rfl rel himmT hlive heval
        (fun y u k hy => hb64 y u k (by rcases hy with h | h <;> simp [h])) inv rest
      exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
        fun _ => ⟨w, hxr, hcw⟩⟩
    | false =>
      have h64 : R0.rawNat64 fr.fn x op [a, b] = false := rawNat64_of_compareOf hc
      have hcg : ∀ a' b', [a, b] = [a', b'] → (compareOf op).isSome = true →
          R0.rawCompare fr.fn a' b' = false := fun a' b' h _ => by
        simp only [List.cons.injEq, and_true] at h; obtain ⟨rfl, rfl⟩ := h; exact hraw
      rw [instrRaw_cmpTagged_eq hc hraw] at hrun
      obtain ⟨las, s1, hco, hpc⟩ := withCoercedArgsCells_true hrun
      have hws : ∀ w ∈ ([none, none] : List (Option Src.Width)), w = none := by simp
      obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells fr.fn R _ [a, b] hco hl ho
      have hpcG : Grows s1 st' := by
        rw [primCells_lib_eq hop] at hpc
        obtain ⟨⟨⟩, s2, hg, hp⟩ := run_bind hpc
        obtain ⟨hgA, hl2, ho2⟩ := mono_libTagGuard _ hg hl1 ho1
        obtain ⟨hgB, -, -⟩ := (MF.primitive' fr.fn R.base x op las).mono hp hl2 ho2
        exact hgA.trans hgB
      have hC1 : Ext C s1 := hpcG.ext hC
      obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
        (rest := rest) hF hH hws hco hC1 hl ho hsup rel.words rel.raws hlive hvs
        hns (htag64 h64 hcg)
      obtain ⟨hlenL, hkz⟩ := coerceArgs_known rel.raws rel.imm himmT hws hco hvs hns
      have hrep := slowArg_natRep inv hargs hns
      have hk : KnownArgs las [R.known fr.fn a, R.known fr.fn b] [na, nb] :=
        knownArgs_of_zip (by simpa using hlenL.symm) hkz
      obtain ⟨bb, rfl⟩ := sem_bool_of_compareOf_some hc hsem
      rcases lib_primCells_dec_star hLS hF hlib hH hT hte hc hpc hC hl1 ho1 hreads hrep hk hns
          hsem hep (rest := rest) with ⟨ρj, hstar2, hrx, hkeep2, hH', hvw⟩ | hfail
      · subst hH'
        obtain ⟨⟨info, hvEq⟩, -⟩ := evalPrim_bool hep hns hsem
        have hext : (fun k => ext k + Own.Rc.refsIn k [v]) = ext := by
          subst hvEq; funext k; simp [Own.Rc.refsIn]
        have hkeep : ∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρl[y]? := fun y hy hyx =>
          (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy)
        exact .inl ⟨mem, addresses, bump, slots, lists, ρj, 0, by simpa using hstar1.trans hstar2,
          by rw [hext]; exact SlowStep.refl inv,
          fun rs => rel.insert hx hxw hrx hvw
            (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
            himm' hwl rs,
          hkeep, fun _ => ⟨_, hrx, hvw⟩⟩
      · exact .inr (FailsHeap.prefix (Star.libStopped hLS hstar1) hfail)
  | none =>
    have hcg : ∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R0.rawCompare fr.fn a b = false := fun _ _ _ h => by simp [hc] at h
    cases hxw : R.varWidth fr.fn x with
    | none =>
      have h64 : R0.rawNat64 fr.fn x op as = false := by
        simp [Rt.NatCells.CellTables.rawNat64, show R0.varWidth fr.fn x = none from hxw]
      cases hfold : Rt.NatCells.litFold op as with
      | some m =>
        rcases instrRaw_foldTagged_sim hF hH hfun hdefs hb hi hc hxw hfold hrun hC ho hsup hx hfa
            halloc hnat rfl rel heval hbnd inv rest with
          ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ | ⟨c, hheap⟩
        · exact .inl ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep,
            fun _ => ⟨w, hxr, hcw⟩⟩
        · exact .inr (FailsHeap.libStopped hLS (failsHeap_of_reaches (hheap 0)))
      | none =>
        rw [instrRaw_natTagged_eq hop hc hxw hfold] at hrun
        obtain ⟨las, s1, hco, hpc⟩ := withCoercedArgsCells_true hrun
        have hws : ∀ w ∈ List.replicate as.length (none : Option Src.Width), w = none :=
          fun _ hw => List.eq_of_mem_replicate hw
        obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells fr.fn R _ as hco hl ho
        have hpcG : Grows s1 st' := by
          rw [primCells_lib_eq hop] at hpc
          obtain ⟨⟨⟩, s2, hg, hp⟩ := run_bind hpc
          obtain ⟨hgA, hl2, ho2⟩ := mono_libTagGuard _ hg hl1 ho1
          obtain ⟨hgB, -, -⟩ := (MF.primitive' fr.fn R.base x op las).mono hp hl2 ho2
          exact hgA.trans hgB
        have hC1 : Ext C s1 := hpcG.ext hC
        obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
          (rest := rest) hF hH hws hco hC1 hl ho hsup rel.words rel.raws hlive hvs
          hns (htag64 h64 hcg)
        obtain ⟨hlenL, hkz⟩ := coerceArgs_known rel.raws rel.imm himmT hws hco hvs hns
        have hrep := slowArg_natRep inv hargs hns
        have hk : KnownArgs las (as.map (R.known fr.fn)) ns :=
          knownArgs_of_zip (by simpa using hlenL.symm) hkz
        obtain ⟨m, rfl⟩ := sem_nat_of_compareOf_none hop hc hsem
        have hpl := evalPrim_nat hep hns hsem (scalarImm_of_compareOf_none hop hc)
        rcases lib_primCells_nat_star hLS hF hlib hH hop hc hpow hgcd hpc hC hl1 ho1
            (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx hsup) hg1.fresh) hreads hrep hk hsem
            (H0 := H) (addresses := addresses) (rest := rest) with
          ⟨ρj, c, hstar2, hm, hrx, hkeep2, hpl', hvw⟩ | hfail
        · rw [hpl] at hpl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
          have hkeep : ∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρl[y]? := fun y hy hyx =>
            (hkeep2 y (Nat.lt_of_lt_of_le hy hg1.fresh) hyx).trans (hkeep1 y hy)
          exact .inl ⟨mem, addresses, bump, slots, lists, ρj, c,
            by simpa using hstar1.trans hstar2, ext_refsIn_lit ext m ▸ SlowStep.refl inv,
            fun rs => rel.insert hx hxw hrx hvw
              (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
              himm' hwl rs,
            hkeep, fun _ => ⟨_, hrx, hvw⟩⟩
        · exact .inr (FailsHeap.prefix (Star.libStopped hLS hstar1) hfail)
    | some w =>
      cases h64 : R.rawNat64 fr.fn x op as with
      | true =>
        obtain ⟨ρl', c, hstar, hss, hrel, hkeep⟩ := instrRaw_natRaw64_sim hF hH hfun hdefs hb hi
          hop hc hxw h64 hrun hC hl ho hsup hx rfl rel himmT hlive heval hb64 (hfit w hxw) inv rest
        exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
          fun h => by cases h.symm.trans hxw⟩
      | false =>
        cases hfold : Rt.NatCells.litFold op as with
        | some m =>
          obtain ⟨ρl', c, hstar, hss, hrel, hkeep⟩ := instrRaw_foldRaw_sim hF hH hfun hdefs hb hi
            hc hxw h64 hfold hrun hC ho hsup hx rfl rel heval (hfit w hxw) inv rest
          exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
            fun h => by cases h.symm.trans hxw⟩
        | none =>
          have hrun' : (Rt.NatCells.withCoercedArgs fr.fn R (List.replicate as.length none) as
              fun las => do
                let t ← freshReg
                Rt.NatCells.primCells fr.fn R.base R.slow Rt.NatCells.failHere t op las
                  (as.map (R.known fr.fn))
                rawDstTail w x t).run st = .ok (true, st') := by
            have hxw' : (libraryTables R0).varWidth fr.fn x = some w := hxw
            have h64' : (libraryTables R0).rawNat64 fr.fn x op as = false := h64
            cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] at hc <;>
              simpa [Rt.NatCells.instrRaw, compareOf, hxw', h64', hfold, rawDstTail, R] using hrun
          obtain ⟨las, s1, hco, hbody⟩ := withCoercedArgsCells_true hrun'
          obtain ⟨t, s2, hfr, hbody2⟩ := run_bind hbody
          rw [freshReg_run] at hfr
          simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
          obtain ⟨rfl, rfl⟩ := hfr
          obtain ⟨⟨⟩, s3, hpc, htail⟩ := run_bind hbody2
          have hws : ∀ w' ∈ List.replicate as.length (none : Option Src.Width), w' = none :=
            fun _ hw => List.eq_of_mem_replicate hw
          obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells fr.fn R _ as hco hl ho
          obtain ⟨hgFr, hl2, ho2⟩ := Mono.freshReg' (rfl : freshReg.run s1 = _) hl1 ho1
          have hpcG : Grows { s1 with fresh := s1.fresh + 1 } s3 ∧ Labels s3 ∧ Open s3 := by
            rw [primCells_lib_eq hop] at hpc
            obtain ⟨⟨⟩, s2', hg, hp⟩ := run_bind hpc
            obtain ⟨hgA, hlA, hoA⟩ := mono_libTagGuard _ hg hl2 ho2
            obtain ⟨hgB, hlB, hoB⟩ := (MF.primitive' fr.fn R.base s1.fresh op las).mono hp hlA hoA
            exact ⟨hgA.trans hgB, hlB, hoB⟩
          have hmt : Mono (rawDstTail w x s1.fresh) := by
            unfold rawDstTail assign
            exact Mono.bind' (mono_untagW w _) fun _ => Mono.emit' _
          obtain ⟨hgT, -, -⟩ := hmt htail hpcG.2.1 hpcG.2.2
          have hC3 : Ext C s3 := hgT.ext hC
          have hC2 : Ext C { s1 with fresh := s1.fresh + 1 } := hpcG.1.ext hC3
          have hC1 : Ext C s1 := hgFr.ext hC2
          obtain ⟨ρ1, hstar1, hkeep1, hargs, hreads⟩ := coerceTagged_star (mem := mem) (ctx := ctx)
            (rest := rest) hF hH hws hco hC1 hl ho hsup rel.words rel.raws hlive
            hvs hns (htag64 h64 hcg)
          obtain ⟨hlenL, hkz⟩ := coerceArgs_known rel.raws rel.imm himmT hws hco hvs hns
          have hrep := slowArg_natRep inv hargs hns
          have hk : KnownArgs las (as.map (R.known fr.fn)) ns :=
            knownArgs_of_zip (by simpa using hlenL.symm) hkz
          obtain ⟨m, rfl⟩ := sem_nat_of_compareOf_none hop hc hsem
          have hpl := evalPrim_nat hep hns hsem (scalarImm_of_compareOf_none hop hc)
          have hreads2 : ∀ a ∈ las, ArgReads (s1.fresh + 1) a :=
            fun a ha y hy => Nat.lt_succ_of_lt (hreads a ha y hy)
          rcases lib_primCells_nat_star hLS hF hlib hH hop hc hpow hgcd hpc hC3 hl2 ho2
              (Nat.lt_succ_self _) hreads2 hrep hk hsem (H0 := H) (addresses := addresses)
              (rest := rest) with ⟨ρj, c, hstar2, hm, hrt, hkeep2, hpl', hvw⟩ | hfail
          · rw [hpl] at hpl'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
            have hmw : m < w.size := (hfit w hxw m rfl).1
            have hrepM : NatRep mem m (UInt64.ofNat (2 * m + 1)) := cellWord_natRep hvw
            obtain ⟨ρl', hstar3, hxr, hkeep3⟩ := rawDst_tail_star (ctx := ctx) (rest := rest) hF hH
              htail hC hpcG.2.1 hpcG.2.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hpcG.1.fresh) hrt
              hrepM hmw
            have hkeep : ∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]? := fun y hy hyx => by
              have hy1 : y < s1.fresh := Nat.lt_of_lt_of_le hy hg1.fresh
              rw [hkeep3 y (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hy1) hpcG.1.fresh) hyx,
                hkeep2 y (Nat.lt_succ_of_lt hy1) (Nat.ne_of_lt hy1), hkeep1 y hy]
            exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c,
              by simpa using (hstar1.trans hstar2).trans hstar3,
              ext_refsIn_lit ext m ▸ SlowStep.refl inv,
              fun rs => rel.insertRawDst (v := .lit (.nat m)) hx hxw hxr ⟨hmw, rfl⟩
                (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
                himm' hwl rs,
              hkeep, fun h => by cases h.symm.trans hxw⟩
          · exact .inr (FailsHeap.prefix (Star.libStopped hLS hstar1) hfail)

/-- `CellsCursor.step_prim` for library functions (`libraryTables R0`, `op ∉ [.natPow, .natGcd]`).
-/
theorem CellsCursor.step_prim_lib {R0 : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp' lp : Lir.Program} {lib : Nat → Bool} (hLS : LibStopped lp' lp lib)
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (hlib : lib source.fn = true) (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor (libraryTables R0) P lp' source target)
    {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W source.fn fd)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel (libraryTables R0) W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd) (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R0.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R0.varWidth source.fn) fd R0.wrapSizeId).contains y)
    {x : Nat} {op : Lam.Prim} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op as)) :: tail)
    (hop : Rt.NatCells.isNatPrim op = true) (hpow : op ≠ .natPow) (hgcd : op ≠ .natGcd)
    (real : x < bound) (hT : BoolsOk R0.base) {ok : Own.Body → Prop}
    (hnat : ∀ m, Own.natCellMin ≤ m → ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp' ta (.packed .w64)) (halloc : R0.leafAlloc = some ta.alloc)
    {H H' : Own.Heap true} {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R0.base) source.env H (.prim op as) = .ok (v, H'))
    (hbnd : Own.Plain.EnvBounded H.size source.env)
    (htag64 : R0.rawNat64 source.fn x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true → R0.rawCompare source.fn a b = false) →
      ∀ y u, .var y ∈ as → R0.varWidth source.fn y = some .w64 → source.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hcmpx : (compareOf op).isSome = true → R0.varWidth source.fn x = none)
    (hb64 : ∀ y u k, .var y ∈ as → R0.below64 source.fn y = true → source.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    {cert : Fir.Shape.ShapeCert} {σx : Shape.Shape} {wv : Fir.Val}
    (hkeeps : ∀ w, R0.varWidth source.fn x = some w →
      NatCells.keepsRaw w σx (W.mem source.fn x) = true)
    (hden : Own.Proof.Den H' v wv) (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σx wv)
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists', ∃ after : Lir.Frame, ∃ c,
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp')
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor (libraryTables R0) P lp'
        { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' ∧
      CellsEnvRel (libraryTables R0) W fd addresses' bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        FusedDoneCells (libraryTables R0) fd block H'
          { source with rest := tail, env := source.env.insert x v } ∧
        TestedWord (libraryTables R0) fd block addresses'
          { source with rest := tail, env := source.env.insert x v } after.env) ∨
    FailsHeap lp
      (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  let R := libraryTables R0
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have hblockMem : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hinstrMem : Cfg.Instr.bind x (.fir (.prim op as)) ∈ block.body := by rw [← body]; simp
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  have hne := ne_erased_of_natArgs hvs hns
  have hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind block hblockMem x _ hinstrMem hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId)
      (source.env.insert x v) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hblockMem hinstrMem
      (fun _ => ⟨_, _, hvs, hep⟩)
  by_cases skip : ∃ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') ∧
      tail = []
  · obtain ⟨init, c, a, a', hf, rfl⟩ := skip
    have ht : (Rt.NatCells.fusedTested source.fn R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = false := by
      simp [R, libraryTables]
    obtain ⟨y, op', alts, d, equal, rfl, hc, hterm⟩ := fused_last hf body
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨rfl, rfl, rfl⟩ := equal
    have omitted : Fused R.base fd x :=
      ⟨source.blk, block, pre, c, a, a', alts, d, blockLookup, hf, hterm⟩
    have hxw := hcmpx (by simp [hc])
    obtain ⟨bb, rfl⟩ := sem_bool_of_compareOf_some hc hsem
    obtain ⟨⟨info, rfl⟩, rfl⟩ := evalPrim_bool hep hns hsem
    have hext : (fun k => ext k + Own.Rc.refsIn k [.ctor0 info]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    refine .inl ⟨mem, addresses, bump, slots, lists, { target with dsts := [] }, 0, rfl, .refl _,
      ?_, by rw [hext]; exact SlowStep.refl inv,
      rel.insert_omitted real omitted hxw (fun _ _ _ => rfl) (fun _ _ _ => rfl) himm' hwl [], ?_⟩
    · refine ⟨fd, block, function, starts, off, chunk, state, final, lookup, blockLookup,
        targetLookup, layout, start, held, ?_, extension, labeled, opened, fresh,
        ⟨pre ++ [.bind x (.fir (.prim op [a, a']))], by simpa using body⟩, fn, label, pos⟩
      have hf' : fusable (libraryTables R0).base (useCounts fd) block = some (pre, c, a, a') := hf
      have ht' : (Rt.NatCells.fusedTested source.fn (libraryTables R0) c a a' &&
          ((libraryTables R0).slow.entry (Rt.NatCells.compareOp c)).isSome) = false := ht
      unfold restActCells at lowering ⊢
      simp only [hf', ht', Bool.false_eq_true, ↓reduceIte] at lowering ⊢
      simpa using lowering
    · intro block' hb'
      rw [blockLookup] at hb'; cases hb'
      obtain ⟨va, vb, rfl⟩ : ∃ va vb, vs = [va, vb] := by
        have hl2 : vs.length = 2 := by
          have := Own.evalArgs_length source.env hvs; simpa using this
        match vs, hl2 with | [va, vb], _ => exact ⟨va, vb, rfl⟩
      have different : ∀ z ∈ Cfg.Check.argVars [a, a'], z ≠ x := by
        intro z member eq; subst z
        exact instr_live (T := R.base) blockLookup body x
          (by simpa [Cfg.Check.rhsVars] using member) omitted
      refine ⟨FusedDoneCells.of_last ⟨pre, by simpa using body.symm⟩
        (by rw [evalArgs_insert_irrel different]; exact hvs) hep
        (Src.NatMap.get?_insert_self _ _ _) (below64_insert different hb64), ?_⟩
      intro _ c' _ _ _ _ he' _
      simp [libraryTables] at he'
  · have hcons : ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
        (Rt.NatCells.fusedTested source.fn R c a a' &&
          (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true ∨ tail ≠ [] := by
      intro init c a a' hf
      right
      intro htl
      exact skip ⟨init, c, a, a', hf, htl⟩
    have hword : W.mem source.fn x = false := by
      cases hm : W.mem source.fn x with
      | false => rfl
      | true =>
        rcases NatCells.WordLits.wordRhs_prim (hfun.bind block hblockMem x _ hinstrMem hm) with
          ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
    have hfold : ∀ w m, R.varWidth source.fn x = some w → Rt.NatCells.litFold op as = some m →
        m < w.size := by
      intro w m hw hl
      have hc : compareOf op = none := by
        cases h : compareOf op with
        | none => rfl
        | some _ => cases (hcmpx (by simp [h])).symm.trans hw
      obtain ⟨hpl, -⟩ := evalRhs_litFold hc hl heval
      have hfit' := fit_of_keepsRaw (by rw [← hword]; exact hkeeps w hw) hden hval
      exact (hfit' m (by have h := placeNat_natIn H m; rw [hpl] at h; exact h)).1
    obtain ⟨b₁, next, lowered, hk⟩ := restCells_cons_tested lowering hcons
    have hbools : (compareOf op).isSome = true →
        ∃ te ee : Word, R.base.bools = some (te, ee) := by
      intro hc'
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc'
      have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
      obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
      have hlen := natArgs_length hvs hns
      match as, hlen, hvs, hne, lowered with
      | [a, b], _, hvs, hne, lowered => exact instrRaw_compare_bools hc hvs hne lowered
    have hb₁ : b₁ = true :=
      instrRaw_prim_true (R := libraryTables R0) halloc hop hvs hne hbools hfold lowered
    subst hb₁
    obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
    obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
    have nextExt : Ext chunk next := (restCells_grows rest labeled' opened').ext extension
    have hfit : ∀ w, R0.varWidth source.fn x = some w → ∀ k, v.natIn H' = some k →
        k < w.size ∧ k < 2 ^ 63 :=
      fun w hw => fit_of_keepsRaw (by rw [← hword]; exact hkeeps w hw) hden hval
    rcases instrRaw_prim_sim_lib hLS targetLookup hlib held hfun hdefs hblockMem hinstrMem hop
        hpow hgcd lowered nextExt labeled opened hsup real hT hbools hnat hfa halloc rfl rel himmT
        hlive heval hbnd htag64 hcmpx hb64 hfit inv callers with
      ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, -, -⟩ | hfail
    · refine .inl ⟨mem', a', b', sl', li',
        { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }, c, rfl,
        ?_, ?_, hss, hrel tail, ?_⟩
      · rw [fn, label, pos]; exact hstar
      · exact ⟨fd, block, function, starts, off, chunk, next, final, lookup, blockLookup,
          targetLookup, layout, start, held, rest, extension, labeled', opened',
          Nat.le_trans fresh grows.fresh,
          ⟨pre ++ [.bind x (.fir (.prim op as))], by simpa using body⟩, rfl, rfl, rfl⟩
      · intro block' hb'
        rw [blockLookup] at hb'; cases hb'
        by_cases htl : tail = []
        · subst htl
          cases hf : fusable R.base (useCounts fd) block with
          | none =>
            refine ⟨FusedDoneCells.of_notFusable hf, TestedWord.of_notFusable hf⟩
          | some q =>
            obtain ⟨init, cnd, a, a'⟩ := q
            exact absurd ⟨init, cnd, a, a', hf, rfl⟩ skip
        · exact ⟨FusedDoneCells.of_rest htl, TestedWord.of_rest htl⟩
    · rw [fn, label, pos]
      exact .inr hfail

/-! ## Library `projCells` and `CellsCursor.step_proj_lib` -/

/-- The tagged `Nat.succ` peel under `libraryTables`: an immediate operand runs `y - 2`, and a
cell operand jumps to `failHere` → `FailsHeap lp`. -/
theorem lib_projCells_succ_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {R0 : Rt.NatCells.CellTables}
    {d y : VReg} {c : Key.CtorKey} {st st' : St}
    (hrun : (Rt.NatCells.projCells f (libraryTables R0) d y c 0).run st = .ok ((), st'))
    (hsucc : R0.base.known.natSucc = some c) (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {ok : Own.Body → Prop} {ρl : Lir.Env} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {u : Own.RVal} {n : Nat} {wy : Word}
    (hy : ρl[y]? = some wy) (hcw : CellWord addresses u wy) (hyf : y < st.fresh)
    (hn : u.natIn H = some (n + 1)) (himm : R0.immVar f y = true → ImmVal u)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (rest : List Lir.Frame) :
    (∃ uw ρj, Sem.Star (Lir.semStep lp')
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        0 (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[d]? = some uw ∧ (∀ z, z < st.fresh → z ≠ d → ρj[z]? = ρl[z]?) ∧
      Own.Plain.placeNat H n = (.lit (.nat n), H) ∧
      valueWord addresses (.lit (.nat n)) = some uw) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  have hp0 : proj f R0.base d y c 0 = assign d (.bin .sub .w64 (.v y) (.imm 2)) := by
    simp [Lower.proj, hsucc]
  have runPeel : ∀ (s s' : St) (ρ0 : Lir.Env), (proj f R0.base d y c 0).run s = .ok ((), s') →
      Ext C s' → Open s → ρ0[y]? = some (UInt64.ofNat (2 * (n + 1) + 1)) → n + 1 < 2 ^ 63 →
      ∃ uw ρj, Sem.Star (Lir.semStep lp')
          (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρ0 rest)
          0 (Lir.atState mem ctx fn (off + s'.cur) s'.acc.length ρj rest) ∧
        ρj[d]? = some uw ∧ (∀ z, z < s.fresh → z ≠ d → ρj[z]? = ρ0[z]?) ∧
        Own.Plain.placeNat H n = (.lit (.nat n), H) ∧
        valueWord addresses (.lit (.nat n)) = some uw := by
    intro s s' ρ0 hp hCs hos hy0 hk
    rw [hp0, assign_run] at hp
    simp only [Except.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    have hw : natWord (n + 1) = some (UInt64.ofNat (2 * (n + 1) + 1)) := natWord_of_lt hk
    have hpw := natPred_word hw
    have hne : UInt64.ofNat (2 * (n + 1) + 1) ≠ 1 := by
      intro h; have h2 := natWord_toNat hw; rw [h] at h2; simp at h2
    rw [ite_eq_right hne, Nat.add_sub_cancel, natWord_of_lt (by omega : n < 2 ^ 63)] at hpw
    have hres : UInt64.ofNat (2 * (n + 1) + 1) - 2 = UInt64.ofNat (2 * n + 1) :=
      (Option.some.inj hpw).symm
    have hx : Lir.execList ρ0 mem ctx [.assign d (.bin .sub .w64 (.v y) (.imm 2))] =
        some (ρ0.insert d (UInt64.ofNat (2 * n + 1)), mem) := by
      simp only [lir_eval, Lir.BinOp.eval, truncate_w64, hy0, hres]
    exact ⟨UInt64.ofNat (2 * n + 1), ρ0.insert d (UInt64.ofNat (2 * n + 1)),
      straight_star (ss := [.assign d (.bin .sub .w64 (.v y) (.imm 2))]) (f' := s.fresh)
        hF hH hCs hos (by simp [Lir.Stmt.isCall]) hx,
      by simp, fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd),
      placeNat_small' (by omega), by simp [valueWord, natWord_of_lt (by omega : n < 2 ^ 63)]⟩
  cases himmy : R0.immVar f y with
  | true =>
    have hcond : ((libraryTables R0).base.known.natSucc == some c &&
        !(libraryTables R0).immVar f y) = false := by
      simp [libraryTables, himmy]
    simp only [Rt.NatCells.projCells, hcond, Bool.false_eq_true, ↓reduceIte] at hrun
    have hk : n + 1 < 2 ^ 63 ∧ u = .lit (.nat (n + 1)) := by
      rcases himm himmy with ⟨k, hk, rfl⟩ | ⟨c0, rfl⟩
      · simp only [Own.RVal.natIn, Option.some.injEq] at hn; subst hn; exact ⟨hk, rfl⟩
      · simp [Own.RVal.natIn] at hn
    obtain ⟨hk, rfl⟩ := hk
    have hwy : wy = UInt64.ofNat (2 * (n + 1) + 1) := by
      have hvw' : natWord (n + 1) = some wy := hcw
      rw [natWord_of_lt hk, Option.some.injEq] at hvw'; exact hvw'.symm
    subst hwy
    exact .inl (runPeel st st' ρl hrun hC ho hy hk)
  | false =>
    have hcond : ((libraryTables R0).base.known.natSucc == some c &&
        !(libraryTables R0).immVar f y) = true := by
      simp [libraryTables, hsucc, himmy]
    simp only [Rt.NatCells.projCells, hcond, ↓reduceIte] at hrun
    rw [guarded_library] at hrun
    have hrun' : (do libTagGuard [.v y]; proj f R0.base d y c 0).run st = .ok ((), st') := hrun
    obtain ⟨⟨⟩, s1, hguard, hproj⟩ := run_bind hrun'
    obtain ⟨hg1, hl1, ho1⟩ := mono_libTagGuard [.v y] hguard hl ho
    have hprojG : Grows s1 st' := by
      rw [hp0, assign_run] at hproj
      simp only [Except.ok.injEq, Prod.mk.injEq] at hproj
      obtain ⟨-, rfl⟩ := hproj
      exact grows_acc [Lir.Stmt.assign d (.bin .sub .w64 (.v y) (.imm 2))] s1.fresh (Nat.le_refl _)
    have hC1 : Ext C s1 := hprojG.ext hC
    have htsw : Lir.evalArgs ρl [.v y] = some [wy] := by simp [Lir.evalArgs, Lir.Arg.eval, hy]
    have htsr : ∀ a ∈ ([.v y] : List Lir.Arg), ArgReads st.fresh a := by
      intro a ha z hz; simp only [List.mem_singleton] at ha; subst ha; cases hz; exact hyf
    rcases lib_tagTest_failHere_star hLS hF hlib hH hguard hC1 hl ho htsr htsw with
      ⟨ρ₁, hkeep1, hall, hstar1⟩ | hfail
    · have hodd : wy &&& 1 = 1 := hall wy List.mem_cons_self
      have hrep := slowHeap_natRep inv hy hcw hn
      obtain ⟨hk, hwy⟩ : n + 1 < 2 ^ 63 ∧ wy = UInt64.ofNat (2 * (n + 1) + 1) := by
        rcases hrep with ⟨hk, rfl⟩ | ⟨_, _, hv⟩
        · exact ⟨hk, rfl⟩
        · have hev : wy &&& 1 = 0 := hv.even
          rw [hev] at hodd; cases hodd
      have hy1 : ρ₁[y]? = some (UInt64.ofNat (2 * (n + 1) + 1)) := by
        rw [hkeep1 y hyf, hy, hwy]
      obtain ⟨uw, ρj, hstar2, hrd, hkeep2, hpl, hvw⟩ := runPeel s1 st' ρ₁ hproj hC ho1 hy1 hk
      exact .inl ⟨uw, ρj, hstar1.trans hstar2, hrd,
        fun z hz hzd => (hkeep2 z (Nat.lt_of_lt_of_le hz hg1.fresh) hzd).trans (hkeep1 z hz),
        hpl, hvw⟩
    · exact .inr hfail

/-- `CellsCursor.step_proj` for library functions (`libraryTables R0`). -/
theorem CellsCursor.step_proj_lib {R0 : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp' lp : Lir.Program} {lib : Nat → Bool} (hLS : LibStopped lp' lp lib)
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (hlib : lib source.fn = true) (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor (libraryTables R0) P lp' source target)
    {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {x y : Nat} {c : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y c i) :: tail)
    {bound : Nat} (real : x < bound) (supply : bound ≤ supOf fd)
    (himmT : ∀ z, R0.immVar source.fn z =
      (Rt.NatCells.immVarsOf (R0.varWidth source.fn) fd R0.wrapSizeId).contains z)
    {ok : Own.Body → Prop} (hnat : ∀ m, Own.natCellMin ≤ m → ok (Own.natBody m))
    {fns : IxCC.Rt.Rc.Array.Ops.Fns} (halloc : R0.leafAlloc = some fns.alloc)
    (hfns : FnsOk lp' fns (.packed .w64))
    {addresses : AddressMap} {H H' : Own.Heap true} {mem : Memory}
    {ext ext' : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (env : CellsEnvRel (libraryTables R0) W fd addresses bound source target.env)
    (hbnd : Own.Plain.EnvBounded H.size source.env) {v : Own.RVal}
    (model : ProjModel R0.base.known source.env H target.env addresses mem ext y c i v H' ext')
    (hfit : ∀ w, R0.varWidth source.fn x = some w →
      ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ n < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ (after : Lir.Frame) (mem' : Memory) (addresses' : AddressMap) (bump' : Word)
        (slots' : List Slot) (lists' : Nat → List Word) (cost : Nat),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp')
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) cost
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor (libraryTables R0) P lp'
        { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' ext' ctx base bump' limit regionBytes
        slots' lists' ∧
      CellsEnvRel (libraryTables R0) W fd addresses' bound
        { source with rest := tail, env := source.env.insert x v } after.env) ∨
    FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  let R := libraryTables R0
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.proj y c i) ∈ block.body := by rw [← body]; simp
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hyNotFused : ¬ Rt.Proof.Fused R.base fd y :=
    instr_live (T := R.base) blockLookup body y (by simp [Cfg.Check.rhsVars])
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, st₁, hlow, hk⟩ := restCells_cons lowering unfused
  obtain ⟨rfl, hcases⟩ := instrCells_proj_cases hlow
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells hlow labeled opened
  have nextExt : Ext chunk st₁ := (restCells_grows rest labeled' opened').ext extension
  have hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    have h := hfun.bind block hb x _ hi hm; cases h
  have haddr : ∀ (a' : AddressMap), (∀ l, l < H.size → a' l = addresses l) →
      ∀ z l, source.env.get? z = some (.loc l) → a' l = addresses l :=
    fun a' hs z l hz => hs l (hbnd z _ hz)
  have finish : ∀ (ρl' : Lir.Env) (mem' : Memory) (a' : AddressMap) (b' : Word)
      (sl' : List Slot) (li' : Nat → List Word) (cost : Nat),
      Sem.Star (Lir.semStep lp')
        (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) cost
        (Lir.atState mem' ctx source.fn (off + st₁.cur) st₁.acc.length ρl' callers) →
      SlowStep ok H addresses mem H' a' mem' ext' ctx base b' limit regionBytes sl' li' →
      (¬ OmitW (R.varWidth source.fn) (Rt.Proof.Fused R.base fd) x →
        ∃ u, CellWord a' v u ∧ ρl'[x]? = some u) →
      (∀ w, R.varWidth source.fn x = some w → ∃ word, ρl'[x]? = some word ∧ RawValW w v word) →
      (∀ z, z < state.fresh → z ≠ x → ρl'[z]? = target.env[z]?) →
      ∃ (after : Lir.Frame) (mem' : Memory) (addresses' : AddressMap) (bump' : Word)
        (slots' : List Slot) (lists' : Nat → List Word) (cost : Nat),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp')
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) cost
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp' { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' ext' ctx base bump' limit regionBytes
        slots' lists' ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert x v } after.env := by
    intro ρl' mem' a' b' sl' li' cost hstar hss hword hraw hkeep
    refine ⟨Lir.Frame.mk source.fn (off + st₁.cur) st₁.acc.length ρl' [], mem', a', b',
      sl', li', cost, rfl, ?_, ?_, hss, ?_⟩
    · rw [fn, label, pos]; exact hstar
    · exact ⟨fd, block, function, starts, off, chunk, st₁, final,
        lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
        labeled', opened', Nat.le_trans fresh grows.fresh,
        ⟨pre ++ [.bind x (.proj y c i)], by simpa using body⟩, rfl, rfl, rfl⟩
    · exact env.bind_of hdefs hb hi (T := ownTables R.base) (H := H) trivial real hword hraw
        (fun z hz hzx => hkeep z (Nat.lt_of_lt_of_le hz hsup) hzx) (haddr a' hss.retained)
        hwl tail
  by_cases hrs : R.base.known.natSucc = some c ∧ (R.varWidth source.fn y).isSome = true
  · rcases hcases with ⟨-, -, -, hA⟩ | ⟨hno, -⟩
    rotate_left
    · exact absurd hrs hno
    obtain ⟨hns, hwySome⟩ := hrs
    obtain ⟨wy, hwy⟩ := Option.isSome_iff_exists.1 hwySome
    rcases model with ⟨_, rfl, hext, u, n, hyu, hn, -, hpl⟩ | ⟨hne, -⟩
    rotate_left
    · exact absurd hns hne
    obtain ⟨uy, hρy, hrawY⟩ := env.raws.word hyu hwy
    obtain ⟨ny, rfl, hltWy, rfl⟩ := hrawY.lit
    simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    have hlt64 : n + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le hltWy (width_size_le_u64 wy)
    rcases hA with ⟨sw, hwx, rfl⟩ | ⟨hwx, hdeliv⟩
    · obtain ⟨m, rfl, hm, -⟩ := hfit sw hwx
      obtain ⟨rfl, rfl, -⟩ := placeNat_lit hpl
      subst hext
      have hexec : Lir.execList target.env mem ctx [.assign x (.bin .sub .w64 (.v y) (.imm 1))] =
          some (target.env.insert x (UInt64.ofNat n), mem) := by simp [lir_eval, hρy]
      have hstar := straight_star (rest := callers) (f' := state.fresh) targetLookup held nextExt
        opened (by simp [Lir.Stmt.isCall]) hexec
      exact .inl (finish _ mem addresses bump slots lists 0 hstar
        (ext_refsIn_lit ext n ▸ SlowStep.refl inv)
        (fun hom => absurd (omitW_of_raw hwx) hom)
        (fun w hw => by rw [hwx] at hw; cases hw; exact ⟨_, by simp, hm, rfl⟩)
        (fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)))
    · rw [hwy, Option.getD_some] at hdeliv
      let s : Lir.Stmt := .assign state.fresh (.bin .sub .w64 (.v y) (.imm 1))
      have hlB : Labels { state with acc := [s].reverse ++ state.acc, fresh := state.fresh + 1 } :=
        labels_acc [s] _ labeled
      have hoB : Open { state with acc := [s].reverse ++ state.acc, fresh := state.fresh + 1 } :=
        open_acc [s] _ opened
      obtain ⟨hgD, _, _⟩ := mono_deliverCells _ x none wy (.v state.fresh) hdeliv hlB hoB
      have hCB := hgD.ext nextExt
      have hexec1 : Lir.execList target.env mem ctx [s] =
          some (target.env.insert state.fresh (UInt64.ofNat n), mem) := by
        simp [s, lir_eval, hρy]
      have hstar1 := straight_star (rest := callers) targetLookup held hCB opened
        (by simp [s, Lir.Stmt.isCall]) hexec1
      have hn64 : n < 2 ^ 64 := by omega
      have hev : (Lir.Arg.v state.fresh).eval (target.env.insert state.fresh (UInt64.ofNat n)) =
          some (UInt64.ofNat n) := by simp [Lir.Arg.eval]
      have hkeepB : ∀ (ρl' : Lir.Env), (∀ z, z < state.fresh + 1 → z ≠ x →
          ρl'[z]? = (target.env.insert state.fresh (UInt64.ofNat n))[z]?) →
          ∀ z, z < state.fresh → z ≠ x → ρl'[z]? = target.env[z]? := by
        intro ρl' hk z hz hzx
        rw [hk z (Nat.lt_succ_of_lt hz) hzx, Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)]
      by_cases hw64 : wy = .w64
      · subst hw64
        rw [deliverCells_checked, show (libraryTables R0).leafAlloc = some fns.alloc from halloc]
          at hdeliv
        rcases checked64Cells_counted_star (ctx := ctx) targetLookup held hfns hdeliv nextExt hlB
            (fun z hz => by cases hz; exact Nat.lt_succ_self _)
            (ρl := target.env.insert state.fresh (UInt64.ofNat n)) (u := UInt64.ofNat n)
            hev hnat inv callers with
          ⟨uw, mem'', v0, H'', a'', b'', sl'', li'', ρl', c', hstar2, hx, hkeep2, hpl',
            hss, hvw, -, -⟩ | ⟨c', h⟩
        · rw [toNat_ofNat_lt hn64, hpl] at hpl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
          subst hext
          exact .inl (finish ρl' mem'' a'' b'' sl'' li'' _ (hstar1.trans hstar2) hss
            (fun _ => ⟨uw, hvw, hx⟩) (fun w hw => by rw [hwx] at hw; cases hw)
            (hkeepB ρl' hkeep2))
        · rw [fn, label, pos]
          exact .inr (FailsHeap.libStopped hLS
            (failsHeap_of_reaches (by simpa using Sem.Reaches.star hstar1 (h 0))))
      · obtain ⟨ρl', w0, hstar2, hx, hslot, hkeep2⟩ := deliverCells_raw_star (ctx := ctx)
          (addresses := addresses) (rest := callers) (mem := mem) targetLookup held hdeliv
          (fun h => hw64 h.2) nextExt hlB hoB hev (toNat_ofNat_lt hn64) (by omega)
          (fun _ h => by cases h)
        have hslot' : natWord n = some w0 := hslot
        have hn63 := natWord_lt hslot'
        rw [placeNat_small' hn63] at hpl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
        subst hext
        exact .inl (finish ρl' mem addresses bump slots lists _ (hstar1.trans hstar2)
          (ext_refsIn_lit ext n ▸ SlowStep.refl inv)
          (fun _ => ⟨w0, hslot, hx⟩) (fun w hw => by rw [hwx] at hw; cases hw)
          (hkeepB ρl' fun z _ hzx => hkeep2 z hzx))
  · rcases hcases with ⟨h1, h2, -, -⟩ | ⟨-, hB⟩
    · exact absurd ⟨h1, h2⟩ hrs
    have core : ∀ (d : VReg) (s0 s2 : St),
        (Rt.NatCells.projCells source.fn R d y c i).run s0 = .ok ((), s2) → Ext chunk s2 →
        Labels s0 → Open s0 → s0.cur = state.cur → s0.acc = state.acc →
        state.fresh ≤ s0.fresh →
        (∃ uw ρj,
          Sem.Star (Lir.semStep lp')
            (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) 0
            (Lir.atState mem ctx source.fn (off + s2.cur) s2.acc.length ρj callers) ∧
          ρj[d]? = some uw ∧ (∀ z, z < s0.fresh → z ≠ d → ρj[z]? = target.env[z]?) ∧
          SlowStep ok H addresses mem H' addresses mem ext' ctx base bump limit regionBytes slots
            lists ∧
          CellWord addresses v uw) ∨
        FailsHeap lp
          (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env
            callers) := by
      intro d s0 s2 hpr hC2 hl0 ho0 hcur hacc hle
      rw [← hcur, ← hacc]
      rcases model with ⟨hsucc, rfl, hext, u, n, hyu, hn, -, hpl⟩ |
        ⟨hne, rfl, hext, addr, fieldW, hy, hload, hvw⟩
      · have hyw : R.varWidth source.fn y = none := by
          cases h : R.varWidth source.fn y with
          | none => rfl
          | some _ => exact absurd ⟨hsucc, by simp [h]⟩ hrs
        have hnotOm : ¬ OmitW (R.varWidth source.fn) (Rt.Proof.Fused R.base fd) y := by
          rintro (hf | hr)
          · exact hyNotFused hf
          · simp [hyw] at hr
        obtain ⟨wy, hcw, hρy⟩ := env.words.word hyu hnotOm
        have hyf : y < s0.fresh :=
          Nat.lt_of_lt_of_le (env.words.dom hyu) (Nat.le_trans hsup hle)
        have himm : R0.immVar source.fn y = true → ImmVal u := fun h =>
          env.imm y u (himmT y ▸ h) hyu
        rcases lib_projCells_succ_star hLS targetLookup hlib held hpr hsucc hC2 hl0 ho0 hρy hcw
            hyf hn himm inv callers with ⟨uw, ρj, hstar, hx, hkeep, hpl', hvw⟩ | hfail
        · rw [hpl] at hpl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
          subst hext
          exact .inl ⟨uw, ρj, hstar, hx, hkeep, ext_refsIn_lit ext n ▸ SlowStep.refl inv, hvw⟩
        · exact .inr hfail
      · subst hext
        exact .inl ⟨fieldW, target.env.insert d fieldW,
          projCells_field_star targetLookup held hpr hne hC2 ho0 hy hload, by simp,
          fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd), SlowStep.refl inv, hvw⟩
    rcases hB with ⟨w, s2, hwx, hpr, htail'⟩ | ⟨hwx, hcode⟩
    rotate_left
    · rcases core x state st₁ hcode nextExt labeled opened rfl rfl (Nat.le_refl _) with
        ⟨uw, ρj, hstar, hx, hkeep, hss, hcw⟩ | hfail
      · exact .inl (finish ρj mem addresses bump slots lists 0 hstar hss (fun _ => ⟨uw, hcw, hx⟩)
          (fun w hw => by rw [hwx] at hw; cases hw) hkeep)
      · rw [fn, label, pos]; exact .inr hfail
    · have hmt : Mono (rawDstTail w x state.fresh) := by
        unfold rawDstTail assign
        exact Mono.bind' (mono_untagW w _) fun _ => Mono.emit' _
      obtain ⟨_, hl4, ho4⟩ := Mono.freshReg' (rfl : freshReg.run state = _) labeled opened
      obtain ⟨hg2, hl2, ho2⟩ := (MF.projCells' source.fn R state.fresh y c i).mono hpr hl4 ho4
      have hCt : Ext chunk s2 := (hmt htail' hl2 ho2).1.ext nextExt
      rcases core state.fresh _ s2 hpr hCt hl4 ho4 rfl rfl (Nat.le_succ _) with
        ⟨uw, ρj, hstar, hx, hkeep, hss, hcw⟩ | hfail
      · obtain ⟨m, rfl, hm, -⟩ := hfit w hwx
        have hrep : NatRep mem m uw := cellWord_natRep hcw
        obtain ⟨ρl', hstar3, hxr, hkeep3⟩ := rawDst_tail_star (ctx := ctx) (rest := callers)
          targetLookup held htail' nextExt hl2 ho2
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hg2.fresh) hx hrep hm
        exact .inl (finish ρl' mem addresses bump slots lists _ (hstar.trans hstar3) hss
          (fun hom => absurd (omitW_of_raw hwx) hom)
          (fun w' hw' => by rw [hwx] at hw'; cases hw'; exact ⟨_, hxr, hm, rfl⟩)
          (fun z hz hzx => by
            rw [hkeep3 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz) hg2.fresh) hzx,
              hkeep z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)]))
      · rw [fn, label, pos]; exact .inr hfail

/-! ## Library fused `case` step (`CellsCursor.fused_step_lib`) -/

private theorem lib_fused_key {T : Tables} {H : Own.Heap true} {op : Lam.Prim} {va vb v : Own.RVal}
    {H' : Own.Heap true} {na nb : Nat} {r : Bool}
    (hT : Own.Plain.evalPrim (ownTables T) H op [va, vb] = .ok (v, H'))
    (hns : Own.Plain.natArgsIn H [va, vb] = some [na, nb])
    (hsem : op.sem [na, nb] = some (.bool r))
    {key : Key.CtorKey} {fs : List Own.RVal} (hctor : v.asCtor T.known H = some (key, fs)) :
    (if r then T.known.boolTrue else T.known.boolFalse) = some key := by
  simp only [Own.Plain.evalPrim, hns, hsem] at hT
  have hknown : (ownTables T).known = T.known := rfl
  rw [hknown] at hT
  generalize hko : (if r then T.known.boolTrue else T.known.boolFalse) = ko at hT ⊢
  cases ko with
  | none => cases hT
  | some c =>
    simp only [Own.ctor0Of] at hT
    cases hk : Fir.CtorInfo.ofKey (ownTables T).ctors c with
    | none => simp [hk, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hT
    | some info =>
      simp only [hk] at hT
      split at hT
      · simp only [Sem.Result.ofOption, Sem.Result.map] at hT
        obtain ⟨rfl, -⟩ := hT
        have h0 : (Own.RVal.ctor0 info).asCtor T.known H = some (info.key, []) := rfl
        rw [h0] at hctor; cases hctor; rw [ofKey_key hk]
      · simp [Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hT

private theorem lib_evalArgs_two {ρ : Own.Env} {H : Own.Heap true} {a b : Fir.Arg}
    {va vb : Own.RVal} {ns : List Nat} (hvs : Own.evalArgs ρ [a, b] = some [va, vb])
    (hns : Own.Plain.natArgsIn H [va, vb] = some ns) :
    ∃ na nb, ns = [na, nb] ∧ Own.evalArg ρ a = some va ∧ Own.evalArg ρ b = some vb ∧
      va.natIn H = some na ∧ vb.natIn H = some nb := by
  simp only [Own.evalArgs] at hvs
  cases ha : Own.evalArg ρ a with
  | none => simp [ha] at hvs
  | some va' =>
    cases hb : Own.evalArg ρ b with
    | none => simp [ha, hb] at hvs
    | some vb' =>
      simp only [ha, hb, Option.some.injEq, List.cons.injEq, and_true] at hvs
      obtain ⟨rfl, rfl⟩ := hvs
      cases hna : va'.natIn H with
      | none => simp [Own.Plain.natArgsIn, hna] at hns
      | some na =>
        cases hnb : vb'.natIn H with
        | none => simp [Own.Plain.natArgsIn, hna, hnb] at hns
        | some nb =>
          simp only [Own.Plain.natArgsIn, hna, hnb, Option.some.injEq] at hns
          exact ⟨na, nb, hns.symm, rfl, rfl, rfl, rfl⟩

private theorem lib_rawCompare_false_var {R : Rt.NatCells.CellTables} {f : Fir.FunId}
    {a b : Fir.Arg} (h : R.rawCompare f a b = false) :
    ∀ y, (a = .var y ∨ b = .var y) → R.varWidth f y = none := by
  rintro y (rfl | rfl) <;>
  · simp only [Rt.NatCells.CellTables.rawCompare, Rt.NatCells.compareReadsRaw,
      Bool.or_eq_false_iff] at h
    cases hw : R.varWidth f y with
    | none => rfl
    | some w => simp [hw] at h

private theorem lib_toTaggedCells_some {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg}
    {st st' : St} {o : Option Lir.Arg} (h : (Rt.NatCells.toTagged f R a).run st = .ok (o, st'))
    (hw : ∀ y, a = .var y → R.varWidth f y = none) (hne : a ≠ .erased)
    (hstr : ∀ s, a ≠ .lit (.str s)) : ∃ la, o = some la := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toTagged, LowerRaw.toTagged, hw y rfl, StateT.run, pure,
      StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨_, h.1.symm⟩
  | lit l =>
    cases l with
    | nat k =>
      simp only [Rt.NatCells.toTagged] at h
      exact ⟨_, (Cfg.Rc.NatCells.natLitCells_ok h).2.1⟩
    | str s => exact absurd rfl (hstr s)
  | erased => exact absurd rfl hne

private theorem lib_coerceArgs_two_shape {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {a b : Fir.Arg} {st st' : St} {las : List Lir.Arg}
    (h : (Rt.NatCells.coerceArgs f R ws [a, b]).run st = .ok (some las, st')) :
    ∃ la lb, las = [la, lb] := by
  simp only [Rt.NatCells.coerceArgs] at h
  obtain ⟨oa, s1, -, h2⟩ := run_bind h
  cases oa with
  | none => simp [StateT.run, pure, StateT.pure, Except.pure] at h2
  | some la =>
    obtain ⟨o', s', h3, h4⟩ := run_bind h2
    obtain ⟨ob, s'', -, h6⟩ := run_bind h3
    cases ob with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h6
      obtain ⟨rfl, rfl⟩ := h6
      simp [StateT.run, pure, StateT.pure, Except.pure] at h4
    | some lb =>
      obtain ⟨o'', s''', h7, h8⟩ := run_bind h6
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h7 h8 h4
      obtain ⟨rfl, rfl⟩ := h7
      obtain ⟨rfl, rfl⟩ := h8
      obtain ⟨h4a, rfl⟩ := h4
      exact ⟨la, lb, by simp_all⟩

private theorem lib_coerceTagged_two_some {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {a b : Fir.Arg} {st st' : St} {o : Option (List Lir.Arg)}
    (h : (Rt.NatCells.coerceArgs f R [none, none] [a, b]).run st = .ok (o, st'))
    (ha : ∀ {s s' oa}, (Rt.NatCells.toTagged f R a).run s = .ok (oa, s') → ∃ la, oa = some la)
    (hb : ∀ {s s' ob}, (Rt.NatCells.toTagged f R b).run s = .ok (ob, s') → ∃ lb, ob = some lb) :
    ∃ las, o = some las := by
  simp only [Rt.NatCells.coerceArgs, Rt.NatCells.coerceAt, List.headD, List.tail] at h
  obtain ⟨oa, s1, h1, h2⟩ := run_bind h
  obtain ⟨la, rfl⟩ := ha h1
  obtain ⟨o', s', h3, h4⟩ := run_bind h2
  obtain ⟨ob, s'', h5, h6⟩ := run_bind h3
  obtain ⟨lb, rfl⟩ := hb h5
  obtain ⟨o'', s''', h7, h8⟩ := run_bind h6
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h7 h8 h4
  obtain ⟨rfl, rfl⟩ := h7
  obtain ⟨rfl, rfl⟩ := h8
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨_, rfl⟩

private theorem lib_selectEdge_mem {key : Key.CtorKey} {d : Option Cfg.Edge} {e : Cfg.Edge} :
    ∀ {l : List (Key.CtorKey × Cfg.Edge)}, Cfg.selectEdge key l d = some e →
      (∃ k, (k, e) ∈ l) ∨ d = some e
  | [], h => .inr h
  | (k, e') :: tl, h => by
    simp only [Cfg.selectEdge] at h
    split at h
    · cases h; exact .inl ⟨k, by simp⟩
    · rcases lib_selectEdge_mem h with ⟨k', hk'⟩ | hde
      · exact .inl ⟨k', List.mem_cons_of_mem _ hk'⟩
      · exact .inr hde

private theorem lib_compareOp_of {op : Lam.Prim} {c : Lir.Cond}
    (hc : Rt.Lower.compareOf op = some c) : Rt.NatCells.compareOp c = op := by
  rcases compareOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem lib_complete_nil_fused
    {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program} {C : List PBlock}
    {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat}
    {source : Cfg.Frame} {off : Nat} {e : Cfg.Edge} {targetBlock : Cfg.Block}
    {pe : PEdge} {le : Lir.Edge} {mem : X86.Memory} {ctx : Word} {callers : List Lir.Frame}
    {ρl ρl' : Lir.Env} {s : Lir.State} {W : WordDefs.WordDefs} {addresses : AddressMap}
    {bound : Nat}
    (lookup : P.fun? source.fn = some fd) (targetLookup : lp.funcs[source.fn]? = some function)
    (layout : LoweredCells R source.fn fd function starts)
    (start : ∃ eoff, starts.get? source.blk = some eoff ∧ eoff ≤ off)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (hargs : e.args = []) (htpNil : targetBlock.params = [])
    (hok : EdgeOk C source.fn R.base e pe) (hback : e.back = decide (e.target ≤ source.blk))
    (hres : resolveEdge source.fn off starts pe = .ok le)
    (hreach : ReachesEdge lp source.fn function mem ctx callers off s le ρl')
    (hkeep : ∀ y < bound, ρl'[y]? = ρl[y]?)
    (env : CellsEnvRel R W fd addresses bound source ρl) :
    ∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) s cost (Lir.atState mem ctx source.fn offset 0 targetEnv callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv := by
  have hnoLoop : ¬ LoopGuardAt fd function targetBlock starts := by
    intro ⟨_, _, _, _, _, _, _, gp, _, _, _, _, _, hgpLen, hgpPfx, _, _, _⟩
    rw [htpNil] at hgpLen
    simp only [List.length_nil] at hgpLen
    omega
  obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  rcases layout.head targetBlockLookup hot with ⟨tb, htb, htp⟩ | hloop
  · have htbParams : tb.params = [] := by
      rw [htp]; unfold headParams; simp [htpNil]
    have hpe : pe = ⟨.blk e.target, []⟩ := by
      rcases hok with ⟨las, hop, hpe⟩ | ⟨l, hop, _, _⟩
      · rw [hargs] at hop
        simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hop
        subst hop; exact hpe
      · rw [hargs] at hop
        simp [Lower.operandsAt, pure, Except.pure] at hop
    subst hpe
    simp only [resolveEdge, resolveTgt, hot, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hres
    subst hres
    obtain ⟨c0, L, pos, hlow, hstar, hstep⟩ := hreach
    have h1 := hstep [] tb ρl' rfl htb (by simp [htbParams, Lir.bindParams])
    have env' : CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env } ρl' :=
      ⟨env.words.agree hkeep, env.raws.agree fun hl _ => hkeep _ (env.words.dom hl), env.imm,
        env.wl⟩
    refine ⟨c0 + (decide (ot ≤ L)).toNat, ρl', ot, ?_, hstar.trans (Lir.star_of_step h1),
      CellsCursor.head lookup targetLookup layout targetBlockLookup hot (fun _ => hnoLoop)
        source.env ρl', env'⟩
    cases hb : e.back with
    | false => simp
    | true =>
      rw [hb] at hback
      have hle : e.target ≤ source.blk := of_decide_eq_true hback.symm
      obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
      have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
      simp only [Bool.toNat_true]
      rw [decide_eq_true (by omega)]; simp
  · exact absurd hloop.2.2.1 hnoLoop

/-- `CellsCursor.fused_step` for library functions (`libraryTables R0`): when `fusedTested = true`,
the tagged operands are tag-tested to `failHere` (`FailsHeap lp` on a cell operand) before
`fusedSwitchRaw`. -/
theorem CellsCursor.fused_step_lib {R0 : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp' lp : Lir.Program} {lib : Nat → Bool} (hLS : LibStopped lp' lp lib)
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    {block targetBlock : Cfg.Block} (hlib : lib source.fn = true)
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor (libraryTables R0) P lp' source target)
    (empty : source.rest = []) {x : Nat} {alts : List (Key.CtorKey × Cfg.Edge)}
    {d : Option Cfg.Edge} (hterm : block.term = .switch x alts d)
    (haltsNil : ∀ ke ∈ alts, ke.2.args = []) (hdNil : ∀ e, d = some e → e.args = [])
    {init : List Cfg.Instr} {c : Lir.Cond} {a a' : Fir.Arg}
    (hf : fusable R0.base (useCounts fd) block = some (init, c, a, a'))
    (himmT : ∀ y, R0.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R0.varWidth source.fn) fd R0.wrapSizeId).contains y)
    {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel (libraryTables R0) W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    {ok : Own.Body → Prop} {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {context base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (done : FusedDoneCells (libraryTables R0) fd block H source)
    {v : Own.RVal} {key : Key.CtorKey} {fields : List Own.RVal} {e : Cfg.Edge}
    (hval : source.env.get? x = some v)
    (hctor : v.asCtor R0.base.known H = some (key, fields))
    (hsel : Cfg.selectEdge key alts d = some e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    (htpNil : targetBlock.params = [])
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost targetEnv offset,
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp') { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
      CellsCursor (libraryTables R0) P lp'
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
      CellsEnvRel (libraryTables R0) W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
        targetEnv) ∨
    FailsHeap lp { mem, ctx := context, stack := target :: callers } := by
  let R := libraryTables R0
  have hnotBoth : (Rt.NatCells.fusedTested source.fn R c a a' &&
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = false := by
    simp [R, libraryTables]
  by_cases hft : Rt.NatCells.fusedTested source.fn R c a a' = false
  · exact .inl (CellsCursor.fused_step lookup blockLookup cursor empty hf hnotBoth
      (fun h => by rw [hft] at h; cases h) hterm haltsNil hdNil himmT env supply inv done hval
      hctor hsel targetBlockLookup htpNil running callers)
  · have hftTrue : Rt.NatCells.fusedTested source.fn R c a a' = true := by
      cases h : Rt.NatCells.fusedTested source.fn R c a a' with
      | true => rfl
      | false => exact absurd h hft
    have hraw : R.rawCompare source.fn a a' = false := by
      simp only [Rt.NatCells.fusedTested, Bool.and_eq_true, Bool.not_eq_true'] at hftTrue
      exact hftTrue.1
    obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
      otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened,
      fresh, _, fn, label, pos⟩ := cursor
    rw [lookup] at sourceLookup; cases sourceLookup
    rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
    rw [empty] at lowering
    have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
    have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
        Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
          callers := by
      cases target; simp_all [Lir.atState]
    rw [hstEq]
    have haltsOk : ∀ ke ∈ alts, ke.2.args = [] ∧ ke.2.back = decide (ke.2.target ≤ source.blk) :=
      fun ke hke => ⟨haltsNil ke hke,
        layout.edges blockLookup (by rw [hterm]; simp [Cfg.Term.edges]; left; exact ⟨ke.1, hke⟩)⟩
    have hdOk : ∀ e', d = some e' → e'.args = [] ∧ e'.back = decide (e'.target ≤ source.blk) :=
      fun e' he' => ⟨hdNil e' he',
        layout.edges blockLookup (by rw [hterm, he']; simp [Cfg.Term.edges])⟩
    have heOk : e.args = [] ∧ e.back = decide (e.target ≤ source.blk) := by
      rcases lib_selectEdge_mem hsel with ⟨k, hk⟩ | hde
      · exact haltsOk (k, e) hk
      · exact hdOk e hde
    have finish : ∀ pe le ρl', EdgeOk chunk source.fn R.base e pe →
        resolveEdge source.fn off starts pe = .ok le →
        ReachesEdge lp' source.fn function mem context callers off
          (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env callers)
          le ρl' →
        (∀ y < bound, ρl'[y]? = target.env[y]?) →
        ∃ cost targetEnv offset,
          e.back.toNat ≤ cost ∧
          Sem.Star (Lir.semStep lp')
            (Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
              callers) cost
            (Lir.atState mem context source.fn offset 0 targetEnv callers) ∧
          CellsCursor R P lp'
            { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
            { fn := source.fn, label := offset, pos := 0, env := targetEnv } ∧
          CellsEnvRel R W fd addresses bound
            { fn := source.fn, blk := e.target, rest := targetBlock.body, env := source.env }
            targetEnv :=
      fun pe le ρl' hok hres hreach hkeep => lib_complete_nil_fused lookup targetLookup layout
        start targetBlockLookup heOk.1 htpNil hok heOk.2 hres hreach hkeep env
    have hf' : fusable (libraryTables R0).base (useCounts fd) block = some (init, c, a, a') := hf
    have hnotBoth' : (Rt.NatCells.fusedTested source.fn (libraryTables R0) c a a' &&
        ((libraryTables R0).slow.entry (Rt.NatCells.compareOp c)).isSome) = false := hnotBoth
    unfold restActCells at lowering
    simp only [hf', hnotBoth', Bool.false_eq_true, ↓reduceIte, List.dropLast_nil,
      Rt.NatCells.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind,
      Except.pure] at lowering
    obtain ⟨x0, op, alts0, d0, hbody, hcmp, hterm0, _, _⟩ := fusable_some hf
    obtain ⟨x1, op1, va, vb, v1, H', hbody1, hevs, hprim, hx1, _⟩ := done init c a a' hf empty
    rw [hbody] at hbody1
    simp only [List.append_cancel_left_eq, List.cons.injEq, Cfg.Instr.bind.injEq,
      Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at hbody1
    obtain ⟨rfl, rfl⟩ := hbody1
    rw [hterm] at hterm0
    simp only [Cfg.Term.switch.injEq] at hterm0
    obtain ⟨rfl, -, -⟩ := hterm0
    have hv1 : v1 = v := Option.some.inj (hx1.symm.trans hval)
    subst hv1
    have hlive : ∀ arg ∈ [a, a'], LiveArg (Fused R.base fd) arg :=
      liveArgs_of (instr_live (T := R.base) blockLookup hbody.symm)
    cases hns : Own.Plain.natArgsIn H [va, vb] with
    | none => simp [Own.Plain.evalPrim, hns] at hprim
    | some ns =>
    obtain ⟨na, nb, rfl, hva, hvb, hna, hnb⟩ := lib_evalArgs_two hevs hns
    have hneE : ∀ {arg : Fir.Arg} {u : Own.RVal} {n : Nat}, Own.evalArg source.env arg = some u →
        u.natIn H = some n → arg ≠ .erased := by
      rintro arg u n hu hn rfl
      simp only [Own.evalArg, Option.some.injEq] at hu; subst hu; simp [Own.RVal.natIn] at hn
    have hae : a ≠ .erased := hneE hva hna
    have hbe : a' ≠ .erased := hneE hvb hnb
    have hkeyOf : ∀ r, op.sem [na, nb] = some (.bool r) →
        (if r then R.base.known.boolTrue else R.base.known.boolFalse) = some key :=
      fun r hsem => lib_fused_key hprim hns hsem hctor
    have hraw' : (libraryTables R0).rawCompare source.fn a a' = false := hraw
    unfold Rt.NatCells.fusedEndRaw at lowering
    simp only [hraw', hterm, Bool.false_eq_true, ↓reduceIte] at lowering
    obtain ⟨_, stMid, hwca, hpure⟩ := run_bind lowering
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hpure
    obtain ⟨-, rfl⟩ := hpure
    have htag := lib_rawCompare_false_var hraw
    have hstr : ∀ {arg : Fir.Arg} {u : Own.RVal} {n : Nat}, Own.evalArg source.env arg = some u →
        u.natIn H = some n → ∀ s, arg ≠ .lit (.str s) := by
      rintro arg u n hu hn s rfl
      simp only [Own.evalArg, Option.some.injEq] at hu; subst hu; simp [Own.RVal.natIn] at hn
    have hsomeA : ∀ {s s' oa}, (Rt.NatCells.toTagged source.fn R a).run s = .ok (oa, s') →
        ∃ la, oa = some la := fun h => lib_toTaggedCells_some h (fun y hy => htag y (.inl hy))
          hae (hstr hva hna)
    have hsomeB : ∀ {s s' ob}, (Rt.NatCells.toTagged source.fn R a').run s = .ok (ob, s') →
        ∃ lb, ob = some lb := fun h => lib_toTaggedCells_some h (fun y hy => htag y (.inr hy))
          hbe (hstr hvb hnb)
    rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
    · obtain ⟨la, lb, rfl⟩ := lib_coerceArgs_two_shape hco
      have hk' : (do
          libTagGuard (Rt.NatCells.untested (Rt.NatCells.compareOp c) [la, lb]
            [R.known source.fn a, R.known source.fn a'])
          Rt.NatCells.fusedSwitchRaw source.fn R source.blk c la lb alts d).run st₁ =
          .ok ((), stMid) := by
        simp only [Bool.not_false, ↓reduceIte] at hk
        cases hts : (Rt.NatCells.untested (Rt.NatCells.compareOp c) [la, lb]
            [(libraryTables R0).known source.fn a,
             (libraryTables R0).known source.fn a']).isEmpty with
        | true =>
          simp only [hts, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk
          simpa only [R, libTagGuard, hts, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            pure_bind] using hk
        | false =>
          simp only [hts, Bool.not_false, ↓reduceIte] at hk
          simpa only [R, libTagGuard, hts, Bool.not_false, ↓reduceIte, bind_assoc] using hk
      obtain ⟨⟨⟩, st₂, hguard, hsw⟩ := run_bind hk'
      obtain ⟨hg1, hl1, ho1⟩ := mono_coerceArgs_cells source.fn R _ _ hco labeled opened
      obtain ⟨hg2, hl2, ho2⟩ := mono_libTagGuard _ hguard hl1 ho1
      have hC2 : Ext chunk st₂ := (mono_fusedSwitchCells hsw hl2 ho2).ext extension
      have hC1 : Ext chunk st₁ := hg2.ext hC2
      obtain ⟨ρ1, hstar1, hkeep1, hrel, hreads⟩ := coerceTagged_star (ctx := context)
        (rest := callers) targetLookup held (by simp) hco hC1 labeled opened hsup env.words
        env.raws hlive hevs hns (by
          intro y u hy hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with h | h
          · cases (htag y (.inl h.symm)).symm.trans hw
          · cases (htag y (.inr h.symm)).symm.trans hw)
      obtain ⟨-, hkz⟩ := coerceArgs_known env.raws env.imm himmT (by simp) hco hevs hns
      have hrep := slowArg_natRep inv hrel hns
      have hka : KnownArgs [la, lb] [R.known source.fn a, R.known source.fn a'] [na, nb] :=
        knownArgs_of_zip (by simp) hkz
      obtain ⟨tws, htsw⟩ :=
        untested_eval (op := Rt.NatCells.compareOp c)
          (known := [R.known source.fn a, R.known source.fn a']) hrep
      have htsr : ∀ z ∈ Rt.NatCells.untested (Rt.NatCells.compareOp c) [la, lb]
          [R.known source.fn a, R.known source.fn a'], ArgReads st₁.fresh z :=
        fun z hz => hreads z (mem_untested hz)
      rcases lib_tagTest_failHere_star hLS targetLookup hlib held hguard hC2 hl1 ho1 htsr htsw with
        ⟨ρ2, hkeep2, hall, hstar2⟩ | hfail
      · have hcmpOp : Rt.NatCells.compareOp c = op := lib_compareOp_of hcmp
        rw [hcmpOp] at htsw
        have hsemW : ∃ wa wb, la.eval ρ2 = some wa ∧ lb.eval ρ2 = some wb ∧
            op.sem [na, nb] = some (.bool (c.holds .w64 wa wb)) := by
          by_cases hbeq : op = .natBeq
          · subst hbeq
            have hce : c = .eq := by simp [compareOf] at hcmp; exact hcmp.symm
            subst hce
            obtain ⟨hrep2, k, hkMem, hsmall⟩ :=
              untested_beq_pre (by simp) hreads hrep hka htsw hall ρ2 hkeep2
            match hrep2 with
            | .cons ⟨wa, hla, hra⟩ (.cons ⟨wb, hlb, hrb⟩ .nil) =>
              have hs : na < 2 ^ 63 ∨ nb < 2 ^ 63 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hkMem
                rcases hkMem with rfl | rfl
                · exact .inl hsmall
                · exact .inr hsmall
              have hiff := beq_word_iff hra hrb hs
              refine ⟨wa, wb, hla, hlb, ?_⟩
              simp only [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2, Lir.holds_eq]
              by_cases heq : na = nb
              · simp [heq, hiff.2 heq]
              · simp [heq, mt hiff.1 heq]
          · have himm2 := untested_imm_pre hbeq hreads hrep hka htsw hall ρ2 hkeep2
            match himm2 with
            | .cons ⟨hna', hla⟩ (.cons ⟨hnb', hlb⟩ .nil) =>
              exact ⟨_, _, hla, hlb, cmp_sem hcmp (natWord_of_lt hna') (natWord_of_lt hnb')⟩
        obtain ⟨wa, wb, hla, hlb, hsem⟩ := hsemW
        rw [fusedSwitchCells_nil_eq haltsOk hdOk] at hsw
        obtain ⟨pe, le, hok, -, hres, hreach⟩ := fused_sim (mem := mem) (ctx := context)
          (rest := callers) targetLookup held hsw hl2 ho2 (Grows.refl _) extension hla hlb
          (hkeyOf _ hsem) hsel
        exact .inl (finish pe le ρ2 hok hres
          (ReachesEdge.pre (hstar1.trans hstar2) (Nat.le_add_right _ _) hreach)
          (fun y hy => by
            have hy0 := Nat.lt_of_lt_of_le hy hsup
            rw [hkeep2 y (Nat.lt_of_lt_of_le hy0 hg1.fresh), hkeep1 y hy0]))
      · exact .inr (FailsHeap.prefix (Star.libStopped hLS hstar1) hfail)
    · obtain ⟨las, hlas⟩ := lib_coerceTagged_two_some hco hsomeA hsomeB
      cases hlas

end IxCC.Cfg.Rc.Proof.Array.Cells
