import IxCC.Cfg.Rc.Proof.Array.CellsGuarded

/-! # Fast leaves of the tag-tested primitives (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Instances of `FastLeaf` for the fast leaves `Rt.NatCells.primCells` and `Rt.NatCells.projCells`
hand to `Rt.NatCells.guarded`. A leaf is named by an equation `fast (some slow) r = …` with the
code as the lowering emits it, so that the dispatch on the primitive discharges it by `rfl`.

`Rt.NatCells.overflowTo slow m` sends the `fail natOverflow` blocks `m` places to `slow`; when `m`
places no block it is `m` itself (`overflowTo_run_same`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## `overflowTo` around code that places no block -/

theorem overflowTo_run_same {slow : Nat} {m : M Unit} {s s1 : St} (h : m.run s = .ok ((), s1))
    (hn : s1.next = s.next) : (Rt.NatCells.overflowTo slow m).run s = .ok ((), s1) := by
  have h' : m s = .ok ((), s1) := h
  simp only [Rt.NatCells.overflowTo, StateT.run, bind, StateT.bind, get, getThe, MonadState.get,
    MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, h', hn, Nat.sub_self,
    List.range'_zero, List.foldl_nil]
  rw [← hn]

/-! ## The `natSucc` peel -/

/-- **The peel's fast leaf** (`Lower.proj` of the successor's field of an immediate, `y - 2`): on
the immediate of a successor `k + 1` it leaves the immediate of `k`, `natPred`'s natural, and never
reaches the slow block. -/
theorem fastLeaf_peel {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {y : VReg} {c : Key.CtorKey} {i : Nat} (hsucc : T.known.natSucc = some c) :
    FastLeaf lp ctx fn off C .natPred [.v y] (fun ns => ∃ k, ns = [k + 1])
      (fun _ r => proj f T r y c i) := by
  intro slow r
  by_cases hi : i = 0
  · subst hi
    have hp : proj f T r y c 0 = assign r (.bin .sub .w64 (.v y) (.imm 2)) := by
      simp [Lower.proj, hsucc]
    simp only [hp]
    refine ⟨Mono.emit' _, Fwd.emit' _,
      fun s s' hrun hC _ ho _ _ _ ρl mem rest ns hargs hpre => ?_⟩
    rw [assign_run] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    obtain ⟨k, rfl⟩ := hpre
    match hargs with
    | .cons ⟨hk, hy⟩ .nil =>
      have hw : natWord (k + 1) = some (UInt64.ofNat (2 * (k + 1) + 1)) := natWord_of_lt hk
      have hpw := natPred_word hw
      have hne : UInt64.ofNat (2 * (k + 1) + 1) ≠ 1 := by
        intro h
        have h2 := natWord_toNat hw
        rw [h] at h2
        simp at h2
      rw [ite_eq_right hne, Nat.add_sub_cancel, natWord_of_lt (by omega : k < 2 ^ 63)] at hpw
      have hres : UInt64.ofNat (2 * (k + 1) + 1) - 2 = UInt64.ofNat (2 * k + 1) :=
        (Option.some.inj hpw).symm
      have hx : Lir.execList ρl mem ctx [.assign r (.bin .sub .w64 (.v y) (.imm 2))] =
          some (ρl.insert r (UInt64.ofNat (2 * k + 1)), mem) := by
        simp only [lir_eval, Lir.BinOp.eval, truncate_w64, hy, hres]
      refine ⟨ρl.insert r (UInt64.ofNat (2 * k + 1)), 0,
        fun z _ hzr => Lir.env_insert_ne _ _ (Ne.symm hzr), .inl ⟨k, ?_, by omega, by simp, ?_⟩⟩
      · simp [Lam.Prim.sem, Src.PrimOp.eval2]
      · exact straight_star (ss := [.assign r (.bin .sub .w64 (.v y) (.imm 2))]) (f' := s.fresh)
          hF hH hC ho (by simp [Lir.Stmt.isCall]) hx
  · have hp : proj f T r y c i = throw (.form f "a projection past the Nat successor's field") := by
      simp [Lower.proj, hsucc, hi]
    simp only [hp]
    have hfail : ∀ s : St, ∀ u s', ¬ (throw (.form f "a projection past the Nat successor's field") :
        M Unit).run s = .ok (u, s') := by
      intro s u s' h
      cases h
    exact ⟨fun s u s' h => absurd h (hfail s u s'), fun s u s' h => absurd h (hfail s u s'),
      fun s s' h => absurd h (hfail s () s')⟩

/-! ## `natSub` -/

/-- The statements of `Lower.primitive`'s `natSub` into `r`, with temporaries from `t`: the
difference of the words, made odd, or `1` when the first word is below the second. -/
def subStmts (t r : VReg) (a b : Lir.Arg) : List Lir.Stmt :=
  [.assign t (.bin .sub .w64 a b), .assign (t + 1) (.bin .or .w64 (.v t) (.imm 1)),
   .assign r (.select .ult .w64 a b (.imm 1) (.v (t + 1)))]

theorem sub_run (f : Fir.FunId) (T : Tables) (r : VReg) (a b : Lir.Arg) (s : St) :
    (primitive f T r .natSub [a, b]).run s =
      .ok ((), { s with acc := (subStmts s.fresh r a b).reverse ++ s.acc,
                        fresh := s.fresh + 1 + 1 }) := rfl

/-- **`natSub`'s fast leaf** (`Lower.primitive`, under `overflowTo`, which changes nothing since
it places no block): on immediates it leaves the immediate of the truncated difference. -/
theorem fastLeaf_natSub {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natSub [a, b])) :
    FastLeaf lp ctx fn off C .natSub [a, b] (fun _ => True) fast := by
  intro slow r
  rw [hfast slow r]
  have hrun : ∀ s : St, (Rt.NatCells.overflowTo slow (primitive f T r .natSub [a, b])).run s =
      .ok ((), { s with acc := (subStmts s.fresh r a b).reverse ++ s.acc,
                        fresh := s.fresh + 1 + 1 }) :=
    fun s => overflowTo_run_same (sub_run f T r a b s) rfl
  have hle : ∀ n : Nat, n ≤ n + 1 + 1 := fun n => Nat.le_add_right_of_le (Nat.le_add_right _ _)
  refine ⟨fun s u s' h hl ho => ?_, fun s u s' h hl => ?_,
    fun s s' h hC _ ho hr _ hreads ρl mem rest ns hargs _ => ?_⟩
  · rw [hrun] at h
    cases h
    exact ⟨grows_acc _ _ (hle _), labels_acc _ _ hl, open_acc _ _ ho⟩
  · rw [hrun] at h
    cases h
    exact ⟨⟨hl.cur, hl.done⟩, Nat.le_refl _, hle _, .inl rfl, fun _ _ _ => rfl⟩
  · rw [hrun] at h
    cases h
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      have hra : ArgReads s.fresh a := hreads a (by simp)
      have hrb : ArgReads s.fresh b := hreads b (by simp)
      have hwa : natWord p = some (UInt64.ofNat (2 * p + 1)) := natWord_of_lt hp
      have hwb : natWord q = some (UInt64.ofNat (2 * q + 1)) := natWord_of_lt hq
      have hlt : p - q < 2 ^ 63 := by omega
      have hres := (natSub_word hwa hwb).symm.trans (natWord_of_lt hlt)
      have hres' := Option.some.inj hres
      have hx : Lir.execList ρl mem ctx (subStmts s.fresh r a b) =
          some (((ρl.insert s.fresh (UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1))).insert
            (s.fresh + 1) ((UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1)) ||| 1)).insert r
            (if UInt64.ofNat (2 * p + 1) < UInt64.ofNat (2 * q + 1) then 1
              else (UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1)) ||| 1), mem) := by
        simp only [subStmts, lir_eval, ha, hb, arg_eval_temp hra (t := s.fresh) (Nat.le_refl _),
          arg_eval_temp hrb (t := s.fresh) (Nat.le_refl _),
          arg_eval_temp hra (t := s.fresh + 1) (Nat.le_succ _),
          arg_eval_temp hrb (t := s.fresh + 1) (Nat.le_succ _), ↓reduceIte]
      refine ⟨((ρl.insert s.fresh (UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1))).insert
          (s.fresh + 1) ((UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1)) ||| 1)).insert r
          (if UInt64.ofNat (2 * p + 1) < UInt64.ofNat (2 * q + 1) then 1
            else (UInt64.ofNat (2 * p + 1) - UInt64.ofNat (2 * q + 1)) ||| 1), 0,
        fun z hz hzr => ?_, .inl ⟨p - q, ?_, hlt, by rw [← hres']; simp, ?_⟩⟩
      · rw [Lir.env_insert_ne _ _ (Ne.symm hzr),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_succ_of_lt hz)),
          Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)]
      · simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]
      · exact straight_star (ss := subStmts s.fresh r a b) (f' := s.fresh + 1 + 1)
          hF hH hC ho (by simp [subStmts, Lir.Stmt.isCall]) hx

end IxCC.Cfg.Rc.Proof.Array.Cells
