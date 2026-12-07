import IxCC.Rt.BigNat.LowerRepBigPrimProof
import IxCC.Rt.Proof.OpsDiv
import IxCC.Rt.Proof.Mono

/-! # Phase 4 Rep-Aware Lowering (`lowerRepBig`) `SafeM` & Operand Refinement
(`IxCC.Rt.BigNat.LowerRepBigOpProof`)

Builds directly on `IxCC.Rt.BigNat.LowerRepBigPrimProof` to prove:
1. **Composable `SafeM` Monotonicity (`Grows` / `Labels` / `Open`)** for all `LowerBig` builders.
2. **Full Operand Simulations**: `operandBig_safe_sim`, `operandRaw64Big_full_sim`,
   `operandsRaw64Big_full_sim`, `operandNatValBig_full_sim`, `operandsNatValBig_full_sim`,
   `operandAtRepBig_full_sim`, `operandsAtRepsBig_full_sim`, `operandNarrowRepBig_full_sim`,
   `operandsNarrowRepBig_full_sim`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Rt.Proof.LowerRep (BoxedAt ObjWordRep PrimCoreRaw wordRaw64_core)
open IxCC.Rt.Rc.Array
open IxCC.Src (NatMap Width WordOp)
open IxCC.X86 (Memory)
open IxCC.X86.ELFRodata

/-! ## Section 1: Composable `SafeM` Monotonicity (`Grows` / `Labels` / `Open`) -/

/-- A `Lower.M` action preserves `Labels` and `Open`, and grows the chunk state monotonically. -/
def SafeM {α : Type} (act : M α) : Prop :=
  ∀ ⦃st st' : St⦄ ⦃a : α⦄, act.run st = .ok (a, st') →
    Labels st → Open st → Grows st st' ∧ Labels st' ∧ Open st'

namespace SafeM

theorem of_pure {α : Type} (a : α) : SafeM (Pure.pure a : M α) := by
  intro st st' a' hrun hl ho
  simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨_, rfl⟩ := hrun
  exact ⟨Grows.refl st, hl, ho⟩

theorem throw_act {α : Type} (e : Error) : SafeM (throw e : M α) := by
  intro _ _ _ hrun
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun

theorem of_bind {α β : Type} {act : M α} {k : α → M β}
    (h1 : SafeM act) (h2 : ∀ a, SafeM (k a)) : SafeM (act >>= k) := by
  intro st st' b hrun hl ho
  obtain ⟨a, st1, hr1, hr2⟩ := run_bind hrun
  obtain ⟨hg1, hl1, ho1⟩ := h1 hr1 hl ho
  obtain ⟨hg2, hl2, ho2⟩ := h2 a hr2 hl1 ho1
  exact ⟨hg1.trans hg2, hl2, ho2⟩

theorem emit_safe (s : Lir.Stmt) : SafeM (emit s) := by
  intro st st' _ hrun hl ho
  rw [emit_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  refine ⟨⟨Nat.le_refl _, Nat.le_refl _, fun h => h, fun ho' => .inl ⟨rfl, ho', rfl, ?_⟩⟩,
    ⟨hl.cur, hl.done⟩, ho⟩
  exact ⟨[s], by simp⟩

theorem assign_safe (x : VReg) (r : Lir.Rhs) : SafeM (assign x r) :=
  emit_safe (.assign x r)

theorem freshReg_safe : SafeM freshReg := by
  intro st st' _ hrun hl ho
  rw [freshReg_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨_, rfl⟩ := hrun
  exact ⟨⟨Nat.le_refl _, Nat.le_succ _, fun h => h, fun ho' => .inl ⟨rfl, ho', rfl, List.prefix_refl _⟩⟩,
    ⟨hl.cur, hl.done⟩, ho⟩

theorem temp_safe (r : Lir.Rhs) : SafeM (temp r) :=
  of_bind freshReg_safe fun x => of_bind (assign_safe x r) fun _ => of_pure (Lir.Arg.v x)

theorem bin_safe (o : Lir.BinOp) (a b : Lir.Arg) : SafeM (bin o a b) :=
  temp_safe (.bin o .w64 a b)

theorem forM_safe {α : Type} {xs : List α} {f : α → M Unit}
    (hf : ∀ a ∈ xs, SafeM (f a)) : SafeM (xs.forM f) := by
  induction xs with
  | nil => exact of_pure ()
  | cons a rest ih =>
    exact of_bind (hf a (by simp)) fun _ => ih (fun b hb => hf b (by simp [hb]))

/-- Helper: inserting a list of `(key, block)` pairs into `st.done`. -/
def insAll (m : NatMap PBlock) : List (Nat × PBlock) → NatMap PBlock
  | [] => m
  | (k, b) :: rest => (insAll m rest).insert k b

theorem get?_insAll_old {m : NatMap PBlock} {ks : List (Nat × PBlock)} {j : Nat}
    (hne : ∀ p ∈ ks, p.1 ≠ j) : (insAll m ks).get? j = m.get? j := by
  induction ks with
  | nil => rfl
  | cons p rest ih =>
    simp only [insAll, NatMap.get?_insert]
    rw [ite_eq_right (Ne.symm (hne p (by simp)))]
    exact ih (fun q hq => hne q (by simp [hq]))

theorem get?_insAll_lt {m : NatMap PBlock} {ks : List (Nat × PBlock)} {next : Nat}
    (hm : ∀ {j b}, m.get? j = some b → j < next)
    (hks : ∀ p ∈ ks, p.1 < next) :
    ∀ {j b}, (insAll m ks).get? j = some b → j < next := by
  induction ks with
  | nil => exact hm
  | cons p rest ih =>
    intro j b hj
    simp only [insAll, NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; exact hks p (by simp)
    · exact ih (fun q hq => hks q (by simp [hq])) hj

/-- One-shot `SafeM` proof builder for any multi-block diamond that closes `st.cur` (with `bCur`),
inserts fresh blocks `ks` at keys `≥ st.next` and `< newNext`, and opens `newCur ∈ [st.next, newNext)`
distinct from all keys in `ks`. -/
theorem of_diamond {st : St} (hl : Labels st) (ho : Open st)
    {bCur : PBlock} {ks : List (Nat × PBlock)}
    {newCur newNext newFresh : Nat} {newParams : List VReg} {newAcc : List Lir.Stmt}
    (hnext : st.next ≤ newNext) (hfresh : st.fresh ≤ newFresh)
    (hcurLo : st.next ≤ newCur) (hcurHi : newCur < newNext)
    (hbp : bCur.params = st.params) (hpre : st.acc.reverse <+: bCur.body)
    (hksLo : ∀ p ∈ ks, st.next ≤ p.1)
    (hksHi : ∀ p ∈ ks, p.1 < newNext)
    (hksNeCur : ∀ p ∈ ks, p.1 ≠ newCur) :
    let st' : St :=
      { done := insAll (st.done.insert st.cur bCur) ks,
        cur := newCur, params := newParams, acc := newAcc,
        next := newNext, fresh := newFresh }
    Grows st st' ∧ Labels st' ∧ Open st' := by
  have hcurLt := hl.cur
  refine ⟨⟨hnext, hfresh, ?_, ?_⟩, ?_, ?_⟩
  · intro j b hj
    have hjlt := hl.done hj
    have hjne : j ≠ st.cur := fun e => by subst e; rw [ho] at hj; cases hj
    rw [get?_insAll_old (fun p hp => by have := hksLo p hp; omega)]
    rw [NatMap.get?_insert, ite_eq_right hjne]
    exact hj
  · intro _
    right
    refine ⟨bCur, ?_, hbp, hpre⟩
    rw [get?_insAll_old (fun p hp => by have := hksLo p hp; omega)]
    simp [NatMap.get?_insert]
  · refine ⟨hcurHi, get?_insAll_lt (fun {j b} hj => ?_) hksHi⟩
    rw [NatMap.get?_insert] at hj
    split at hj
    · rename_i heq; subst heq; omega
    · have := hl.done hj; omega
  · simp only [Open]
    rw [get?_insAll_old hksNeCur, NatMap.get?_insert, ite_eq_right (by omega)]
    cases hq : st.done.get? newCur with
    | none => rfl
    | some _ => have := hl.done hq; omega

theorem of_mono {α : Type} {act : M α} (h : Mono act) : SafeM act :=
  fun _ _ _ hr hl ho => h hr hl ho

theorem check_safe (res : Sem.Resource) (mk : PEdge → PEdge → PTerm) :
    SafeM (check res mk) := of_mono (Mono.check' res mk)

theorem promoteRaw64ToNatVal_safe (x : VReg) (r : Lir.Arg) :
    SafeM (promoteRaw64ToNatVal x r) := by
  intro st st' _ hrun hl ho
  rw [promoteRaw64ToNatVal_run] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  have h := of_diamond hl ho
    (bCur := {
      params := st.params, body := st.acc.reverse,
      term := .br .ugt r (.imm 0x7fffffffffffffff) (loc (st.next + 1)) (loc st.next) })
    (ks := [
      (st.next + 4, {
        body := [.store .w64 (Lower.mem (st.fresh + 1) 24) r,
          .store .w64 (Lower.mem (st.fresh + 1) 16) (.imm 1),
          .store .w64 (Lower.mem (st.fresh + 1) 8) (.imm 1),
          .store .w64 (Lower.mem (st.fresh + 1) 0) (.v (st.fresh + 4)),
          .assign (st.fresh + 4) (.arg (.imm (staticHeader 0 tagLimbArray))),
          .store .w64 (ctxAt bumpOff) (.v (st.fresh + 2))].reverse,
        term := .jump ⟨.loc (st.next + 2), [.v (st.fresh + 1)]⟩ }),
      (st.next + 1, {
        body := [.assign (st.fresh + 3) (.load .w64 .zero (ctxAt limitOff)),
          .assign (st.fresh + 2) (.addr (Lower.mem (st.fresh + 1) 32)),
          .assign (st.fresh + 1) (.load .w64 .zero (ctxAt bumpOff))].reverse,
        term := .br .ugt (.v (st.fresh + 2)) (.v (st.fresh + 3)) (loc (st.next + 3)) (loc (st.next + 4)) }),
      (st.next + 3, { term := .fail .heap, cold := true }),
      (st.next, {
        body := [.assign st.fresh (retag r)],
        term := .jump ⟨.loc (st.next + 2), [.v st.fresh]⟩ })
    ])
    (newCur := st.next + 2) (newNext := st.next + 5) (newFresh := st.fresh + 5)
    (newParams := [x]) (newAcc := [])
    (by omega) (Nat.le_add_right _ _) (by omega) (by omega) rfl (List.prefix_refl _)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
  exact h

theorem box64_safe (x : VReg) (r : Lir.Arg) : SafeM (box64 x r) := by
  unfold box64
  by_cases h : (r == .v x) = true
  · simp only [h, ↓reduceIte]
    exact of_bind (temp_safe (.arg r)) fun r' =>
      of_bind (assign_safe x (.load .w64 .zero (ctxAt bumpOff))) fun _ =>
      of_bind freshReg_safe fun e =>
      of_bind (assign_safe e (.addr (Lower.mem x (cellBytes 1)))) fun _ =>
      of_bind (temp_safe (.load .w64 .zero (ctxAt limitOff))) fun l =>
      of_bind (check_safe .heap fun ok bad => .br .ugt (.v e) l bad ok) fun _ =>
      of_bind (emit_safe (.store .w64 (ctxAt bumpOff) (.v e))) fun _ =>
      of_bind (emit_safe (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))))) fun _ =>
      of_bind (emit_safe (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))) fun _ =>
      emit_safe (.store .w64 (Lower.mem x (fieldOffset 0)) r')
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact of_bind (of_pure r) fun r' =>
      of_bind (assign_safe x (.load .w64 .zero (ctxAt bumpOff))) fun _ =>
      of_bind freshReg_safe fun e =>
      of_bind (assign_safe e (.addr (Lower.mem x (cellBytes 1)))) fun _ =>
      of_bind (temp_safe (.load .w64 .zero (ctxAt limitOff))) fun l =>
      of_bind (check_safe .heap fun ok bad => .br .ugt (.v e) l bad ok) fun _ =>
      of_bind (emit_safe (.store .w64 (ctxAt bumpOff) (.v e))) fun _ =>
      of_bind (emit_safe (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow 0 0 0))))) fun _ =>
      of_bind (emit_safe (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))) fun _ =>
      emit_safe (.store .w64 (Lower.mem x (fieldOffset 0)) r')

theorem finishRaw64Big_safe (x : VReg) (rx : Fir.Rep) (r : Lir.Arg) :
    SafeM (finishRaw64Big x rx r) := by
  cases rx with
  | word => exact assign_safe x (.arg r)
  | obj => exact box64_safe x r
  | tobj => exact promoteRaw64ToNatVal_safe x r
  | erased => exact assign_safe x (.arg r)

theorem natValLow64_safe (x : VReg) (a : Lir.Arg) : SafeM (natValLow64 x a) := by
  intro st st' _ hrun hl ho
  cases a with
  | imm w =>
    simp only [natValLow64] at hrun
    exact assign_safe x (.arg (.imm (w >>> 1))) hrun hl ho
  | v y =>
    simp only [natValLow64, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
      StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    exact of_diamond hl ho
      (bCur := {
        params := st.params, body := st.acc.reverse,
        term := .br .tz (.v y) (.imm 1) (loc (st.next + 1)) (loc st.next) })
      (ks := [
        (st.next + 1, {
          body := [.assign (st.fresh + 1) (.load .w64 .zero (Lower.mem y 24))],
          term := .jump ⟨.loc (st.next + 1 + 1), [.v (st.fresh + 1)]⟩, cold := true }),
        (st.next, {
          body := [.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))],
          term := .jump ⟨.loc (st.next + 1 + 1), [.v st.fresh]⟩ })
      ])
      (newCur := st.next + 1 + 1) (newNext := st.next + 1 + 1 + 1) (newFresh := st.fresh + 1 + 1)
      (newParams := [x]) (newAcc := [])
      (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl (List.prefix_refl _)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)

theorem unbox64OrBigNat_safe (x : VReg) (a : Lir.Arg) : SafeM (unbox64OrBigNat x a) := by
  intro st st' _ hrun hl ho
  cases a with
  | imm w =>
    simp only [unbox64OrBigNat] at hrun
    exact assign_safe x (.arg (.imm (w >>> 1))) hrun hl ho
  | v y =>
    simp only [unbox64OrBigNat, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
      StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    exact of_diamond hl ho
      (bCur := {
        params := st.params, body := st.acc.reverse,
        term := .br .tz (.v y) (.imm 1) (loc (st.next + 1)) (loc st.next) })
      (ks := [
        (st.next + 1 + 1 + 1, {
          body := [.assign (st.fresh + 1 + 1 + 1) (.load .w64 .zero (Lower.mem y 24))],
          term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1)]⟩, cold := true }),
        (st.next + 1 + 1, {
          body := [.assign (st.fresh + 1 + 1) (.load .w64 .zero (Lower.mem y (fieldOffset 0)))],
          term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1)]⟩ }),
        (st.next + 1, {
          body := [.assign (st.fresh + 1) (.load .w16 .zero (Lower.mem y tagOffset))],
          term := .br .eq (.v (st.fresh + 1)) (.imm (UInt64.ofNat tagLimbArray))
            (loc (st.next + 1 + 1 + 1)) (loc (st.next + 1 + 1)) }),
        (st.next, {
          body := [.assign st.fresh (.bin .shr .w64 (.v y) (.imm 1))],
          term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v st.fresh]⟩ })
      ])
      (newCur := st.next + 1 + 1 + 1 + 1) (newNext := st.next + 1 + 1 + 1 + 1 + 1)
      (newFresh := st.fresh + 1 + 1 + 1 + 1) (newParams := [x]) (newAcc := [])
      (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl (List.prefix_refl _)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)

theorem objToNatVal_safe (x : VReg) (a : Lir.Arg) : SafeM (objToNatVal x a) := by
  intro st st' _ hrun hl ho
  cases a with
  | imm w =>
    simp only [objToNatVal] at hrun
    exact assign_safe x (.arg (.imm w)) hrun hl ho
  | v y =>
    simp only [objToNatVal, newLabel, close, openAt, freshReg, assign, emit, put, loc, StateT.run,
      bind, StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure] at hrun
    rw [promoteRaw64ToNatVal_run_raw] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
    subst hrun
    let n0 := st.next
    let rTag := st.fresh; let rRaw := st.fresh + 1; let rNv := st.fresh + 2
    let stPre : St :=
      { done := (((st.done.insert st.cur {
          params := st.params, body := st.acc.reverse,
          term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) }).insert
          n0 { term := .jump ⟨.loc (n0 + 4), [.v y]⟩ }).insert
          (n0 + 1) {
            body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
            term := .br .eq (.v rTag) (.imm (UInt64.ofNat tagLimbArray)) (loc (n0 + 2)) (loc (n0 + 3)) }).insert
          (n0 + 2) { term := .jump ⟨.loc (n0 + 4), [.v y]⟩, cold := true },
        cur := n0 + 3, params := [],
        acc := [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))],
        next := n0 + 5, fresh := st.fresh + 3 }
    let stMid := promoteRaw64St rNv (.v rRaw) stPre
    have hPre : Grows st stPre ∧ Labels stPre ∧ Open stPre :=
      of_diamond hl ho
        (bCur := {
          params := st.params, body := st.acc.reverse,
          term := .br .tz (.v y) (.imm 1) (loc (n0 + 1)) (loc n0) })
        (ks := [
          (n0 + 2, { term := .jump ⟨.loc (n0 + 4), [.v y]⟩, cold := true }),
          (n0 + 1, {
            body := [.assign rTag (.load .w16 .zero (Lower.mem y tagOffset))],
            term := .br .eq (.v rTag) (.imm (UInt64.ofNat tagLimbArray)) (loc (n0 + 2)) (loc (n0 + 3)) }),
          (n0, { term := .jump ⟨.loc (n0 + 4), [.v y]⟩ })
        ])
        (newCur := n0 + 3) (newNext := n0 + 5) (newFresh := st.fresh + 3)
        (newParams := []) (newAcc := [.assign rRaw (.load .w64 .zero (Lower.mem y (fieldOffset 0)))])
        (by omega) (Nat.le_add_right _ _) (by omega) (by omega) rfl (List.prefix_refl _)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
    obtain ⟨hg1, hl1, ho1⟩ := hPre
    obtain ⟨hg2, hl2, ho2⟩ := promoteRaw64ToNatVal_safe rNv (.v rRaw) (promoteRaw64ToNatVal_run rNv (.v rRaw) stPre) hl1 ho1
    let bMid : PBlock := {
      params := stMid.params, body := stMid.acc.reverse,
      term := .jump ⟨.loc (n0 + 4), [.v rNv]⟩ }
    let stEnd : St := {
      done := stMid.done.insert stMid.cur bMid,
      cur := n0 + 4, params := [x], acc := [], next := stMid.next, fresh := stMid.fresh }
    have hfin : Grows stMid stEnd ∧ Labels stEnd ∧ Open stEnd := by
      have hcurSt : st.cur < n0 := hl.cur
      have hcurMid : stMid.cur = n0 + 7 := rfl
      have hnextMid : stMid.next = n0 + 10 := rfl
      refine ⟨⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩, ?_, ?_⟩
      · intro j bj hj
        have hjne : j ≠ stMid.cur := fun e => by subst e; rw [ho2] at hj; cases hj
        rw [NatMap.get?_insert, ite_eq_right hjne]; exact hj
      · intro _
        right; refine ⟨bMid, ?_, rfl, List.prefix_refl _⟩
        simp only [stEnd, NatMap.get?_insert, ↓reduceIte]
      · refine ⟨by show n0 + 4 < stMid.next; rw [hnextMid]; omega, fun {j bj} hj => ?_⟩
        rw [NatMap.get?_insert] at hj
        split at hj
        · rename_i heq; subst heq; exact hl2.cur
        · exact hl2.done hj
      · simp only [Open, stEnd, NatMap.get?_insert, hcurMid]
        rw [ite_eq_right (by omega)]
        simp only [stMid, promoteRaw64St, stPre, NatMap.get?_insert]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        cases hq : st.done.get? (n0 + 4) with
        | none => rfl
        | some _ => have := hl.done hq; omega
    exact ⟨hg1.trans (hg2.trans hfin.1), hfin.2.1, hfin.2.2⟩

theorem operandBig_safe (f : FunId) (sc : StrCtx) (bc : BigNatLitCtx) (a : Fir.Arg) :
    SafeM (operandBig f sc bc a) := by
  cases a with
  | var x => exact of_pure (Lir.Arg.v x)
  | erased => exact of_pure (Lir.Arg.imm erasedWord)
  | lit l =>
    cases l with
    | nat n =>
      unfold operandBig; dsimp only
      split
      · exact of_pure _
      · cases bc.rodataAddrs.lookup n with
        | some addr => exact of_pure _
        | none =>
          cases bc.litFns.lookup n with
          | none => exact throw_act _
          | some fnId => exact of_bind freshReg_safe fun t => of_bind (emit_safe (.call [t] fnId [])) fun _ => of_pure (Lir.Arg.v t)
    | str s =>
      unfold operandBig; dsimp only
      cases sc.rodataAddrs.lookup s with
      | some addr => exact of_pure _
      | none =>
        cases sc.strFns.lookup s with
        | none => exact throw_act _
        | some fnId => exact of_bind freshReg_safe fun t => of_bind (emit_safe (.call [t] fnId [])) fun _ => of_pure (Lir.Arg.v t)

theorem operandRaw64Big_safe (f : FunId) (fc : Fir.Rep.FunCert) (a : Fir.Arg) :
    SafeM (operandRaw64Big f fc a) := by
  cases a with
  | var y =>
    unfold operandRaw64Big; dsimp only
    cases fc.varRep y with
    | word => exact of_pure _
    | tobj => exact of_bind freshReg_safe fun r => of_bind (natValLow64_safe r (.v y)) fun _ => of_pure (Lir.Arg.v r)
    | obj => exact of_bind freshReg_safe fun r => of_bind (unbox64OrBigNat_safe r (.v y)) fun _ => of_pure (Lir.Arg.v r)
    | erased => exact of_pure _
  | lit l =>
    cases l with
    | nat n => exact of_pure _
    | str _ => exact throw_act _
  | erased => exact of_pure _

theorem operandsRaw64Big_safe (f : FunId) (fc : Fir.Rep.FunCert) (as : List Fir.Arg) :
    SafeM (operandsRaw64Big f fc as) := by
  induction as with
  | nil => exact of_pure []
  | cons a rest ih =>
    exact of_bind (operandRaw64Big_safe f fc a) fun la =>
      of_bind ih fun las => of_pure (la :: las)

theorem operandNatValBig_safe (f : FunId) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (a : Fir.Arg) :
    SafeM (operandNatValBig f fc sc bc a) := by
  cases a with
  | var y =>
    unfold operandNatValBig; dsimp only
    cases fc.varRep y with
    | word => exact of_bind freshReg_safe fun r => of_bind (promoteRaw64ToNatVal_safe r (.v y)) fun _ => of_pure (Lir.Arg.v r)
    | obj => exact of_bind freshReg_safe fun r => of_bind (objToNatVal_safe r (.v y)) fun _ => of_pure (Lir.Arg.v r)
    | tobj => exact of_pure _
    | erased => exact of_pure _
  | lit l => exact operandBig_safe f sc bc (.lit l)
  | erased => exact operandBig_safe f sc bc .erased

theorem operandsNatValBig_safe (f : FunId) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (as : List Fir.Arg) :
    SafeM (operandsNatValBig f fc sc bc as) := by
  induction as with
  | nil => exact of_pure []
  | cons a rest ih =>
    exact of_bind (operandNatValBig_safe f fc sc bc a) fun la =>
      of_bind ih fun las => of_pure (la :: las)

theorem operandAtRepBig_safe (f : FunId) (fc : Fir.Rep.FunCert) (a : Fir.Arg)
    (expected : Fir.Rep) (sc : StrCtx) (bc : BigNatLitCtx) :
    SafeM (operandAtRepBig f fc a expected sc bc) := by
  cases expected with
  | word => exact operandRaw64Big_safe f fc a
  | tobj =>
    cases a with
    | var y =>
      unfold operandAtRepBig; dsimp only
      split
      · exact of_bind freshReg_safe fun r => of_bind (promoteRaw64ToNatVal_safe r (.v y)) fun _ => of_pure (Lir.Arg.v r)
      · exact of_pure _
    | lit l => exact operandBig_safe f sc bc (.lit l)
    | erased => exact operandBig_safe f sc bc .erased
  | obj =>
    cases a with
    | var y =>
      unfold operandAtRepBig; dsimp only
      split
      · exact of_bind freshReg_safe fun b => of_bind (box64_safe b (.v y)) fun _ => of_pure (Lir.Arg.v b)
      · exact of_pure _
    | lit l =>
      cases l with
      | nat n =>
        unfold operandAtRepBig; dsimp only
        split
        · exact of_pure _
        · exact operandBig_safe f sc bc (.lit (.nat n))
      | str s => exact operandBig_safe f sc bc (.lit (.str s))
    | erased => exact operandBig_safe f sc bc .erased
  | erased => exact of_pure _

theorem operandsAtRepsBig_safe (f : FunId) (fc : Fir.Rep.FunCert)
    (as : List Fir.Arg) (rs : List Fir.Rep) (sc : StrCtx) (bc : BigNatLitCtx) :
    SafeM (operandsAtRepsBig f fc as rs sc bc) := by
  induction as generalizing rs with
  | nil => exact of_pure []
  | cons a rest ih =>
    exact of_bind (operandAtRepBig_safe f fc a (rs.headD .tobj) sc bc) fun la =>
      of_bind (ih rs.tail) fun las => of_pure (la :: las)

theorem operandNarrowRepBig_safe (f : FunId) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (a : Fir.Arg) :
    SafeM (operandNarrowRepBig f fc sc bc a) := by
  cases a with
  | var y =>
    unfold operandNarrowRepBig; dsimp only
    cases fc.varRep y with
    | word => exact temp_safe (retag (.v y))
    | obj => exact of_bind freshReg_safe fun u => of_bind (unbox64OrBigNat_safe u (.v y)) fun _ => temp_safe (retag (.v u))
    | tobj => exact of_pure _
    | erased => exact of_pure _
  | lit l => exact operandBig_safe f sc bc (.lit l)
  | erased => exact operandBig_safe f sc bc .erased

theorem operandsNarrowRepBig_safe (f : FunId) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (as : List Fir.Arg) :
    SafeM (operandsNarrowRepBig f fc sc bc as) := by
  induction as with
  | nil => exact of_pure []
  | cons a rest ih =>
    exact of_bind (operandNarrowRepBig_safe f fc sc bc a) fun la =>
      of_bind ih fun las => of_pure (la :: las)

theorem divModRaw64_safe (x : VReg) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (a b : Lir.Arg) :
    SafeM (divModRaw64 x o zero a b) := of_mono (Mono.divModRaw64' x o zero a b)

theorem clz64Code_safe (x : VReg) (u : Lir.Arg) (tagged : Bool) : SafeM (clz64Code x u tagged) :=
  of_mono (Mono.clz64Code' x u tagged)

theorem wordRaw64_safe (f : FunId) (x : VReg) (op : WordOp) (as : List Lir.Arg) :
    SafeM (wordRaw64 f x op as) := of_mono (Mono.wordRaw64' f x op as)

theorem binFastSlow_safe (slowFn : Lir.FunId) (x : VReg) (a b : Lir.Arg)
    (fastBody : List Lir.Stmt) (fastRes : Lir.Arg → Lir.Arg) :
    SafeM (binFastSlow slowFn x a b fastBody fastRes) := by
  intro st st' _ hrun hl ho
  simp only [binFastSlow, bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := (.assign st.fresh (.bin .and .w64 a b) :: st.acc).reverse,
      term := .br .tz (.v st.fresh) (.imm 1) (loc (st.next + 1)) (loc st.next) })
    (ks := [
      (st.next + 1, {
        body := [.call [st.fresh + 1] slowFn [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1), [.v (st.fresh + 1)]⟩, cold := true }),
      (st.next, { body := fastBody, term := .jump ⟨.loc (st.next + 1 + 1), [fastRes (.v st.fresh)]⟩ })
    ])
    (newCur := st.next + 1 + 1) (newNext := st.next + 1 + 1 + 1) (newFresh := st.fresh + 1 + 1)
    (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl ⟨[.assign st.fresh (.bin .and .w64 a b)], by simp⟩
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)

theorem natAddBig_safe (procs : BigNatProcs) (x : VReg) (a b : Lir.Arg) :
    SafeM (natAddBig procs x a b) := by
  intro st st' _ hrun hl ho
  simp only [natAddBig, bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := (.assign st.fresh (.bin .and .w64 a b) :: st.acc).reverse,
      term := .br .tz (.v st.fresh) (.imm 1) (loc (st.next + 1 + 1)) (loc st.next) })
    (ks := [
      (st.next + 1 + 1 + 1, {
        body := [.call [st.fresh + 1 + 1 + 1 + 1] procs.add [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1 + 1, {
        body := [.call [st.fresh + 1 + 1 + 1] procs.add [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1, { term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1)]⟩ }),
      (st.next, {
        body := [.assign (st.fresh + 1) (.bin .sub .w64 b (.imm 1))],
        term := .brOvf .addC (st.fresh + 1 + 1) a (.v (st.fresh + 1)) (loc (st.next + 1)) (loc (st.next + 1 + 1 + 1)) })
    ])
    (newCur := st.next + 1 + 1 + 1 + 1) (newNext := st.next + 1 + 1 + 1 + 1 + 1)
    (newFresh := st.fresh + 1 + 1 + 1 + 1 + 1) (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl ⟨[.assign st.fresh (.bin .and .w64 a b)], by simp⟩
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)

theorem natPredBig_safe (procs : BigNatProcs) (x : VReg) (a : Lir.Arg) :
    SafeM (natPredBig procs x a) := by
  intro st st' _ hrun hl ho
  simp only [natPredBig, freshReg, newLabel, close, openAt, put, loc, StateT.run, bind,
    StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hrun
  subst hrun
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := st.acc.reverse,
      term := .br .tz a (.imm 1) (loc (st.next + 1)) (loc st.next) })
    (ks := [
      (st.next + 1, {
        body := [.call [st.fresh + 1 + 1] procs.pred [a]],
        term := .jump ⟨.loc (st.next + 1 + 1), [.v (st.fresh + 1 + 1)]⟩, cold := true }),
      (st.next, {
        body := [.assign st.fresh (.bin .sub .w64 a (.imm 2)),
          .assign (st.fresh + 1) (.select .eq .w64 a (.imm 1) (.imm 1) (.v st.fresh))],
        term := .jump ⟨.loc (st.next + 1 + 1), [.v (st.fresh + 1)]⟩ })
    ])
    (newCur := st.next + 1 + 1) (newNext := st.next + 1 + 1 + 1) (newFresh := st.fresh + 1 + 1 + 1)
    (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl (List.prefix_refl _)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega)

theorem natMulBig_safe (procs : BigNatProcs) (x : VReg) (a b : Lir.Arg) :
    SafeM (natMulBig procs x a b) := by
  intro st st' _ hrun hl ho
  simp only [natMulBig, bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := (.assign st.fresh (.bin .and .w64 a b) :: st.acc).reverse,
      term := .br .tz (.v st.fresh) (.imm 1) (loc (st.next + 1 + 1)) (loc st.next) })
    (ks := [
      (st.next + 1 + 1 + 1, {
        body := [.call [st.fresh + 1 + 1 + 1 + 1 + 1 + 1] procs.mul [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1 + 1, {
        body := [.call [st.fresh + 1 + 1 + 1 + 1 + 1] procs.mul [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1, {
        body := [.assign (st.fresh + 1 + 1 + 1 + 1) (.bin .or .w64 (.v (st.fresh + 1 + 1 + 1)) (.imm 1))],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1)]⟩ }),
      (st.next, {
        body := [.assign (st.fresh + 1) (.bin .shr .w64 a (.imm 1)),
          .assign (st.fresh + 1 + 1) (.bin .sub .w64 b (.imm 1))],
        term := .brOvf .mulOvf (st.fresh + 1 + 1 + 1) (.v (st.fresh + 1)) (.v (st.fresh + 1 + 1))
          (loc (st.next + 1)) (loc (st.next + 1 + 1 + 1)) })
    ])
    (newCur := st.next + 1 + 1 + 1 + 1) (newNext := st.next + 1 + 1 + 1 + 1 + 1)
    (newFresh := st.fresh + 1 + 1 + 1 + 1 + 1 + 1 + 1) (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl ⟨[.assign st.fresh (.bin .and .w64 a b)], by simp⟩
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)

theorem natDivModBig_safe (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (slowFn : Lir.FunId)
    (x : VReg) (a b : Lir.Arg) : SafeM (natDivModBig o zero slowFn x a b) := by
  intro st st' _ hrun hl ho
  simp only [natDivModBig, bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := (.assign st.fresh (.bin .and .w64 a b) :: st.acc).reverse,
      term := .br .tz (.v st.fresh) (.imm 1) (loc (st.next + 1 + 1 + 1)) (loc st.next) })
    (ks := [
      (st.next + 1 + 1 + 1, {
        body := [.call [st.fresh + 1 + 1 + 1 + 1 + 1] slowFn [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1 + 1, {
        body := [.assign (st.fresh + 1) (.bin .shr .w64 a (.imm 1)),
          .assign (st.fresh + 1 + 1) (.bin .shr .w64 b (.imm 1)),
          .assign (st.fresh + 1 + 1 + 1) (.bin o .w64 (.v (st.fresh + 1)) (.v (st.fresh + 1 + 1))),
          .assign (st.fresh + 1 + 1 + 1 + 1) (retag (.v (st.fresh + 1 + 1 + 1)))],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (st.fresh + 1 + 1 + 1 + 1)]⟩ }),
      (st.next + 1, { term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [zero a]⟩, cold := true }),
      (st.next, { term := .br .eq b (.imm 1) (loc (st.next + 1)) (loc (st.next + 1 + 1)) })
    ])
    (newCur := st.next + 1 + 1 + 1 + 1) (newNext := st.next + 1 + 1 + 1 + 1 + 1)
    (newFresh := st.fresh + 1 + 1 + 1 + 1 + 1 + 1) (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl ⟨[.assign st.fresh (.bin .and .w64 a b)], by simp⟩
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)

theorem natShlBig_safe (procs : BigNatProcs) (x : VReg) (a b : Lir.Arg) :
    SafeM (natShlBig procs x a b) := by
  intro st st' _ hrun hl ho
  simp only [natShlBig, bin, temp, freshReg, assign, emit, newLabel, close, openAt, put, loc,
    StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq,
    Prod.mk.injEq, true_and] at hrun
  subst hrun
  let f0 := st.fresh
  exact of_diamond hl ho
    (bCur := {
      params := st.params, body := (.assign f0 (.bin .and .w64 a b) :: st.acc).reverse,
      term := .br .tz (.v f0) (.imm 1) (loc (st.next + 1 + 1)) (loc st.next) })
    (ks := [
      (st.next + 1 + 1 + 1, {
        body := [.call [f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1] procs.shl [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1 + 1, {
        body := [.call [f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1] procs.shl [a, b]],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)]⟩, cold := true }),
      (st.next + 1, {
        body := [.assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
          (.bin .or .w64 (.v (f0 + 1 + 1 + 1)) (.imm 1))],
        term := .jump ⟨.loc (st.next + 1 + 1 + 1 + 1), [.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)]⟩ }),
      (st.next, {
        body := [
          .assign (f0 + 1) (.bin .shr .w64 b (.imm 1)),
          .assign (f0 + 1 + 1) (.bin .sub .w64 a (.imm 1)),
          .assign (f0 + 1 + 1 + 1) (.bin .shl .w64 (.v (f0 + 1 + 1)) (.v (f0 + 1))),
          .assign (f0 + 1 + 1 + 1 + 1) (.bin .shr .w64 (.v (f0 + 1 + 1 + 1)) (.v (f0 + 1))),
          .assign (f0 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (f0 + 1 + 1 + 1 + 1)) (.v (f0 + 1 + 1))),
          .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1) (.test .ugt .w64 (.v (f0 + 1)) (.imm 63)),
          .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (.bin .or .w64 (.v (f0 + 1 + 1 + 1 + 1 + 1)) (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1))),
          .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (.test .ne .w64 (.v (f0 + 1 + 1)) (.imm 0)),
          .assign (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (.bin .and .w64 (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)))],
        term := .br .ne (.v (f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) (.imm 0)
          (loc (st.next + 1 + 1 + 1)) (loc (st.next + 1)) })
    ])
    (newCur := st.next + 1 + 1 + 1 + 1) (newNext := st.next + 1 + 1 + 1 + 1 + 1)
    (newFresh := f0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    (newParams := [x]) (newAcc := [])
    (by omega) (by repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)) (by omega) (by omega) rfl ⟨[.assign f0 (.bin .and .w64 a b)], by simp⟩
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)

theorem primitiveBig_safe (f : FunId) (bt : BigNatTables) (x : VReg)
    (op : Lam.Prim) (as : List Lir.Arg) : SafeM (primitiveBig f bt x op as) := by
  unfold primitiveBig
  cases op with
  | natAdd => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact natAddBig_safe _ _ _ _ | exact throw_act _
  | natSub => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | (exact of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => binFastSlow_safe _ _ _ _ _ _) | exact throw_act _
  | natPred => rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> first | exact natPredBig_safe _ _ _ | exact throw_act _
  | natMul => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact natMulBig_safe _ _ _ _ | exact throw_act _
  | natDiv => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact natDivModBig_safe _ _ _ _ _ _ | exact throw_act _
  | natMod => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact natDivModBig_safe _ _ _ _ _ _ | exact throw_act _
  | natPow => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact emit_safe _ | exact throw_act _
  | natGcd => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact emit_safe _ | exact throw_act _
  | natBeq | natBle | natBlt =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> try exact throw_act _
    cases bt.bools with
    | none => exact throw_act _
    | some _ => exact of_bind freshReg_safe fun _ => binFastSlow_safe _ _ _ _ _ _
  | natLand => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact binFastSlow_safe _ _ _ _ _ _ | exact throw_act _
  | natLor => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | (exact of_bind freshReg_safe fun _ => binFastSlow_safe _ _ _ _ _ _) | exact throw_act _
  | natXor => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | (exact of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => binFastSlow_safe _ _ _ _ _ _) | exact throw_act _
  | natShl => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | exact natShlBig_safe _ _ _ _ | exact throw_act _
  | natShr => rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> first | (exact of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => of_bind freshReg_safe fun _ => binFastSlow_safe _ _ _ _ _ _) | exact throw_act _
  | _ => exact throw_act _

theorem divModVar_safe (x : VReg) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (a b : Lir.Arg) :
    SafeM (Lower.divModVar x o zero a b) := of_mono (Mono.divModVar' x o zero a b)

theorem untag_safe (a : Lir.Arg) : SafeM (Lower.untag a) := of_mono (Mono.untag' a)

theorem divMod_safe (x : VReg) (o : Lir.BinOp) (zero : Lir.Arg → Lir.Arg) (a b : Lir.Arg) :
    SafeM (Lower.divMod x o zero a b) := of_mono (Mono.divMod' x o zero a b)

theorem wordBig_narrow_safe (f : FunId) (x : VReg) (w : Width) (hw : w ≠ .w64)
    (op : WordOp) (as : List Lir.Arg) : SafeM (wordBig f x w op as) := by
  unfold wordBig
  have hbeq : (w == .w64) = false := beq_false_of_ne hw
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  cases op with
  | ofNat =>
    rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only
    · exact of_mono (Mono.word' f x w .ofNat [])
    · exact of_bind freshReg_safe fun u => of_bind (natValLow64_safe u a) fun _ =>
        of_bind (temp_safe (retag (.v u))) fun t => assign_safe x (.bin .and .w64 t (.imm (tagMask w)))
    · exact of_mono (Mono.word' f x w .ofNat _)
  | _ => dsimp only; exact of_mono (Mono.word' f x w _ as)

theorem primitiveRepBig_safe (f : FunId) (T : Tables) (procs : BigNatProcs) (fc : Fir.Rep.FunCert)
    (sc : StrCtx) (bc : BigNatLitCtx) (x : VReg) (op : Lam.Prim) (as : List Fir.Arg) :
    SafeM (primitiveRepBig f T procs fc sc bc x op as) := by
  unfold primitiveRepBig
  dsimp only
  split
  · rename_i wo
    cases wo with
    | toNat =>
      rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only <;>
        first | (exact of_bind (operandRaw64Big_safe f fc a) fun la => finishRaw64Big_safe x (fc.varRep x) la) | exact throw_act _
    | convert w' =>
      dsimp only
      split
      · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only <;>
          first | (exact of_bind (operandRaw64Big_safe f fc a) fun la => finishRaw64Big_safe x (fc.varRep x) la) | exact throw_act _
      · rcases as with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only <;> try exact throw_act _
        refine of_bind (operandRaw64Big_safe f fc a) fun la =>
          of_bind (bin_safe .and la (.imm (UInt64.ofNat (w'.size - 1)))) fun m => ?_
        cases fc.varRep x <;> exact assign_safe x _
    | _ =>
      dsimp only
      refine of_bind (operandsRaw64Big_safe f fc as) fun las => ?_
      split
      · exact wordRaw64_safe f x _ las
      · exact of_bind freshReg_safe fun tmp => of_bind (wordRaw64_safe f tmp _ las) fun _ =>
          finishRaw64Big_safe x (fc.varRep x) (.v tmp)
  · rename_i w _
    refine of_bind (operandsRaw64Big_safe f fc as) fun las => ?_
    rcases las with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> dsimp only
    · exact throw_act _
    · exact finishRaw64Big_safe x (fc.varRep x) a
    · exact throw_act _
  · rename_i w wo hw _
    have hne : w ≠ .w64 := by intro heq; subst heq; exact hw rfl
    refine of_bind (operandsNarrowRepBig_safe f fc sc bc as) fun las => ?_
    split
    · exact of_bind freshReg_safe fun tmp => of_bind (wordBig_narrow_safe f tmp w hne wo las) fun _ =>
        natValLow64_safe x (.v tmp)
    · exact wordBig_narrow_safe f x w hne wo las
  · rename_i op' _ _ _
    split
    · split
      · refine of_bind (operandsRaw64Big_safe f fc _) fun las => ?_
        rcases las with _ | ⟨la, _ | ⟨lb, _ | ⟨_, _⟩⟩⟩ <;> dsimp only <;> try exact throw_act _
        cases T.bools with
        | some p => exact assign_safe x (.select _ .w64 la lb (.imm p.1) (.imm p.2))
        | none => exact throw_act _
      · exact of_bind (operandsNatValBig_safe f fc sc bc _) fun las => primitiveBig_safe f _ x _ las
    · exact of_bind (operandsNatValBig_safe f fc sc bc _) fun las => primitiveBig_safe f _ x _ las

theorem allocRepBig_safe (f : FunId) (T : Tables) (cert : Fir.Rep.Cert) (fc : Fir.Rep.FunCert)
    (x : VReg) (c : Fir.CtorInfo) (as : List Fir.Arg)
    (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (hrc : rc.enabled = false)
    (liveAfter : Src.NatSet) : SafeM (allocRepBig f T cert fc x c as sc bc rc liveAfter) := by
  intro st st' u hrun hl ho
  unfold allocRepBig at hrun
  rw [hrc, Bool.false_and, ite_eq_right Bool.false_ne_true, Bool.false_and, ite_eq_right Bool.false_ne_true] at hrun
  by_cases hnat : isNatKey T c.key = true
  · simp [hnat, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind, Except.bind] at hrun
  · rw [ite_eq_right hnat] at hrun
    cases hbase : Fir.CtorInfo.ofKey T.ctors c.key with
    | none => simp [hbase, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
    | some baseInfo =>
      simp only [hbase] at hrun
      have hbody : ∀ (nobj nscalar : Nat) (fieldReps : List Fir.Rep),
          ((do
            let totalArity := nobj + nscalar
            if as.length != totalArity || totalArity != baseInfo.arity then
              throw (Error.form f s!"an allocation of {as.length} fields for {totalArity}")
            if baseInfo.tag > maxTag then throw (Error.layout f s!"constructor tag {baseInfo.tag} above {maxTag}")
            if totalArity == 0 then
              assign x (.arg (.imm (ctor0Word baseInfo.tag)))
            else
              if totalArity > maxFields then throw (Error.layout f s!"{totalArity} fields, above {maxFields}")
              emitIncCallArgs rc fc liveAfter as (List.replicate nobj true ++ List.replicate nscalar false)
              let las ← operandsAtRepsBig f fc as fieldReps sc bc
              if las.any (· == Lir.Arg.v x) then throw (Error.form f "an allocation reads the variable it defines")
              assign x (.load .w64 .zero (ctxAt bumpOff))
              let e ← freshReg
              assign e (.addr (Lower.mem x (cellBytes totalArity)))
              let l ← temp (.load .w64 .zero (ctxAt limitOff))
              check .heap fun ok bad => .br .ugt (.v e) l bad ok
              emit (.store .w64 (ctxAt bumpOff) (.v e))
              emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow nobj 0 baseInfo.tag))))
              emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
              las.zipIdx.forM fun (a, i) => emit (.store .w64 (Lower.mem x (fieldOffset i)) a)) : M Unit).run st = .ok (u, st') →
          Grows st st' ∧ Labels st' ∧ Open st' := by
        intro nobj nscalar fieldReps hb
        by_cases har : (as.length != nobj + nscalar || nobj + nscalar != baseInfo.arity) = true
        · simp [har, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind, Except.bind] at hb
        · rw [ite_eq_right har] at hb
          by_cases htag : baseInfo.tag > maxTag
          · simp [htag, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind, Except.bind] at hb
          · rw [ite_eq_right htag] at hb
            by_cases hzero : (nobj + nscalar == 0) = true
            · rw [ite_eq_left hzero] at hb
              exact assign_safe x _ hb hl ho
            · rw [ite_eq_right hzero] at hb
              by_cases hmf : nobj + nscalar > maxFields
              · simp [hmf, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind, Except.bind] at hb
              · rw [ite_eq_right hmf] at hb
                unfold emitIncCallArgs at hb
                obtain ⟨_, st0, h0, hrest0⟩ := run_bind hb
                obtain ⟨hg0, hl0, ho0⟩ := forM_safe (fun _ _ => emit_safe _) h0 hl ho
                obtain ⟨las, st1, hops, hrest1⟩ := run_bind hrest0
                obtain ⟨hg1, hl1, ho1⟩ := operandsAtRepsBig_safe f fc as fieldReps sc bc hops hl0 ho0
                by_cases hself : (las.any (· == .v x)) = true
                · simp [hself, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, bind, StateT.bind, Except.bind] at hrest1
                · rw [ite_eq_right hself] at hrest1
                  have htail : SafeM (do
                      assign x (.load .w64 .zero (ctxAt bumpOff))
                      let e ← freshReg
                      assign e (.addr (Lower.mem x (cellBytes (nobj + nscalar))))
                      let l ← temp (.load .w64 .zero (ctxAt limitOff))
                      check .heap fun ok bad => .br .ugt (.v e) l bad ok
                      emit (.store .w64 (ctxAt bumpOff) (.v e))
                      emit (.store .w32 (Lower.mem x 0) (.imm (UInt64.ofNat (headerLow nobj 0 baseInfo.tag))))
                      emit (.store .w32 (Lower.mem x 4) (.imm (UInt64.ofNat immortalRc)))
                      las.zipIdx.forM fun (a, i) => emit (.store .w64 (Lower.mem x (fieldOffset i)) a)) :=
                    of_bind (assign_safe x (.load .w64 .zero (ctxAt bumpOff))) fun _ =>
                    of_bind freshReg_safe fun e =>
                    of_bind (assign_safe e (.addr (Lower.mem x _))) fun _ =>
                    of_bind (temp_safe (.load .w64 .zero (ctxAt limitOff))) fun l =>
                    of_bind (check_safe .heap fun ok bad => .br .ugt (.v e) l bad ok) fun _ =>
                    of_bind (emit_safe (.store .w64 (ctxAt bumpOff) (.v e))) fun _ =>
                    of_bind (emit_safe (.store .w32 (Lower.mem x 0) _)) fun _ =>
                    of_bind (emit_safe (.store .w32 (Lower.mem x 4) _)) fun _ =>
                    forM_safe (fun _ _ => emit_safe _)
                  obtain ⟨hg2, hl2, ho2⟩ := htail hrest1 hl1 ho1
                  exact ⟨hg0.trans (hg1.trans hg2), hl2, ho2⟩
      cases hcr : cert.ctorRep? c.key with
      | some cr => simp only [hcr] at hrun; exact hbody cr.nobj cr.nscalar _ hrun
      | none => simp only [hcr] at hrun; exact hbody c.nobj c.nscalar _ hrun

theorem projRepBig_safe (f : FunId) (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (fc : Fir.Rep.FunCert) (x y : VReg) (c : Key.CtorKey) (i : Nat)
    (rc : RcCtx) (hrc : rc.enabled = false) (liveAfter liveTerm : Src.NatSet)
    (rest : List Cfg.Instr) :
    SafeM (projRepBig f T procs cert fc x y c i rc liveAfter liveTerm rest) := by
  unfold projRepBig
  simp only [hrc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · split
      · exact of_bind freshReg_safe fun yn => of_bind (objToNatVal_safe yn (.v y)) fun _ =>
          natPredBig_safe procs x (.v yn)
      · exact natPredBig_safe procs x (.v y)
    · exact throw_act _
  · split
    · exact throw_act _
    · cases Fir.CtorInfo.ofKey T.ctors c with
      | none => exact throw_act _
      | some info =>
        dsimp only
        split
        · split
          · exact of_bind freshReg_safe fun tmp => of_bind (assign_safe tmp _) fun _ => box64_safe x (.v tmp)
          · split
            · exact of_bind freshReg_safe fun tmp => of_bind (assign_safe tmp _) fun _ => promoteRaw64ToNatVal_safe x (.v tmp)
            · split
              · exact of_bind freshReg_safe fun tmp => of_bind (assign_safe tmp _) fun _ => unbox64OrBigNat_safe x (.v tmp)
              · exact of_bind (assign_safe x _) fun _ => of_pure ()
        · exact throw_act _

theorem emitLimbPairBig_safe (f : FunId) (fc : Fir.Rep.FunCert) (kind : LimbPairKind)
    (r1 r2 : VReg) (as : List Fir.Arg) :
    SafeM (emitLimbPairBig f fc kind r1 r2 as) := by
  unfold emitLimbPairBig
  refine of_bind (operandsRaw64Big_safe f fc as) fun las =>
    of_bind freshReg_safe fun t1 =>
    of_bind freshReg_safe fun t2 => ?_
  cases kind with
  | mulWide =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> dsimp only <;> try exact throw_act _
    exact of_bind (emit_safe (.limb t1 t2 (.mulWide64 a b))) fun _ =>
      of_bind (finishRaw64Big_safe r1 (fc.varRep r1) (.v t1)) fun _ =>
      finishRaw64Big_safe r2 (fc.varRep r2) (.v t2)
  | divWide =>
    rcases las with _ | ⟨hi, _ | ⟨lo, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩ <;> dsimp only <;> try exact throw_act _
    exact of_bind (emit_safe (.limb t1 t2 (.divWide64 hi lo d))) fun _ =>
      of_bind (finishRaw64Big_safe r1 (fc.varRep r1) (.v t1)) fun _ =>
      finishRaw64Big_safe r2 (fc.varRep r2) (.v t2)
  | addCarry =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> dsimp only <;> try exact throw_act _
    exact of_bind (emit_safe (.limb t1 t2 (.addCarry64 a b c))) fun _ =>
      of_bind (finishRaw64Big_safe r1 (fc.varRep r1) (.v t1)) fun _ =>
      finishRaw64Big_safe r2 (fc.varRep r2) (.v t2)
  | subBorrow =>
    rcases las with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> dsimp only <;> try exact throw_act _
    exact of_bind (emit_safe (.limb t1 t2 (.subBorrow64 a b c))) fun _ =>
      of_bind (finishRaw64Big_safe r1 (fc.varRep r1) (.v t1)) fun _ =>
      finishRaw64Big_safe r2 (fc.varRep r2) (.v t2)

theorem instrRepBig_safe (f : FunId) (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (fc : Fir.Rep.FunCert) (ins : Cfg.Instr) (sc : StrCtx) (bc : BigNatLitCtx)
    (rc : RcCtx) (hrc : rc.enabled = false) (liveAfter liveTerm : Src.NatSet)
    (rest : List Cfg.Instr) :
    SafeM (instrRepBig f T procs cert fc ins sc bc rc liveAfter liveTerm rest) := by
  cases ins with
  | bind x r =>
    cases r with
    | fir e =>
      cases e with
      | arg a =>
        unfold instrRepBig
        cases a <;> simp only [hrc, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
          exact of_bind (operandAtRepBig_safe f fc _ (fc.varRep x) sc bc) fun la => assign_safe x (.arg la)
      | prim op as => exact primitiveRepBig_safe f T procs fc sc bc x op as
      | call g as =>
        unfold instrRepBig; dsimp only
        refine of_bind (forM_safe (fun _ _ => emit_safe _)) fun _ =>
          of_bind (operandsAtRepsBig_safe f fc as (cert.funCert g).params sc bc) fun las => ?_
        split
        · exact of_bind freshReg_safe fun tmp => of_bind (emit_safe (.call [tmp] g las)) fun _ => box64_safe x (.v tmp)
        · split
          · exact of_bind freshReg_safe fun tmp => of_bind (emit_safe (.call [tmp] g las)) fun _ =>
              promoteRaw64ToNatVal_safe x (.v tmp)
          · exact emit_safe (.call [x] g las)
      | ctor _ _ => exact throw_act _
      | proj _ _ _ => exact throw_act _
    | alloc c as _ => exact allocRepBig_safe f T cert fc x c as sc bc rc hrc liveAfter
    | proj y c i => exact projRepBig_safe f T procs cert fc x y c i rc hrc liveAfter liveTerm rest

theorem instrsRepBigAnn_safe (f : FunId) (T : Tables) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (fc : Fir.Rep.FunCert) (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) (hrc : rc.enabled = false)
    (liveTerm : Src.NatSet) (ann : List (Cfg.Instr × Src.NatSet)) :
    SafeM (instrsRepBigAnn f T procs cert fc sc bc rc liveTerm ann) := by
  have go : ∀ n (l : List (Cfg.Instr × Src.NatSet)), l.length = n →
      SafeM (instrsRepBigAnn f T procs cert fc sc bc rc liveTerm l) := fun n =>
    Nat.strongRecOn (motive := fun n => ∀ l, l.length = n →
      SafeM (instrsRepBigAnn f T procs cert fc sc bc rc liveTerm l)) n fun n ih l hlen => by
      match l with
      | [] => exact of_pure ()
      | [(i, la)] => exact instrRepBig_safe f T procs cert fc i sc bc rc hrc la liveTerm []
      | (i1, la1) :: (i2, la2) :: rest =>
        rw [instrsRepBigAnn.eq_3]
        cases matchLimbPair i1 i2 with
        | some p =>
          obtain ⟨kind, r1, r2, as⟩ := p
          dsimp only
          have hrec := ih rest.length (by simp only [List.length_cons] at hlen; omega) rest rfl
          exact of_bind (emitLimbPairBig_safe f fc kind r1 r2 as) fun _ => hrec
        | none =>
          dsimp only
          have h1 := instrRepBig_safe f T procs cert fc i1 sc bc rc hrc la1 liveTerm (i2 :: rest.map (·.1))
          have htailLen : ((i2, la2) :: rest).length < n := by simp only [List.length_cons] at hlen ⊢; omega
          generalize ((i2, la2) :: rest) = tail at htailLen ⊢
          exact of_bind h1 fun _ => ih tail.length htailLen tail rfl
  exact go ann.length ann rfl

end SafeM

/-! ## Section 2: Representation Compatibility & Operand Simulations -/

/-- Exact compatibility predicate for an argument `a` evaluated at target representation `expected`
under `operandAtRepBig` (mirroring `Fir.Rep.argCompat`):
* `.obj` does not silently coerce to `.tobj` (only `.word` and `.tobj` flow to `.tobj`);
* `.erased` variables only flow to `.erased`;
* `.lit (.str _)` never flows to `.word`. -/
def ArgCompatRep (fc : Fir.Rep.FunCert) (a : Fir.Arg) (expected : Fir.Rep) : Prop :=
  match expected with
  | .word =>
    match a with
    | .var y => fc.varRep y ≠ .erased
    | .lit (.nat n) => n < 2 ^ 64
    | .lit (.str _) => False
    | .erased => True
  | .tobj =>
    match a with
    | .var y => fc.varRep y = .word ∨ fc.varRep y = .tobj
    | _ => True
  | .obj =>
    match a with
    | .var y => fc.varRep y ≠ .erased
    | _ => True
  | .erased => True

/-- Helper: if `la` reads `< sup1` and `ρl'` agrees with `ρl` below `sup1`, `la.eval` is preserved. -/
theorem arg_eval_agree {ρl ρl' : Lir.Env} {sup : Nat} {la : Lir.Arg} {w : Word}
    (hr : ArgReads sup la) (hfr : ∀ z, z < sup → ρl'[z]? = ρl[z]?)
    (he : la.eval ρl = some w) : la.eval ρl' = some w := by
  cases la with
  | imm _ => exact he
  | v y =>
    simp only [Lir.Arg.eval] at he ⊢
    rw [hfr y (hr y rfl)]
    exact he

theorem evalArgs_agree {ρl ρl' : Lir.Env} {sup : Nat} {las : List Lir.Arg} {ws : List Word}
    (hr : ∀ la ∈ las, ArgReads sup la) (hfr : ∀ z, z < sup → ρl'[z]? = ρl[z]?)
    (he : Lir.evalArgs ρl las = some ws) : Lir.evalArgs ρl' las = some ws := by
  induction las generalizing ws with
  | nil => exact he
  | cons a rest ih =>
    simp only [Lir.evalArgs_cons, Option.bind_eq_bind] at he ⊢
    cases ha : a.eval ρl with
    | none => simp [ha] at he
    | some w =>
      rw [arg_eval_agree (hr a (by simp)) hfr ha]
      simp only [ha] at he ⊢
      cases hrest : Lir.evalArgs ρl rest with
      | none => simp [hrest] at he
      | some ws' =>
        rw [ih (fun b hb => hr b (by simp [hb])) hrest]
        simpa [hrest] using he

/-- **Full simulation of `operandBig f sc bc a`** for `.var y` (when `fc.varRep y = .tobj`),
arbitrary-precision `.lit (.nat n)` (small `< 2^63`, `.rodata`, or `litFn`), `.lit (.str s)`,
and `.erased`, returning `RepValBig ... .tobj v w` under `BigHeapExt` + `BumpAt` + `FailsNoOvf`. -/
theorem operandBig_safe_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandBig f sc bc a).run st = .ok (la, st'))
    (hC : Ext C st') (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {v : Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (ha : Own.evalArg ρ a = some v)
    (hvar : ∀ y, a = .var y → ¬ D y ∧ fc.varRep y = .tobj) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        la.eval ρl' = some w ∧ ArgReads st'.fresh la ∧
        RepValBig T Pw ctx b' lim mem' .tobj v w ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases a with
  | var y =>
    simp only [operandBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨hDy, hrep⟩ := hvar y rfl
    simp only [Own.evalArg] at ha
    obtain ⟨w, hw, hv⟩ := hρ.val ha hDy
    rw [hrep] at hv
    left
    refine ⟨0, ρl, mem, b, w, .refl _, .refl ctx mem, hb, Nat.le_refl _,
      by simp [Lir.Arg.eval, hw], fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (hρ.dom ha) hsup,
      hv, fun _ _ => rfl⟩
  | erased =>
    simp only [operandBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
    left
    exact ⟨0, ρl, mem, b, erasedWord, .refl _, .refl ctx mem, hb, Nat.le_refl _,
      rfl, (fun _ h => by cases h), rfl, fun _ _ => rfl⟩
  | lit l =>
    simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
    cases l with
    | nat n =>
      unfold operandBig at hrun; dsimp only at hrun
      split at hrun
      · rename_i hlt
        simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        left
        exact ⟨0, ρl, mem, b, UInt64.ofNat (2 * n + 1), .refl _, .refl ctx mem, hb, Nat.le_refl _,
          rfl, (fun _ h => by cases h), SafeNatVal.small (natWord_of_lt hlt), fun _ _ => rfl⟩
      · rename_i hge
        have hge' : Rt.natLimit ≤ n := Nat.le_of_not_lt hge
        cases hro : bc.rodataAddrs.lookup n with
        | some addr =>
          simp only [hro, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          left
          exact ⟨0, ρl, mem, b, addr, .refl _, .refl ctx mem, hb, Nat.le_refl _,
            rfl, (fun _ h => by cases h), henv.rodataNat_ok mem b lim n addr hb hro hge', fun _ _ => rfl⟩
        | none =>
          simp only [hro] at hrun
          cases hfn : bc.litFns.lookup n with
          | none =>
            simp [hfn, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
          | some fnId =>
            simp only [hfn, bind, StateT.bind, freshReg, emit, pure, StateT.pure, Except.pure,
              modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, StateT.run,
              Except.bind, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            obtain ⟨B, _, hB, -, hbody⟩ := holds_open hH [.call [st.fresh] fnId []] (st.fresh + 1) hC ho
            have hpos : st.acc.length < B.body.size := by rw [← Array.length_toList, hbody]; simp
            have hcall : B.body[st.acc.length] = .call [st.fresh] fnId [] := by
              rw [← Array.getElem_toList (h := hpos)]
              simp only [hbody]
              rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
            have hspec := henv.litNatFn_ok mem b lim n fnId hb hfn hge'
            rcases call_procSpec (rest := rest) hF hB hpos hcall rfl hspec with
              ⟨c, mem', w, hstar, hext, hnv⟩ | hfail
            · obtain ⟨b', hb', hble'⟩ := hext.bump hb
              left
              exact ⟨c, ρl.insert st.fresh w, mem', b', w, by simpa [List.length_cons] using hstar,
                hext, hb', hble', by simp [Lir.Arg.eval],
                fun z hz => by cases hz; exact Nat.lt_succ_self _, hnv b' hb',
                fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)⟩
            · right; exact hfail
    | str s =>
      unfold operandBig at hrun; dsimp only at hrun
      cases hro : sc.rodataAddrs.lookup s with
      | some addr =>
        simp only [hro, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        left
        exact ⟨0, ρl, mem, b, addr, .refl _, .refl ctx mem, hb, Nat.le_refl _,
          rfl, (fun _ h => by cases h), henv.rodataStr_ok s addr hro, fun _ _ => rfl⟩
      | none =>
        simp only [hro] at hrun
        cases hfn : sc.strFns.lookup s with
        | none =>
          simp [hfn, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
        | some fnId =>
          simp only [hfn, bind, StateT.bind, freshReg, emit, pure, StateT.pure, Except.pure,
            modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, modify, StateT.run,
            Except.bind, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨B, _, hB, -, hbody⟩ := holds_open hH [.call [st.fresh] fnId []] (st.fresh + 1) hC ho
          have hpos : st.acc.length < B.body.size := by rw [← Array.length_toList, hbody]; simp
          have hcall : B.body[st.acc.length] = .call [st.fresh] fnId [] := by
            rw [← Array.getElem_toList (h := hpos)]
            simp only [hbody]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hspec := henv.litStrFn_ok mem b lim s fnId hb hfn
          rcases call_procSpec (rest := rest) hF hB hpos hcall rfl hspec with
            ⟨c, mem', w, hstar, hext, hstr⟩ | hfail
          · obtain ⟨b', hb', hble'⟩ := hext.bump hb
            left
            exact ⟨c, ρl.insert st.fresh w, mem', b', w, by simpa [List.length_cons] using hstar,
              hext, hb', hble', by simp [Lir.Arg.eval],
              fun z hz => by cases hz; exact Nat.lt_succ_self _, hstr,
              fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)⟩
          · right; exact hfail

/-- **Full simulation of `operandRaw64Big f fc a`** (memory unchanged, zero failure!):
for any numeric value `.lit (.nat n)` (of arbitrary precision `n`!) or `.erased`,
produces `UInt64.ofNat (n % 2^64)` or `0` while keeping every register `< st.fresh` unchanged! -/
theorem operandRaw64Big_full_sim {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word} {D : Nat → Prop} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandRaw64Big f fc a).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {v : Own.RVal}
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (ha : Own.evalArg ρ a = some v)
    (hvar : ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased)
    (hval : (∃ n, v = .lit (.nat n)) ∨ (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word))) :
    ∃ c ρl' w,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      la.eval ρl' = some w ∧ ArgReads st'.fresh la ∧
      (∀ n, v = .lit (.nat n) → w = UInt64.ofNat (n % 2 ^ 64)) ∧
      (v = .erased → w = 0) ∧
      ∀ z, z < st.fresh → ρl'[z]? = ρl[z]? := by
  cases a with
  | erased =>
    simp only [operandRaw64Big, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
    exact ⟨0, ρl, 0, .refl _, rfl, (fun _ h => by cases h), (fun _ h => by cases h), fun _ => rfl, fun _ _ => rfl⟩
  | lit l =>
    cases l with
    | str _ =>
      simp [operandRaw64Big, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.run, Functor.map, Except.map] at hrun
    | nat n =>
      simp only [operandRaw64Big, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
      exact ⟨0, ρl, UInt64.ofNat (n % 2 ^ 64), .refl _, rfl, (fun _ h => by cases h),
        (fun _ h => by cases h; rfl), (fun h => by cases h), fun _ _ => rfl⟩
  | var y =>
    obtain ⟨hDy, hneE⟩ := hvar y rfl
    simp only [Own.evalArg] at ha
    obtain ⟨wy, hwy, hvy⟩ := hρ.val ha hDy
    have hyLt : y < st.fresh := Nat.lt_of_lt_of_le (hρ.dom ha) hsup
    unfold operandRaw64Big at hrun; dsimp only at hrun
    cases hrep : fc.varRep y with
    | erased => exact absurd hrep hneE
    | word =>
      simp only [hrep, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [hrep] at hvy
      refine ⟨0, ρl, wy, .refl _, by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt,
        ?_, ?_, fun _ _ => rfl⟩
      · intro n hv; subst hv
        obtain ⟨hnlt, rfl⟩ := hvy
        rw [Nat.mod_eq_of_lt hnlt]
      · intro hv; subst hv; exact hvy
    | tobj =>
      simp only [hrep] at hrun
      obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
      rw [freshReg_run] at hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨_, st2, hnl, hpure⟩ := run_bind hrest
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨rfl, rfl⟩ := hpure
      rcases hval with ⟨n, rfl⟩ | ⟨rfl, hbad⟩
      · rw [hrep] at hvy
        have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
        obtain ⟨c, ρl', hstar, hrx', hframe⟩ :=
          natValLow64_full_sim (sup := st.fresh + 1) hF hH hnl hC hl1 (Nat.le_refl _)
            ρl mem rest hwy (SafeNatVal.toNatVal hvy)
        have hle : st.fresh + 1 ≤ st2.fresh := by
          simp only [natValLow64, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
            StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hnl
          rw [← hnl]; exact Nat.le_succ_of_le (Nat.le_succ _)
        refine ⟨c, ρl', UInt64.ofNat (n % 2 ^ 64), hstar, by simp [Lir.Arg.eval, hrx'], ?_,
          (fun _ h => by cases h; rfl), (fun h => by cases h), ?_⟩
        · intro z hz; cases hz
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self st.fresh) hle
        · intro z hz
          exact hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)
      · rcases hbad with h1 | ⟨y', h1, h2⟩
        · cases h1
        · cases h1; rw [hrep] at h2; cases h2
    | obj =>
      simp only [hrep] at hrun
      obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
      rw [freshReg_run] at hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨_, st2, hub, hpure⟩ := run_bind hrest
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨rfl, rfl⟩ := hpure
      rcases hval with ⟨n, rfl⟩ | ⟨rfl, hbad⟩
      · rw [hrep] at hvy
        have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
        obtain ⟨c, ρl', hstar, hrx', hframe⟩ :=
          unbox64OrBigNat_full_sim (sup := st.fresh + 1) hF hH hub hC hl1 (Nat.le_refl _)
            (Nat.lt_succ_of_lt hyLt) ρl mem rest hwy hvy
        have hle : st.fresh + 1 ≤ st2.fresh := by
          simp only [unbox64OrBigNat, newLabel, close, openAt, freshReg, put, loc, StateT.run, bind,
            StateT.bind, pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
            MonadState.modifyGet, Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq, true_and] at hub
          rw [← hub]; repeat (first | exact Nat.le_refl _ | apply Nat.le_succ_of_le)
        refine ⟨c, ρl', UInt64.ofNat (n % 2 ^ 64), hstar, by simp [Lir.Arg.eval, hrx'], ?_,
          (fun _ h => by cases h; rfl), (fun h => by cases h), ?_⟩
        · intro z hz; cases hz
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self st.fresh) hle
        · intro z hz
          exact hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)
      · rcases hbad with h1 | ⟨y', h1, h2⟩
        · cases h1
        · cases h1; rw [hrep] at h2; cases h2

/-- **Inductive lift of `operandRaw64Big_full_sim`** over a list of numeric arguments `as`. -/
theorem operandsRaw64Big_full_sim {f : FunId} {T : Tables} {fc : Fir.Rep.FunCert}
    {lp : Lir.Program} {ctx : Word} {D : Nat → Prop} {sup fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {as : List Fir.Arg} {las : List Lir.Arg} {st st' : St}
    (hrun : (operandsRaw64Big f fc as).run st = .ok (las, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {ns : List Nat}
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (has : Own.evalArgs ρ as = some (ns.map fun n => Own.RVal.lit (.nat n)))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) :
    ∃ c ρl' ws,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      Lir.evalArgs ρl' las = some ws ∧
      (∀ la ∈ las, ArgReads st'.fresh la) ∧
      ListRel (fun n w => w = UInt64.ofNat (n % 2 ^ 64)) ns ws ∧
      ∀ z, z < st.fresh → ρl'[z]? = ρl[z]? := by
  induction as generalizing las st st' ρl ns with
  | nil =>
    simp only [operandsRaw64Big, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    cases ns with
    | nil =>
      exact ⟨0, ρl, [], .refl _, rfl, (fun _ h => by cases h), .nil, fun _ _ => rfl⟩
    | cons _ _ => simp [Own.evalArgs] at has
  | cons a restAs ih =>
    cases ns with
    | nil =>
      simp only [List.map_nil, Own.evalArgs] at has
      cases h1 : Own.evalArg ρ a with
      | none => simp [h1] at has
      | some _ =>
        cases h2 : Own.evalArgs ρ restAs with
        | none => simp [h1, h2] at has
        | some _ => simp [h1, h2] at has
    | cons n restNs =>
      simp only [List.map_cons, Own.evalArgs] at has
      cases ha : Own.evalArg ρ a with
      | none => simp [ha] at has
      | some v =>
        cases hrest : Own.evalArgs ρ restAs with
        | none => simp [ha, hrest] at has
        | some vs =>
          simp only [ha, hrest, Option.some.injEq, List.cons.injEq] at has
          obtain ⟨rfl, rfl⟩ := has
          unfold operandsRaw64Big at hrun
          obtain ⟨la, st1, hr1, hrRest⟩ := run_bind hrun
          obtain ⟨las1, st2, hr2, hpure⟩ := run_bind hrRest
          simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hpure
          obtain ⟨rfl, rfl⟩ := hpure
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandRaw64Big_safe f fc a hr1 hl ho
          obtain ⟨hg2, hl2, ho2⟩ := SafeM.operandsRaw64Big_safe f fc restAs hr2 hl1 ho1
          have hC1 : Ext C st1 := hg2.ext hC
          obtain ⟨c1, ρl1, w1, hst1, hla1, hread1, hw1, -, hfr1⟩ :=
            operandRaw64Big_full_sim hF hH hr1 hC1 hl hsup hρ ha
              (hvars a (by simp)) (.inl ⟨n, rfl⟩)
          have hρ1 : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl1 :=
            hρ.frame (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hsup))
          obtain ⟨c2, ρl2, ws2, hst2, hlas2, hread2, hrel2, hfr2⟩ :=
            ih hr2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh) hρ1 hrest
              (fun b hb => hvars b (by simp [hb]))
          have hla2 : la.eval ρl2 = some w1 := arg_eval_agree hread1 hfr2 hla1
          refine ⟨c1 + c2, ρl2, w1 :: ws2, hst1.trans hst2, ?_, ?_,
            .cons (hw1 n rfl) hrel2, fun z hz => (hfr2 z (Nat.lt_of_lt_of_le hz hg1.fresh)).trans (hfr1 z hz)⟩
          · simp [Lir.evalArgs_cons, hla2, hlas2]
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact fun z hz => Nat.lt_of_lt_of_le (hread1 z hz) hg2.fresh
            · exact hread2 x hx'

/-- **Full simulation of `operandNatValBig f fc sc bc a`**:
produces a `SafeNatVal` word for any numeric argument (`.word`, `.obj`, `.tobj`, or `.lit (.nat n)`)
under `BigHeapExt` + `BumpAt` + `FailsNoOvf`. -/
theorem operandNatValBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandNatValBig f fc sc bc a).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {n : Nat}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (ha : Own.evalArg ρ a = some (.lit (.nat n)))
    (hvar : ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        la.eval ρl' = some w ∧ ArgReads st'.fresh la ∧
        SafeNatVal ctx b' lim mem' n w ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases a with
  | var y =>
    obtain ⟨hDy, hneE⟩ := hvar y rfl
    simp only [Own.evalArg] at ha
    obtain ⟨wy, hwy, hvy⟩ := hρ.val ha hDy
    have hyLt : y < st.fresh := Nat.lt_of_lt_of_le (hρ.dom ha) hsup
    unfold operandNatValBig at hrun; dsimp only at hrun
    cases hrep : fc.varRep y with
    | erased => exact absurd hrep hneE
    | tobj =>
      simp only [hrep, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [hrep] at hvy
      left
      exact ⟨0, ρl, mem, b, wy, .refl _, .refl ctx mem, hb, Nat.le_refl _,
        by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt, hvy, fun _ _ => rfl⟩
    | word =>
      simp only [hrep] at hrun
      obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
      rw [freshReg_run] at hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨_, st2, hpr, hpure⟩ := run_bind hrest
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨rfl, rfl⟩ := hpure
      rw [hrep] at hvy
      obtain ⟨hnlt, rfl⟩ := hvy
      have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
      rcases promoteRaw64ToNatVal_full_sim (sup := st.fresh + 1) hF hH hpr hC hl1 (Nat.le_refl _)
          (fun z hz => by cases hz; exact Nat.lt_succ_of_lt hyLt) ρl mem rest hb hwy with
        ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', hnv, hrx', hframe⟩ | hfail
      · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnlt] at hnv
        have hle : st.fresh + 1 ≤ st2.fresh :=
          (SafeM.promoteRaw64ToNatVal_safe st.fresh (.v y) hpr hl1 ho).1.fresh
        left
        exact ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', by simp [Lir.Arg.eval, hrx'],
          fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, hnv,
          fun z hz => hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
      · right; exact hfail
    | obj =>
      simp only [hrep] at hrun
      obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
      rw [freshReg_run] at hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨_, st2, hot, hpure⟩ := run_bind hrest
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
      obtain ⟨rfl, rfl⟩ := hpure
      rw [hrep] at hvy
      have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
      rcases objToNatVal_full_sim (sup := st.fresh + 1) hF hH hot hC hl1 (Nat.le_refl _)
          (Nat.lt_succ_of_lt hyLt) ρl mem rest hb hwy hvy with
        ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', hnv, hrx', hframe⟩ | hfail
      · have hle : st.fresh + 1 ≤ st2.fresh :=
          (SafeM.objToNatVal_safe st.fresh (.v y) hot hl1 ho).1.fresh
        left
        exact ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', by simp [Lir.Arg.eval, hrx'],
          fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, hnv,
          fun z hz => hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
      · right; exact hfail
  | lit l =>
    exact operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h)
  | erased => simp [Own.evalArg] at ha

/-- **Inductive lift of `operandNatValBig_full_sim`** over a list of numeric arguments `as`. -/
theorem operandsNatValBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {as : List Fir.Arg} {las : List Lir.Arg} {st st' : St}
    (hrun : (operandsNatValBig f fc sc bc as).run st = .ok (las, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {ns : List Nat}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (has : Own.evalArgs ρ as = some (ns.map fun n => Own.RVal.lit (.nat n)))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) :
    (∃ c ρl' mem' b' ws,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        Lir.evalArgs ρl' las = some ws ∧
        (∀ la ∈ las, ArgReads st'.fresh la) ∧
        ListRel (SafeNatVal ctx b' lim mem') ns ws ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  induction as generalizing las st st' ρl mem b ns with
  | nil =>
    simp only [operandsNatValBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    cases ns with
    | nil =>
      left
      exact ⟨0, ρl, mem, b, [], .refl _, .refl ctx mem, hb, Nat.le_refl _,
        rfl, (fun _ h => by cases h), .nil, fun _ _ => rfl⟩
    | cons _ _ => simp [Own.evalArgs] at has
  | cons a restAs ih =>
    cases ns with
    | nil =>
      simp only [List.map_nil, Own.evalArgs] at has
      cases h1 : Own.evalArg ρ a with
      | none => simp [h1] at has
      | some _ =>
        cases h2 : Own.evalArgs ρ restAs with
        | none => simp [h1, h2] at has
        | some _ => simp [h1, h2] at has
    | cons n restNs =>
      simp only [List.map_cons, Own.evalArgs] at has
      cases ha : Own.evalArg ρ a with
      | none => simp [ha] at has
      | some v =>
        cases hrest : Own.evalArgs ρ restAs with
        | none => simp [ha, hrest] at has
        | some vs =>
          simp only [ha, hrest, Option.some.injEq, List.cons.injEq] at has
          obtain ⟨rfl, rfl⟩ := has
          unfold operandsNatValBig at hrun
          obtain ⟨la, st1, hr1, hrRest⟩ := run_bind hrun
          obtain ⟨las1, st2, hr2, hpure⟩ := run_bind hrRest
          simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hpure
          obtain ⟨rfl, rfl⟩ := hpure
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandNatValBig_safe f fc sc bc a hr1 hl ho
          obtain ⟨hg2, hl2, ho2⟩ := SafeM.operandsNatValBig_safe f fc sc bc restAs hr2 hl1 ho1
          have hC1 : Ext C st1 := hg2.ext hC
          rcases operandNatValBig_full_sim henv hF hH hr1 hC1 hl ho hsup hb hρ ha
              (hvars a (by simp)) with
            ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hla1, hread1, hnv1, hfr1⟩ | hfail1
          · have hρ1 : RepEnvRel T fc Pw D sup ctx b1 lim mem1 ρ ρl1 :=
              (hρ.mono hb hb1 hext1 hble1 (List.prefix_refl _)).frame
                (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hsup))
            rcases ih hr2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh) hb1 hρ1 hrest
                (fun x hx => hvars x (by simp [hx])) with
              ⟨c2, ρl2, mem2, b2, ws2, hst2, hext2, hb2, hble2, hlas2, hread2, hrel2, hfr2⟩ | hfail2
            · have hla2 : la.eval ρl2 = some w1 := arg_eval_agree hread1 hfr2 hla1
              left
              refine ⟨c1 + c2, ρl2, mem2, b2, w1 :: ws2, hst1.trans hst2,
                hext1.trans hext2, hb2, Nat.le_trans hble1 hble2,
                by simp [Lir.evalArgs_cons, hla2, hlas2], ?_,
                .cons (hnv1.mono_ext hb1 hb2 hext2 hble2) hrel2,
                fun z hz => (hfr2 z (Nat.lt_of_lt_of_le hz hg1.fresh)).trans (hfr1 z hz)⟩
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact fun z hz => Nat.lt_of_lt_of_le (hread1 z hz) hg2.fresh
              · exact hread2 x hx'
            · right; exact hfail2.prepend hst1
          · right; exact hfail1

/-- **Full simulation of `operandAtRepBig f fc a expected sc bc`** across all 4 target
representations (`.word`, `.tobj`, `.obj`, `.erased`) under `ArgCompatRep`. -/
theorem operandAtRepBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {expected : Fir.Rep} {la : Lir.Arg}
    (hrun : (operandAtRepBig f fc a expected sc bc).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {v : Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (ha : Own.evalArg ρ a = some v)
    (hcompat : ArgCompatRep fc a expected)
    (hvar : ∀ y, a = .var y → ¬ D y)
    (hvalWord : expected = .word → (∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word)))
    (hvalProm : (expected = .tobj ∨ expected = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, v = .lit (.nat n)) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        la.eval ρl' = some w ∧ ArgReads st'.fresh la ∧
        RepValBig T Pw ctx b' lim mem' expected v w ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases expected with
  | erased =>
    simp only [operandAtRepBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    left
    exact ⟨0, ρl, mem, b, erasedWord, .refl _, .refl ctx mem, hb, Nat.le_refl _,
      rfl, (fun _ h => by cases h), trivial, fun _ _ => rfl⟩
  | word =>
    unfold operandAtRepBig at hrun; dsimp only at hrun
    rcases hvalWord rfl with ⟨n, rfl, hnlt⟩ | ⟨rfl, hEr⟩
    · obtain ⟨c, ρl', w, hstar, hla, hread, hwn, -, hfr⟩ :=
        operandRaw64Big_full_sim hF hH hrun hC hl hsup hρ ha
          (fun y hy => ⟨hvar y hy, by rw [hy] at hcompat; exact hcompat⟩) (.inl ⟨n, rfl⟩)
      left
      exact ⟨c, ρl', mem, b, w, hstar, .refl ctx mem, hb, Nat.le_refl _, hla, hread,
        ⟨hnlt, by rw [hwn n rfl, Nat.mod_eq_of_lt hnlt]⟩, hfr⟩
    · obtain ⟨c, ρl', w, hstar, hla, hread, -, hwe, hfr⟩ :=
        operandRaw64Big_full_sim hF hH hrun hC hl hsup hρ ha
          (fun y hy => ⟨hvar y hy, by rw [hy] at hcompat; exact hcompat⟩) (.inr ⟨rfl, hEr⟩)
      left
      exact ⟨c, ρl', mem, b, w, hstar, .refl ctx mem, hb, Nat.le_refl _, hla, hread, hwe rfl, hfr⟩
  | tobj =>
    cases a with
    | var y =>
      have hDy := hvar y rfl
      simp only [Own.evalArg] at ha
      obtain ⟨wy, hwy, hvy⟩ := hρ.val ha hDy
      have hyLt : y < st.fresh := Nat.lt_of_lt_of_le (hρ.dom ha) hsup
      unfold operandAtRepBig at hrun; dsimp only at hrun
      simp only [ArgCompatRep] at hcompat
      rcases hcompat with hrep | hrep
      · simp only [hrep, BEq.rfl, ↓reduceIte] at hrun
        obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
        rw [freshReg_run] at hfr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        obtain ⟨_, st2, hpr, hpure⟩ := run_bind hrest
        simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        obtain ⟨n, rfl⟩ := hvalProm (.inl rfl) y rfl hrep
        rw [hrep] at hvy
        obtain ⟨hnlt, rfl⟩ := hvy
        have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
        rcases promoteRaw64ToNatVal_full_sim (sup := st.fresh + 1) hF hH hpr hC hl1 (Nat.le_refl _)
            (fun z hz => by cases hz; exact Nat.lt_succ_of_lt hyLt) ρl mem rest hb hwy with
          ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', hnv, hrx', hframe⟩ | hfail
        · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnlt] at hnv
          have hle := (SafeM.promoteRaw64ToNatVal_safe st.fresh (.v y) hpr hl1 ho).1.fresh
          left
          exact ⟨c, ρl', mem', b', w', hstar, hext, hb', hble', by simp [Lir.Arg.eval, hrx'],
            fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle, hnv,
            fun z hz => hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
        · right; exact hfail
      · simp only [hrep] at hrun
        cases hrun
        rw [hrep] at hvy
        left
        exact ⟨0, ρl, mem, b, wy, .refl _, .refl ctx mem, hb, Nat.le_refl _,
          by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt, hvy, fun _ _ => rfl⟩
    | lit l =>
      simp only [operandAtRepBig] at hrun
      exact operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h)
    | erased =>
      simp only [operandAtRepBig] at hrun
      exact operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h)
  | obj =>
    cases a with
    | var y =>
      have hDy := hvar y rfl
      simp only [Own.evalArg] at ha
      obtain ⟨wy, hwy, hvy⟩ := hρ.val ha hDy
      have hyLt : y < st.fresh := Nat.lt_of_lt_of_le (hρ.dom ha) hsup
      unfold operandAtRepBig at hrun; dsimp only at hrun
      simp only [ArgCompatRep] at hcompat
      cases hrep : fc.varRep y with
      | erased => exact absurd hrep hcompat
      | word =>
        simp only [hrep, BEq.rfl, ↓reduceIte] at hrun
        obtain ⟨r, st1, hfr, hrest⟩ := run_bind hrun
        rw [freshReg_run] at hfr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
        obtain ⟨rfl, rfl⟩ := hfr
        obtain ⟨_, st2, hbx, hpure⟩ := run_bind hrest
        simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        obtain ⟨n, rfl⟩ := hvalProm (.inr rfl) y rfl hrep
        rw [hrep] at hvy
        obtain ⟨hnlt, rfl⟩ := hvy
        have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
        rcases box64_full_sim (sup := st.fresh + 1) hF hH hbx hC hl1 ho (Nat.le_refl _)
            (Nat.lt_succ_self _) (fun z hz => by cases hz; exact Nat.lt_succ_of_lt hyLt)
            ρl mem rest hb hwy with
          ⟨c, ρl', mem', b', hstar, hext, hb', hble', hsbx, hrx', hframe⟩ | hfail
        · rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnlt] at hsbx
          have hle := (SafeM.box64_safe st.fresh (.v y) hbx hl1 ho).1.fresh
          left
          exact ⟨c, ρl', mem', b', b, hstar, hext, hb', hble', by simp [Lir.Arg.eval, hrx'],
            fun z hz => by cases hz; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle,
            Or.inr hsbx, fun z hz => hframe z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
        · right; exact hfail
      | tobj =>
        simp only [hrep] at hrun
        cases hrun
        rw [hrep] at hvy
        left
        exact ⟨0, ρl, mem, b, wy, .refl _, .refl ctx mem, hb, Nat.le_refl _,
          by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt, hvy.tobj_to_obj,
          fun _ _ => rfl⟩
      | obj =>
        simp only [hrep] at hrun
        cases hrun
        rw [hrep] at hvy
        left
        exact ⟨0, ρl, mem, b, wy, .refl _, .refl ctx mem, hb, Nat.le_refl _,
          by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt, hvy, fun _ _ => rfl⟩
    | lit l =>
      cases l with
      | nat n =>
        simp only [Own.evalArg, Option.some.injEq] at ha; subst ha
        unfold operandAtRepBig at hrun; dsimp only at hrun
        split at hrun
        · rename_i hlt
          simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          left
          exact ⟨0, ρl, mem, b, UInt64.ofNat (2 * n + 1), .refl _, .refl ctx mem, hb, Nat.le_refl _,
            rfl, (fun _ h => by cases h), Or.inl (SafeNatVal.small (natWord_of_lt hlt)), fun _ _ => rfl⟩
        · rcases operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ rfl (fun _ h => by cases h) with
            ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv, hfr⟩ | hfail
          · exact Or.inl ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv.tobj_to_obj, hfr⟩
          · exact Or.inr hfail
      | str s =>
        simp only [operandAtRepBig] at hrun
        rcases operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h) with
          ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv, hfr⟩ | hfail
        · exact Or.inl ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv.tobj_to_obj, hfr⟩
        · exact Or.inr hfail
    | erased =>
      simp only [operandAtRepBig] at hrun
      rcases operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h) with
        ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv, hfr⟩ | hfail
      · exact Or.inl ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv.tobj_to_obj, hfr⟩
      · exact Or.inr hfail

/-- **Inductive lift of `operandAtRepBig_full_sim`** over `as` and target reps `rs`. -/
theorem operandsAtRepsBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {as : List Fir.Arg} {rs : List Fir.Rep} {las : List Lir.Arg} {st st' : St}
    (hrun : (operandsAtRepsBig f fc as rs sc bc).run st = .ok (las, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {vs : List Own.RVal}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (has : Own.evalArgs ρ as = some vs)
    (hcompat : ∀ i a, as[i]? = some a → ArgCompatRep fc a (rs.getD i .tobj))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y)
    (hvalWord : ∀ i a v, as[i]? = some a → vs[i]? = some v → rs.getD i .tobj = .word →
      (∃ n, v = .lit (.nat n) ∧ n < 2 ^ 64) ∨
      (v = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ fc.varRep y = .word)))
    (hvalProm : ∀ i a v, as[i]? = some a → vs[i]? = some v →
      (rs.getD i .tobj = .tobj ∨ rs.getD i .tobj = .obj) →
      ∀ y, a = .var y → fc.varRep y = .word → ∃ n, v = .lit (.nat n)) :
    (∃ c ρl' mem' b' ws,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        Lir.evalArgs ρl' las = some ws ∧
        (∀ la ∈ las, ArgReads st'.fresh la) ∧
        ws.length = vs.length ∧
        (∀ i v w, vs[i]? = some v → ws[i]? = some w →
          RepValBig T Pw ctx b' lim mem' (rs.getD i .tobj) v w) ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  induction as generalizing rs las st st' ρl mem b vs with
  | nil =>
    simp only [operandsAtRepsBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [Own.evalArgs, Option.some.injEq] at has; subst has
    left
    exact ⟨0, ρl, mem, b, [], .refl _, .refl ctx mem, hb, Nat.le_refl _,
      rfl, (fun _ h => by cases h), rfl, (fun _ _ _ h => by simp at h), fun _ _ => rfl⟩
  | cons a restAs ih =>
    simp only [Own.evalArgs] at has
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at has
    | some v =>
      cases hrest : Own.evalArgs ρ restAs with
      | none => simp [ha, hrest] at has
      | some vsRest =>
        simp only [ha, hrest, Option.some.injEq] at has
        subst has
        unfold operandsAtRepsBig at hrun
        obtain ⟨la, st1, hr1, hrRest⟩ := run_bind hrun
        obtain ⟨las1, st2, hr2, hpure⟩ := run_bind hrRest
        simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hpure
        obtain ⟨rfl, rfl⟩ := hpure
        obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandAtRepBig_safe f fc a (rs.headD .tobj) sc bc hr1 hl ho
        obtain ⟨hg2, hl2, ho2⟩ := SafeM.operandsAtRepsBig_safe f fc restAs rs.tail sc bc hr2 hl1 ho1
        have hC1 : Ext C st1 := hg2.ext hC
        have hhd : rs.headD .tobj = rs.getD 0 .tobj := by cases rs <;> rfl
        have htl : ∀ i, rs.tail.getD i .tobj = rs.getD (i + 1) .tobj := by
          intro i; cases rs <;> simp [List.getD]
        rcases operandAtRepBig_full_sim henv hF hH hr1 hC1 hl ho hsup hb hρ ha
            (hhd ▸ hcompat 0 a rfl) (hvars a (by simp))
            (fun h => hvalWord 0 a v rfl rfl (hhd.symm.trans h))
            (fun h => hvalProm 0 a v rfl rfl (hhd ▸ h)) with
          ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hla1, hread1, hv1, hfr1⟩ | hfail1
        · have hρ1 : RepEnvRel T fc Pw D sup ctx b1 lim mem1 ρ ρl1 :=
            (hρ.mono hb hb1 hext1 hble1 (List.prefix_refl _)).frame
              (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hsup))
          rcases ih hr2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh) hb1 hρ1 hrest
              (fun i x hx => htl i ▸ hcompat (i + 1) x hx)
              (fun x hx => hvars x (by simp [hx]))
              (fun i x vx hx hvx hw => hvalWord (i + 1) x vx hx hvx ((htl i).symm.trans hw))
              (fun i x vx hx hvx hp => hvalProm (i + 1) x vx hx hvx (htl i ▸ hp)) with
            ⟨c2, ρl2, mem2, b2, ws2, hst2, hext2, hb2, hble2, hlas2, hread2, hlen2, hrel2, hfr2⟩ | hfail2
          · have hla2 : la.eval ρl2 = some w1 := arg_eval_agree hread1 hfr2 hla1
            left
            refine ⟨c1 + c2, ρl2, mem2, b2, w1 :: ws2, hst1.trans hst2,
              hext1.trans hext2, hb2, Nat.le_trans hble1 hble2,
              by simp [Lir.evalArgs_cons, hla2, hlas2], ?_, by simp [hlen2], ?_,
              fun z hz => (hfr2 z (Nat.lt_of_lt_of_le hz hg1.fresh)).trans (hfr1 z hz)⟩
            · intro x hx
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact fun z hz => Nat.lt_of_lt_of_le (hread1 z hz) hg2.fresh
              · exact hread2 x hx'
            · intro i vx wx hvx hwx
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hvx hwx
                subst hvx; subst hwx
                rw [← hhd]
                exact hv1.mono hb1 hb2 hext2 hble2 (List.prefix_refl _)
              | succ j =>
                simp only [List.getElem?_cons_succ] at hvx hwx
                rw [← htl j]
                exact hrel2 j vx wx hvx hwx
          · right; exact hfail2.prepend hst1
        · right; exact hfail1

/-- Helper: retagging a 64-bit word `w` produces an odd word `2 * w + 1 (mod 2^64)`. -/
theorem retag_odd_mod64 (w : Word) :
    let u := w + w * X86.Scale.one.word + Lir.dispWord 1
    u &&& 1 = 1 ∧ (u >>> 1).toNat = w.toNat % 2 ^ 63 := by
  have hu : w + w * X86.Scale.one.word + Lir.dispWord 1 = UInt64.ofNat (2 * w.toNat + 1) := by
    apply UInt64.toNat_inj.mp
    rw [show X86.Scale.one.word = 1 from rfl, show Lir.dispWord 1 = 1 from rfl, UInt64.mul_one,
      UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [show (1 : Word).toNat = 1 from rfl, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  dsimp only
  rw [hu]
  have hto : (UInt64.ofNat (2 * w.toNat + 1)).toNat = (2 * w.toNat + 1) % 2 ^ 64 := UInt64.toNat_ofNat'
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, hto, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]
    have : ((2 * w.toNat + 1) % 2 ^ 64) % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ 64 := by decide
      rw [Nat.mod_mod_of_dvd _ h2]; omega
    exact this
  · rw [UInt64.toNat_shiftRight, hto, show (1 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have : (2 * w.toNat + 1) % 2 ^ 64 = 2 * (w.toNat % 2 ^ 63) + 1 := by omega
    rw [this]; omega

/-- Narrow-operand value predicate: either a true `SafeNatVal` (for `.tobj`/`.lit`), OR an odd
retagged word `2 * (n % 2^63) + 1` (exact `natWord n` whenever `n < 2^63`, and exact mod `w.size`
for any narrow width `w ≠ .w64`!). -/
def NarrowArgVal (ctx b lim : Word) (m : Memory) (n : Nat) (w : Word) : Prop :=
  SafeNatVal ctx b lim m n w ∨ (w &&& 1 = 1 ∧ (w >>> 1).toNat = n % 2 ^ 63)

theorem NarrowArgVal.of_lt_limit {ctx b lim : Word} {m : Memory} {n : Nat} {w : Word}
    (h : NarrowArgVal ctx b lim m n w) (hlt : n < Rt.natLimit) : Rt.natWord n = some w := by
  rcases h with hnv | ⟨hodd, hshr⟩
  · cases hnv with
    | small hw => exact hw
    | big hc => have := hc.toCell.ge_limit; omega
  · have hlt' : n < 2 ^ 63 := hlt
    rw [Nat.mod_eq_of_lt hlt'] at hshr
    have hwEq : w = UInt64.ofNat (2 * n + 1) := by
      apply UInt64.toNat_inj.mp
      have h1 : w.toNat % 2 = 1 := by
        have := congrArg UInt64.toNat hodd
        rw [UInt64.toNat_and, show (1 : Word).toNat = 1 from rfl, Nat.and_one_is_mod] at this
        exact this
      have h2 : w.toNat / 2 = n := by
        rw [UInt64.toNat_shiftRight, show (1 : Word).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by decide : 1 < 64), Nat.shiftRight_eq_div_pow, Nat.pow_one] at hshr
        exact hshr
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hwEq]
    exact natWord_of_lt hlt

theorem NarrowArgVal.mono_ext {ctx b₁ b₂ lim : Word} {m₁ m₂ : Memory} {n : Nat} {w : Word}
    (hb₁ : BumpAt ctx m₁ b₁ lim) (hb₂ : BumpAt ctx m₂ b₂ lim)
    (hext : BigHeapExt ctx m₁ m₂) (hle : b₁.toNat ≤ b₂.toNat)
    (h : NarrowArgVal ctx b₁ lim m₁ n w) : NarrowArgVal ctx b₂ lim m₂ n w := by
  rcases h with hnv | hodd
  · exact Or.inl (hnv.mono_ext hb₁ hb₂ hext hle)
  · exact Or.inr hodd

/-- **Full simulation of `operandNarrowRepBig f fc sc bc a`**. -/
theorem operandNarrowRepBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {st st' : St} {a : Fir.Arg} {la : Lir.Arg}
    (hrun : (operandNarrowRepBig f fc sc bc a).run st = .ok (la, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {n : Nat}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (ha : Own.evalArg ρ a = some (.lit (.nat n)))
    (hvar : ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) :
    (∃ c ρl' mem' b' w,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        la.eval ρl' = some w ∧ ArgReads st'.fresh la ∧
        NarrowArgVal ctx b' lim mem' n w ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  cases a with
  | var y =>
    obtain ⟨hDy, hneE⟩ := hvar y rfl
    simp only [Own.evalArg] at ha
    obtain ⟨wy, hwy, hvy⟩ := hρ.val ha hDy
    have hyLt : y < st.fresh := Nat.lt_of_lt_of_le (hρ.dom ha) hsup
    unfold operandNarrowRepBig at hrun; dsimp only at hrun
    cases hrep : fc.varRep y with
    | erased => exact absurd hrep hneE
    | tobj =>
      simp only [hrep, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [hrep] at hvy
      left
      exact ⟨0, ρl, mem, b, wy, .refl _, .refl ctx mem, hb, Nat.le_refl _,
        by simp [Lir.Arg.eval, hwy], fun z hz => by cases hz; exact hyLt, Or.inl hvy, fun _ _ => rfl⟩
    | word =>
      simp only [hrep] at hrun
      rw [temp_run] at hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [hrep] at hvy
      obtain ⟨hnlt, rfl⟩ := hvy
      obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st.fresh (retag (.v y))] (st.fresh + 1) hC ho
      let u : Word := UInt64.ofNat n + UInt64.ofNat n * X86.Scale.one.word + Lir.dispWord 1
      have hxe : Lir.execList ρl mem ctx [.assign st.fresh (retag (.v y))] = some (ρl.insert st.fresh u, mem) := by
        simp [lir_eval, retag, hwy, u]
      have hstar := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
        (pre := st.acc.reverse) (post := post) hF hB
        (by simpa [List.reverse_cons, List.append_assoc] using hbody)
        (by simp [Lir.Stmt.isCall]) hxe
      simp only [List.length_reverse] at hstar
      have hmod := retag_odd_mod64 (UInt64.ofNat n)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hnlt] at hmod
      left
      exact ⟨0, ρl.insert st.fresh u, mem, b, u, by simpa [List.length_cons] using hstar,
        .refl ctx mem, hb, Nat.le_refl _, by simp [Lir.Arg.eval],
        (fun z hz => by cases hz; exact Nat.lt_succ_self _), Or.inr hmod,
        fun z hz => Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)⟩
    | obj =>
      simp only [hrep] at hrun
      obtain ⟨u, st1, hfr, hrest⟩ := run_bind hrun
      rw [freshReg_run] at hfr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨_, st2, hub, htmp⟩ := run_bind hrest
      rw [temp_run] at htmp
      simp only [Except.ok.injEq, Prod.mk.injEq] at htmp
      obtain ⟨rfl, rfl⟩ := htmp
      rw [hrep] at hvy
      have hl1 : Labels { st with fresh := st.fresh + 1 } := ⟨hl.cur, hl.done⟩
      obtain ⟨hgub, hl2, ho2⟩ := SafeM.unbox64OrBigNat_safe st.fresh (.v y) hub hl1 ho
      have hgTmp : Grows st2 { st2 with fresh := st2.fresh + 1, acc := .assign st2.fresh (retag (.v st.fresh)) :: st2.acc } :=
        (SafeM.temp_safe (retag (.v st.fresh)) (temp_run st2 (retag (.v st.fresh))) hl2 ho2).1
      have hC2 : Ext C st2 := hgTmp.ext hC
      obtain ⟨c1, ρl1, hst1, hru1, hfr1⟩ :=
        unbox64OrBigNat_full_sim (sup := st.fresh + 1) hF hH hub hC2 hl1 (Nat.le_refl _)
          (Nat.lt_succ_of_lt hyLt) ρl mem rest hwy hvy
      obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.assign st2.fresh (retag (.v st.fresh))] (st2.fresh + 1) hC ho2
      let low : Word := UInt64.ofNat (n % 2 ^ 64)
      let uv : Word := low + low * X86.Scale.one.word + Lir.dispWord 1
      have hxe : Lir.execList ρl1 mem ctx [.assign st2.fresh (retag (.v st.fresh))] =
          some (ρl1.insert st2.fresh uv, mem) := by
        simp [lir_eval, retag, hru1, low, uv]
      have hst2 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
        (pre := st2.acc.reverse) (post := post) hF hB
        (by simpa [List.reverse_cons, List.append_assoc] using hbody)
        (by simp [Lir.Stmt.isCall]) hxe
      simp only [List.length_reverse] at hst2
      have hmod := retag_odd_mod64 low
      have hlowMod : low.toNat % 2 ^ 63 = n % 2 ^ 63 := by
        simp only [low, UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64)]
      rw [hlowMod] at hmod
      have hle2 : st.fresh + 1 ≤ st2.fresh := hgub.fresh
      left
      exact ⟨c1 + 0, ρl1.insert st2.fresh uv, mem, b, uv,
        hst1.trans (by simpa [List.length_cons] using hst2),
        .refl ctx mem, hb, Nat.le_refl _, by simp [Lir.Arg.eval],
        (fun z hz => by cases hz; exact Nat.lt_succ_self _), Or.inr hmod,
        fun z hz => by
          rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz) hle2))]
          exact hfr1 z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)⟩
  | lit _ =>
    rcases operandBig_safe_sim henv hF hH hrun hC ho hsup hb hρ ha (fun _ h => by cases h) with
      ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, hv, hfr⟩ | hfail
    · exact Or.inl ⟨c, ρl', mem', b', w, hstar, hext, hb', hble', hla, hread, Or.inl hv, hfr⟩
    · exact Or.inr hfail
  | erased => simp [Own.evalArg] at ha

/-- **Inductive lift of `operandNarrowRepBig_full_sim`** over `as`. -/
theorem operandsNarrowRepBig_full_sim {f : FunId} {T : Tables} {procs : BigNatProcs}
    {fc : Fir.Rep.FunCert} {sc : StrCtx} {bc : BigNatLitCtx} {tWord fWord : Word}
    {lp : Lir.Program} {ctx : Word}
    (henv : BigNatRuntimeEnv lp ctx procs sc bc tWord fWord)
    {D : Nat → Prop} {sup fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {as : List Fir.Arg} {las : List Lir.Arg} {st st' : St}
    (hrun : (operandsNarrowRepBig f fc sc bc as).run st = .ok (las, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hsup : sup ≤ st.fresh)
    {Pw : List Word} {ρ : Own.Env} {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {b lim : Word} {ns : List Nat}
    (hb : BumpAt ctx mem b lim)
    (hρ : RepEnvRel T fc Pw D sup ctx b lim mem ρ ρl)
    (has : Own.evalArgs ρ as = some (ns.map fun n => Own.RVal.lit (.nat n)))
    (hvars : ∀ a ∈ as, ∀ y, a = .var y → ¬ D y ∧ fc.varRep y ≠ .erased) :
    (∃ c ρl' mem' b' ws,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        BigHeapExt ctx mem mem' ∧ BumpAt ctx mem' b' lim ∧ b.toNat ≤ b'.toNat ∧
        Lir.evalArgs ρl' las = some ws ∧
        (∀ la ∈ las, ArgReads st'.fresh la) ∧
        ListRel (NarrowArgVal ctx b' lim mem') ns ws ∧
        ∀ z, z < st.fresh → ρl'[z]? = ρl[z]?) ∨
    FailsNoOvf lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  induction as generalizing las st st' ρl mem b ns with
  | nil =>
    simp only [operandsNarrowRepBig, Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    cases ns with
    | nil =>
      left
      exact ⟨0, ρl, mem, b, [], .refl _, .refl ctx mem, hb, Nat.le_refl _,
        rfl, (fun _ h => by cases h), .nil, fun _ _ => rfl⟩
    | cons _ _ => simp [Own.evalArgs] at has
  | cons a restAs ih =>
    cases ns with
    | nil =>
      simp only [List.map_nil, Own.evalArgs] at has
      cases h1 : Own.evalArg ρ a with
      | none => simp [h1] at has
      | some _ =>
        cases h2 : Own.evalArgs ρ restAs with
        | none => simp [h1, h2] at has
        | some _ => simp [h1, h2] at has
    | cons n restNs =>
      simp only [List.map_cons, Own.evalArgs] at has
      cases ha : Own.evalArg ρ a with
      | none => simp [ha] at has
      | some v =>
        cases hrest : Own.evalArgs ρ restAs with
        | none => simp [ha, hrest] at has
        | some vs =>
          simp only [ha, hrest, Option.some.injEq, List.cons.injEq] at has
          obtain ⟨rfl, rfl⟩ := has
          unfold operandsNarrowRepBig at hrun
          obtain ⟨la, st1, hr1, hrRest⟩ := run_bind hrun
          obtain ⟨las1, st2, hr2, hpure⟩ := run_bind hrRest
          simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at hpure
          obtain ⟨rfl, rfl⟩ := hpure
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandNarrowRepBig_safe f fc sc bc a hr1 hl ho
          obtain ⟨hg2, hl2, ho2⟩ := SafeM.operandsNarrowRepBig_safe f fc sc bc restAs hr2 hl1 ho1
          have hC1 : Ext C st1 := hg2.ext hC
          rcases operandNarrowRepBig_full_sim henv hF hH hr1 hC1 hl ho hsup hb hρ ha
              (hvars a (by simp)) with
            ⟨c1, ρl1, mem1, b1, w1, hst1, hext1, hb1, hble1, hla1, hread1, hnv1, hfr1⟩ | hfail1
          · have hρ1 : RepEnvRel T fc Pw D sup ctx b1 lim mem1 ρ ρl1 :=
              (hρ.mono hb hb1 hext1 hble1 (List.prefix_refl _)).frame
                (fun z hz => hfr1 z (Nat.lt_of_lt_of_le hz hsup))
            rcases ih hr2 hC hl1 ho1 (Nat.le_trans hsup hg1.fresh) hb1 hρ1 hrest
                (fun x hx => hvars x (by simp [hx])) with
              ⟨c2, ρl2, mem2, b2, ws2, hst2, hext2, hb2, hble2, hlas2, hread2, hrel2, hfr2⟩ | hfail2
            · have hla2 : la.eval ρl2 = some w1 := arg_eval_agree hread1 hfr2 hla1
              left
              refine ⟨c1 + c2, ρl2, mem2, b2, w1 :: ws2, hst1.trans hst2,
                hext1.trans hext2, hb2, Nat.le_trans hble1 hble2,
                by simp [Lir.evalArgs_cons, hla2, hlas2], ?_,
                .cons (hnv1.mono_ext hb1 hb2 hext2 hble2) hrel2,
                fun z hz => (hfr2 z (Nat.lt_of_lt_of_le hz hg1.fresh)).trans (hfr1 z hz)⟩
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx'
              · exact fun z hz => Nat.lt_of_lt_of_le (hread1 z hz) hg2.fresh
              · exact hread2 x hx'
            · right; exact hfail2.prepend hst1
          · right; exact hfail1

end IxCC.Rt.BigNat
