import IxCC.Rt.Proof.Mono

/-! # The arbitrary-precision `Nat` code in the chunk (obligation O2 of lane nat-rc)

`Rt.Lower.natSlowCode` builds each shape with one `splice`: the open block is closed with the tag
test, the shape's blocks go to the new labels `n`, `n + 1`, … (`n` the next free label), and the
code continues in the join `n + k`, whose parameter is the result. This module gives `splice`'s
state (`spliceSt`), its run equation, the labels and openness it keeps, and what the final chunk
holds (`ext_splice`); then the run equations of the shapes (`natSafe2_run`, `natOvf2_run`,
`natPred_run`), so a simulation reads each block of a shape off the Lir function. -/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- The state after `splice mk ps`. -/
def spliceSt (st : St) (mk : Nat → PTerm × List PBlock) (ps : List Lir.VReg) : St :=
  { st with
    done := (putAll st.done st.next (mk st.next).2).insert st.cur
      { params := st.params, body := st.acc.reverse, term := (mk st.next).1 }
    cur := st.next + (mk st.next).2.length
    params := ps
    acc := []
    next := st.next + (mk st.next).2.length + 1 }

theorem splice_run (st : St) (mk : Nat → PTerm × List PBlock) (ps : List Lir.VReg) :
    (splice mk ps).run st = .ok ((), spliceSt st mk ps) := rfl

/-- `putAll` puts the `i`-th block at `l + i`. -/
theorem putAll_get?_at {bs : List PBlock} :
    ∀ {d : NatMap PBlock} {l i : Nat}, i < bs.length → (putAll d l bs).get? (l + i) = bs[i]? := by
  induction bs with
  | nil => intro d l i h; exact absurd h (Nat.not_lt_zero _)
  | cons b bs ih =>
    intro d l i h
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero]
      show (putAll (d.insert l b) (l + 1) bs).get? (l + 0) = some b
      rw [putAll_get?_lt (show l + 0 < l + 1 by omega), Nat.add_zero, NatMap.get?_insert_self]
    | succ i =>
      rw [List.getElem?_cons_succ]
      show (putAll (d.insert l b) (l + 1) bs).get? (l + (i + 1)) = bs[i]?
      rw [show l + (i + 1) = (l + 1) + i by omega]
      exact ih (by simp only [List.length_cons] at h; omega)

theorem labels_splice {st : St} (hl : Labels st) (mk : Nat → PTerm × List PBlock)
    (ps : List Lir.VReg) : Labels (spliceSt st mk ps) where
  cur := by show st.next + (mk st.next).2.length < st.next + (mk st.next).2.length + 1; omega
  done {j b} hj := by
    have hcur := hl.cur
    change ((putAll st.done st.next (mk st.next).2).insert st.cur _).get? j = some b at hj
    show j < st.next + (mk st.next).2.length + 1
    rw [NatMap.get?_insert] at hj
    split at hj
    · omega
    · rcases putAll_get?_some hj with h' | ⟨_, h2⟩
      · have := hl.done h'; omega
      · omega

theorem open_splice {st : St} (hl : Labels st) (mk : Nat → PTerm × List PBlock)
    (ps : List Lir.VReg) : Open (spliceSt st mk ps) := by
  have hcur := hl.cur
  show ((putAll st.done st.next (mk st.next).2).insert st.cur _).get?
    (st.next + (mk st.next).2.length) = none
  rw [NatMap.get?_insert_ne _ _ (by omega), putAll_get?_ge (Nat.le_refl _)]
  cases hd : st.done.get? (st.next + (mk st.next).2.length) with
  | none => rfl
  | some b => have := hl.done hd; omega

/-- **What a `splice` leaves in the final chunk**: the closed block at `cur` (ending with the
shape's test), the shape's blocks at `next`, `next + 1`, …, and the open join after them, with
parameters `ps`. -/
theorem ext_splice {st : St} {C : List PBlock} {mk : Nat → PTerm × List PBlock}
    {ps : List Lir.VReg} (hC : Ext C (spliceSt st mk ps)) (hl : Labels st) :
    C[st.cur]? = some { params := st.params, body := st.acc.reverse, term := (mk st.next).1 } ∧
    (∀ i, i < (mk st.next).2.length → C[st.next + i]? = (mk st.next).2[i]?) ∧
    ∃ b, C[st.next + (mk st.next).2.length]? = some b ∧ b.params = ps := by
  have hcur := hl.cur
  refine ⟨hC.done (NatMap.get?_insert_self _ _ _), fun i hi => ?_, ?_⟩
  · have hget : (spliceSt st mk ps).done.get? (st.next + i) = (mk st.next).2[i]? := by
      show ((putAll st.done st.next (mk st.next).2).insert st.cur _).get? (st.next + i) = _
      rw [NatMap.get?_insert_ne _ _ (by omega), putAll_get?_at hi]
    rw [List.getElem?_eq_getElem hi] at hget ⊢
    exact hC.done hget
  · obtain ⟨b, hb, hp, -⟩ := hC.cur (open_splice hl mk ps)
    exact ⟨b, hb, hp⟩

/-! ## The shapes' run equations -/

/-- `natSafe2`'s run: the tag test `t := a &&& b` in the open block, then its `splice`. -/
theorem natSafe2_run (st : St) (s : Fir.FunId) (x : Nat) (a b : Lir.Arg)
    (body : Lir.Arg → List Lir.Stmt) (res : Lir.Arg → Lir.Arg) :
    (natSafe2 s x a b body res).run st = .ok ((), spliceSt
      { st with acc := .assign st.fresh (.bin .and .w64 a b) :: st.acc, fresh := st.fresh + 1 + 1 }
      (fun n => (.br .tz (.v st.fresh) (.imm 1) (loc (n + 1)) (loc n),
        [{ body := body (.v st.fresh), term := .jump ⟨.loc (n + 2), [res (.v st.fresh)]⟩ },
         slowBlock s [a, b] (st.fresh + 1) (n + 2)])) [x]) := rfl

/-- `natOvf2`'s run: the tag test, then its `splice`. -/
theorem natOvf2_run (st : St) (s : Fir.FunId) (x : Nat) (a b : Lir.Arg) (body : List Lir.Stmt)
    (test : PEdge → PEdge → PTerm) (fin : List Lir.Stmt) (res : Lir.Arg) :
    (natOvf2 s x a b body test fin res).run st = .ok ((), spliceSt
      { st with acc := .assign st.fresh (.bin .and .w64 a b) :: st.acc, fresh := st.fresh + 1 + 1 }
      (fun n => (.br .tz (.v st.fresh) (.imm 1) (loc (n + 1)) (loc n),
        [{ body, term := test (loc (n + 2)) (loc (n + 1)) }, slowBlock s [a, b] (st.fresh + 1) (n + 3),
         { body := fin, term := .jump ⟨.loc (n + 3), [res]⟩ }])) [x]) := rfl

/-- `natPred`'s run: the operand's tag test closes the open block. -/
theorem natPred_run (st : St) (f : Fir.FunId) (T : Tables) (s : Fir.FunId) (x : Nat) (a : Lir.Arg) :
    (natSlowCode f T s x .natPred [a]).run st = .ok ((), spliceSt
      { st with fresh := st.fresh + 1 + 1 + 1 }
      (fun n => (.br .tz a (.imm 1) (loc (n + 1)) (loc n),
        [{ body := [.assign st.fresh (.bin .sub .w64 a (.imm 2)),
                    .assign (st.fresh + 1) (.select .eq .w64 a (.imm 1) (.imm 1) (.v st.fresh))]
           term := .jump ⟨.loc (n + 2), [.v (st.fresh + 1)]⟩ },
         slowBlock s [a] (st.fresh + 1 + 1) (n + 2)])) [x]) := rfl

end IxCC.Rt.Proof
