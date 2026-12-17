import IxCC.Cfg.Rc.Proof.Array.CellsFastLeaf
import IxCC.Rt.Proof.OpsCheck

/-! # Fast leaves of `natAdd` and `natMul` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`FastLeaf` instances for the two checked arithmetic leaves of `Rt.NatCells.primCells`.

* `natAdd`'s leaf (`addLeaf`) adds the tagged word of one operand to the other word less one and
  closes the open block with `brOvf addC`, whose carry edge goes to the slow block. Its run is a
  close-and-open (`closeOpenSt`); `fastLeaf_closeOpenOvf` gives `FastLeaf` from the arithmetic.
* `natMul`'s leaf is `overflowTo slow (Lower.primitive … .natMul …)`. Each of its code shapes ends
  the open block with one `check .natOverflow` (`CheckSt`), whose cold `fail natOverflow` block
  `overflowTo` turns into a jump to the slow block (`checkToSt`, `overflowTo_check`).
  `fastLeaf_checkToBr` and `fastLeaf_checkToOvf` give `FastLeaf` from the arithmetic of a check by
  `br` or by `brOvf`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

theorem natWord_some {m : Nat} {w : Word} (h : natWord m = some w) :
    m < 2 ^ 63 ∧ w = UInt64.ofNat (2 * m + 1) := by
  have hm := natWord_lt h
  exact ⟨hm, Option.some.inj (h.symm.trans (natWord_of_lt hm))⟩

/-! ## Closing the open block and opening the next label -/

/-- The state after `ss` is emitted into the open block, the block is closed with `t`, and a new
block is opened at the next label. -/
def closeOpenSt (st : St) (ss : List Lir.Stmt) (t : PTerm) (f' : Nat) : St :=
  { st with
    done := st.done.insert st.cur
      { params := st.params, body := (ss.reverse ++ st.acc).reverse, term := t },
    cur := st.next, params := [], acc := [], next := st.next + 1, fresh := f' }

theorem closeOpen_labels {st : St} (hl : Labels st) (ss : List Lir.Stmt) (t : PTerm) (f' : Nat) :
    Labels (closeOpenSt st ss t f') := by
  have hcur := hl.cur
  refine ⟨Nat.lt_succ_self _, fun {j} {b} hj => ?_⟩
  simp only [closeOpenSt, NatMap.get?_insert] at hj
  split at hj
  · rename_i e; subst e; exact Nat.lt_succ_of_lt hcur
  · exact Nat.lt_succ_of_lt (hl.done hj)

theorem closeOpen_open {st : St} (hl : Labels st) (ss : List Lir.Stmt) (t : PTerm) (f' : Nat) :
    Open (closeOpenSt st ss t f') := by
  have hcur := hl.cur
  show (st.done.insert st.cur _).get? st.next = none
  rw [NatMap.get?_insert, ite_eq_right (Nat.ne_of_gt hcur)]
  cases hq : st.done.get? st.next with
  | none => rfl
  | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)

/-- An action whose run is a close-and-open grows the chunk and changes no earlier block but the
open one. -/
theorem closeOpen_mono_fwd {act : M Unit} {ss : Nat → List Lir.Stmt} {t : St → PTerm}
    {f' : Nat → Nat}
    (hrun : ∀ s : St, act.run s = .ok ((), closeOpenSt s (ss s.fresh) (t s) (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) : Mono act ∧ Fwd act := by
  refine ⟨fun st u st' h hl ho => ?_, fun st u st' h hl => ?_⟩
  · rw [hrun] at h
    cases h
    let sa : St := { st with acc := (ss st.fresh).reverse ++ st.acc, fresh := f' st.fresh }
    have hga : Grows st sa := grows_acc _ _ (hf _)
    obtain ⟨hg, hl', ho'⟩ := grows_closeOpen (st := sa)
      (st' := closeOpenSt st (ss st.fresh) (t st) (f' st.fresh)) (labels_acc _ _ hl)
      (open_acc _ _ ho) (t st) (Nat.le_succ _) (Nat.le_refl _)
      (by simp only [sa, closeOpenSt, NatMap.get?_insert, ↓reduceIte])
      (fun j _ hjc => by simp only [sa, closeOpenSt, NatMap.get?_insert, ite_eq_right hjc])
      (closeOpen_labels hl _ _ _).done (closeOpen_labels hl _ _ _).cur
      (closeOpen_open hl _ _ _)
    exact ⟨hga.trans hg, hl', ho'⟩
  · rw [hrun] at h
    cases h
    exact ⟨closeOpen_labels hl _ _ _, Nat.le_succ _, hf _, .inr (Nat.le_refl _), fun j _ hjc => by
      simp only [closeOpenSt, NatMap.get?_insert, ite_eq_right hjc]⟩

/-- From the closed block of a close-and-open by `brOvf o r ca cb ok slow`: the statements `ss`,
then the branch, which binds `r` and goes to `slow` on overflow and to the open block otherwise. -/
theorem closeOpen_brOvf_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {s : St} {ss : List Lir.Stmt} {o : Lir.Ovf} {r : VReg} {ca cb : Lir.Arg} {slow f' : Nat}
    (hC : Ext C (closeOpenSt s ss (.brOvf o r ca cb (loc s.next) (loc slow)) f'))
    (hl : Labels s) (hslow : ∃ b, C[slow]? = some b ∧ b.params = [])
    (hnc : ∀ x ∈ ss, x.isCall = false) {ρl ρl1 : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {wa wb : Word} (hx : Lir.execList ρl mem ctx ss = some (ρl1, mem))
    (hca : ca.eval ρl1 = some wa) (hcb : cb.eval ρl1 = some wb) :
    ∃ c, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) c
      (Lir.atState mem ctx fn (off + if (o.eval wa wb).2 then slow else s.next) 0
        (ρl1.insert r (o.eval wa wb).1) rest) := by
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := s.cur)
    (b := { params := s.params, body := (ss.reverse ++ s.acc).reverse,
            term := .brOvf o r ca cb (loc s.next) (loc slow) })
    (by simp only [closeOpenSt, NatMap.get?_insert, ↓reduceIte]))
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := s.acc.reverse) (post := [])
    hF hlb (by simpa using hbody) hnc hx
  simp only [List.length_reverse] at h1
  have hpos : s.acc.length + ss.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  obtain ⟨okb, hokb, hokp, -⟩ := hC.cur (closeOpen_open hl _ _ _)
  obtain ⟨oklb, hoklb, hoklp, -, -⟩ := blockAt hH hokb
  obtain ⟨sb, hsb, hsbp⟩ := hslow
  obtain ⟨slb, hslb, hslp, -, -⟩ := blockAt hH hsb
  cases hz : (o.eval wa wb).2 with
  | true =>
    have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert r (o.eval wa wb).1) (e := ⟨off + slow, []⟩) (vals := []) hF hlb hpos
      hterm.symm hca hcb (by rw [ite_eq_left hz]) rfl hslb (by rw [hslp, hsbp]; rfl)
    exact ⟨_, h1.trans (Lir.star_of_step h2)⟩
  | false =>
    have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert r (o.eval wa wb).1) (e := ⟨off + s.next, []⟩) (vals := []) hF hlb hpos
      hterm.symm hca hcb (by rw [ite_eq_right (by simp [hz])]) rfl hoklb (by rw [hoklp, hokp]; rfl)
    exact ⟨_, h1.trans (Lir.star_of_step h2)⟩

/-- **A fast leaf ending in a carry branch to the slow block**: the leaf emits `ss` into the open
block, closes it with `brOvf o r ca cb ok slow` and opens `ok`. If, on immediate operands, the
statements keep the registers below the supply and memory, and a branch without overflow leaves in
`r` the word of the model's result, the leaf satisfies `FastLeaf`. -/
theorem fastLeaf_closeOpenOvf {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {as : List Lir.Arg} {pre : List Nat → Prop}
    {fast : Option Nat → VReg → M Unit} {o : Lir.Ovf} {ss : Nat → List Lir.Stmt}
    {ca cb : Nat → Lir.Arg} {f' : Nat → Nat}
    (hrun : ∀ slow r s, (fast (some slow) r).run s = .ok ((), closeOpenSt s (ss s.fresh)
      (.brOvf o r (ca s.fresh) (cb s.fresh) (loc s.next) (loc slow)) (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) (hnc : ∀ n, ∀ x ∈ ss n, x.isCall = false)
    (hsem : ∀ (n : Nat) (ρl : Lir.Env) (mem : Memory) (ns : List Nat), (∀ a ∈ as, ArgReads n a) →
      ImmArgs ρl as ns → pre ns → ∃ ρl1 wa wb, Lir.execList ρl mem ctx (ss n) = some (ρl1, mem) ∧
        (ca n).eval ρl1 = some wa ∧ (cb n).eval ρl1 = some wb ∧
        (∀ y, y < n → ρl1[y]? = ρl[y]?) ∧
        ((o.eval wa wb).2 = false →
          ∃ m, op.sem ns = some (.nat m) ∧ natWord m = some (o.eval wa wb).1)) :
    FastLeaf lp ctx fn off C op as pre fast := by
  intro slow r
  obtain ⟨hmono, hfwd⟩ := closeOpen_mono_fwd (hrun slow r) hf
  refine ⟨hmono, hfwd, fun s s' h hC hl _ _ hslow hreads ρl mem rest ns hargs hpre => ?_⟩
  rw [hrun] at h
  cases h
  obtain ⟨ρl1, wa, wb, hx, hca, hcb, hag, hok⟩ := hsem s.fresh ρl mem ns hreads hargs hpre
  obtain ⟨c, hstar⟩ := closeOpen_brOvf_star (rest := rest) hF hH hC hl hslow (hnc _) hx hca hcb
  refine ⟨ρl1.insert r (o.eval wa wb).1, c,
    fun y hy hyr => (Lir.env_insert_ne _ _ (Ne.symm hyr)).trans (hag y hy), ?_⟩
  cases hz : (o.eval wa wb).2 with
  | true =>
    rw [ite_eq_left hz] at hstar
    exact .inr hstar
  | false =>
    rw [ite_eq_right (by simp [hz])] at hstar
    obtain ⟨m, hsem', hw⟩ := hok hz
    obtain ⟨hm, hwm⟩ := natWord_some hw
    exact .inl ⟨m, hsem', hm, by rw [Lir.env_insert_self, hwm], hstar⟩

/-! ## `natAdd` -/

/-- `natAdd`'s fast leaf as `Rt.NatCells.primCells` emits it: `a + (b - 1)` (an immediate operand
folded into `imm (w - 1)`) by `brOvf addC` into `r`, the carry edge to `slow`. -/
def addLeaf (slow r : Nat) (a b : Lir.Arg) : M Unit := do
  let (a', b') ← match a, b with
    | a, .imm w => pure (a, Lir.Arg.imm (w - 1))
    | .imm w, b => pure (b, Lir.Arg.imm (w - 1))
    | a, b => do pure (a, ← bin .sub b (.imm 1))
  let ok ← newLabel
  close (.brOvf .addC r a' b' (loc ok) (loc slow))
  openAt ok

theorem natAdd_sem (p q : Nat) : Lam.Prim.sem .natAdd [p, q] = some (.nat (p + q)) := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]

/-- **`natAdd`'s fast leaf**: on immediates `2p + 1` and `2q + 1` the sum without carry is the
immediate of `p + q`; a carry goes to the slow block. -/
theorem fastLeaf_natAdd {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r = addLeaf slow r a b) :
    FastLeaf lp ctx fn off C .natAdd [a, b] (fun _ => True) fast := by
  cases b with
  | imm wb =>
    refine fastLeaf_closeOpenOvf hF hH (o := .addC) (ss := fun _ => []) (ca := fun _ => a)
      (cb := fun _ => .imm (wb - 1)) (f' := id)
      (fun slow r s => by rw [hfast]; cases a <;> rfl) (fun _ => Nat.le_refl _) (by simp) ?_
    intro n ρl mem ns _ hargs _
    match ns, hargs with
    | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
      simp only [Lir.Arg.eval_imm, Option.some.injEq] at hb
      subst hb
      refine ⟨ρl, _, _, rfl, ha, rfl, fun _ _ => rfl, fun hz => ⟨p + q, natAdd_sem p q, ?_⟩⟩
      exact natAdd_word (natAdd_operands (natWord_of_lt hp) (natWord_of_lt hq)).2
        (by simpa [Lir.Ovf.eval] using hz)
  | v yb =>
    cases a with
    | imm wa =>
      refine fastLeaf_closeOpenOvf hF hH (o := .addC) (ss := fun _ => []) (ca := fun _ => .v yb)
        (cb := fun _ => .imm (wa - 1)) (f' := id)
        (fun slow r s => by rw [hfast]; rfl) (fun _ => Nat.le_refl _) (by simp) ?_
      intro n ρl mem ns _ hargs _
      match ns, hargs with
      | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
        simp only [Lir.Arg.eval_imm, Option.some.injEq] at ha
        subst ha
        refine ⟨ρl, _, _, rfl, hb, rfl, fun _ _ => rfl, fun hz => ⟨p + q, natAdd_sem p q, ?_⟩⟩
        have := (natAdd_operands (natWord_of_lt hp) (natWord_of_lt hq)).1
        exact natAdd_word (by omega) (by simpa [Lir.Ovf.eval] using hz)
    | v ya =>
      refine fastLeaf_closeOpenOvf hF hH (o := .addC)
        (ss := fun n => [.assign n (.bin .sub .w64 (.v yb) (.imm 1))]) (ca := fun _ => .v ya)
        (cb := fun n => .v n) (f' := fun n => n + 1)
        (fun slow r s => by rw [hfast]; rfl) (fun _ => Nat.le_succ _)
        (by simp [Lir.Stmt.isCall]) ?_
      intro n ρl mem ns hreads hargs _
      match ns, hargs with
      | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
        have hya : ya < n := hreads (.v ya) (by simp) ya rfl
        have ha' : ρl[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
        have hb' : ρl[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
        refine ⟨ρl.insert n (UInt64.ofNat (2 * q + 1) - 1), _, _, by simp only [lir_eval, hb'],
          (by
            show (ρl.insert n _)[ya]? = _
            rw [Lir.env_insert_ne _ _ (Nat.ne_of_gt hya)]; exact ha'),
          Lir.env_insert_self _ _ _, fun y hy => Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
          fun hz => ⟨p + q, natAdd_sem p q, ?_⟩⟩
        exact natAdd_word (natAdd_operands (natWord_of_lt hp) (natWord_of_lt hq)).2
          (by simpa [Lir.Ovf.eval] using hz)

/-! ## A check under `overflowTo` -/

/-- The state `overflowTo slow` leaves after a checked expansion (`CheckSt`): its cold block at the
starting `next` jumps to `slow` instead of failing with `natOverflow`. -/
def checkToSt (st : St) (slow : Nat) (ss1 ss2 : List Lir.Stmt) (t : PTerm) (f' : Nat) : St :=
  { CheckSt st .natOverflow ss1 ss2 t f' with
    done := (CheckSt st .natOverflow ss1 ss2 t f').done.insert st.next
      { term := .jump (loc slow), cold := true } }

theorem overflowTo_check {slow : Nat} {m : M Unit} {s : St} {ss1 ss2 : List Lir.Stmt} {t : PTerm}
    {f' : Nat} (h : m.run s = .ok ((), CheckSt s .natOverflow ss1 ss2 t f')) (hl : Labels s) :
    (Rt.NatCells.overflowTo slow m).run s = .ok ((), checkToSt s slow ss1 ss2 t f') := by
  have h' : m s = .ok ((), CheckSt s .natOverflow ss1 ss2 t f') := h
  have hcur := hl.cur
  have hnone : s.done.get? (s.next + 1) = none := by
    cases hq : s.done.get? (s.next + 1) with
    | none => rfl
    | some b => exact absurd (hl.done hq) (by omega)
  have hlen : (CheckSt s .natOverflow ss1 ss2 t f').next - s.next = 2 := by
    show s.next + 1 + 1 - s.next = 2
    omega
  have hr : List.range' s.next 2 = [s.next, s.next + 1] := rfl
  have hne1 : s.next ≠ s.cur := Nat.ne_of_gt hcur
  have hne2 : s.next + 1 ≠ s.cur := by omega
  have hne3 : s.next + 1 ≠ s.next := Nat.succ_ne_self _
  simp only [Rt.NatCells.overflowTo, StateT.run, bind, StateT.bind, get, getThe, MonadState.get,
    MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, h', hlen, hr,
    List.foldl_cons, List.foldl_nil]
  simp only [CheckSt, NatMap.get?_insert, hne1, hne2, hne3, hnone, ↓reduceIte]
  rfl

theorem checkTo_get {st : St} {slow : Nat} {ss1 ss2 : List Lir.Stmt} {t : PTerm} {f' : Nat}
    (j : Nat) : (checkToSt st slow ss1 ss2 t f').done.get? j =
      if j = st.next then some { term := .jump (loc slow), cold := true }
      else if j = st.cur then
        some { params := st.params, body := (ss1.reverse ++ st.acc).reverse, term := t }
      else if j = st.next then some { term := .fail .natOverflow, cold := true }
      else st.done.get? j := by
  simp only [checkToSt, CheckSt, NatMap.get?_insert]

theorem checkTo_labels {st : St} (hl : Labels st) (slow : Nat) (ss1 ss2 : List Lir.Stmt) (t : PTerm)
    (f' : Nat) : Labels (checkToSt st slow ss1 ss2 t f') := by
  have hcur := hl.cur
  refine ⟨show st.next + 1 < st.next + 1 + 1 from Nat.lt_succ_self _, fun {j} {b} hj => ?_⟩
  show j < st.next + 1 + 1
  rw [checkTo_get] at hj
  split at hj
  · omega
  split at hj
  · omega
  have := hl.done hj
  omega

theorem checkTo_open {st : St} (hl : Labels st) (slow : Nat) (ss1 ss2 : List Lir.Stmt) (t : PTerm)
    (f' : Nat) : Open (checkToSt st slow ss1 ss2 t f') := by
  have hcur := hl.cur
  show (checkToSt st slow ss1 ss2 t f').done.get? (st.next + 1) = none
  rw [checkTo_get, ite_eq_right (Nat.succ_ne_self _), ite_eq_right (by omega),
    ite_eq_right (Nat.succ_ne_self _)]
  cases hq : st.done.get? (st.next + 1) with
  | none => rfl
  | some b => have := hl.done hq; omega

theorem checkTo_keep {st : St} {slow : Nat} {ss1 ss2 : List Lir.Stmt} {t : PTerm}
    {f' : Nat} {j : Nat} (hj : j < st.next) (hjc : j ≠ st.cur) :
    (checkToSt st slow ss1 ss2 t f').done.get? j = st.done.get? j := by
  rw [checkTo_get, ite_eq_right (Nat.ne_of_lt hj), ite_eq_right hjc, ite_eq_right (Nat.ne_of_lt hj)]

/-- An action whose run is a check under `overflowTo` grows the chunk and changes no earlier
block but the open one. -/
theorem checkTo_mono_fwd {act : M Unit} {slow : Nat} {ss1 ss2 : Nat → List Lir.Stmt}
    {t : St → PTerm} {f' : Nat → Nat}
    (hrun : ∀ s : St, Labels s →
      act.run s = .ok ((), checkToSt s slow (ss1 s.fresh) (ss2 s.fresh) (t s) (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) : Mono act ∧ Fwd act := by
  refine ⟨fun st u st' h hl ho => ?_, fun st u st' h hl => ?_⟩
  · rw [hrun st hl] at h
    cases h
    have hcur := hl.cur
    refine ⟨⟨show st.next ≤ st.next + 1 + 1 by omega, hf _, fun {j} {b} hj => ?_, fun _ => .inr ?_⟩,
      checkTo_labels hl _ _ _ _ _, checkTo_open hl _ _ _ _ _⟩
    · have hjn := hl.done hj
      have hjc : j ≠ st.cur := fun e => by subst e; rw [ho] at hj; cases hj
      rw [checkTo_keep hjn hjc]
      exact hj
    · refine ⟨_, by rw [checkTo_get, ite_eq_right (Nat.ne_of_lt hcur), ite_eq_left rfl], rfl,
        ⟨ss1 st.fresh, by simp [List.reverse_append]⟩⟩
  · rw [hrun st hl] at h
    cases h
    have hcur := hl.cur
    refine ⟨checkTo_labels hl _ _ _ _ _, show st.next ≤ st.next + 1 + 1 by omega, hf _,
      .inr (Nat.le_succ _), fun j hj hjc => ?_⟩
    rw [checkTo_get, ite_eq_right (Nat.ne_of_lt hj), ite_eq_right hjc,
      ite_eq_right (Nat.ne_of_lt hj)]

/-- The three blocks a check under `overflowTo` leaves: the closed block at `cur` (the statements
`ss1`, then `t`), the cold block at `next` jumping to `slow`, the continuation at `next + 1`. -/
theorem checkTo_code {f : Fir.FunId} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} (hH : Holds f F off starts C) {st : St} {slow : Nat}
    {ss1 ss2 : List Lir.Stmt} {t : PTerm} {f' : Nat}
    (hC : Ext C (checkToSt st slow ss1 ss2 t f')) (hl : Labels st) :
    (∃ lb, F.blocks[off + st.cur]? = some lb ∧ lb.body.toList = st.acc.reverse ++ ss1 ∧
      resolveTerm f off starts t = .ok lb.term) ∧
    (∃ bl, F.blocks[off + st.next]? = some bl ∧ bl.params = [] ∧ bl.body.size = 0 ∧
      bl.term = .jump ⟨off + slow, []⟩) ∧
    (∃ cb post, F.blocks[off + (st.next + 1)]? = some cb ∧ cb.params = [] ∧
      cb.body.toList = ss2 ++ post) := by
  have hcur := hl.cur
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur)
      (b := { params := st.params, body := (ss1.reverse ++ st.acc).reverse, term := t })
      (by rw [checkTo_get, ite_eq_right (Nat.ne_of_lt hcur), ite_eq_left rfl]))
    exact ⟨lb, hlb, by rw [hbody]; simp, hterm⟩
  · obtain ⟨bl, hbl, hblp, hbody, hterm⟩ := blockAt hH (hC.done (j := st.next)
      (b := { term := .jump (loc slow), cold := true }) (by rw [checkTo_get, ite_eq_left rfl]))
    simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at hterm
    exact ⟨bl, hbl, hblp, by rw [← Array.length_toList, hbody]; rfl, hterm.symm⟩
  · obtain ⟨b, hb, hbp, hpre⟩ := hC.cur (checkTo_open hl _ _ _ _ _)
    obtain ⟨cb, hcb, hcp, hcbody, -⟩ := blockAt hH hb
    obtain ⟨post, hpost⟩ := hpre
    refine ⟨cb, post, hcb, hcp.trans hbp, ?_⟩
    rw [hcbody, ← hpost]
    simp [checkToSt, CheckSt]

/-- The jump of the cold block to `slow`. -/
theorem checkTo_slow_step {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C) {L slow : Nat} {bl : Lir.Block}
    (hbl : F.blocks[L]? = some bl) (hsz : bl.body.size = 0) (ht : bl.term = .jump ⟨off + slow, []⟩)
    (hslow : ∃ b, C[slow]? = some b ∧ b.params = []) {ρ : Lir.Env} {mem : Memory}
    {rest : List Lir.Frame} :
    ∃ c, Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn L 0 ρ rest) c
      (Lir.atState mem ctx fn (off + slow) 0 ρ rest) := by
  obtain ⟨sb, hsb, hsbp⟩ := hslow
  obtain ⟨slb, hslb, hslp, -, -⟩ := blockAt hH hsb
  exact ⟨_, Lir.star_of_step (Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
    (ρ := ρ) (ρ' := ρ) (vals := []) hF hbl hsz.symm ht rfl hslb (by rw [hslp, hsbp]; rfl))⟩

/-- A check by `br c ca cb bad ok` under `overflowTo`: when `c` holds the run reaches `slow`,
otherwise the continuation after `ss2`. -/
theorem checkTo_br_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {s : St} {slow : Nat} {ss1 ss2 : List Lir.Stmt} {c : Lir.Cond} {ca cb : Lir.Arg} {f' : Nat}
    (hC : Ext C (checkToSt s slow ss1 ss2 (.br c ca cb (loc s.next) (loc (s.next + 1))) f'))
    (hl : Labels s) (hslow : ∃ b, C[slow]? = some b ∧ b.params = [])
    (hnc1 : ∀ x ∈ ss1, x.isCall = false) (hnc2 : ∀ x ∈ ss2, x.isCall = false)
    {ρl ρl1 : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wa wb : Word}
    (hx : Lir.execList ρl mem ctx ss1 = some (ρl1, mem))
    (hca : ca.eval ρl1 = some wa) (hcb : cb.eval ρl1 = some wb) :
    (c.holds .w64 wa wb = true → ∃ k, Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) k
      (Lir.atState mem ctx fn (off + slow) 0 ρl1 rest)) ∧
    (c.holds .w64 wa wb = false → ∀ ρl2, Lir.execList ρl1 mem ctx ss2 = some (ρl2, mem) →
      ∃ k, Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) k
        (Lir.atState mem ctx fn (off + (s.next + 1)) ss2.reverse.length ρl2 rest)) := by
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, ⟨bl, hbl, hblp, hsz, hbt⟩, ⟨cbk, post, hcb', hcp, hcbody⟩⟩ :=
    checkTo_code hH hC hl
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := s.acc.reverse) (post := [])
    hF hlb (by simpa using hbody) hnc1 hx
  simp only [List.length_reverse] at h1
  have hpos : s.acc.length + ss1.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  refine ⟨fun hz => ?_, fun hz ρl2 hx2 => ?_⟩
  · have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1) (ρ' := ρl1)
      (e := ⟨off + s.next, []⟩) (vals := []) (va := wa) (vb := wb) hF hlb hpos hterm.symm hca hcb
      (by simp [hz]) rfl hbl (by rw [hblp]; rfl)
    obtain ⟨k, h3⟩ := checkTo_slow_step (ρ := ρl1) (mem := mem) (rest := rest) (ctx := ctx) hF hH
      hbl hsz hbt hslow
    exact ⟨_, h1.trans ((Lir.star_of_step h2).trans h3)⟩
  · have h2 := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1) (ρ' := ρl1)
      (e := ⟨off + (s.next + 1), []⟩) (vals := []) (va := wa) (vb := wb) hF hlb hpos hterm.symm hca
      hcb (by simp [hz]) rfl hcb' (by rw [hcp]; rfl)
    have h3 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post) hF hcb'
      (by simpa using hcbody) hnc2 hx2
    exact ⟨_, h1.trans ((Lir.star_of_step h2).trans (by simpa using h3))⟩

/-- A check by `brOvf o p ca cb ok bad` under `overflowTo`: on overflow the run reaches `slow`,
otherwise the continuation after `ss2`; both bind `p`. -/
theorem checkTo_ovf_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {s : St} {slow : Nat} {ss1 ss2 : List Lir.Stmt} {o : Lir.Ovf} {p : VReg} {ca cb : Lir.Arg}
    {f' : Nat}
    (hC : Ext C (checkToSt s slow ss1 ss2 (.brOvf o p ca cb (loc (s.next + 1)) (loc s.next)) f'))
    (hl : Labels s) (hslow : ∃ b, C[slow]? = some b ∧ b.params = [])
    (hnc1 : ∀ x ∈ ss1, x.isCall = false) (hnc2 : ∀ x ∈ ss2, x.isCall = false)
    {ρl ρl1 : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {wa wb : Word}
    (hx : Lir.execList ρl mem ctx ss1 = some (ρl1, mem))
    (hca : ca.eval ρl1 = some wa) (hcb : cb.eval ρl1 = some wb) :
    ((o.eval wa wb).2 = true → ∃ k, Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) k
      (Lir.atState mem ctx fn (off + slow) 0 (ρl1.insert p (o.eval wa wb).1) rest)) ∧
    ((o.eval wa wb).2 = false → ∀ ρl2,
      Lir.execList (ρl1.insert p (o.eval wa wb).1) mem ctx ss2 = some (ρl2, mem) →
      ∃ k, Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) k
        (Lir.atState mem ctx fn (off + (s.next + 1)) ss2.reverse.length ρl2 rest)) := by
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, ⟨bl, hbl, hblp, hsz, hbt⟩, ⟨cbk, post, hcb', hcp, hcbody⟩⟩ :=
    checkTo_code hH hC hl
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have h1 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := s.acc.reverse) (post := [])
    hF hlb (by simpa using hbody) hnc1 hx
  simp only [List.length_reverse] at h1
  have hpos : s.acc.length + ss1.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  refine ⟨fun hz => ?_, fun hz ρl2 hx2 => ?_⟩
  · have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert p (o.eval wa wb).1) (e := ⟨off + s.next, []⟩) (vals := []) hF hlb hpos
      hterm.symm hca hcb (by rw [ite_eq_left hz]) rfl hbl (by rw [hblp]; rfl)
    obtain ⟨k, h3⟩ := checkTo_slow_step (ρ := ρl1.insert p (o.eval wa wb).1) (mem := mem)
      (rest := rest) (ctx := ctx) hF hH hbl hsz hbt hslow
    exact ⟨_, h1.trans ((Lir.star_of_step h2).trans h3)⟩
  · have h2 := Lir.brOvf_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert p (o.eval wa wb).1) (e := ⟨off + (s.next + 1), []⟩) (vals := []) hF hlb
      hpos hterm.symm hca hcb (by rw [ite_eq_right (by simp [hz])]) rfl hcb' (by rw [hcp]; rfl)
    have h3 := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (pre := []) (post := post) hF hcb'
      (by simpa using hcbody) hnc2 hx2
    exact ⟨_, h1.trans ((Lir.star_of_step h2).trans (by simpa using h3))⟩

/-- **A fast leaf with one check by `br` under `overflowTo`**: if, on immediate operands, `ss1`
keeps the registers below the supply and memory, and when the check passes `ss2` leaves in `r`
the word of the model's result, the leaf satisfies `FastLeaf`. -/
theorem fastLeaf_checkToBr {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {as : List Lir.Arg} {pre : List Nat → Prop}
    {fast : Option Nat → VReg → M Unit} {c : Lir.Cond} {ss1 : Nat → List Lir.Stmt}
    {ss2 : VReg → Nat → List Lir.Stmt} {ca cb : Nat → Lir.Arg} {f' : Nat → Nat}
    (hrun : ∀ slow r s, Labels s → (fast (some slow) r).run s = .ok ((), checkToSt s slow
      (ss1 s.fresh) (ss2 r s.fresh)
      (.br c (ca s.fresh) (cb s.fresh) (loc s.next) (loc (s.next + 1)))
      (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) (hnc1 : ∀ n, ∀ x ∈ ss1 n, x.isCall = false)
    (hnc2 : ∀ r n, ∀ x ∈ ss2 r n, x.isCall = false)
    (hsem : ∀ (r n : Nat) (ρl : Lir.Env) (mem : Memory) (ns : List Nat), r < n →
      (∀ a ∈ as, ArgReads n a) → ImmArgs ρl as ns → pre ns →
      ∃ ρl1 wa wb, Lir.execList ρl mem ctx (ss1 n) = some (ρl1, mem) ∧
        (ca n).eval ρl1 = some wa ∧ (cb n).eval ρl1 = some wb ∧
        (∀ y, y < n → ρl1[y]? = ρl[y]?) ∧
        (c.holds .w64 wa wb = false → ∃ ρl2 m w,
          Lir.execList ρl1 mem ctx (ss2 r n) = some (ρl2, mem) ∧
          (∀ y, y < n → y ≠ r → ρl2[y]? = ρl[y]?) ∧ op.sem ns = some (.nat m) ∧
          natWord m = some w ∧ ρl2[r]? = some w)) :
    FastLeaf lp ctx fn off C op as pre fast := by
  intro slow r
  obtain ⟨hmono, hfwd⟩ := checkTo_mono_fwd (ss2 := ss2 r)
    (t := fun s => .br c (ca s.fresh) (cb s.fresh) (loc s.next) (loc (s.next + 1)))
    (hrun slow r) hf
  refine ⟨hmono, hfwd, fun s s' h hC hl _ hr hslow hreads ρl mem rest ns hargs hpre => ?_⟩
  rw [hrun slow r s hl] at h
  cases h
  obtain ⟨ρl1, wa, wb, hx, hca, hcb, hag, hok⟩ := hsem r s.fresh ρl mem ns hr hreads hargs hpre
  have hst := checkTo_br_star (rest := rest) hF hH hC hl hslow (hnc1 _) (hnc2 _ _) hx hca hcb
  cases hz : c.holds .w64 wa wb with
  | true =>
    obtain ⟨k, hk⟩ := hst.1 hz
    exact ⟨ρl1, k, fun y hy _ => hag y hy, .inr hk⟩
  | false =>
    obtain ⟨ρl2, m, w, hx2, hag2, hsem', hw, hrw⟩ := hok hz
    obtain ⟨k, hk⟩ := hst.2 hz ρl2 hx2
    obtain ⟨hm, hwm⟩ := natWord_some hw
    exact ⟨ρl2, k, hag2, .inl ⟨m, hsem', hm, by rw [hrw, hwm], hk⟩⟩

/-- **A fast leaf with one check by `brOvf` under `overflowTo`**: as `fastLeaf_checkToBr`, the
check binding the temporary `p n` (at or above the supply `n`) on both edges. -/
theorem fastLeaf_checkToOvf {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {op : Lam.Prim} {as : List Lir.Arg} {pre : List Nat → Prop}
    {fast : Option Nat → VReg → M Unit} {o : Lir.Ovf} {p : Nat → VReg}
    {ss1 : Nat → List Lir.Stmt} {ss2 : VReg → Nat → List Lir.Stmt} {ca cb : Nat → Lir.Arg}
    {f' : Nat → Nat}
    (hrun : ∀ slow r s, Labels s → (fast (some slow) r).run s = .ok ((), checkToSt s slow
      (ss1 s.fresh) (ss2 r s.fresh)
      (.brOvf o (p s.fresh) (ca s.fresh) (cb s.fresh) (loc (s.next + 1)) (loc s.next))
      (f' s.fresh)))
    (hf : ∀ n, n ≤ f' n) (hp : ∀ n, n ≤ p n) (hnc1 : ∀ n, ∀ x ∈ ss1 n, x.isCall = false)
    (hnc2 : ∀ r n, ∀ x ∈ ss2 r n, x.isCall = false)
    (hsem : ∀ (r n : Nat) (ρl : Lir.Env) (mem : Memory) (ns : List Nat), r < n →
      (∀ a ∈ as, ArgReads n a) → ImmArgs ρl as ns → pre ns →
      ∃ ρl1 wa wb, Lir.execList ρl mem ctx (ss1 n) = some (ρl1, mem) ∧
        (ca n).eval ρl1 = some wa ∧ (cb n).eval ρl1 = some wb ∧
        (∀ y, y < n → ρl1[y]? = ρl[y]?) ∧
        ((o.eval wa wb).2 = false → ∃ ρl2 m w,
          Lir.execList (ρl1.insert (p n) (o.eval wa wb).1) mem ctx (ss2 r n) = some (ρl2, mem) ∧
          (∀ y, y < n → y ≠ r → ρl2[y]? = ρl[y]?) ∧ op.sem ns = some (.nat m) ∧
          natWord m = some w ∧ ρl2[r]? = some w)) :
    FastLeaf lp ctx fn off C op as pre fast := by
  intro slow r
  obtain ⟨hmono, hfwd⟩ := checkTo_mono_fwd (ss2 := ss2 r)
    (t := fun s => .brOvf o (p s.fresh) (ca s.fresh) (cb s.fresh) (loc (s.next + 1)) (loc s.next))
    (hrun slow r) hf
  refine ⟨hmono, hfwd, fun s s' h hC hl _ hr hslow hreads ρl mem rest ns hargs hpre => ?_⟩
  rw [hrun slow r s hl] at h
  cases h
  obtain ⟨ρl1, wa, wb, hx, hca, hcb, hag, hok⟩ := hsem r s.fresh ρl mem ns hr hreads hargs hpre
  have hst := checkTo_ovf_star (rest := rest) hF hH hC hl hslow (hnc1 _) (hnc2 _ _) hx hca hcb
  cases hz : (o.eval wa wb).2 with
  | true =>
    obtain ⟨k, hk⟩ := hst.1 hz
    exact ⟨_, k, fun y hy _ => (Lir.env_insert_ne _ _
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hy (hp _)))).trans (hag y hy), .inr hk⟩
  | false =>
    obtain ⟨ρl2, m, w, hx2, hag2, hsem', hw, hrw⟩ := hok hz
    obtain ⟨k, hk⟩ := hst.2 hz ρl2 hx2
    obtain ⟨hm, hwm⟩ := natWord_some hw
    exact ⟨ρl2, k, hag2, .inl ⟨m, hsem', hm, by rw [hrw, hwm], hk⟩⟩

/-! ## `natMul` -/

theorem natMul_sem (p q : Nat) : Lam.Prim.sem .natMul [p, q] = some (.nat (p * q)) := by
  simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2]

theorem imm_word {ρl : Lir.Env} {w : Word} {p : Nat} (hp : p < 2 ^ 63)
    (h : (Lir.Arg.imm w).eval ρl = some (UInt64.ofNat (2 * p + 1))) :
    natWord p = some w := by
  simp only [Lir.Arg.eval_imm, Option.some.injEq] at h
  rw [h]
  exact natWord_of_lt hp

/-- The general product (`mulGen` with a register `a`): `(a >>> 1) · (b - 1)` checked by
`brOvf mulOvf`. -/
theorem mulGenV_sem {ctx : Word} {ya : VReg} {b : Lir.Arg} (r n : Nat) (ρl : Lir.Env)
    (mem : Memory) (ns : List Nat) (hreads : ∀ a ∈ [Lir.Arg.v ya, b], ArgReads n a)
    (hargs : ImmArgs ρl [.v ya, b] ns) :
    ∃ ρl1 wa wb, Lir.execList ρl mem ctx [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
        .assign (n + 1) (.bin .sub .w64 b (.imm 1))] = some (ρl1, mem) ∧
      (Lir.Arg.v n).eval ρl1 = some wa ∧ (Lir.Arg.v (n + 1)).eval ρl1 = some wb ∧
      (∀ y, y < n → ρl1[y]? = ρl[y]?) ∧
      ((Lir.Ovf.eval .mulOvf wa wb).2 = false → ∃ ρl2 m w,
        Lir.execList (ρl1.insert (n + 1 + 1) (Lir.Ovf.eval .mulOvf wa wb).1) mem ctx
          [.assign r (.bin .or .w64 (.v (n + 1 + 1)) (.imm 1))] = some (ρl2, mem) ∧
        (∀ y, y < n → y ≠ r → ρl2[y]? = ρl[y]?) ∧ Lam.Prim.sem .natMul ns = some (.nat m) ∧
        natWord m = some w ∧ ρl2[r]? = some w) := by
  match ns, hargs with
  | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
    have hya : ya < n := hreads (.v ya) (by simp) ya rfl
    have hrb : ArgReads n b := hreads b (by simp)
    have ha' : ρl[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
    have hwa := natWord_of_lt hp
    have hwb := natWord_of_lt hq
    refine ⟨(ρl.insert n (UInt64.ofNat (2 * p + 1) >>> 1)).insert (n + 1)
        (UInt64.ofNat (2 * q + 1) - 1), _, _,
      by simp only [lir_eval, ha', arg_eval_temp hrb (t := n) (Nat.le_refl _), hb],
      by rw [Lir.Arg.eval_v, Lir.env_insert_ne _ _ (Nat.succ_ne_self n), Lir.env_insert_self],
      by rw [Lir.Arg.eval_v, Lir.env_insert_self],
      fun y hy => by
        rw [Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)],
      fun hz => ?_⟩
    have hok : ¬ 2 ^ 64 ≤ (UInt64.ofNat (2 * p + 1) >>> 1).toNat *
        (UInt64.ofNat (2 * q + 1) - 1).toNat := by simpa [Lir.Ovf.eval] using hz
    have hw := natMul_ovf_word hwa hwb hok
    refine ⟨_, p * q, _, by simp only [lir_eval, Lir.Ovf.eval, Lir.env_insert_self]; rfl,
      fun y hy hyr => ?_, natMul_sem p q, hw, Lir.env_insert_self _ _ _⟩
    rw [Lir.env_insert_ne _ _ (Ne.symm hyr), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]

/-- The general product with an immediate `a` (`mulGen`): `(w >>> 1) · (b - 1)` checked by
`brOvf mulOvf`. -/
theorem mulGenImm_sem {ctx : Word} {wa : Word} {b : Lir.Arg} (r n : Nat) (ρl : Lir.Env)
    (mem : Memory) (ns : List Nat)
    (hargs : ImmArgs ρl [.imm wa, b] ns) :
    ∃ ρl1 xa xb, Lir.execList ρl mem ctx [.assign n (.bin .sub .w64 b (.imm 1))] =
        some (ρl1, mem) ∧
      (Lir.Arg.imm (wa >>> 1)).eval ρl1 = some xa ∧ (Lir.Arg.v n).eval ρl1 = some xb ∧
      (∀ y, y < n → ρl1[y]? = ρl[y]?) ∧
      ((Lir.Ovf.eval .mulOvf xa xb).2 = false → ∃ ρl2 m w,
        Lir.execList (ρl1.insert (n + 1) (Lir.Ovf.eval .mulOvf xa xb).1) mem ctx
          [.assign r (.bin .or .w64 (.v (n + 1)) (.imm 1))] = some (ρl2, mem) ∧
        (∀ y, y < n → y ≠ r → ρl2[y]? = ρl[y]?) ∧ Lam.Prim.sem .natMul ns = some (.nat m) ∧
        natWord m = some w ∧ ρl2[r]? = some w) := by
  match ns, hargs with
  | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
    have hwa := imm_word hp ha
    have hwb := natWord_of_lt hq
    refine ⟨ρl.insert n (UInt64.ofNat (2 * q + 1) - 1), _, _, by simp only [lir_eval, hb], rfl,
      by rw [Lir.Arg.eval_v, Lir.env_insert_self],
      fun y hy => Lir.env_insert_ne _ _ (Nat.ne_of_gt hy),
      fun hz => ?_⟩
    have hok : ¬ 2 ^ 64 ≤ (wa >>> 1).toNat * (UInt64.ofNat (2 * q + 1) - 1).toNat := by
      simpa [Lir.Ovf.eval] using hz
    have hw := natMul_ovf_word hwa hwb hok
    refine ⟨_, p * q, _, by simp only [lir_eval, Lir.Ovf.eval, Lir.env_insert_self]; rfl,
      fun y hy hyr => ?_, natMul_sem p q, hw, Lir.env_insert_self _ _ _⟩
    rw [Lir.env_insert_ne _ _ (Ne.symm hyr), Lir.env_insert_ne _ _ (by omega),
      Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]

/-- **`natMul`'s fast leaf** (`Lower.primitive`'s `natMul` under `overflowTo`): on immediates the
product passing its check is the immediate of `p · q`; a failing check (the cold `natOverflow`
block, redirected) goes to the slow block. The five code shapes: `a = imm 5` and `a = imm 7` (a
bound on `b`, then `lea`), a square (a bound on `a`), and the general product (`brOvf mulOvf`). -/
theorem fastLeaf_natMul {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {a b : Lir.Arg} {fast : Option Nat → VReg → M Unit}
    (hfast : ∀ slow r, fast (some slow) r =
      Rt.NatCells.overflowTo slow (primitive f T r .natMul [a, b])) :
    FastLeaf lp ctx fn off C .natMul [a, b] (fun _ => True) fast := by
  cases a with
  | imm wa =>
    by_cases hw5 : wa = 5
    · subst hw5
      cases b with
      | imm wb =>
        refine fastLeaf_checkToBr hF hH (c := .ugt) (ss1 := fun _ => [])
          (ss2 := fun r _ => [.assign r (.arg (.imm (2 * wb - 1)))]) (ca := fun _ => .imm wb)
          (cb := fun _ => .imm 0x7fffffffffffffff) (f' := id)
          (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl) (fun _ => Nat.le_refl _)
          (by simp) (by simp [Lir.Stmt.isCall]) ?_
        intro r n ρl mem ns _ _ hargs _
        match ns, hargs with
        | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
          have hp2 : p = 2 := (natWord_eq_five (imm_word hp ha)).1 rfl
          subst hp2
          have hwb := imm_word hq hb
          refine ⟨ρl, _, _, rfl, rfl, rfl, fun _ _ => rfl, fun hz => ?_⟩
          have hfl : ¬ (0x7fffffffffffffff : Word) < wb := by simpa [Lir.holds_ugt] using hz
          exact ⟨_, 2 * q, _, by simp only [lir_eval],
            fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), natMul_sem 2 q,
            natMul2_word hwb hfl, Lir.env_insert_self _ _ _⟩
      | v yb =>
        refine fastLeaf_checkToBr hF hH (c := .ugt) (ss1 := fun _ => [])
          (ss2 := fun r _ =>
            [.assign r (.addr { base := some (.v yb), index := some (yb, .one), disp := -1 })])
          (ca := fun _ => .v yb) (cb := fun _ => .imm 0x7fffffffffffffff) (f' := id)
          (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl) (fun _ => Nat.le_refl _)
          (by simp) (by simp [Lir.Stmt.isCall]) ?_
        intro r n ρl mem ns _ _ hargs _
        match ns, hargs with
        | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
          have hp2 : p = 2 := (natWord_eq_five (imm_word hp ha)).1 rfl
          subst hp2
          have hwb := natWord_of_lt hq
          have hb' : ρl[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
          refine ⟨ρl, _, _, rfl, hb, rfl, fun _ _ => rfl, fun hz => ?_⟩
          have hfl : ¬ (0x7fffffffffffffff : Word) < UInt64.ofNat (2 * q + 1) := by
            simpa [Lir.holds_ugt] using hz
          exact ⟨_, 2 * q, _, by simp only [lir_eval, hb'],
            fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), natMul_sem 2 q,
            natMul2_addr_word hwb hfl, Lir.env_insert_self _ _ _⟩
    · by_cases hw7 : wa = 7
      · subst hw7
        cases b with
        | imm wb =>
          refine fastLeaf_checkToBr hF hH (c := .ugt) (ss1 := fun _ => [])
            (ss2 := fun r _ => [.assign r (.arg (.imm (3 * wb - 2)))]) (ca := fun _ => .imm wb)
            (cb := fun _ => .imm 0x5555555555555555) (f' := id)
            (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl)
            (fun _ => Nat.le_refl _) (by simp) (by simp [Lir.Stmt.isCall]) ?_
          intro r n ρl mem ns _ _ hargs _
          match ns, hargs with
          | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
            have hp3 : p = 3 := (natWord_eq_seven (imm_word hp ha)).1 rfl
            subst hp3
            have hwb := imm_word hq hb
            refine ⟨ρl, _, _, rfl, rfl, rfl, fun _ _ => rfl, fun hz => ?_⟩
            have hfl : ¬ (0x5555555555555555 : Word) < wb := by simpa [Lir.holds_ugt] using hz
            exact ⟨_, 3 * q, _, by simp only [lir_eval],
              fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), natMul_sem 3 q,
              natMul3_word hwb hfl, Lir.env_insert_self _ _ _⟩
        | v yb =>
          refine fastLeaf_checkToBr hF hH (c := .ugt) (ss1 := fun _ => [])
            (ss2 := fun r _ =>
              [.assign r (.addr { base := some (.v yb), index := some (yb, .two), disp := -2 })])
            (ca := fun _ => .v yb) (cb := fun _ => .imm 0x5555555555555555) (f' := id)
            (fun slow r s hl => by rw [hfast]; exact overflowTo_check rfl hl)
            (fun _ => Nat.le_refl _) (by simp) (by simp [Lir.Stmt.isCall]) ?_
          intro r n ρl mem ns _ _ hargs _
          match ns, hargs with
          | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
            have hp3 : p = 3 := (natWord_eq_seven (imm_word hp ha)).1 rfl
            subst hp3
            have hwb := natWord_of_lt hq
            have hb' : ρl[yb]? = some (UInt64.ofNat (2 * q + 1)) := hb
            refine ⟨ρl, _, _, rfl, hb, rfl, fun _ _ => rfl, fun hz => ?_⟩
            have hfl : ¬ (0x5555555555555555 : Word) < UInt64.ofNat (2 * q + 1) := by
              simpa [Lir.holds_ugt] using hz
            exact ⟨_, 3 * q, _, by simp only [lir_eval, hb'],
              fun y _ hyr => Lir.env_insert_ne _ _ (Ne.symm hyr), natMul_sem 3 q,
              natMul3_addr_word hwb hfl, Lir.env_insert_self _ _ _⟩
      · have hw5' : (wa == 5) = false := by simpa using hw5
        have hw7' : (wa == 7) = false := by simpa using hw7
        refine fastLeaf_checkToOvf hF hH (o := .mulOvf) (p := fun n => n + 1)
          (ss1 := fun n => [.assign n (.bin .sub .w64 b (.imm 1))])
          (ss2 := fun r n => [.assign r (.bin .or .w64 (.v (n + 1)) (.imm 1))])
          (ca := fun _ => .imm (wa >>> 1)) (cb := fun n => .v n) (f' := fun n => n + 1 + 1)
          (fun slow r s hl => by
            rw [hfast]
            refine overflowTo_check ?_ hl
            simp only [primitive, hw5', hw7', Bool.false_eq_true, ↓reduceIte]
            rfl)
          (fun n => by omega) (fun n => Nat.le_succ _) (by simp [Lir.Stmt.isCall])
          (by simp [Lir.Stmt.isCall]) ?_
        intro r n ρl mem ns _ _ hargs _
        exact mulGenImm_sem r n ρl mem ns hargs
  | v ya =>
    have hgen : ∀ {b : Lir.Arg}, (∀ slow r s, Labels s →
        (Rt.NatCells.overflowTo slow (primitive f T r .natMul [.v ya, b])).run s =
          .ok ((), checkToSt s slow
            [.assign s.fresh (.bin .shr .w64 (.v ya) (.imm 1)),
             .assign (s.fresh + 1) (.bin .sub .w64 b (.imm 1))]
            [.assign r (.bin .or .w64 (.v (s.fresh + 1 + 1)) (.imm 1))]
            (.brOvf .mulOvf (s.fresh + 1 + 1) (.v s.fresh) (.v (s.fresh + 1))
              (loc (s.next + 1)) (loc s.next))
            (s.fresh + 1 + 1 + 1))) →
        (∀ slow r, fast (some slow) r =
          Rt.NatCells.overflowTo slow (primitive f T r .natMul [.v ya, b])) →
        FastLeaf lp ctx fn off C .natMul [.v ya, b] (fun _ => True) fast := by
      intro b hrun hfast'
      refine fastLeaf_checkToOvf hF hH (o := .mulOvf) (p := fun n => n + 1 + 1)
        (ss1 := fun n => [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
          .assign (n + 1) (.bin .sub .w64 b (.imm 1))])
        (ss2 := fun r n => [.assign r (.bin .or .w64 (.v (n + 1 + 1)) (.imm 1))])
        (ca := fun n => .v n) (cb := fun n => .v (n + 1)) (f' := fun n => n + 1 + 1 + 1)
        (fun slow r s hl => by rw [hfast']; exact hrun slow r s hl)
        (fun n => by omega) (fun n => by omega)
        (by simp [Lir.Stmt.isCall]) (by simp [Lir.Stmt.isCall]) ?_
      intro r n ρl mem ns _ hreads hargs _
      exact mulGenV_sem r n ρl mem ns hreads hargs
    cases b with
    | imm wb => exact hgen (fun slow r s hl => overflowTo_check rfl hl) hfast
    | v yb =>
      by_cases hy : ya = yb
      · subst hy
        refine fastLeaf_checkToBr hF hH (c := .ugt) (ss1 := fun _ => [])
          (ss2 := fun r n => [.assign n (.bin .shr .w64 (.v ya) (.imm 1)),
            .assign (n + 1) (.bin .sub .w64 (.v ya) (.imm 1)),
            .assign (n + 1 + 1) (.bin .mul .w64 (.v n) (.v (n + 1))),
            .assign r (.bin .or .w64 (.v (n + 1 + 1)) (.imm 1))])
          (ca := fun _ => .v ya) (cb := fun _ => .imm 0x16a09e667) (f' := fun n => n + 1 + 1 + 1)
          (fun slow r s hl => by
            rw [hfast]
            refine overflowTo_check ?_ hl
            simp only [primitive, beq_self_eq_true, ↓reduceIte]
            rfl)
          (fun n => by omega) (by simp) (by simp [Lir.Stmt.isCall]) ?_
        intro r n ρl mem ns _ hreads hargs _
        match ns, hargs with
        | [p, q], .cons ⟨hp, ha⟩ (.cons ⟨hq, hb⟩ .nil) =>
          have hya : ya < n := hreads (.v ya) (by simp) ya rfl
          have ha' : ρl[ya]? = some (UInt64.ofNat (2 * p + 1)) := ha
          have hb' : ρl[ya]? = some (UInt64.ofNat (2 * q + 1)) := hb
          have hwa := natWord_of_lt hp
          have hwb := natWord_of_lt hq
          refine ⟨ρl, _, _, rfl, ha, rfl, fun _ _ => rfl, fun hz => ?_⟩
          have hfl : ¬ (0x16a09e667 : Word) < UInt64.ofNat (2 * p + 1) := by
            simpa [Lir.holds_ugt] using hz
          have hw := natMulSq_word hwa hwb (Option.some.inj (ha'.symm.trans hb')) hfl
          refine ⟨(((ρl.insert n (UInt64.ofNat (2 * p + 1) >>> 1)).insert (n + 1)
              (UInt64.ofNat (2 * p + 1) - 1)).insert (n + 1 + 1)
              ((UInt64.ofNat (2 * p + 1) >>> 1) * (UInt64.ofNat (2 * p + 1) - 1))).insert r
              (((UInt64.ofNat (2 * p + 1) >>> 1) * (UInt64.ofNat (2 * p + 1) - 1)) ||| 1),
            p * q, _, ?_, fun y hy hyr => ?_, natMul_sem p q, hw, Lir.env_insert_self _ _ _⟩
          · simp (disch := omega) only [lir_eval, ha', Nat.ne_of_gt hya, ↓reduceIte,
              ite_eq_right]
            try rfl
          · rw [Lir.env_insert_ne _ _ (Ne.symm hyr), Lir.env_insert_ne _ _ (by omega),
              Lir.env_insert_ne _ _ (by omega), Lir.env_insert_ne _ _ (Nat.ne_of_gt hy)]
      · have hbeq : (ya == yb) = false := beq_eq_false_iff_ne.mpr hy
        exact hgen (fun slow r s hl => by
          refine overflowTo_check ?_ hl
          simp only [primitive, hbeq, Bool.false_eq_true, ↓reduceIte]
          rfl) hfast

/-! ## The leaves `primCells` hands to `guarded` -/

/-- `natAdd`'s dispatch: `primCells` guards `addLeaf`. -/
theorem primCells_natAdd (f : Fir.FunId) (T : Tables) (S : Rt.NatCells.NatSlow) (bad : M Nat)
    (x : VReg) (a b : Lir.Arg) (known : List Bool) :
    Rt.NatCells.primCells f T S bad x .natAdd [a, b] known =
      Rt.NatCells.guarded S bad .natAdd [a, b] (Rt.NatCells.untested .natAdd [a, b] known) x
        fun slow? r => match slow? with
          | some slow => addLeaf slow r a b
          | none => primitive f T r .natAdd [a, b] := by
  simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]
  rfl

/-- `natMul`'s dispatch: `primCells` guards `Lower.primitive` under `overflowTo`. -/
theorem primCells_natMul (f : Fir.FunId) (T : Tables) (S : Rt.NatCells.NatSlow) (bad : M Nat)
    (x : VReg) (a b : Lir.Arg) (known : List Bool) :
    Rt.NatCells.primCells f T S bad x .natMul [a, b] known =
      Rt.NatCells.guarded S bad .natMul [a, b] (Rt.NatCells.untested .natMul [a, b] known) x
        fun slow? r => match slow? with
          | some slow => Rt.NatCells.overflowTo slow (primitive f T r .natMul [a, b])
          | none => primitive f T r .natMul [a, b] := by
  simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim]
  rfl

end IxCC.Cfg.Rc.Proof.Array.Cells
