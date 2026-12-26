import IxCC.Cfg.Rc.Proof.NatCells.BoxEval
import IxCC.Cfg.Rc.Proof.NatCells.BoxLit
import IxCC.Cfg.Rc.Proof.Array.RawLower
import IxCC.Own.Plain.Proof.AlphaRename
import IxCC.Own.Plain.Proof.FirOpt

/-! # Explicit word boxing and big literals preserve every run (`Box.run_sim`)

The word-boxing step of a round of `Box.run` either changes no body (the layout is the trivial
one, so no coercion fires: `boxCode_noFire`), or its layout's certificate checks, and then the
rewritten program simulates the original one (`eval_sim`, through `SimEnv`). Its big-literal step
simulates its input under any layout (`lit_sim`, through `LitEnv`). Rounds compose with
`AlphaRename.run_sim`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId JoinId Arg Rhs Code Alt Env Val JEntry)

/-! ## A counter that did not move means an unchanged body -/

theorem coerceIf_id {need : Bool} {rhs : Arg → Rhs} {a : Arg} {n : Nat}
    (h : (coerceIf need rhs a n).2.2 = n) :
    (coerceIf need rhs a n).1 = [] ∧ (coerceIf need rhs a n).2.1 = a := by
  unfold coerceIf at h ⊢
  split at h <;> simp_all

theorem boxArgs_id (c : Ctx) : ∀ (ts : List Bool) (as : List Arg) (n : Nat),
    (boxArgs c ts as n).2.2 = n → (boxArgs c ts as n).1 = [] ∧ (boxArgs c ts as n).2.1 = as
  | _, [], _, _ => by simp [boxArgs]
  | ts, a :: as, n, h => by
    simp only [boxArgs] at h ⊢
    have h1 := coerceIf_le (ts.headD false && c.isW a) toNatRhs a n
    have h2 := boxArgs_le c ts.tail as (coerceIf (ts.headD false && c.isW a) toNatRhs a n).2.2
    have e1 : (coerceIf (ts.headD false && c.isW a) toNatRhs a n).2.2 = n :=
      Nat.le_antisymm (Nat.le_trans h2 (Nat.le_of_eq h)) h1
    obtain ⟨c1, c2⟩ := coerceIf_id e1
    obtain ⟨b1, b2⟩ := boxArgs_id c ts.tail as _ (h.trans e1.symm)
    rw [c1, c2, b1, b2]
    simp

theorem unboxArgs_id (c : Ctx) (hoisted : Src.NatMap Var) (hh : ∀ y, hoisted.get? y = none) :
    ∀ (us : List Bool) (as : List Arg) (n : Nat),
    (unboxArgs c hoisted us as n).2.2 = n →
      (unboxArgs c hoisted us as n).1 = [] ∧ (unboxArgs c hoisted us as n).2.1 = as
  | _, [], _, _ => by simp [unboxArgs]
  | us, a :: as, n, h => by
    simp only [unboxArgs] at h ⊢
    by_cases hcond : (us.headD false && c.needsParamUnbox a) = true
    · simp only [hcond, ↓reduceIte] at h
      have hinc : n + 1 ≤ (unboxArgs c hoisted us.tail as (n + 1)).2.2 :=
        unboxArgs_le c hoisted us.tail as (n + 1)
      cases a with
      | var x =>
        simp only [hh x, coerceIf, ↓reduceIte] at h
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hinc (Nat.le_of_eq h)))
          (Nat.lt_irrefl n)
      | lit _ | erased =>
        simp only [coerceIf, ↓reduceIte] at h
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans hinc (Nat.le_of_eq h)))
          (Nat.lt_irrefl n)
    · have hcf : (us.headD false && c.needsParamUnbox a) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨b1, b2⟩ := unboxArgs_id c hoisted hh us.tail as n h
      rw [b1, b2]
      exact ⟨rfl, rfl⟩

theorem arrUnbox_id (c : Ctx) (k : Rt.Rc.Array.ElemKind) (op : Src.ArrOp) (as : List Arg)
    (n : Nat) (h : (arrUnbox c k op as n).2.2 = n) :
    (arrUnbox c k op as n).1 = [] ∧ (arrUnbox c k op as n).2.1 = as := by
  unfold arrUnbox at h ⊢
  split at h
  · next hk =>
    simp only [hk, ↓reduceIte]
    split at h <;> simp only at h
    · obtain ⟨c1, c2⟩ := coerceIf_id h; simp [c1, c2]
    · obtain ⟨c1, c2⟩ := coerceIf_id h; simp [c1, c2]
    · obtain ⟨c1, c2⟩ := coerceIf_id h; simp [c1, c2]
    · exact ⟨rfl, rfl⟩
  · next hk => simp [hk]

theorem boxBind_id {c : Ctx} {x : Var} {rhs : Rhs} {n : Nat} (h : (boxBind c x rhs n).2 = n) :
    (boxBind c x rhs n).1 = [(x, rhs)] := by
  cases rhs with
  | ctor ci as =>
    simp only [boxBind] at h ⊢
    obtain ⟨b1, b2⟩ := boxArgs_id c _ as n h; rw [b1, b2]; rfl
  | prim op as =>
    cases op with
    | arr aop =>
      simp only [boxBind] at h ⊢
      have h1 := boxArgs_le c (arrOpTagged (ArrayNative.arrOpKind c.L c.f x aop as true) aop as)
        as n
      have h2 := arrUnbox_le c (ArrayNative.arrOpKind c.L c.f x aop as true) aop
        (boxArgs c (arrOpTagged (ArrayNative.arrOpKind c.L c.f x aop as true) aop as) as n).2.1
        (boxArgs c (arrOpTagged (ArrayNative.arrOpKind c.L c.f x aop as true) aop as) as n).2.2
      have e1 : (boxArgs c (arrOpTagged (ArrayNative.arrOpKind c.L c.f x aop as true) aop as)
          as n).2.2 = n := Nat.le_antisymm (Nat.le_trans h2 (Nat.le_of_eq h)) h1
      obtain ⟨b1, a1⟩ := boxArgs_id c _ as n e1
      obtain ⟨b2, a2⟩ := arrUnbox_id c _ aop _ n (by rw [e1] at h; exact h)
      rw [e1, b1, b2, a2, a1]; rfl
    | word w wop => simp [boxBind]
    | _ =>
      simp only [boxBind] at h ⊢
      split at h
      · next ht => simp [ht]
      · next ht => simp only [ht, Bool.false_eq_true, ↓reduceIte]
                   obtain ⟨b1, b2⟩ := boxArgs_id c _ as n h; rw [b1, b2]; rfl
  | arg a =>
    simp only [boxBind] at h ⊢
    obtain ⟨b1, b2⟩ := coerceIf_id h; rw [b1, b2]; rfl
  | call g as =>
    simp only [boxBind] at h ⊢
    split at h
    · exfalso
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (boxArgs_le c (c.paramsTagged g) as n))
        (Nat.le_of_eq h)) (Nat.lt_irrefl n)
    · next ht => simp only [ht, Bool.false_eq_true, ↓reduceIte]
                 obtain ⟨b1, b2⟩ := boxArgs_id c _ as n h; rw [b1, b2]; rfl
  | proj y ci i => simp [boxBind]

mutual
theorem boxCodeCore_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (code : Code) (n : Nat), (boxCodeCore c jps code n).2 = n → (boxCodeCore c jps code n).1 = code
  | .bind x rhs k, n, h => by
    simp only [boxCodeCore] at h ⊢
    have e1 : (boxBind c x rhs n).2 = n := Nat.le_antisymm
      (Nat.le_trans (boxCodeCore_le c jps k _) (Nat.le_of_eq h)) (boxBind_le c x rhs n)
    rw [boxBind_id e1, boxCodeCore_id c jps k _ (h.trans e1.symm)]
    rfl
  | .jp j ps r b k, n, h => by
    simp only [boxCodeCore] at h ⊢
    have e1 : (boxCodeCore c ((j, ps) :: jps) b n).2 = n := Nat.le_antisymm
      (Nat.le_trans (boxCodeCore_le c _ k _) (Nat.le_of_eq h)) (boxCodeCore_le c _ b n)
    rw [boxCodeCore_id c _ b n e1, boxCodeCore_id c _ k _ (h.trans e1.symm)]
  | .jmp j as, n, h => by
    simp only [boxCodeCore] at h ⊢
    obtain ⟨b1, b2⟩ := boxArgs_id c _ as n h
    rw [b1, b2]
    rfl
  | .case x alts d, n, h => by
    simp only [boxCodeCore] at h ⊢
    have e1 : (boxAlts c jps alts n).2 = n := Nat.le_antisymm
      (Nat.le_trans (boxOpt_le c jps d _) (Nat.le_of_eq h)) (boxAlts_le c jps alts n)
    rw [boxAlts_id c jps alts n e1, boxOpt_id c jps d _ (h.trans e1.symm)]
  | .ret a, n, h => by
    simp only [boxCodeCore] at h ⊢
    obtain ⟨b1, b2⟩ := coerceIf_id h
    rw [b1, b2]
    rfl
  | .tcall g as, n, h => by
    simp only [boxCodeCore] at h ⊢
    split at h
    · exfalso
      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ_of_le
        (boxArgs_le c (c.paramsTagged g) as n))) (Nat.le_of_eq h)) (Nat.lt_irrefl n)
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, b2⟩ := boxArgs_id c _ as n h
      rw [b1, b2]
      rfl
  | .trap, _, _ => by simp [boxCodeCore]
theorem boxAlts_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (alts : List Alt) (n : Nat), (boxAlts c jps alts n).2 = n → (boxAlts c jps alts n).1 = alts
  | [], _, _ => by simp [boxAlts]
  | .mk key b :: rest, n, h => by
    simp only [boxAlts] at h ⊢
    have e1 : (boxCodeCore c jps b n).2 = n := Nat.le_antisymm
      (Nat.le_trans (boxAlts_le c jps rest _) (Nat.le_of_eq h)) (boxCodeCore_le c jps b n)
    rw [boxCodeCore_id c jps b n e1, boxAlts_id c jps rest _ (h.trans e1.symm)]
theorem boxOpt_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (d : Option Code) (n : Nat), (boxOpt c jps d n).2 = n → (boxOpt c jps d n).1 = d
  | none, _, _ => by simp [boxOpt]
  | some b, n, h => by
    simp only [boxOpt] at h ⊢
    rw [boxCodeCore_id c jps b n h]
end

private theorem nm_get?_erase_empty {α : Type} {m : Src.NatMap α} (hm : ∀ y, m.get? y = none)
    (x : Nat) : ∀ y, (m.erase x).get? y = none := by
  intro y
  rw [Src.NatMap.erase, Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  split
  · rfl
  · exact hm y

mutual
theorem unboxCode_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (code : Code) (hoisted : Src.NatMap Var) (_ : ∀ y, hoisted.get? y = none) (n : Nat),
      (unboxCode c jps hoisted code n).2 = n → (unboxCode c jps hoisted code n).1 = code
  | .bind x (.call g as) k, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    have h1 := unboxArgs_le c hoisted (c.paramsPromoted g) as n
    have h2 := unboxCode_le c jps (hoisted.erase x) k
      (unboxArgs c hoisted (c.paramsPromoted g) as n).2.2
    have e1 : (unboxArgs c hoisted (c.paramsPromoted g) as n).2.2 = n :=
      Nat.le_antisymm (Nat.le_trans h2 (Nat.le_of_eq h)) h1
    obtain ⟨b1, b2⟩ := unboxArgs_id c hoisted hh (c.paramsPromoted g) as n e1
    rw [b1, b2, e1, unboxCode_id c jps k (hoisted.erase x) (nm_get?_erase_empty hh x) n
      (by rwa [e1] at h)]
    rfl
  | .bind x (.proj _ _ _) k, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    cases hsh : c.shouldHoist x with
    | true =>
      simp only [hsh, ↓reduceIte] at h
      have := unboxCode_le c jps (hoisted.insert x n) k (n + 1)
      omega
    | false =>
      simp only [hsh, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [unboxCode_id c jps k (hoisted.erase x) (nm_get?_erase_empty hh x) n h]
  | .bind x (.arg _) k, hoisted, hh, n, h | .bind x (.ctor _ _) k, hoisted, hh, n, h
  | .bind x (.prim _ _) k, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    rw [unboxCode_id c jps k (hoisted.erase x) (nm_get?_erase_empty hh x) n h]
  | .jp j ps r b k, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    have e1 : (unboxCode c ((j, ps) :: jps) .leaf b n).2 = n := Nat.le_antisymm
      (Nat.le_trans (unboxCode_le c _ hoisted k _) (Nat.le_of_eq h))
      (unboxCode_le c _ .leaf b n)
    rw [unboxCode_id c _ b .leaf (fun _ => rfl) n e1,
      unboxCode_id c _ k hoisted hh _ (h.trans e1.symm)]
  | .jmp j as, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    obtain ⟨b1, b2⟩ := unboxArgs_id c hoisted hh _ as n h
    rw [b1, b2]
    rfl
  | .case x alts d, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    have e1 : (unboxAlts c jps hoisted alts n).2 = n := Nat.le_antisymm
      (Nat.le_trans (unboxOpt_le c jps hoisted d _) (Nat.le_of_eq h))
      (unboxAlts_le c jps hoisted alts n)
    rw [unboxAlts_id c jps alts hoisted hh n e1,
      unboxOpt_id c jps d hoisted hh _ (h.trans e1.symm)]
  | .ret _, _, _, _, _ => by simp [unboxCode]
  | .tcall g as, hoisted, hh, n, h => by
    simp only [unboxCode] at h ⊢
    obtain ⟨b1, b2⟩ := unboxArgs_id c hoisted hh _ as n h
    rw [b1, b2]
    rfl
  | .trap, _, _, _, _ => by simp [unboxCode]
theorem unboxAlts_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (alts : List Alt) (hoisted : Src.NatMap Var) (_ : ∀ y, hoisted.get? y = none) (n : Nat),
      (unboxAlts c jps hoisted alts n).2 = n → (unboxAlts c jps hoisted alts n).1 = alts
  | [], _, _, _, _ => by simp [unboxAlts]
  | .mk key b :: rest, hoisted, hh, n, h => by
    simp only [unboxAlts] at h ⊢
    have e1 : (unboxCode c jps hoisted b n).2 = n := Nat.le_antisymm
      (Nat.le_trans (unboxAlts_le c jps hoisted rest _) (Nat.le_of_eq h))
      (unboxCode_le c jps hoisted b n)
    rw [unboxCode_id c jps b hoisted hh n e1,
      unboxAlts_id c jps rest hoisted hh _ (h.trans e1.symm)]
theorem unboxOpt_id (c : Ctx) (jps : List (JoinId × List Var)) :
    ∀ (d : Option Code) (hoisted : Src.NatMap Var) (_ : ∀ y, hoisted.get? y = none) (n : Nat),
      (unboxOpt c jps hoisted d n).2 = n → (unboxOpt c jps hoisted d n).1 = d
  | none, _, _, _, _ => by simp [unboxOpt]
  | some b, hoisted, hh, n, h => by
    simp only [unboxOpt] at h ⊢
    rw [unboxCode_id c jps b hoisted hh n h]
end

theorem boxCode_id (c : Ctx) (jps : List (JoinId × List Var)) (code : Code) (n : Nat)
    (h : (boxCode c jps code n).2 = n) : (boxCode c jps code n).1 = code := by
  unfold boxCode at h ⊢
  cases hpr : c.promote <;> simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact boxCodeCore_id c jps code n h
  · exact unboxCode_id c jps code .leaf (fun _ => rfl) n h

/-! ## No coercion fires -/

/-- No operand is word-defined, no array has `.packed .w64` elements, and no function has a word
result. -/
def NoFire (c : Ctx) : Prop :=
  (∀ a, c.isW a = false) ∧ (∀ a, (c.L.argArrKind c.f a == .packed .w64) = false) ∧
    (∀ x, (c.L.arrKind c.f x == .packed .w64) = false) ∧ ∀ g, c.W.ret g = false

theorem boxArgs_noFire {c : Ctx} (hN : NoFire c) :
    ∀ (ts : List Bool) (as : List Arg) (n : Nat), (boxArgs c ts as n).2.2 = n
  | _, [], _ => by simp [boxArgs]
  | ts, a :: as, n => by
    simp only [boxArgs, hN.1 a, Bool.and_false]
    exact boxArgs_noFire hN ts.tail as n

theorem arrOpKind_not_packed64 {c : Ctx} (hN : NoFire c) (x : Var) (op : Src.ArrOp)
    (as : List Arg) : (ArrayNative.arrOpKind c.L c.f x op as true == .packed .w64) = false := by
  unfold ArrayNative.arrOpKind
  split <;> first | decide | exact hN.2.1 _ | exact hN.2.2.1 x |
    (simp only [↓reduceIte]; exact hN.2.1 _)

theorem arrUnbox_noFire (c : Ctx) {k : Rt.Rc.Array.ElemKind} (hk : (k == .packed .w64) = false)
    (op : Src.ArrOp) (as : List Arg) (n : Nat) : (arrUnbox c k op as n).2.2 = n := by
  simp [arrUnbox, hk]

theorem boxBind_noFire {c : Ctx} (hN : NoFire c) (x : Var) (rhs : Rhs) (n : Nat) :
    (boxBind c x rhs n).2 = n := by
  cases rhs with
  | ctor ci as => exact boxArgs_noFire hN _ as n
  | prim op as =>
    cases op with
    | arr aop =>
      simp only [boxBind]
      rw [arrUnbox_noFire c (arrOpKind_not_packed64 hN x aop as)]
      exact boxArgs_noFire hN _ as n
    | word w wop => rfl
    | _ => simp only [boxBind]; split <;> first | rfl | exact boxArgs_noFire hN _ as n
  | arg a => simp [boxBind, coerceIf, hN.1 a]
  | call g as =>
    simp only [boxBind, hN.2.2.2 g, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact boxArgs_noFire hN _ as n
  | proj y ci i => rfl

mutual
theorem boxCodeCore_noFire {c : Ctx} (hN : NoFire c) (jps : List (JoinId × List Var)) :
    ∀ (code : Code) (n : Nat), (boxCodeCore c jps code n).2 = n
  | .bind x rhs k, n => by
    simp only [boxCodeCore, boxBind_noFire hN x rhs n]
    exact boxCodeCore_noFire hN jps k n
  | .jp j ps r b k, n => by
    simp only [boxCodeCore, boxCodeCore_noFire hN _ b n]
    exact boxCodeCore_noFire hN _ k n
  | .jmp j as, n => by
    simp only [boxCodeCore]
    exact boxArgs_noFire hN _ as n
  | .case x alts d, n => by
    simp only [boxCodeCore, boxAlts_noFire hN jps alts n]
    exact boxOpt_noFire hN jps d n
  | .ret a, n => by simp [boxCodeCore, coerceIf, hN.1 a]
  | .tcall g as, n => by
    simp only [boxCodeCore, hN.2.2.2 g, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact boxArgs_noFire hN _ as n
  | .trap, _ => by simp [boxCodeCore]
theorem boxAlts_noFire {c : Ctx} (hN : NoFire c) (jps : List (JoinId × List Var)) :
    ∀ (alts : List Alt) (n : Nat), (boxAlts c jps alts n).2 = n
  | [], _ => by simp [boxAlts]
  | .mk key b :: rest, n => by
    simp only [boxAlts, boxCodeCore_noFire hN jps b n]
    exact boxAlts_noFire hN jps rest n
theorem boxOpt_noFire {c : Ctx} (hN : NoFire c) (jps : List (JoinId × List Var)) :
    ∀ (d : Option Code) (n : Nat), (boxOpt c jps d n).2 = n
  | none, _ => by simp [boxOpt]
  | some b, n => by
    simp only [boxOpt]
    exact boxCodeCore_noFire hN jps b n
end

theorem boxCode_noFire {c : Ctx} (hN : NoFire c) (hpr : c.promote = false)
    (jps : List (JoinId × List Var)) (code : Code) (n : Nat) : (boxCode c jps code n).2 = n := by
  simp only [boxCode, hpr, Bool.false_eq_true, ↓reduceIte]
  exact boxCodeCore_noFire hN jps code n

/-! ## `boxFun` -/

theorem boxFun_fst (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs.WordDefs) (f : FunId)
    (fd : Fir.Fun) (U : WordDefs.WordDefs := {}) (H : WordDefs.WordDefs := {})
    (promote : Bool := false) :
    (boxFun F L W f fd U H promote).1.params = fd.params ∧
      (boxFun F L W f fd U H promote).1.body =
        (boxCode { F, L, W, f, shapes := regShapes L f fd, U, H, promote } [] fd.body
          (max fd.vars (Own.Plain.NatDemand.freshBase fd))).1 := by
  unfold boxFun
  dsimp only
  split
  · rename_i h
    exact ⟨rfl, (boxCode_id _ [] _ _ (beq_iff_eq.mp h)).symm⟩
  · exact ⟨rfl, rfl⟩

theorem boxFun_noFire {F : Fir.Program} {L : Raw.ArrLayout} {W : WordDefs.WordDefs} {f : FunId}
    {fd : Fir.Fun} (hN : NoFire { F, L, W, f, shapes := regShapes L f fd }) :
    (boxFun F L W f fd).1 = fd := by
  unfold boxFun
  dsimp only
  simp only [boxCode_noFire hN rfl [] fd.body, beq_self_eq_true, ↓reduceIte]

/-! ## Function tables -/

theorem mapWithKeyAux_get? {α β : Type} (f : Nat → α → β) :
    ∀ (m : Src.NatMap α) (base step k : Nat),
      (Own.Plain.AlphaRename.mapWithKeyAux f base step m).get? k = (m.get? k).map (f (base + k * step))
  | .leaf, _, _, _ => rfl
  | .node v z o, base, step, k => by
    simp only [Own.Plain.AlphaRename.mapWithKeyAux, Src.NatMap.get?_node_eq]
    split
    · next hk =>
      have hk0 : k = 0 := beq_iff_eq.mp hk
      subst hk0; simp
    · next hk =>
      split
      · next hev =>
        have hmod : k % 2 = 0 := beq_iff_eq.mp hev
        rw [mapWithKeyAux_get? f z base (2 * step) (k / 2)]
        have hmul : k / 2 * (2 * step) = k * step := by
          have : k / 2 * 2 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hmul]
      · next hodd =>
        have hmod : k % 2 = 1 := by
          have : k % 2 ≠ 0 := fun h => hodd (beq_iff_eq.mpr h)
          omega
        rw [mapWithKeyAux_get? f o (base + step) (2 * step) (k / 2)]
        have hmul : base + step + k / 2 * (2 * step) = base + k * step := by
          have h1 : k = 2 * (k / 2) + 1 := by omega
          calc base + step + k / 2 * (2 * step)
              = base + (1 + 2 * (k / 2)) * step := by
                rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (k / 2) 2,
                  Nat.add_assoc]
            _ = base + k * step := by congr 2; omega
        rw [hmul]

theorem nm_get?_map {α β : Type} (f : α → β) : ∀ (m : Src.NatMap α) (k : Nat),
    (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_get?_map f z _
      · exact nm_get?_map f o _

theorem map_fst_mapWithKeyAux {α β : Type} (g : Nat → α → α × β) (hg : ∀ k v, (g k v).1 = v) :
    ∀ (m : Src.NatMap α) (k w : Nat),
      (Own.Plain.AlphaRename.mapWithKeyAux g k w m).map (·.1) = m
  | .leaf, _, _ => rfl
  | .node v z o, k, w => by
    simp only [Own.Plain.AlphaRename.mapWithKeyAux, Src.NatMap.map, Option.map_map,
      map_fst_mapWithKeyAux g hg z, map_fst_mapWithKeyAux g hg o]
    congr 1
    cases v <;> simp [hg]

/-- The program a round produces from layout `L`. -/
def boxProg (Q : Fir.Program) (L : Raw.ArrLayout) : Fir.Program :=
  let F := Own.Plain.plainLowerFir Q
  let (L', Wctx, U, H, promote) := roundState F L Q
  { Q with funs := (Own.Plain.AlphaRename.mapWithKeyAux
      (fun f fd => boxFun F L' Wctx f fd U H promote) 0 1 Q.funs).map (·.1) }

theorem boxProg_fun? (Q : Fir.Program) (L : Raw.ArrLayout) (g : FunId) :
    (boxProg Q L).fun? g = (Q.fun? g).map fun fd =>
      let F := Own.Plain.plainLowerFir Q
      let st := roundState F L Q
      (boxFun F st.1 st.2.1 g fd st.2.2.1 st.2.2.2.1 st.2.2.2.2).1 := by
  unfold boxProg Fir.Program.fun?
  dsimp only
  rw [nm_get?_map, mapWithKeyAux_get?, Option.map_map]
  simp only [Nat.zero_add, Nat.mul_one]
  rfl

theorem plainLowerFir_fun? (Q : Fir.Program) (g : FunId) :
    ∃ h : Fir.Fun → Fir.Fun, (∀ fd, (h fd).params = fd.params ∧ (h fd).body = fd.body) ∧
      (Own.Plain.plainLowerFir Q).fun? g = (Q.fun? g).map h := by
  unfold Own.Plain.plainLowerFir Fir.Program.fun?
  dsimp only
  split
  · exact ⟨id, fun _ => ⟨rfl, rfl⟩, by simp⟩
  · exact ⟨Own.Plain.normalizeFunContracts, fun _ => ⟨rfl, rfl⟩, nm_get?_map _ _ _⟩

/-! ## The word-defined registers are certified candidates -/

theorem nm_foldl_holds {α β : Type} {P : Nat → β → Prop} (key : α → Nat) (val : α → β) :
    ∀ (xs : List α) (m : Src.NatMap β), (∀ k v, m.get? k = some v → P k v) →
      (∀ x ∈ xs, P (key x) (val x)) →
      ∀ k v, (xs.foldl (fun acc x => acc.insert (key x) (val x)) m).get? k = some v → P k v
  | [], _, hm, _, k, v, hg => hm k v hg
  | x :: rest, m, hm, hxs, k, v, hg => by
    simp only [List.foldl_cons] at hg
    refine nm_foldl_holds key val rest _ ?_ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) k v hg
    intro k' v' hg'
    rw [Src.NatMap.get?_insert] at hg'
    split at hg'
    · rename_i heq
      subst heq
      cases hg'
      exact hxs x List.mem_cons_self
    · exact hm k' v' hg'

theorem nm_ofList_holds {β : Type} {P : Nat → β → Prop} {xs : List (Nat × β)}
    (hxs : ∀ p ∈ xs, P p.1 p.2) {k : Nat} {v : β} (hg : (Src.NatMap.ofList xs).get? k = some v) :
    P k v :=
  nm_foldl_holds (P := P) Prod.fst Prod.snd xs .leaf (fun _ _ h => by cases h) hxs k v hg

theorem natSet_mem_ofList {xs : List Nat} {k : Nat} (h : (Src.NatSet.ofList xs).contains k = true) :
    k ∈ xs := by
  unfold Src.NatSet.ofList Src.NatMap.contains at h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  have := nm_ofList_holds (P := fun k (_ : Unit) => k ∈ xs) (xs := xs.map (·, ()))
    (fun p hp => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      exact hy) hu
  exact this

theorem candidates_mem (L : Raw.ArrLayout) (f y : Nat)
    (h : (WordDefs.candidates L).mem f y = true) :
    ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true := by
  unfold WordDefs.WordDefs.mem Src.NatMap.getD at h
  cases hs : (WordDefs.candidates L).vars.get? f with
  | none =>
    rw [hs] at h
    cases h
  | some s =>
    rw [hs] at h
    simp only [Option.getD_some] at h
    simp only [WordDefs.candidates] at hs
    refine nm_ofList_holds (P := fun f (s : Src.NatSet) => ∀ y, s.contains y = true →
      ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true) ?_ hs y h
    intro p hp z hz
    obtain ⟨⟨f0, m0⟩, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨z0, w0⟩, hzm, rfl⟩ := List.mem_map.mp (natSet_mem_ofList hz)
    have := (List.mem_filter.mp hzm).2
    simp only [Bool.and_eq_true] at this
    exact this.2.1

theorem candidates_ret (L : Raw.ArrLayout) (g : Nat) (h : (WordDefs.candidates L).ret g = true) :
    (L.cert.fn g).ret.le (.natLt (2 ^ 64)) = true := by
  unfold WordDefs.WordDefs.ret WordDefs.candidates at h
  obtain ⟨⟨g0, w0⟩, hm, rfl⟩ := List.mem_map.mp (natSet_mem_ofList h)
  have := (List.mem_filter.mp hm).2
  simp only [Bool.and_eq_true] at this
  exact this.2.1

theorem nm_get?_erase {α : Type} (m : Src.NatMap α) (k k' : Nat) :
    (m.erase k).get? k' = if k' = k then none else m.get? k' :=
  Src.NatMap.get?_setF (k + 1) m k none k' (Nat.lt_succ_self k)

theorem contains_of_erase {α : Type} {m : Src.NatMap α} {k k' : Nat}
    (h : (m.erase k).contains k' = true) : m.contains k' = true := by
  unfold Src.NatMap.contains at h ⊢
  rw [nm_get?_erase] at h
  split at h
  · cases h
  · exact h

theorem drop_vars_sub : ∀ (vs : List (Nat × Nat)) (m : Src.NatMap Src.NatSet) (f y : Nat),
    ((vs.foldl (fun m (f, x) => m.insert f ((m.getD f .leaf).erase x)) m).getD f .leaf).contains y
      = true → (m.getD f .leaf).contains y = true
  | [], _, _, _, h => h
  | (f0, x0) :: rest, m, f, y, h => by
    have h1 := drop_vars_sub rest _ f y h
    unfold Src.NatMap.getD at h1 ⊢
    rw [Src.NatMap.get?_insert] at h1
    split at h1
    · rename_i he
      subst he
      exact contains_of_erase h1
    · exact h1

theorem drop_rets_sub : ∀ (rs : List Nat) (s : Src.NatSet) (g : Nat),
    (rs.foldl (fun s f => s.erase f) s).contains g = true → s.contains g = true
  | [], _, _, h => h
  | _ :: rest, _, g, h => contains_of_erase (drop_rets_sub rest _ g h)

theorem wordDefs_go_sub (F : Fir.Program) (L : Raw.ArrLayout) :
    ∀ (fuel : Nat) (W : WordDefs.WordDefs),
      (∀ f y, (wordDefs.go F L fuel W).mem f y = true → W.mem f y = true) ∧
        ∀ g, (wordDefs.go F L fuel W).ret g = true → W.ret g = true
  | 0, W => by
    simp [wordDefs.go, WordDefs.WordDefs.mem, WordDefs.WordDefs.ret, Src.NatMap.getD,
      Src.NatMap.contains, Src.NatMap.get?]
  | fuel + 1, W => by
    unfold wordDefs.go
    split
    rename_i vs rs _
    dsimp only
    split
    · exact ⟨fun _ _ h => h, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := wordDefs_go_sub F L fuel _
      exact ⟨fun f y h => drop_vars_sub _ W.vars f y (h1 f y h),
        fun g h => drop_rets_sub _ W.rets g (h2 g h)⟩

theorem wordDefs_mem {F : Fir.Program} {L : Raw.ArrLayout} {f y : Nat}
    (h : (wordDefs F L).mem f y = true) : ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true :=
  candidates_mem L f y ((wordDefs_go_sub F L _ _).1 f y h)

theorem wordDefs_ret {F : Fir.Program} {L : Raw.ArrLayout} {g : Nat}
    (h : (wordDefs F L).ret g = true) : (L.cert.fn g).ret.le (.natLt (2 ^ 64)) = true :=
  candidates_ret L g ((wordDefs_go_sub F L _ _).2 g h)

theorem optWordDefs_go_sub (F : Fir.Program) (L : Raw.ArrLayout) :
    ∀ (fuel : Nat) (W : WordDefs.WordDefs),
      (∀ f y, (optWordDefs.go F L fuel W).mem f y = true → W.mem f y = true) ∧
        ∀ g, (optWordDefs.go F L fuel W).ret g = true → W.ret g = true
  | 0, W => by
    simp [optWordDefs.go, WordDefs.WordDefs.mem, WordDefs.WordDefs.ret, Src.NatMap.getD,
      Src.NatMap.contains, Src.NatMap.get?]
  | fuel + 1, W => by
    unfold optWordDefs.go
    split
    rename_i vs rs _
    dsimp only
    split
    · exact ⟨fun _ _ h => h, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := optWordDefs_go_sub F L fuel _
      exact ⟨fun f y h => drop_vars_sub _ W.vars f y (h1 f y h),
        fun g h => drop_rets_sub _ W.rets g (h2 g h)⟩

theorem optWordDefs_mem {F : Fir.Program} {L : Raw.ArrLayout} {f y : Nat}
    (h : (optWordDefs F L).mem f y = true) : ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true :=
  candidates_mem L f y ((optWordDefs_go_sub F L _ _).1 f y h)

theorem promoteWordParams_mem {F : Fir.Program} {W Wopt : WordDefs.WordDefs} {f y : Nat}
    (h : (promoteWordParams F W Wopt).mem f y = true) : Wopt.mem f y = true := by
  unfold WordDefs.WordDefs.mem Src.NatMap.getD promoteWordParams at h
  dsimp only at h
  cases hs : (Src.NatMap.ofList _).get? f with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only [Option.getD_some] at h
    refine nm_ofList_holds (P := fun f (s : Src.NatSet) => ∀ y, s.contains y = true →
      Wopt.mem f y = true) ?_ hs y h
    intro p hp z hz
    obtain ⟨⟨f0, s0⟩, _, hfm⟩ := List.mem_filterMap.mp hp
    dsimp only at hfm
    split at hfm
    · cases hfm
    · split at hfm
      · cases hfm
      · cases hfm
        have hzm := (List.mem_filter.mp (natSet_mem_ofList hz)).2
        simp only [Bool.and_eq_true] at hzm
        exact hzm.1.1.1

theorem natSet_foldl_insert_sub {P : Nat → Prop} (b : Nat → Bool) (hb : ∀ x, b x = true → P x) :
    ∀ (xs : List (Nat × Unit)) (s : Src.NatSet),
      (∀ y, s.contains y = true → P y) →
      ∀ y, (xs.foldl (fun s (x, _) => if b x then Src.NatSet.insert s x else s) s).contains y = true →
        P y
  | [], _, hs, y, hy => hs y hy
  | (x, _) :: rest, s, hs, y, hy => by
    simp only [List.foldl_cons] at hy
    refine natSet_foldl_insert_sub b hb rest _ ?_ y hy
    intro z hz
    split at hz
    · next hbx =>
      unfold Src.NatSet.insert Src.NatMap.contains at hz
      rw [Src.NatMap.get?_insert] at hz
      split at hz
      · rename_i heq; subst heq; exact hb z hbx
      · exact hs z hz
    · exact hs z hz

theorem unionWordDefs_mem {a b : WordDefs.WordDefs} {f y : Nat}
    (h : (unionWordDefs a b).mem f y = true) : a.mem f y = true ∨ b.mem f y = true := by
  unfold unionWordDefs WordDefs.WordDefs.mem at h
  dsimp only at h
  have hfold : ∀ (xs : List (Nat × Src.NatSet)) (m : Src.NatMap Src.NatSet),
      (∀ f' y', (m.getD f' .leaf).contains y' = true → a.mem f' y' = true ∨ b.mem f' y' = true) →
      ∀ f' y', ((xs.foldl (fun m (f, sb) =>
        let sa := m.getD f .leaf
        m.insert f (sb.toList.foldl (fun s (x, _) =>
          if b.mem f x then Src.NatSet.insert s x else s) sa)) m).getD f' .leaf).contains y' = true →
        a.mem f' y' = true ∨ b.mem f' y' = true := by
    intro xs
    induction xs with
    | nil => intro m hm f' y' hy'; exact hm f' y' hy'
    | cons p rest ih =>
      intro m hm f' y' hy'
      obtain ⟨f0, sb⟩ := p
      simp only [List.foldl_cons] at hy'
      refine ih _ ?_ f' y' hy'
      intro f1 y1 hy1
      unfold Src.NatMap.getD at hy1
      rw [Src.NatMap.get?_insert] at hy1
      split at hy1
      · rename_i heq; subst heq
        simp only [Option.getD_some] at hy1
        exact natSet_foldl_insert_sub (P := fun z => a.mem f1 z = true ∨ b.mem f1 z = true)
          (b.mem f1) (fun x hx => Or.inr hx) sb.toList (m.getD f1 .leaf) (hm f1) y1 hy1
      · exact hm f1 y1 hy1
  exact hfold b.vars.toList a.vars (fun f' y' hy' => Or.inl hy') f y h

theorem unionWordDefs_ret {a b : WordDefs.WordDefs} {g : Nat}
    (h : (unionWordDefs a b).ret g = true) : a.ret g = true ∨ b.ret g = true := by
  unfold unionWordDefs WordDefs.WordDefs.ret at h
  dsimp only at h
  exact natSet_foldl_insert_sub (P := fun z => a.ret z = true ∨ b.ret z = true)
    b.ret (fun x hx => Or.inr hx) b.rets.toList a.rets (fun y hy => Or.inl hy) g h

theorem roundState_cert (F : Fir.Program) (L : Raw.ArrLayout) (Q : Fir.Program) :
    (roundState F L Q).1.cert = L.cert ∧
      (∀ f y, (roundState F L Q).2.1.mem f y = true →
        ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true) ∧
      (∀ g, (roundState F L Q).2.1.ret g = true →
        (L.cert.fn g).ret.le (.natLt (2 ^ 64)) = true) := by
  unfold roundState
  dsimp only
  split
  · refine ⟨rfl, ?_, ?_⟩
    · intro f y h
      rcases unionWordDefs_mem h with hw | hu
      · exact wordDefs_mem hw
      · exact optWordDefs_mem (promoteWordParams_mem hu)
    · intro g h
      rcases unionWordDefs_ret h with hw | hu
      · exact wordDefs_ret hw
      · unfold promoteWordParams WordDefs.WordDefs.ret Src.NatMap.contains Src.NatMap.get? at hu
        cases hu
  · exact ⟨rfl, fun _ _ h => wordDefs_mem h, fun _ h => wordDefs_ret h⟩

/-! ## Calls and runs -/

section Runs

open IxCC.Fir.Shape (ShapeCert ValOk ValsOk EnvOk ParamsOk FunShapes arrEnc)
open IxCC.Fir.Proof.Shape
open IxCC.Sem (Result later Sim Lang)

variable {S T : Fir.Program} {cert : ShapeCert}

theorem call_sim (E : SimEnv S T cert) (k : Nat) (g : FunId) (vs : List Val)
    (hvs : ValsOk cert arrEnc (cert.fn g).params vs) :
    SoE (Fir.evalCall S k g vs) (Fir.evalCall T k g vs) := by
  rw [Fir.evalCall_eq, Fir.evalCall_eq]
  cases hS : S.fun? g with
  | none => exact SoE.stuck _
  | some fdS =>
    obtain ⟨fdT, hT, hps, _, hbl, n0, hn0, hbody⟩ := E.funs g fdS hS
    obtain ⟨hpo, hco⟩ := E.chk.funs g fdS hS
    rw [hT]
    simp only [Result.ofOption, Result.bind_ok, Fir.callFun, hps]
    split
    · cases k with
      | zero => exact SoE.refl _
      | succ k0 =>
        simp only [later]
        rw [hbody]
        exact eval_sim E k0 _ g (cert.fn g) _ _ [] [] fdS.body [] n0
          (Nat.le_refl _) hbl hn0 (fun _ _ => rfl)
          (envOk_bindAll _ _ _ _ (envOk_leaf _ _ _) hpo hvs) (narrow_self cert g) .nil hco
    · exact SoE.stuck _

theorem valsOk_any {fs : FunShapes} :
    ∀ {xs : List Var} {σs : List IxCC.Shape.Shape} (vs : List Val), ParamsOk fs xs σs →
      (∀ x ∈ xs, fs.var x = .any) → vs.length = xs.length → ValsOk cert arrEnc σs vs
  | _, _, [], .nil, _, _ => .nil
  | _, _, _ :: _, .nil, _, h => by cases h
  | _, _, [], .cons _, _, h => by cases h
  | x :: _, _, v :: vs, .cons hp, hx, hl => by
    rw [hx x List.mem_cons_self]
    exact .cons (.any v) (valsOk_any vs hp (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (Nat.succ.inj hl))

theorem sim_of_soe {c₁ c₂ : Nat → Result Val} (h : ∀ k, SoE (c₁ k) (c₂ k)) :
    Sim Eq id c₁ c₂ where
  forward k _ := ⟨k, (h k).refines⟩
  timeout k hk := by
    left
    rcases h k with h' | h'
    · rw [show c₁ k = .timeout from hk] at h'
      cases h'
    · rw [h']
      exact hk

theorem firRun_soe (E : SimEnv S T cert) (hex : T.exports = S.exports)
    (hexp : ∀ f fd, f ∈ S.exports → S.fun? f = some fd → ∀ p ∈ fd.params, (cert.fn f).var p.1 = .any)
    (i : Nat × List Nat) (k : Nat) : SoE (Fir.firRun S i k) (Fir.firRun T i k) := by
  obtain ⟨r, ns⟩ := i
  unfold Fir.firRun
  rw [hex]
  cases hr : S.exports[r]? with
  | none => exact SoE.refl _
  | some f =>
    dsimp only
    cases hS : S.fun? f with
    | none => exact SoE.stuck _
    | some fdS =>
      obtain ⟨fdT, hT, hps, -⟩ := E.funs f fdS hS
      rw [hT]
      dsimp only
      rw [hps]
      have hval : ∀ ms : List Nat, ms.length = fdS.params.length →
          ValsOk cert arrEnc (cert.fn f).params (Fir.litArgs ms) := by
        intro ms hl
        refine valsOk_any _ (E.chk.funs f fdS hS).1 ?_ (by simp [Fir.litArgs, hl])
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hexp f fdS (List.mem_of_getElem? hr) hS p hp
      unfold Sem.entryRun
      split
      · exact call_sim E k f _ (hval ns ‹_›)
      · split
        · exact SoE.refl _
        · exact SoE.bind (call_sim E k f _ (hval _ (by simp only [List.length_take]; omega)))
            (fun _ _ => SoE.refl _)

end Runs

/-! ## A round -/

section Round

open IxCC.Fir.Shape (ShapeCert FunShapes)
open IxCC.Sem (Result Sim Lang)

theorem foldl_max_fst_ge {β : Type} : ∀ (ps : List (Nat × β)) (acc : Nat),
    acc ≤ ps.foldl (fun acc p => Nat.max acc p.1) acc ∧
      ∀ p ∈ ps, p.1 ≤ ps.foldl (fun acc p => Nat.max acc p.1) acc
  | [], _ => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | q :: rest, acc => by
    obtain ⟨h1, h2⟩ := foldl_max_fst_ge rest (Nat.max acc q.1)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 p hp

/-- The simulation context of a round whose layout's certificate checks. -/
def roundEnv (Q : Fir.Program) (L : Raw.ArrLayout)
    (hL : Raw.arrLayoutOk (Own.Plain.plainLowerFir Q) L = true) :
    SimEnv (Own.Plain.plainLowerFir Q) (boxProg Q L) L.cert where
  chk := (Proof.Array.arrLayoutOk_parts hL).checked
  hR ρ r := by cases r <;> rfl
  known := rfl
  ctx g :=
    let F := Own.Plain.plainLowerFir Q
    let st := roundState F L Q
    { F, L := st.1, W := st.2.1, f := g
      shapes := match Q.fun? g with
        | some fd => regShapes st.1 g fd
        | none => .leaf
      U := st.2.2.1
      H := st.2.2.2.1
      promote := st.2.2.2.2 }
  base g := match Q.fun? g with
    | some fd => max fd.vars (Own.Plain.NatDemand.freshBase fd)
    | none => 0
  ctxF _ := rfl
  ctxCert _ := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).1
  wbound g y h := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).2.1 g y h
  rbound _ h hr := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).2.2 h hr
  funs g fdS hS := by
    obtain ⟨hfn, hpb, hF⟩ := plainLowerFir_fun? Q g
    rw [hF] at hS
    cases hQ : Q.fun? g with
    | none => rw [hQ] at hS; cases hS
    | some fdQ =>
      rw [hQ] at hS
      cases hS
      let st := roundState (Own.Plain.plainLowerFir Q) L Q
      obtain ⟨hp, hb⟩ := boxFun_fst (Own.Plain.plainLowerFir Q) st.1 st.2.1 g fdQ
        st.2.2.1 st.2.2.2.1 st.2.2.2.2
      have hfr := foldl_max_fst_ge fdQ.params 0
      refine ⟨_, by rw [boxProg_fun?, hQ]; rfl, by rw [hp, (hpb fdQ).1], ?_, ?_,
        max fdQ.vars (Own.Plain.NatDemand.freshBase fdQ), ?_, ?_⟩
      · intro p hpm
        rw [(hpb fdQ).1] at hpm
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (hfr.2 p hpm)
          (Nat.le_max_left _ _))) (Nat.le_max_right _ _)
      · show Own.Plain.NatDemand.maxCodeVar (hfn fdQ).body < max fdQ.vars _
        rw [(hpb fdQ).2]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
      · exact Nat.le_refl _
      · show _ = (boxCode {
            F := Own.Plain.plainLowerFir Q, L := st.1, W := st.2.1, f := g,
            shapes := regShapes st.1 g fdQ, U := st.2.2.1, H := st.2.2.2.1,
            promote := st.2.2.2.2
          } [] (hfn fdQ).body _).1
        rw [hb, (hpb fdQ).2]

theorem boxProg_soe (Q : Fir.Program) (L : Raw.ArrLayout)
    (hL : Raw.arrLayoutOk (Own.Plain.plainLowerFir Q) L = true) (i : Nat × List Nat) (k : Nat) :
    SoE (Fir.firRun Q i k) (Fir.firRun (boxProg Q L) i k) := by
  rw [← Own.Plain.FirOpt.firRun_plainLowerFir Q i k]
  refine firRun_soe (roundEnv Q L hL) rfl ?_ i k
  intro f fd hf hfd p hp
  exact (((Proof.Array.arrLayoutOk_parts hL).exportsOk hf hfd).2 p hp).2

theorem trivial_var (F : Fir.Program) (f : FunId) (y : Var) :
    ((Fir.ShapeInfer.trivial F).fn f).var y = .any := by
  have hv : ((Fir.ShapeInfer.trivial F).fn f).vars = .leaf := by
    unfold ShapeCert.fn Src.NatMap.getD
    cases h : (Fir.ShapeInfer.trivial F).funs.get? f with
    | none => rfl
    | some fs =>
      simp only [Option.getD_some]
      unfold Fir.ShapeInfer.trivial at h
      exact nm_foldl_holds (P := fun _ (fs : FunShapes) => fs.vars = .leaf) _ _ _ _
        (fun _ _ h => by cases h) (fun _ _ => rfl) _ _ h
  unfold FunShapes.var
  rw [hv]
  rfl

theorem trivial_noFire (F : Fir.Program) (W : WordDefs.WordDefs)
    (hW : ∀ f y, W.mem f y = false) (hR : ∀ g, W.ret g = false) (f : FunId)
    (s : Src.NatMap IxCC.Shape.Shape) :
    NoFire { F, L := cellsLayout W (Raw.trivialArrLayout F), W, f, shapes := s } := by
  refine ⟨?_, ?_, ?_, hR⟩
  · intro a
    cases a with
    | var y => exact hW f y
    | _ => rfl
  · intro a
    cases a with
    | var y =>
      show (Raw.ArrLayout.shapeArrKind ((Fir.ShapeInfer.trivial F).fn f |>.var y) == _) = false
      rw [trivial_var]
      rfl
    | lit l => cases l <;> rfl
    | erased => rfl
  · intro x
    show (Raw.ArrLayout.shapeArrKind ((Fir.ShapeInfer.trivial F).fn f |>.var x) == _) = false
    rw [trivial_var]
    rfl

theorem boxProg_trivial (Q : Fir.Program) :
    boxProg Q (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)) = Q := by
  have hcand : WordDefs.candidates (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)) = {} := by
    simp [WordDefs.candidates, Raw.trivialArrLayout, Src.NatMap.toList, Src.NatMap.entriesAux,
      Src.NatSet.ofList, Src.NatMap.ofList]
  have hWopt : optWordDefs (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)) = {} := by
    unfold optWordDefs
    rw [hcand]
    simp [optWordDefs.go, WordDefs.WordDefs.mem, WordDefs.WordDefs.ret, Src.NatMap.getD,
      Src.NatMap.contains, Src.NatMap.get?]
  have hW : ∀ f y, (wordDefs (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q))).mem f y = false := by
    intro f y
    cases h : (wordDefs (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q))).mem f y with
    | false => rfl
    | true =>
      have := (wordDefs_go_sub _ _ _ _).1 f y h
      rw [hcand] at this
      cases this
  have hR : ∀ g, (wordDefs (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q))).ret g = false := by
    intro g
    cases h : (wordDefs (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q))).ret g with
    | false => rfl
    | true =>
      have := (wordDefs_go_sub _ _ _ _).2 g h
      rw [hcand] at this
      cases this
  have hst : roundState (Own.Plain.plainLowerFir Q)
      (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)) Q =
      (cellsLayout (wordDefs (Own.Plain.plainLowerFir Q)
          (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)))
        (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)),
       wordDefs (Own.Plain.plainLowerFir Q) (Raw.trivialArrLayout (Own.Plain.plainLowerFir Q)),
       {}, {}, false) := by
    unfold roundState
    dsimp only
    rw [hWopt]
    simp [promoteWordParams, Src.NatMap.toList, Src.NatMap.entriesAux, Src.NatMap.ofList]
  unfold boxProg
  dsimp only
  rw [hst]
  dsimp only
  rw [map_fst_mapWithKeyAux _ (fun k fd => boxFun_noFire (trivial_noFire _ _ hW hR k _))]

/-- The program the big-literal step of a round produces from `Q` under the layout `L` over `W`
(`F`: the program the layout was computed on). -/
def litProg (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs.WordDefs) (Q : Fir.Program) :
    Fir.Program :=
  { Q with funs := (Own.Plain.AlphaRename.mapWithKeyAux (litFun F L W) 0 1 Q.funs).map (·.1) }

theorem litProg_fun? (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (Q : Fir.Program) (g : FunId) :
    (litProg F L W Q).fun? g = (Q.fun? g).map fun fd => (litFun F L W g fd).1 := by
  unfold litProg Fir.Program.fun?
  dsimp only
  rw [nm_get?_map, mapWithKeyAux_get?, Option.map_map]
  simp only [Nat.zero_add, Nat.mul_one]
  rfl

/-- The simulation context of the big-literal step: any layout. -/
def litEnv (F : Fir.Program) (L : Raw.ArrLayout) (W : WordDefs.WordDefs) (Q : Fir.Program) :
    LitEnv Q (litProg F L W Q) where
  hR ρ r := by cases r <;> rfl
  known := rfl
  ctx g := { F, L, W, f := g, shapes := match Q.fun? g with
    | some fd => regShapes L g fd
    | none => .leaf }
  base g := match Q.fun? g with
    | some fd => max fd.vars (Own.Plain.NatDemand.freshBase fd)
    | none => 0
  funs g fdS hS := by
    have hfr := foldl_max_fst_ge fdS.params 0
    refine ⟨(litFun F L W g fdS).1, by rw [litProg_fun?, hS]; rfl, rfl, ?_, ?_,
      max fdS.vars (Own.Plain.NatDemand.freshBase fdS), ?_, ?_⟩
    · intro p hpm
      simp only [hS]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (hfr.2 p hpm)
        (Nat.le_max_left _ _))) (Nat.le_max_right _ _)
    · simp only [hS]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
    · simp only [hS]
      exact Nat.le_refl _
    · simp only [hS]
      rfl

theorem round_sim (Q : Fir.Program) (i : Nat × List Nat) :
    Sim Eq id (Fir.firRun Q i) (Fir.firRun (round Q).1 i) := by
  have s1 : Sim Eq id (Fir.firRun Q i) (Fir.firRun (boxProg Q
      (ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q))) i) := by
    unfold ArrayNative.verifiedArrLayoutCells
    dsimp only
    split
    · exact sim_of_soe (boxProg_soe Q _ ‹_› i)
    · rw [boxProg_trivial]
      exact sim_of_soe fun _ => SoE.refl _
  let st := roundState (Own.Plain.plainLowerFir Q)
    (ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)) Q
  have s2 := sim_of_soe (litRun_soe (litEnv (Own.Plain.plainLowerFir Q) st.1 st.2.1
    (boxProg Q (ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)))) rfl i)
  refine (Sim.comp (Lang.mono (round Q).1 i) s1 s2).mono ?_
  rintro _ _ ⟨_, h1, h2⟩
  exact h1.trans h2

end Round

/-- The simulation context of a round whose layout passes `Raw.arrLayoutOkWith expParams`. -/
def roundEnvWith (expParams : Raw.ExportParamShapes) (Q : Fir.Program) (L : Raw.ArrLayout)
    (hL : Raw.arrLayoutOkWith expParams (Own.Plain.plainLowerFir Q) L = true) :
    SimEnv (Own.Plain.plainLowerFir Q) (boxProg Q L) L.cert where
  chk := (Proof.Array.arrLayoutOkWith_parts hL).checked
  hR ρ r := by cases r <;> rfl
  known := rfl
  ctx g :=
    let F := Own.Plain.plainLowerFir Q
    let st := roundState F L Q
    { F, L := st.1, W := st.2.1, f := g
      shapes := match Q.fun? g with
        | some fd => regShapes st.1 g fd
        | none => .leaf
      U := st.2.2.1
      H := st.2.2.2.1
      promote := st.2.2.2.2 }
  base g := match Q.fun? g with
    | some fd => max fd.vars (Own.Plain.NatDemand.freshBase fd)
    | none => 0
  ctxF _ := rfl
  ctxCert _ := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).1
  wbound g y h := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).2.1 g y h
  rbound _ h hr := (roundState_cert (Own.Plain.plainLowerFir Q) L Q).2.2 h hr
  funs g fdS hS := by
    obtain ⟨hfn, hpb, hF⟩ := plainLowerFir_fun? Q g
    rw [hF] at hS
    cases hQ : Q.fun? g with
    | none => rw [hQ] at hS; cases hS
    | some fdQ =>
      rw [hQ] at hS
      cases hS
      let st := roundState (Own.Plain.plainLowerFir Q) L Q
      obtain ⟨hp, hb⟩ := boxFun_fst (Own.Plain.plainLowerFir Q) st.1 st.2.1 g fdQ
        st.2.2.1 st.2.2.2.1 st.2.2.2.2
      have hfr := foldl_max_fst_ge fdQ.params 0
      refine ⟨_, by rw [boxProg_fun?, hQ]; rfl, by rw [hp, (hpb fdQ).1], ?_, ?_,
        max fdQ.vars (Own.Plain.NatDemand.freshBase fdQ), ?_, ?_⟩
      · intro p hpm
        rw [(hpb fdQ).1] at hpm
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_trans (hfr.2 p hpm)
          (Nat.le_max_left _ _))) (Nat.le_max_right _ _)
      · show Own.Plain.NatDemand.maxCodeVar (hfn fdQ).body < max fdQ.vars _
        rw [(hpb fdQ).2]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
      · exact Nat.le_refl _
      · show _ = (boxCode {
            F := Own.Plain.plainLowerFir Q, L := st.1, W := st.2.1, f := g,
            shapes := regShapes st.1 g fdQ, U := st.2.2.1, H := st.2.2.2.1,
            promote := st.2.2.2.2
          } [] (hfn fdQ).body _).1
        rw [hb, (hpb fdQ).2]

/-- General typed-argument simulation for `boxProg` under `arrLayoutOkWith expParams`. -/
theorem boxProgWith_call_soe_typed (expParams : Raw.ExportParamShapes) (Q : Fir.Program)
    (L : Raw.ArrLayout)
    (hL : Raw.arrLayoutOkWith expParams (Own.Plain.plainLowerFir Q) L = true)
    (f : FunId) (vs : List Val)
    (hvals : Fir.Shape.ValsOk L.cert Fir.Shape.arrEnc (L.cert.fn f).params vs) (k : Nat) :
    SoE (Fir.run Q k f vs) (Fir.run (boxProg Q L) k f vs) := by
  rw [← Own.Plain.FirOpt.run_plainLowerFir Q k f vs]
  exact call_sim (roundEnvWith expParams Q L hL) k f vs hvals

/-- **Explicit word boxing preserves every run**, whatever each round reports as changed. -/
theorem run_sim (P : Fir.Program) (i : Nat × List Nat) :
    IxCC.Sem.Sim Eq id (Fir.firRun P i) (Fir.firRun (run P) i) := by
  unfold run
  suffices h : ∀ fuel P, IxCC.Sem.Sim Eq id (Fir.firRun P i) (Fir.firRun (run.go fuel P) i) from
    h 4 P
  intro fuel
  induction fuel with
  | zero => intro P; exact sim_of_soe fun _ => SoE.refl _
  | succ fuel ih =>
    intro P
    unfold run.go
    dsimp only
    split
    · have s1 := round_sim P i
      have s2 : IxCC.Sem.Sim Eq id (Fir.firRun P i)
          (Fir.firRun (Own.Plain.AlphaRename.run (round P).1) i) :=
        (IxCC.Sem.Sim.comp (IxCC.Sem.Lang.mono (Own.Plain.AlphaRename.run (round P).1) i) s1
        (Own.Plain.AlphaRename.run_sim (round P).1 i)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      have s3 : IxCC.Sem.Sim Eq id (Fir.firRun P i)
          (Fir.firRun (run.go fuel (Own.Plain.AlphaRename.run (round P).1)) i) :=
        (IxCC.Sem.Sim.comp (IxCC.Sem.Lang.mono (run.go fuel (Own.Plain.AlphaRename.run (round P).1)) i) s2 (ih _)).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      exact s3
    · exact sim_of_soe fun _ => SoE.refl _

end IxCC.Cfg.Rc.NatCells.Box
