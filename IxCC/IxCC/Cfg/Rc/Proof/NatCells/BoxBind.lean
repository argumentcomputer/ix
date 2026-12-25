import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Fir.Proof.Shape
import IxCC.Fir.Proof.Lang

/-! # Explicit word boxing: one binding at a time

The coercions `Box` inserts are `UInt64.toNat` and `UInt64.ofNat`, both the identity on a literal
below `2^64`. A rewritten binding of `Box.boxBind` (and the coercions `Box.boxArgs` and
`Box.coerceIf` emit) behaves as the original one, when every coerced operand that has a value has
such a literal (`Bnd`), in a target environment that agrees with the source's below the fresh
variables (`Agree`). The relation of results is `SoE`: the source is stuck, or both are equal. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells.Box

open IxCC.Fir (Var FunId Arg Rhs Code Alt Env Val Program JEntry evalRhs evalArgs eval evalCall)
open IxCC.Sem (Result)
open IxCC.Own.Plain.NatDemand (maxArgVar maxArgsVar maxRhsVar maxCodeVar maxAltsVar maxOptVar)

/-! ## Results: stuck source, or equal -/

/-- The source is stuck, or the target has the source's result. -/
def SoE (s t : Result Val) : Prop := s = .stuck ∨ t = s

theorem SoE.refl (s : Result Val) : SoE s s := .inr rfl

theorem SoE.stuck (t : Result Val) : SoE .stuck t := .inl rfl

theorem SoE.of_eq {s t : Result Val} (h : t = s) : SoE s t := .inr h

theorem SoE.bind {s t : Result Val} {f g : Val → Result Val} (h : SoE s t)
    (hf : ∀ v, s = .ok v → SoE (f v) (g v)) : SoE (s.bind f) (t.bind g) := by
  rcases h with h | h
  · left; rw [h]; rfl
  · rw [h]
    cases s with
    | ok v =>
      rcases hf v rfl with h | h
      · left; exact h
      · right; exact h
    | _ => right; rfl

/-- `SoE` is the refinement `Result.Refines Eq` with a matching timeout. -/
theorem SoE.refines {s t : Result Val} (h : SoE s t) : Result.Refines Eq s t := by
  rcases h with h | h
  · subst h; exact .stuck
  · subst h; exact Result.Refines.refl (fun _ => rfl)

/-! ## Environments that agree below a bound -/

/-- `ρt` has `ρs`'s binding at every variable below `b`. -/
def Agree (b : Nat) (ρs ρt : Env) : Prop := ∀ x, x < b → ρt.get? x = ρs.get? x

theorem Agree.insert {b : Nat} {ρs ρt : Env} (h : Agree b ρs ρt) (x : Var) (v : Val) :
    Agree b (ρs.insert x v) (ρt.insert x v) := by
  intro y hy
  rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
  split
  · rfl
  · exact h y hy

theorem Agree.insert_fresh {b : Nat} {ρs ρt : Env} (h : Agree b ρs ρt) {y : Var} (hy : b ≤ y)
    (v : Val) : Agree b ρs (ρt.insert y v) := by
  intro z hz
  have hne : z ≠ y := by omega
  rw [Src.NatMap.get?_insert_ne _ _ hne]
  exact h z hz

theorem Agree.frame {b n : Nat} {ρs ρt ρt' : Env} (h : Agree b ρs ρt) (hn : b ≤ n)
    (hf : ∀ y, y < n → ρt'.get? y = ρt.get? y) : Agree b ρs ρt' :=
  fun x hx => (hf x (by omega)).trans (h x hx)

theorem arg_eval_agree {b : Nat} {ρs ρt : Env} (h : Agree b ρs ρt) {a : Arg}
    (ha : maxArgVar a < b) : a.eval ρt = a.eval ρs := by
  cases a with
  | var x => exact h x ha
  | _ => rfl

theorem maxArgsVar_lt {b : Nat} : ∀ {as : List Arg}, maxArgsVar as < b → ∀ a ∈ as, maxArgVar a < b
  | [], _, _, ha => by cases ha
  | a :: as, h, a', ha' => by
    simp only [maxArgsVar, Nat.max_lt] at h
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h.1
    · exact maxArgsVar_lt h.2 a' ha'

theorem evalArgs_congr {ρs ρt : Env} :
    ∀ {as : List Arg}, (∀ a ∈ as, a.eval ρt = a.eval ρs) → evalArgs ρt as = evalArgs ρs as
  | [], _ => rfl
  | a :: as, h => by
    rw [Fir.evalArgs_cons, Fir.evalArgs_cons, h a List.mem_cons_self,
      evalArgs_congr (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

theorem evalArgs_agree {b : Nat} {ρs ρt : Env} (h : Agree b ρs ρt) {as : List Arg}
    (ha : maxArgsVar as < b) : evalArgs ρt as = evalArgs ρs as :=
  evalArgs_congr fun a ha' => arg_eval_agree h (maxArgsVar_lt ha a ha')

theorem evalArgs_none_of_mem {ρ : Env} :
    ∀ {as : List Arg} {a : Arg}, a ∈ as → a.eval ρ = none → evalArgs ρ as = none
  | [], _, ha, _ => by cases ha
  | a' :: as, a, ha, hn => by
    rw [Fir.evalArgs_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hn]; rfl
    · cases a'.eval ρ with
      | none => rfl
      | some v => simp [evalArgs_none_of_mem ha hn]

theorem evalArgs_append_last {ρ ρ' : Env} {v v' : Arg} (hv : v'.eval ρ' = v.eval ρ) :
    ∀ {pre : List Arg}, (∀ a ∈ pre, a.eval ρ' = a.eval ρ) →
      evalArgs ρ' (pre ++ [v']) = evalArgs ρ (pre ++ [v])
  | [], _ => by simp only [List.nil_append, Fir.evalArgs_cons, hv]; rfl
  | a :: pre, h => by
    simp only [List.cons_append, Fir.evalArgs_cons, h a List.mem_cons_self,
      evalArgs_append_last hv (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

theorem bindAll_agree {b : Nat} :
    ∀ {ρs ρt : Env} (ps : List Var) (vs : List Val), Agree b ρs ρt → (∀ p ∈ ps, p < b) →
      Agree b (Fir.bindAll ρs ps vs) (Fir.bindAll ρt ps vs)
  | _, _, [], _, h, _ => by simpa [Fir.bindAll] using h
  | _, _, _ :: _, [], h, _ => by simpa [Fir.bindAll] using h
  | _, _, p :: ps, v :: vs, h, hp => by
    simp only [Fir.bindAll]
    exact bindAll_agree ps vs (h.insert p v) fun q hq => hp q (List.mem_cons_of_mem _ hq)

/-! ## The coercions on a literal below `2^64` -/

theorem evalRhs_toNat (P : Fir.Program) (ρ : Env) {a : Arg} {m : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hm : m < 2 ^ 64) :
    evalRhs P ρ (toNatRhs a) = .ok (.lit (.nat m)) := by
  simp only [toNatRhs, evalRhs, Fir.evalArgs, ha]
  simp [Fir.primResult, Fir.natArgs, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
    Src.WordOp.isDecision, Src.WordOp.eval, Src.WordResult.val, Src.Width.size, Src.Width.bits,
    hm]

theorem evalRhs_ofNat (P : Fir.Program) (ρ : Env) {a : Arg} {m : Nat}
    (ha : a.eval ρ = some (.lit (.nat m))) (hm : m < 2 ^ 64) :
    evalRhs P ρ (ofNatRhs a) = .ok (.lit (.nat m)) := by
  simp only [ofNatRhs, evalRhs, Fir.evalArgs, ha]
  simp [Fir.primResult, Fir.natArgs, Lam.Prim.sem, Lam.wordSem, Src.WordOp.arity,
    Src.WordOp.isDecision, Src.WordOp.eval, Src.WordResult.val, Src.Width.size, Src.Width.bits,
    Nat.mod_eq_of_lt hm]

theorem wrap_nil (k : Code) : wrap [] k = k := rfl

theorem wrap_cons (y : Var) (r : Rhs) (bs : List (Var × Rhs)) (k : Code) :
    wrap ((y, r) :: bs) k = .bind y r (wrap bs k) := rfl

theorem wrap_append (bs cs : List (Var × Rhs)) (k : Code) :
    wrap (bs ++ cs) k = wrap bs (wrap cs k) := by
  simp [wrap, List.foldr_append]

/-! ## The fresh-variable counter only grows -/

theorem coerceIf_ge {need : Bool} {rhs : Arg → Rhs} {a : Arg} {n : Nat} {bs : List (Var × Rhs)}
    {a' : Arg} {n' : Nat} (h : coerceIf need rhs a n = (bs, a', n')) : n ≤ n' := by
  unfold coerceIf at h
  split at h <;> (simp only [Prod.mk.injEq] at h; omega)

theorem boxArgs_ge (c : Ctx) : ∀ {ts : List Bool} {as : List Arg} {n : Nat}
    {bs : List (Var × Rhs)} {as' : List Arg} {n' : Nat}, boxArgs c ts as n = (bs, as', n') → n ≤ n'
  | _, [], _, _, _, _, h => by simp only [boxArgs, Prod.mk.injEq] at h; omega
  | ts, a :: as, n, bs, as', n', h => by
    simp only [boxArgs] at h
    rcases h1 : coerceIf (ts.headD false && c.isW a) toNatRhs a n with ⟨b1, a1, n1⟩
    rcases h2 : boxArgs c ts.tail as n1 with ⟨b2, a2, n2⟩
    rw [h1] at h
    simp only [h2, Prod.mk.injEq] at h
    have := coerceIf_ge h1
    have := boxArgs_ge c h2
    omega

theorem coerceIf_le (need : Bool) (rhs : Arg → Rhs) (a : Arg) (n : Nat) :
    n ≤ (coerceIf need rhs a n).2.2 := coerceIf_ge (n' := (coerceIf need rhs a n).2.2) rfl

theorem boxArgs_le (c : Ctx) (ts : List Bool) (as : List Arg) (n : Nat) :
    n ≤ (boxArgs c ts as n).2.2 := boxArgs_ge c (n' := (boxArgs c ts as n).2.2) rfl

theorem unboxArgs_ge (c : Ctx) (hoisted : Src.NatMap Var) : ∀ {us : List Bool} {as : List Arg}
    {n : Nat} {bs : List (Var × Rhs)} {as' : List Arg} {n' : Nat},
    unboxArgs c hoisted us as n = (bs, as', n') → n ≤ n'
  | _, [], _, _, _, _, h => by simp only [unboxArgs, Prod.mk.injEq] at h; omega
  | us, a :: as, n, bs, as', n', h => by
    simp only [unboxArgs] at h
    have hstep : n ≤ (if us.headD false && c.needsParamUnbox a then
        match a with
        | .var x =>
          match hoisted.get? x with
          | some u => ([], .var u, n)
          | none => coerceIf true ofNatRhs a n
        | _ => coerceIf true ofNatRhs a n
      else ([], a, n)).2.2 := by
      split
      · cases a with
        | var x => cases hgx : hoisted.get? x <;> simp [hgx, coerceIf]
        | lit _ | erased => simp [coerceIf]
      · exact Nat.le_refl _
    rcases h2 : unboxArgs c hoisted us.tail as _ with ⟨b2, a2, n2⟩
    rw [h2] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact Nat.le_trans hstep (unboxArgs_ge c hoisted h2)

theorem unboxArgs_le (c : Ctx) (hoisted : Src.NatMap Var) (us : List Bool) (as : List Arg) (n : Nat) :
    n ≤ (unboxArgs c hoisted us as n).2.2 :=
  unboxArgs_ge c hoisted (n' := (unboxArgs c hoisted us as n).2.2) rfl

theorem arrUnbox_ge (c : Ctx) {k : Rt.Rc.Array.ElemKind} {op : Src.ArrOp} {as : List Arg}
    {n : Nat} {bs : List (Var × Rhs)} {as' : List Arg} {n' : Nat}
    (h : arrUnbox c k op as n = (bs, as', n')) : n ≤ n' := by
  unfold arrUnbox at h
  split at h
  · split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact coerceIf_le ..
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact coerceIf_le ..
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h; exact coerceIf_le ..
    · simp only [Prod.mk.injEq] at h; omega
  · simp only [Prod.mk.injEq] at h; omega

theorem arrUnbox_le (c : Ctx) (k : Rt.Rc.Array.ElemKind) (op : Src.ArrOp) (as : List Arg)
    (n : Nat) : n ≤ (arrUnbox c k op as n).2.2 :=
  arrUnbox_ge c (n' := (arrUnbox c k op as n).2.2) rfl

theorem boxBind_ge {c : Ctx} {x : Var} {rhs : Rhs} {n : Nat} {bs : List (Var × Rhs)} {n' : Nat}
    (h : boxBind c x rhs n = (bs, n')) : n ≤ n' := by
  unfold boxBind at h
  split at h
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact boxArgs_le ..
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact Nat.le_trans (boxArgs_le ..) (arrUnbox_le ..)
  · simp only [Prod.mk.injEq] at h; omega
  · split at h
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact boxArgs_le ..
  · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact coerceIf_le ..
  · dsimp only at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
      exact Nat.le_succ_of_le (boxArgs_le ..)
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact boxArgs_le ..
  · simp only [Prod.mk.injEq] at h; omega

theorem boxBind_le (c : Ctx) (x : Var) (rhs : Rhs) (n : Nat) : n ≤ (boxBind c x rhs n).2 :=
  boxBind_ge (n' := (boxBind c x rhs n).2) rfl

/-! ## Evaluating the emitted bindings -/

/-- Every coerced operand that has a value in `ρ` has a literal below `2^64`. -/
def Bnd (c : Ctx) (ρ : Env) : Prop :=
  ∀ a, (c.isW a = true ∨ c.needsUnbox a = true ∨ c.needsParamUnbox a = true) →
    ∀ v, a.eval ρ = some v → ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64

/-- `ρ'` has `ρ`'s binding below `n`. -/
def Frame (n : Nat) (ρ ρ' : Env) : Prop := ∀ y, y < n → ρ'.get? y = ρ.get? y

/-- Every variable of `a` is below `n`. -/
def VarsLt (n : Nat) (a : Arg) : Prop := ∀ y, a = .var y → y < n

theorem arg_eval_frame {n : Nat} {ρ ρ' : Env} (h : Frame n ρ ρ') {a : Arg} (ha : VarsLt n a) :
    a.eval ρ' = a.eval ρ := by
  cases a with
  | var y => exact h y (ha y rfl)
  | _ => rfl

theorem Frame.trans {n m : Nat} {ρ₁ ρ₂ ρ₃ : Env} (h₁ : Frame n ρ₁ ρ₂) (h₂ : Frame m ρ₂ ρ₃)
    (hnm : n ≤ m) : Frame n ρ₁ ρ₃ :=
  fun y hy => (h₂ y (by omega)).trans (h₁ y hy)

theorem Frame.refl (n : Nat) (ρ : Env) : Frame n ρ ρ := fun _ _ => rfl

theorem VarsLt.mono {n m : Nat} {a : Arg} (h : VarsLt n a) (hnm : n ≤ m) : VarsLt m a :=
  fun y hy => Nat.lt_of_lt_of_le (h y hy) hnm

theorem varsLt_of_max {b : Nat} {a : Arg} (h : maxArgVar a < b) : VarsLt b a := by
  intro y hy; subst hy; exact h

/-- A coercion that is the identity on a literal below `2^64`. -/
def IdRhs (T : Fir.Program) (rhs : Arg → Rhs) : Prop :=
  (∀ a g as, rhs a ≠ .call g as) ∧
    ∀ (ρ : Env) (a : Arg) (m : Nat), a.eval ρ = some (.lit (.nat m)) → m < 2 ^ 64 →
      evalRhs T ρ (rhs a) = .ok (.lit (.nat m))

theorem idRhs_toNat (T : Fir.Program) : IdRhs T toNatRhs :=
  ⟨fun _ _ _ h => (by cases h), fun ρ _ _ ha hm => evalRhs_toNat T ρ ha hm⟩

theorem idRhs_ofNat (T : Fir.Program) : IdRhs T ofNatRhs :=
  ⟨fun _ _ _ h => (by cases h), fun ρ _ _ ha hm => evalRhs_ofNat T ρ ha hm⟩

section
variable (T : Fir.Program) (k : Nat) (J : List JEntry)

theorem coerceIf_eval {need : Bool} {rhs : Arg → Rhs} (hrhs : IdRhs T rhs) {a : Arg} {n : Nat}
    {ρs ρt : Env} (hv : VarsLt n a) (ha : a.eval ρt = a.eval ρs)
    (hb : need = true → ∀ v, a.eval ρs = some v → ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64) :
    a.eval ρs = none ∨ ∃ ρt', Frame n ρt ρt' ∧ (coerceIf need rhs a n).2.1.eval ρt' = a.eval ρs ∧
      VarsLt (coerceIf need rhs a n).2.2 (coerceIf need rhs a n).2.1 ∧
      ∀ K, eval T k ρt J (wrap (coerceIf need rhs a n).1 K) = eval T k ρt' J K := by
  cases hs : a.eval ρs with
  | none => exact .inl rfl
  | some v =>
    right
    cases need with
    | false =>
      refine ⟨ρt, Frame.refl n ρt, by simp [coerceIf, ha, hs], ?_, fun K => rfl⟩
      simpa [coerceIf] using hv
    | true =>
      obtain ⟨m, rfl, hm⟩ := hb rfl v hs
      refine ⟨ρt.insert n (.lit (.nat m)), fun y hy => ?_, ?_, ?_, fun K => ?_⟩
      · exact Src.NatMap.get?_insert_ne _ _ (by omega)
      · simp [coerceIf, Fir.Arg.eval, Src.NatMap.get?_insert_self]
      · intro y hy
        have e : y = n := by
          simp only [coerceIf, ↓reduceIte] at hy
          injection hy with hy
          exact hy.symm
        subst e
        simp [coerceIf]
      · simp only [coerceIf, ↓reduceIte, wrap_cons, wrap_nil]
        rw [Fir.eval_bindRhs T k ρt J n _ K (hrhs.1 a), hrhs.2 ρt a m (ha.trans hs) hm]
        rfl

theorem boxArgs_eval (c : Ctx) : ∀ (ts : List Bool) (as : List Arg) (n : Nat) {ρs ρt : Env},
    (∀ a ∈ as, VarsLt n a) → (∀ a ∈ as, a.eval ρt = a.eval ρs) → Bnd c ρs →
    evalArgs ρs as = none ∨ ∃ ρt', Frame n ρt ρt' ∧
      evalArgs ρt' (boxArgs c ts as n).2.1 = evalArgs ρs as ∧
      ∀ K, eval T k ρt J (wrap (boxArgs c ts as n).1 K) = eval T k ρt' J K
  | _, [], n, _, ρt, _, _, _ => .inr ⟨ρt, Frame.refl n ρt, rfl, fun _ => rfl⟩
  | ts, a :: as, n, ρs, ρt, hv, ha, hb => by
    have hbA : (ts.headD false && c.isW a) = true → ∀ v, a.eval ρs = some v →
        ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64 :=
      fun h => hb a (.inl (Bool.and_eq_true .. |>.mp h).2)
    rcases coerceIf_eval T k J (idRhs_toNat T) (n := n) (hv a List.mem_cons_self)
        (ha a List.mem_cons_self) hbA with hn | ⟨ρ1, hf1, he1, hv1, hw1⟩
    · left; rw [Fir.evalArgs_cons, hn]; rfl
    · have hle := coerceIf_le (ts.headD false && c.isW a) toNatRhs a n
      rcases boxArgs_eval c ts.tail as _
          (fun a' h' => (hv a' (List.mem_cons_of_mem _ h')).mono hle)
          (fun a' h' => (arg_eval_frame hf1 (hv a' (List.mem_cons_of_mem _ h'))).trans
            (ha a' (List.mem_cons_of_mem _ h'))) hb
        with hn | ⟨ρ2, hf2, he2, hw2⟩
      · left; rw [Fir.evalArgs_cons, hn]; cases a.eval ρs <;> rfl
      · right
        refine ⟨ρ2, hf1.trans hf2 hle, ?_, fun K => ?_⟩
        · simp only [boxArgs]
          rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2, arg_eval_frame hf2 hv1, he1]
        · simp only [boxArgs, wrap_append, hw1, hw2]

/-- Every hoisted unboxed copy in `hoisted` lies in `[b, n)` and agrees with the source binding. -/
def HoistOk (b n : Nat) (hoisted : Src.NatMap Var) (ρs ρt : Env) : Prop :=
  ∀ x u, hoisted.get? x = some u → b ≤ u ∧ u < n ∧ ρt.get? u = ρs.get? x

theorem HoistOk.leaf (b n : Nat) (ρs ρt : Env) : HoistOk b n .leaf ρs ρt :=
  fun _ _ h => by cases h

theorem HoistOk.mono {b n n' : Nat} {hoisted : Src.NatMap Var} {ρs ρt : Env}
    (h : HoistOk b n hoisted ρs ρt) (hle : n ≤ n') : HoistOk b n' hoisted ρs ρt :=
  fun x u hu => let ⟨hge, hlt, heq⟩ := h x u hu; ⟨hge, Nat.lt_of_lt_of_le hlt hle, heq⟩

theorem HoistOk.frame {b n : Nat} {hoisted : Src.NatMap Var} {ρs ρt ρt' : Env}
    (h : HoistOk b n hoisted ρs ρt) (hf : Frame n ρt ρt') : HoistOk b n hoisted ρs ρt' :=
  fun x u hu => let ⟨hge, hlt, heq⟩ := h x u hu; ⟨hge, hlt, (hf u hlt).trans heq⟩

theorem HoistOk.erase_insert {b n : Nat} {hoisted : Src.NatMap Var} {ρs ρt : Env}
    (h : HoistOk b n hoisted ρs ρt) {x : Var} (hx : x < b) (v : Val) :
    HoistOk b n (hoisted.erase x) (ρs.insert x v) (ρt.insert x v) := by
  intro y u hu
  have her : (hoisted.erase x).get? y = if y = x then none else hoisted.get? y :=
    Src.NatMap.get?_setF (x + 1) hoisted x none y (Nat.lt_succ_self x)
  rw [her] at hu
  split at hu
  · cases hu
  · next hne =>
    obtain ⟨hge, hlt, heq⟩ := h y u hu
    have hux : u ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hge)
    refine ⟨hge, hlt, ?_⟩
    rw [Src.NatMap.get?_insert_ne ρs v hne, Src.NatMap.get?_insert_ne ρt v hux]
    exact heq

theorem HoistOk.insert_fresh {b n : Nat} {hoisted : Src.NatMap Var} {ρs ρt : Env}
    (h : HoistOk b n hoisted ρs ρt) (hbn : b ≤ n) {x : Var} (hx : x < b) (v : Val) :
    HoistOk b (n + 1) (hoisted.insert x n) (ρs.insert x v) ((ρt.insert x v).insert n v) := by
  intro y u hu
  rw [Src.NatMap.get?_insert] at hu
  split at hu
  · next hyx =>
    subst hyx
    injection hu with hun; subst hun
    exact ⟨hbn, Nat.lt_succ_self n, by rw [Src.NatMap.get?_insert_self, Src.NatMap.get?_insert_self]⟩
  · next hne =>
    obtain ⟨hge, hlt, heq⟩ := h y u hu
    have hux : u ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hx hge)
    have hun : u ≠ n := Nat.ne_of_lt hlt
    refine ⟨hge, Nat.lt_succ_of_lt hlt, ?_⟩
    rw [Src.NatMap.get?_insert_ne _ v hun, Src.NatMap.get?_insert_ne _ v hux,
      Src.NatMap.get?_insert_ne _ v hne]
    exact heq

theorem unboxArgs_eval (c : Ctx) (hoisted : Src.NatMap Var) :
    ∀ (us : List Bool) (as : List Arg) (n : Nat) {b : Nat} {ρs ρt : Env},
    (∀ a ∈ as, VarsLt n a) → (∀ a ∈ as, a.eval ρt = a.eval ρs) → Bnd c ρs →
    HoistOk b n hoisted ρs ρt →
    evalArgs ρs as = none ∨ ∃ ρt', Frame n ρt ρt' ∧
      evalArgs ρt' (unboxArgs c hoisted us as n).2.1 = evalArgs ρs as ∧
      ∀ K, eval T k ρt J (wrap (unboxArgs c hoisted us as n).1 K) = eval T k ρt' J K
  | _, [], n, _, _, ρt, _, _, _, _ => .inr ⟨ρt, Frame.refl n ρt, rfl, fun _ => rfl⟩
  | us, a :: as, n, b, ρs, ρt, hv, ha, hb, hh => by
    have hbA : (us.headD false && c.needsParamUnbox a) = true → ∀ v, a.eval ρs = some v →
        ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64 :=
      fun h => hb a (.inr (.inr (Bool.and_eq_true .. |>.mp h).2))
    by_cases hcond : (us.headD false && c.needsParamUnbox a) = true
    · cases a with
      | var x =>
        cases hgx : hoisted.get? x with
        | some u =>
          obtain ⟨_, hult, hueq⟩ := hh x u hgx
          rcases unboxArgs_eval c hoisted us.tail as n
              (fun a' h' => hv a' (List.mem_cons_of_mem _ h'))
              (fun a' h' => ha a' (List.mem_cons_of_mem _ h')) hb hh
            with hn | ⟨ρ2, hf2, he2, hw2⟩
          · left; rw [Fir.evalArgs_cons, hn]; cases Arg.eval ρs (.var x) <;> rfl
          · right
            refine ⟨ρ2, hf2, ?_, fun K => ?_⟩
            · simp only [unboxArgs, hcond, ↓reduceIte, hgx]
              rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2]
              have hu2 : Arg.eval ρ2 (.var u) = Arg.eval ρs (.var x) :=
                (hf2 u hult).trans hueq
              rw [hu2]
            · simp only [unboxArgs, hcond, ↓reduceIte, hgx, List.nil_append, hw2]
        | none =>
          rcases coerceIf_eval T k J (idRhs_ofNat T) (need := true) (n := n)
              (hv (.var x) List.mem_cons_self) (ha (.var x) List.mem_cons_self)
              (fun _ => hbA hcond) with hn | ⟨ρ1, hf1, he1, hv1, hw1⟩
          · left; rw [Fir.evalArgs_cons, hn]; rfl
          · have hle := coerceIf_le true ofNatRhs (.var x) n
            rcases unboxArgs_eval c hoisted us.tail as _
                (fun a' h' => (hv a' (List.mem_cons_of_mem _ h')).mono hle)
                (fun a' h' => (arg_eval_frame hf1 (hv a' (List.mem_cons_of_mem _ h'))).trans
                  (ha a' (List.mem_cons_of_mem _ h'))) hb ((hh.frame hf1).mono hle)
              with hn | ⟨ρ2, hf2, he2, hw2⟩
            · left; rw [Fir.evalArgs_cons, hn]; cases Arg.eval ρs (.var x) <;> rfl
            · right
              refine ⟨ρ2, hf1.trans hf2 hle, ?_, fun K => ?_⟩
              · simp only [unboxArgs, hcond, ↓reduceIte, hgx]
                rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2, arg_eval_frame hf2 hv1, he1]
              · simp only [unboxArgs, hcond, ↓reduceIte, hgx, wrap_append, hw1, hw2]
      | lit l =>
        rcases coerceIf_eval T k J (idRhs_ofNat T) (need := true) (n := n)
            (hv (.lit l) List.mem_cons_self) (ha (.lit l) List.mem_cons_self)
            (fun _ => hbA hcond) with hn | ⟨ρ1, hf1, he1, hv1, hw1⟩
        · left; rw [Fir.evalArgs_cons, hn]; rfl
        · have hle := coerceIf_le true ofNatRhs (.lit l) n
          rcases unboxArgs_eval c hoisted us.tail as _
              (fun a' h' => (hv a' (List.mem_cons_of_mem _ h')).mono hle)
              (fun a' h' => (arg_eval_frame hf1 (hv a' (List.mem_cons_of_mem _ h'))).trans
                (ha a' (List.mem_cons_of_mem _ h'))) hb ((hh.frame hf1).mono hle)
            with hn | ⟨ρ2, hf2, he2, hw2⟩
          · left; rw [Fir.evalArgs_cons, hn]; cases Arg.eval ρs (.lit l) <;> rfl
          · right
            refine ⟨ρ2, hf1.trans hf2 hle, ?_, fun K => ?_⟩
            · simp only [unboxArgs, hcond, ↓reduceIte]
              rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2, arg_eval_frame hf2 hv1, he1]
            · simp only [unboxArgs, hcond, ↓reduceIte, wrap_append, hw1, hw2]
      | erased =>
        rcases coerceIf_eval T k J (idRhs_ofNat T) (need := true) (n := n)
            (hv .erased List.mem_cons_self) (ha .erased List.mem_cons_self)
            (fun _ => hbA hcond) with hn | ⟨ρ1, hf1, he1, hv1, hw1⟩
        · left; rw [Fir.evalArgs_cons, hn]; rfl
        · have hle := coerceIf_le true ofNatRhs .erased n
          rcases unboxArgs_eval c hoisted us.tail as _
              (fun a' h' => (hv a' (List.mem_cons_of_mem _ h')).mono hle)
              (fun a' h' => (arg_eval_frame hf1 (hv a' (List.mem_cons_of_mem _ h'))).trans
                (ha a' (List.mem_cons_of_mem _ h'))) hb ((hh.frame hf1).mono hle)
            with hn | ⟨ρ2, hf2, he2, hw2⟩
          · left; rw [Fir.evalArgs_cons, hn]; cases Arg.eval ρs .erased <;> rfl
          · right
            refine ⟨ρ2, hf1.trans hf2 hle, ?_, fun K => ?_⟩
            · simp only [unboxArgs, hcond, ↓reduceIte]
              rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2, arg_eval_frame hf2 hv1, he1]
            · simp only [unboxArgs, hcond, ↓reduceIte, wrap_append, hw1, hw2]
    · have hcf : (us.headD false && c.needsParamUnbox a) = false := Bool.eq_false_iff.mpr hcond
      rcases unboxArgs_eval c hoisted us.tail as n
          (fun a' h' => hv a' (List.mem_cons_of_mem _ h'))
          (fun a' h' => ha a' (List.mem_cons_of_mem _ h')) hb hh
        with hn | ⟨ρ2, hf2, he2, hw2⟩
      · left; rw [Fir.evalArgs_cons, hn]; cases a.eval ρs <;> rfl
      · right
        refine ⟨ρ2, hf2, ?_, fun K => ?_⟩
        · simp only [unboxArgs, hcf, Bool.false_eq_true, ↓reduceIte]
          rw [Fir.evalArgs_cons, Fir.evalArgs_cons, he2,
            arg_eval_frame hf2 (hv a List.mem_cons_self), ha a List.mem_cons_self]
        · simp only [unboxArgs, hcf, Bool.false_eq_true, ↓reduceIte, List.nil_append, hw2]

theorem boxArgs_length (c : Ctx) : ∀ (ts : List Bool) (as : List Arg) (n : Nat),
    (boxArgs c ts as n).2.1.length = as.length
  | _, [], _ => rfl
  | ts, a :: as, n => by
    simp only [boxArgs, List.length_cons, boxArgs_length c ts.tail as]

theorem boxArgs_varsLt (c : Ctx) : ∀ (ts : List Bool) (as : List Arg) (n : Nat),
    (∀ a ∈ as, VarsLt n a) →
    ∀ a' ∈ (boxArgs c ts as n).2.1, VarsLt (boxArgs c ts as n).2.2 a'
  | _, [], _, _, _, ha => by cases ha
  | ts, a :: as, n, hv, a', ha' => by
    simp only [boxArgs, List.mem_cons] at ha'
    have h1 := coerceIf_le (ts.headD false && c.isW a) toNatRhs a n
    have h2 := boxArgs_le c ts.tail as (coerceIf (ts.headD false && c.isW a) toNatRhs a n).2.2
    rcases ha' with rfl | ha'
    · refine VarsLt.mono ?_ h2
      cases hb : (ts.headD false && c.isW a) with
      | false => simpa [coerceIf, hb] using hv a List.mem_cons_self
      | true =>
        intro y hy
        simp only [coerceIf, ↓reduceIte] at hy ⊢
        injection hy with hy; subst hy; exact Nat.lt_succ_self n
    · exact boxArgs_varsLt c ts.tail as _
        (fun x hx => (hv x (List.mem_cons_of_mem _ hx)).mono h1) a' ha'

private theorem arrUnbox_noop_len (c : Ctx) (k : Rt.Rc.Array.ElemKind) (op : Src.ArrOp)
    (as : List Arg) (n : Nat) (h : as.length ≠ op.arity) :
    arrUnbox c k op as n = ([], as, n) := by
  unfold arrUnbox; split
  · split
    · simp [Src.ArrOp.arity] at h
    · simp [Src.ArrOp.arity] at h
    · simp [Src.ArrOp.arity] at h
    · rfl
  · rfl

end

/-! ## One rewritten binding -/

/-- The source's step at `x := r`: a call's result, or another right-hand side's value. -/
def RhsStep (S : Fir.Program) (k : Nat) (ρ : Env) : Rhs → Val → Prop
  | .call g as, v => ∃ vs, evalArgs ρ as = some vs ∧ evalCall S k g vs = .ok v
  | r, v => evalRhs S ρ r = .ok v

theorem rhsStep_of {S : Fir.Program} {k : Nat} {ρ : Env} {r : Rhs} {v : Val}
    (hr : ∀ g as, r ≠ .call g as) (h : evalRhs S ρ r = .ok v) : RhsStep S k ρ r v := by
  cases r with
  | call g as => exact absurd rfl (hr g as)
  | _ => exact h

section
variable {S T : Fir.Program} (hR : ∀ ρ r, evalRhs T ρ r = evalRhs S ρ r) (k : Nat)
  (Js Jt : List JEntry)
include hR

theorem evalRhs_agree {b : Nat} {ρs ρt : Env} (h : Agree b ρs ρt) {r : Rhs}
    (hr : maxRhsVar r < b) : evalRhs T ρt r = evalRhs S ρs r := by
  rw [hR]
  cases r with
  | arg a => simp only [Fir.evalRhs_arg, arg_eval_agree h hr]
  | ctor ci as => simp only [Fir.evalRhs_ctor, evalArgs_agree h hr]
  | proj y ci i => simp only [Fir.evalRhs_proj, h y hr]
  | prim op as => simp only [Fir.evalRhs_prim, evalArgs_agree h hr]
  | call g as => rfl

theorem bind_sink {x : Var} {r r' : Rhs} {kk K : Code} {ρs ρt : Env} {b : Nat}
    (hr : ∀ g as, r ≠ .call g as) (hr' : ∀ g as, r' ≠ .call g as)
    (he : evalRhs S ρt r' = evalRhs S ρs r) (hag : Agree b ρs ρt)
    (hk : ∀ v ρt', RhsStep S k ρs r v → Agree b (ρs.insert x v) ρt' →
      SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x r kk)) (eval T k ρt Jt (.bind x r' K)) := by
  rw [Fir.eval_bindRhs _ _ _ _ _ _ _ hr, Fir.eval_bindRhs _ _ _ _ _ _ _ hr', hR, he]
  exact SoE.bind (SoE.refl _) fun v hv => hk v _ (rhsStep_of hr hv) (hag.insert x v)

/-- A binding whose arguments `pre ++ [v]` keep their values, with `v` coerced by `coerceIf`. -/
theorem store_sim {x : Var} {op : Src.ArrOp} {pre : List Arg} {v : Arg} {kk K : Code}
    {ρs ρt : Env} {b n : Nat} {need : Bool} {rhs : Arg → Rhs} (hrhs : IdRhs T rhs)
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (hpre : ∀ a ∈ pre, maxArgVar a < b)
    (hv : maxArgVar v < b)
    (hb : need = true → ∀ w, v.eval ρs = some w → ∃ m, w = .lit (.nat m) ∧ m < 2 ^ 64)
    (hk : ∀ w ρt', RhsStep S k ρs (.prim (.arr op) (pre ++ [v])) w →
      Agree b (ρs.insert x w) ρt' →
      SoE (eval S k (ρs.insert x w) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x (.prim (.arr op) (pre ++ [v])) kk))
      (eval T k ρt Jt (wrap ((coerceIf need rhs v n).1 ++
        [(x, .prim (.arr op) (pre ++ [(coerceIf need rhs v n).2.1]))]) K)) := by
  rcases coerceIf_eval T k Jt hrhs (n := n) (need := need) ((varsLt_of_max hv).mono hbn)
      (arg_eval_agree hag hv) hb with hn | ⟨ρ1, hf1, he1, _, hw1⟩
  · left
    rw [Fir.eval_bind_prim, Fir.evalRhs_prim,
      evalArgs_none_of_mem (List.mem_append_right pre List.mem_cons_self) hn]
    rfl
  · rw [wrap_append, hw1, wrap_cons, wrap_nil]
    have hag1 := hag.frame hbn hf1
    refine bind_sink hR k Js Jt (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_ hag1 hk
    simp only [Fir.evalRhs_prim]
    rw [evalArgs_append_last he1 fun a ha =>
      (arg_eval_frame hf1 ((varsLt_of_max (hpre a ha)).mono hbn)).trans
        (arg_eval_agree hag (hpre a ha))]

/-- Coerce the trailing stored element `v` of `pre1 ++ [v]` in `ρ1` (produced from `pre ++ [v]`
by an earlier pass of bindings `bs1`), preserving the evaluated argument list. -/
theorem unbox_last_sim {x : Var} {op : Src.ArrOp} {pre pre1 : List Arg} {v : Arg} {kk K : Code}
    {ρs ρt ρ1 : Env} {b n n1 : Nat} {need : Bool} {bs1 : List (Var × Rhs)}
    (hbn : b ≤ n) (hn1 : n ≤ n1) (hag : Agree b ρs ρt) (hf1 : Frame n ρt ρ1)
    (hpre1 : ∀ a ∈ pre1, VarsLt n1 a) (hv : maxArgVar v < b)
    (he1 : evalArgs ρ1 (pre1 ++ [v]) = evalArgs ρs (pre ++ [v]))
    (hw1 : ∀ M, eval T k ρt Jt (wrap bs1 M) = eval T k ρ1 Jt M)
    (hb : need = true → ∀ w, v.eval ρs = some w → ∃ m, w = .lit (.nat m) ∧ m < 2 ^ 64)
    (hk : ∀ w ρt', RhsStep S k ρs (.prim (.arr op) (pre ++ [v])) w →
      Agree b (ρs.insert x w) ρt' →
      SoE (eval S k (ρs.insert x w) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x (.prim (.arr op) (pre ++ [v])) kk))
      (eval T k ρt Jt (wrap (bs1 ++ (coerceIf need ofNatRhs v n1).1 ++
        [(x, .prim (.arr op) (pre1 ++ [(coerceIf need ofNatRhs v n1).2.1]))]) K)) := by
  have hv1 : v.eval ρ1 = v.eval ρs :=
    (arg_eval_frame hf1 ((varsLt_of_max hv).mono hbn)).trans (arg_eval_agree hag hv)
  rcases coerceIf_eval T k Jt (idRhs_ofNat T) (n := n1) (need := need)
      ((varsLt_of_max hv).mono (Nat.le_trans hbn hn1)) hv1 hb with hn | ⟨ρ2, hf2, he2, _, hw2⟩
  · left
    rw [Fir.eval_bind_prim, Fir.evalRhs_prim,
      evalArgs_none_of_mem (List.mem_append_right pre List.mem_cons_self) hn]
    rfl
  · rw [wrap_append, wrap_append, hw1, hw2, wrap_cons, wrap_nil]
    have hag2 := hag.frame hbn (hf1.trans hf2 hn1)
    refine bind_sink hR k Js Jt (fun _ _ h => by cases h) (fun _ _ h => by cases h) ?_ hag2 hk
    simp only [Fir.evalRhs_prim]
    rw [evalArgs_append_last (he2.trans hv1.symm)
      (fun a ha => arg_eval_frame hf2 (hpre1 a ha)), he1]

theorem args_sim (c : Ctx) {x : Var} {kk K : Code} {ρs ρt : Env} {b n : Nat}
    (mk : List Arg → Rhs) (ts : List Bool) (as : List Arg)
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (has : maxArgsVar as < b) (hb : Bnd c ρs)
    (hnc : ∀ as g bs, mk as ≠ .call g bs)
    (hmk : ∀ ρ ρ' as as', evalArgs ρ' as' = evalArgs ρ as → evalRhs S ρ' (mk as') = evalRhs S ρ (mk as))
    (hnone : ∀ ρ as, evalArgs ρ as = none → evalRhs S ρ (mk as) = .stuck)
    (hk : ∀ v ρt', RhsStep S k ρs (mk as) v → Agree b (ρs.insert x v) ρt' →
      SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x (mk as) kk))
      (eval T k ρt Jt (wrap ((boxArgs c ts as n).1 ++ [(x, mk (boxArgs c ts as n).2.1)]) K)) := by
  rcases boxArgs_eval T k Jt c ts as n
      (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
      (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) hb with hn | ⟨ρ1, hf1, he1, hw1⟩
  · left
    rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (hnc as), hnone _ _ hn]
    rfl
  · rw [wrap_append, hw1, wrap_cons, wrap_nil]
    exact bind_sink hR k Js Jt (hnc as) (hnc _) (hmk _ _ _ _ he1) (hag.frame hbn hf1) hk

/-- **One rewritten binding simulates the original one**, when its coerced operands have
literals below `2^64` (`Bnd`), so does a coerced call result (`hret`), and the calls simulate
(`hcall`). -/
theorem boxBind_sim (c : Ctx) {x : Var} {rhs : Rhs} {kk K : Code} {ρs ρt : Env} {b n : Nat}
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (hr : maxRhsVar rhs < b) (hb : Bnd c ρs)
    (hcall : ∀ g as vs, rhs = .call g as → evalArgs ρs as = some vs →
      SoE (evalCall S k g vs) (evalCall T k g vs))
    (hret : ∀ g as vs v, rhs = .call g as → c.W.ret g = true → evalArgs ρs as = some vs →
      evalCall S k g vs = .ok v → ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64)
    (hk : ∀ v ρt', RhsStep S k ρs rhs v → Agree b (ρs.insert x v) ρt' →
      SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) :
    SoE (eval S k ρs Js (.bind x rhs kk)) (eval T k ρt Jt (wrap (boxBind c x rhs n).1 K)) := by
  have same : ∀ r, maxRhsVar r < b → (∀ g as, r ≠ .call g as) →
      (∀ v ρt', RhsStep S k ρs r v → Agree b (ρs.insert x v) ρt' →
        SoE (eval S k (ρs.insert x v) Js kk) (eval T k ρt' Jt K)) →
      SoE (eval S k ρs Js (.bind x r kk)) (eval T k ρt Jt (wrap [(x, r)] K)) :=
    fun r hr hnc hk => bind_sink hR k Js Jt hnc hnc ((hR ρt r).symm.trans (evalRhs_agree hR hag hr))
      hag hk
  have hctor : ∀ ρ ρ' (ci : Fir.CtorInfo) as as', evalArgs ρ' as' = evalArgs ρ as →
      evalRhs S ρ' (.ctor ci as') = evalRhs S ρ (.ctor ci as) := by
    intro ρ ρ' ci as as' h; simp only [Fir.evalRhs_ctor, h]
  have hprim : ∀ ρ ρ' (op : Lam.Prim) as as', evalArgs ρ' as' = evalArgs ρ as →
      evalRhs S ρ' (.prim op as') = evalRhs S ρ (.prim op as) := by
    intro ρ ρ' op as as' h; simp only [Fir.evalRhs_prim, h]
  have hbW : ∀ v, c.isW v = true → ∀ w, v.eval ρs = some w → ∃ m, w = .lit (.nat m) ∧ m < 2 ^ 64 :=
    fun v h => hb v (.inl h)
  have hbU : ∀ v, c.needsUnbox v = true → ∀ w, v.eval ρs = some w →
      ∃ m, w = .lit (.nat m) ∧ m < 2 ^ 64 :=
    fun v h => hb v (.inr (.inl h))
  unfold boxBind
  split
  · next ci as =>
    exact args_sim hR k Js Jt c (.ctor ci) _ as hbn hag hr hb (fun _ _ _ h => by cases h)
      (fun ρ ρ' as as' h => hctor ρ ρ' ci as as' h)
      (fun ρ as h => by simp only [Fir.evalRhs_ctor, h]; rfl) hk
  · next o as =>
    have has : maxArgsVar as < b := hr
    dsimp only
    generalize hk0_eq : ArrayNative.arrOpKind c.L c.f x o as true = k0
    have hvl : ∀ a ∈ as, VarsLt n a :=
      fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn
    rcases boxArgs_eval T k Jt c (arrOpTagged k0 o as) as n hvl
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) hb with hn | ⟨ρ1, hf1, he1, hw1⟩
    · left; rw [Fir.eval_bind_prim, Fir.evalRhs_prim, hn]; rfl
    · have hvl1 := boxArgs_varsLt c (arrOpTagged k0 o as) as n hvl
      have hn1 := boxArgs_le c (arrOpTagged k0 o as) as n
      have hnoop : arrUnbox c k0 o (boxArgs c (arrOpTagged k0 o as) as n).2.1
            (boxArgs c (arrOpTagged k0 o as) as n).2.2 =
          ([], (boxArgs c (arrOpTagged k0 o as) as n).2.1,
            (boxArgs c (arrOpTagged k0 o as) as n).2.2) →
          SoE (eval S k ρs Js (.bind x (.prim (.arr o) as) kk))
            (eval T k ρt Jt (wrap ((boxArgs c (arrOpTagged k0 o as) as n).1 ++
              (arrUnbox c k0 o (boxArgs c (arrOpTagged k0 o as) as n).2.1
                (boxArgs c (arrOpTagged k0 o as) as n).2.2).1 ++
              [(x, .prim (.arr o) (arrUnbox c k0 o (boxArgs c (arrOpTagged k0 o as) as n).2.1
                (boxArgs c (arrOpTagged k0 o as) as n).2.2).2.1)]) K)) := by
        intro hno
        rw [hno, List.append_nil, wrap_append, hw1, wrap_cons, wrap_nil]
        exact bind_sink hR k Js Jt (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (hprim _ _ (.arr o) _ _ he1) (hag.frame hbn hf1) hk
      by_cases hk64 : k0 = .packed .w64
      · cases o with
        | set =>
          match as with
          | [a, i, v] =>
            have hba : boxArgs c (arrOpTagged k0 .set [a, i, v]) [a, i, v] n =
                ((coerceIf (c.isW a) toNatRhs a n).1,
                  [(coerceIf (c.isW a) toNatRhs a n).2.1, i, v],
                  (coerceIf (c.isW a) toNatRhs a n).2.2) := by
              simp [hk64, arrOpTagged, boxArgs, coerceIf]
            have hvl1' : ∀ u ∈ [(coerceIf (c.isW a) toNatRhs a n).2.1, i],
                VarsLt (coerceIf (c.isW a) toNatRhs a n).2.2 u := fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with hu | hu
              · rw [hu]; simpa [hba] using hvl1 _ (by rw [hba]; simp)
              · rw [hu]; simpa [hba] using hvl1 i (by rw [hba]; simp)
            have he1' : evalArgs ρ1 ([(coerceIf (c.isW a) toNatRhs a n).2.1, i] ++ [v]) =
                evalArgs ρs ([a, i] ++ [v]) := by simpa [hba] using he1
            have hw1' : ∀ M, eval T k ρt Jt (wrap (coerceIf (c.isW a) toNatRhs a n).1 M) =
                eval T k ρ1 Jt M := by simpa [hba] using hw1
            have hv' : maxArgVar v < b := maxArgsVar_lt has v (by simp)
            rw [hba, hk64]
            simpa only [arrUnbox, beq_self_eq_true, ↓reduceIte, List.cons_append,
                List.nil_append] using
              unbox_last_sim hR k Js Jt (op := .set) (pre := [a, i])
                (pre1 := [(coerceIf (c.isW a) toNatRhs a n).2.1, i]) (v := v)
                hbn (by simpa [hba] using hn1) hag hf1 hvl1' hv' he1' hw1' (hbU v) hk
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
            exact hnoop (arrUnbox_noop_len c k0 .set _ _
              (by rw [boxArgs_length]; simp [Src.ArrOp.arity]))
        | push =>
          match as with
          | [a, v] =>
            have hba : boxArgs c (arrOpTagged k0 .push [a, v]) [a, v] n =
                ((coerceIf (c.isW a) toNatRhs a n).1,
                  [(coerceIf (c.isW a) toNatRhs a n).2.1, v],
                  (coerceIf (c.isW a) toNatRhs a n).2.2) := by
              simp [hk64, arrOpTagged, boxArgs, coerceIf]
            have hvl1' : ∀ u ∈ [(coerceIf (c.isW a) toNatRhs a n).2.1],
                VarsLt (coerceIf (c.isW a) toNatRhs a n).2.2 u := fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rw [hu]; simpa [hba] using hvl1 _ (by rw [hba]; simp)
            have he1' : evalArgs ρ1 ([(coerceIf (c.isW a) toNatRhs a n).2.1] ++ [v]) =
                evalArgs ρs ([a] ++ [v]) := by simpa [hba] using he1
            have hw1' : ∀ M, eval T k ρt Jt (wrap (coerceIf (c.isW a) toNatRhs a n).1 M) =
                eval T k ρ1 Jt M := by simpa [hba] using hw1
            have hv' : maxArgVar v < b := maxArgsVar_lt has v (by simp)
            rw [hba, hk64]
            simpa only [arrUnbox, beq_self_eq_true, ↓reduceIte, List.cons_append,
                List.nil_append] using
              unbox_last_sim hR k Js Jt (op := .push) (pre := [a])
                (pre1 := [(coerceIf (c.isW a) toNatRhs a n).2.1]) (v := v)
                hbn (by simpa [hba] using hn1) hag hf1 hvl1' hv' he1' hw1' (hbU v) hk
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact hnoop (arrUnbox_noop_len c k0 .push _ _
              (by rw [boxArgs_length]; simp [Src.ArrOp.arity]))
        | replicate =>
          match as with
          | [m, v] =>
            have hba : boxArgs c (arrOpTagged k0 .replicate [m, v]) [m, v] n = ([], [m, v], n) := by
              simp [hk64, arrOpTagged, boxArgs, coerceIf]
            have hvl1' : ∀ u ∈ [m], VarsLt n u := fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rw [hu]; simpa [hba] using hvl1 m (by rw [hba]; simp)
            have he1' : evalArgs ρ1 ([m] ++ [v]) = evalArgs ρs ([m] ++ [v]) := by
              simpa [hba] using he1
            have hw1' : ∀ M, eval T k ρt Jt (wrap [] M) = eval T k ρ1 Jt M := by
              simpa [hba] using hw1
            have hv' : maxArgVar v < b := maxArgsVar_lt has v (by simp)
            rw [hba, hk64]
            simpa only [arrUnbox, beq_self_eq_true, ↓reduceIte, List.cons_append,
                List.nil_append] using
              unbox_last_sim hR k Js Jt (op := .replicate) (pre := [m]) (pre1 := [m]) (v := v)
                hbn (Nat.le_refl n) hag hf1 hvl1' hv' he1' hw1' (hbU v) hk
          | [] | [_] | _ :: _ :: _ :: _ =>
            exact hnoop (arrUnbox_noop_len c k0 .replicate _ _
              (by rw [boxArgs_length]; simp [Src.ArrOp.arity]))
        | empty | size | get | pop | append | extract | copySlice | ofList | toList
        | toLimbs | ofLimbs =>
          exact hnoop (by simp [arrUnbox, hk64])
      · exact hnoop (by simp [arrUnbox, beq_false_of_ne hk64])
  · exact same _ hr (fun _ _ h => by cases h) hk
  · next op as _ _ =>
    split
    · exact same _ hr (fun _ _ h => by cases h) hk
    · exact args_sim hR k Js Jt c (.prim op) _ as hbn hag hr hb (fun _ _ _ h => by cases h)
        (fun ρ ρ' as as' h => hprim ρ ρ' op as as' h)
        (fun ρ as h => by simp only [Fir.evalRhs_prim, h]; rfl) hk
  · next a =>
    have ha : maxArgVar a < b := hr
    rcases coerceIf_eval T k Jt (idRhs_toNat T) (n := n) (need := c.tagged x && c.isW a)
        ((varsLt_of_max ha).mono hbn) (arg_eval_agree hag ha)
        (fun h => hbW a (Bool.and_eq_true .. |>.mp h).2) with hn | ⟨ρ1, hf1, he1, _, hw1⟩
    · left
      rw [Fir.eval_bind_arg, Fir.evalRhs_arg, hn]
      rfl
    · rw [wrap_append, hw1, wrap_cons, wrap_nil]
      exact bind_sink hR k Js Jt (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (by simp only [Fir.evalRhs_arg, he1]) (hag.frame hbn hf1) hk
  · next g as =>
    have has : maxArgsVar as < b := hr
    rcases boxArgs_eval T k Jt c (c.paramsTagged g) as n
        (fun a ha => (varsLt_of_max (maxArgsVar_lt has a ha)).mono hbn)
        (fun a ha => arg_eval_agree hag (maxArgsVar_lt has a ha)) hb with hn | ⟨ρ1, hf1, he1, hw1⟩
    · left
      rw [Fir.eval_bindCall, hn]
      rfl
    · split
      next bs as' n1 hba =>
      rw [hba] at he1 hw1
      have hn1 : n ≤ n1 := boxArgs_ge c hba
      have hag1 := hag.frame hbn hf1
      rw [Fir.eval_bindCall]
      cases hvs : evalArgs ρs as with
      | none => left; rfl
      | some vs =>
        simp only [Result.ofOption, Result.bind_ok]
        split
        · next hc =>
          dsimp only
          rw [wrap_append, hw1, wrap_cons, wrap_cons, wrap_nil, Fir.eval_bindCall, he1, hvs]
          simp only [Result.ofOption, Result.bind_ok]
          refine SoE.bind (hcall g as vs rfl hvs) fun v hv => ?_
          obtain ⟨m, rfl, hm⟩ := hret g as vs v rfl (Bool.and_eq_true .. |>.mp hc).2 hvs hv
          rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
            evalRhs_toNat T _ (by simp [Fir.Arg.eval, Src.NatMap.get?_insert_self]) hm]
          exact hk _ _ ⟨vs, hvs, hv⟩ ((hag1.insert_fresh (by omega) _).insert x _)
        · dsimp only
          rw [wrap_append, hw1, wrap_cons, wrap_nil, Fir.eval_bindCall, he1, hvs]
          simp only [Result.ofOption, Result.bind_ok]
          exact SoE.bind (hcall g as vs rfl hvs) fun v hv => hk _ _ ⟨vs, hvs, hv⟩ (hag1.insert x v)
  · exact same _ hr (fun _ _ h => by cases h) hk

end

/-! ## Agreement between `arrOpTagged` and the cells wrapper parameter widths -/

/-- Every operand at a position marked `true` in `ts` is not word-defined after `boxArgs`,
provided fresh variables from `n` on are not in `c.W`. -/
theorem boxArgs_tagged_not_isW (c : Ctx) :
    ∀ (ts : List Bool) (as : List Arg) (n : Nat),
      (∀ y, n ≤ y → c.W.mem c.f y = false) →
      ∀ (i : Nat) (a' : Arg), (boxArgs c ts as n).2.1[i]? = some a' → ts[i]? = some true →
        c.isW a' = false
  | _, [], _, _, _, _, ha, _ => by simp [boxArgs] at ha
  | ts, a :: as, n, hfresh, 0, a', ha, ht => by
    simp only [boxArgs, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    have hhd : ts.headD false = true := by
      cases ts with
      | nil => simp at ht
      | cons b bs => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; simp [ht]
    simp only [hhd, Bool.true_and, coerceIf]
    cases hw : c.isW a with
    | false => simp [hw]
    | true => simp [Ctx.isW, hfresh n (Nat.le_refl n)]
  | ts, a :: as, n, hfresh, i + 1, a', ha, ht => by
    simp only [boxArgs, List.getElem?_cons_succ] at ha
    have hle := coerceIf_le (ts.headD false && c.isW a) toNatRhs a n
    have ht' : ts.tail[i]? = some true := by
      cases ts with
      | nil => simp at ht
      | cons b bs => simpa using ht
    exact boxArgs_tagged_not_isW c ts.tail as _
      (fun y hy => hfresh y (Nat.le_trans hle hy)) i a' ha ht'

private theorem runtimeParamWidths_empty_of_range (l : Native.Layout) {g : Nat}
    (h1 : g < ArrayNative.arrBase l + 67 ∨ ArrayNative.arrBase l + 107 ≤ g)
    (h2 : g < ArrayNative.arrBase l + 122 ∨ ArrayNative.arrBase l + 126 ≤ g)
    (h3 : g < ArrayUniq.setUniqBase l + 1 ∨ ArrayUniq.setUniqBase l + 5 ≤ g) :
    ArrayNative.runtimeParamWidths l g = [] := by
  unfold ArrayNative.runtimeParamWidths ArrayUniq.uniqRuntimeParamWidths
  have b1 : (ArrayNative.arrBase l + 67 ≤ g && g < ArrayNative.arrBase l + 67 + 40) = false := by
    rw [Bool.and_eq_false_iff]
    rcases h1 with h | h
    · left; exact decide_eq_false (Nat.not_le.mpr h)
    · right; exact decide_eq_false (Nat.not_lt.mpr h)
  have b2 : (ArrayNative.arrBase l + 122 ≤ g && g < ArrayNative.arrBase l + 126) = false := by
    rw [Bool.and_eq_false_iff]
    rcases h2 with h | h
    · left; exact decide_eq_false (Nat.not_le.mpr h)
    · right; exact decide_eq_false (Nat.not_lt.mpr h)
  have b3 : (ArrayUniq.setUniqBase l + 1 ≤ g && g < ArrayUniq.setUniqBase l + 5) = false := by
    rw [Bool.and_eq_false_iff]
    rcases h3 with h | h
    · left; exact decide_eq_false (Nat.not_le.mpr h)
    · right; exact decide_eq_false (Nat.not_lt.mpr h)
  simp only [b1, b2, b3, Bool.false_eq_true, ↓reduceIte]

private theorem runtimeParamWidths_packed (l : Native.Layout) (pw : X86.Width) (idx : Nat)
    (hidx : idx < 10) :
    (ArrayNative.runtimeParamWidths l (ArrayNative.arrPackedWrapperId l pw idx)).map
        Option.isNone =
      match idx with
      | 0 => [false, false]
      | 1 => [true, false]
      | 2 => [true, false, false]
      | 3 => [true, false]
      | 4 => [true]
      | 5 => [true, true]
      | 6 => [true, false, false]
      | 7 => [true, false, true, false, false]
      | 8 => [true]
      | _ => [true] := by
  dsimp only [ArrayNative.runtimeParamWidths, ArrayNative.arrPackedWrapperId,
    ArrayNative.arrPackedWrapperBase]
  have hpk : ArrayNative.packedKindIndex pw < 4 := by cases pw <;> decide
  have hcond : (ArrayNative.arrBase l + 67 ≤
      ArrayNative.arrBase l + 67 + 10 * ArrayNative.packedKindIndex pw + idx &&
      ArrayNative.arrBase l + 67 + 10 * ArrayNative.packedKindIndex pw + idx <
      ArrayNative.arrBase l + 67 + 40) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  simp only [hcond, ↓reduceIte]
  have hsub : ArrayNative.arrBase l + 67 + 10 * ArrayNative.packedKindIndex pw + idx -
      (ArrayNative.arrBase l + 67) = 10 * ArrayNative.packedKindIndex pw + idx := by omega
  have hmod : (10 * ArrayNative.packedKindIndex pw + idx) % 10 = idx := by omega
  rw [hsub, hmod]
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega

private theorem map_isNone_getElem? {xs : List (Option Src.Width)} {bs : List Bool}
    (h : xs.map Option.isNone = bs) {i : Nat} (hi : i < bs.length) :
    bs[i]? = some (xs.getD i none).isNone := by
  have hi' : i < xs.length := by have := congrArg List.length h; simp at this; omega
  rw [← h, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]

/-- `arrOpTagged` agrees at every operand position `i < op.arity` with the positional gate's
tagged predicate `((runtimeParamWidths l callee).getD i none).isNone` for every cells array
wrapper (`arrStaticOpId`, `setUniqId`, `pushUniqId`). -/
theorem arrOpTagged_matches_runtime (l : Native.Layout) (k : Rt.Rc.Array.ElemKind)
    (op : Src.ArrOp) (as : List Arg) (hlen : as.length = op.arity) {callee : Nat}
    (hcallee : ArrayNative.arrStaticOpId l k op true = some callee ∨
      (op = .set ∧ callee = ArrayUniq.setUniqId l k) ∨
      (op = .push ∧ ArrayNative.pushUniqId l k = some callee))
    {i : Nat} (hi : i < as.length) :
    (arrOpTagged k op as)[i]? =
      some ((ArrayNative.runtimeParamWidths l callee).getD i none).isNone := by
  have hnil : ArrayNative.runtimeParamWidths l callee = [] →
      (as.map fun _ => true)[i]? =
        some ((ArrayNative.runtimeParamWidths l callee).getD i none).isNone := fun h => by
    simp [h, List.getElem?_eq_getElem hi]
  rcases hcallee with hstat | ⟨rfl, rfl⟩ | ⟨rfl, hpush⟩
  · cases k with
    | boxed =>
      simp only [ArrayNative.arrStaticOpId] at hstat
      cases op <;> simp only [Rt.Rc.Array.arrOpIndex, Option.map_some, Option.map_none,
        Option.some.injEq, reduceCtorEq] at hstat
      all_goals subst hstat
      all_goals exact hnil (runtimeParamWidths_empty_of_range l
        (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
        (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
        (Or.inl (by simp only [ArrayNative.arrOpWrapperId, ArrayUniq.setUniqBase,
            ArrayNative.arrBase]; omega)))
    | packed pw =>
      cases op with
      | empty =>
        simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hstat; subst hstat
        exact hnil (runtimeParamWidths_empty_of_range l
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId, ArrayUniq.setUniqBase,
              ArrayNative.arrBase]; omega)))
      | size =>
        simp only [ArrayNative.arrStaticOpId, Option.some.injEq] at hstat; subst hstat
        exact hnil (runtimeParamWidths_empty_of_range l
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId]; omega))
          (Or.inl (by simp only [ArrayNative.arrOpWrapperId, ArrayUniq.setUniqBase,
              ArrayNative.arrBase]; omega)))
      | toLimbs =>
        cases pw <;> simp only [ArrayNative.arrStaticOpId, Option.some.injEq, reduceCtorEq] at hstat
        subst hstat
        exact hnil (runtimeParamWidths_empty_of_range l
          (Or.inr (by simp only [ArrayNative.toLimbsId]; omega))
          (Or.inr (Nat.le_refl _))
          (Or.inr (by show (l.init + 110 + 5 : Nat) ≤ l.init + 3 + 126; omega)))
      | ofLimbs =>
        cases pw <;> simp only [ArrayNative.arrStaticOpId, Option.some.injEq, reduceCtorEq] at hstat
        subst hstat
        exact hnil (runtimeParamWidths_empty_of_range l
          (Or.inr (by simp only [ArrayNative.ofLimbsId]; omega))
          (Or.inr (Nat.le_succ _))
          (Or.inr (by show (l.init + 110 + 5 : Nat) ≤ l.init + 3 + 127; omega)))
      | replicate =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 0 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | get =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 1 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | set =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 2 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | push =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 3 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | pop =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 4 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | append =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 5 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | extract =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 6 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | copySlice =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 7 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | ofList =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 8 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
      | toList =>
        simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
          Option.some.injEq] at hstat; subst hstat; simp only [Src.ArrOp.arity] at hlen
        exact map_isNone_getElem? (runtimeParamWidths_packed l pw 9 (by decide))
          (by simpa [arrOpTagged, hlen] using hi)
  · cases k with
    | boxed =>
      exact hnil (runtimeParamWidths_empty_of_range l
        (Or.inr (by simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex,
            ArrayNative.arrBase]; omega))
        (Or.inl (by simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.elemKindIndex,
            ArrayNative.arrBase]; omega))
        (Or.inl (by simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase,
            ArrayUniq.elemKindIndex]; omega)))
    | packed pw =>
      simp only [Src.ArrOp.arity] at hlen
      have hpw : (ArrayNative.runtimeParamWidths l (ArrayUniq.setUniqId l (.packed pw))).map
          Option.isNone = [true, false, false] := by
        dsimp only [ArrayNative.runtimeParamWidths, ArrayUniq.uniqRuntimeParamWidths,
          ArrayUniq.setUniqId]
        have hk : 1 ≤ ArrayUniq.elemKindIndex (.packed pw) ∧
            ArrayUniq.elemKindIndex (.packed pw) < 5 := by cases pw <;> decide
        have h1 : (ArrayNative.arrBase l + 67 ≤
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) &&
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) <
            ArrayNative.arrBase l + 67 + 40) = false := by
          rw [Bool.and_eq_false_iff]; right
          refine decide_eq_false (Nat.not_lt.mpr ?_)
          show (l.init + 3 + 67 + 40 : Nat) ≤ l.init + 110 + ArrayUniq.elemKindIndex (.packed pw)
          omega
        have h2 : (ArrayNative.arrBase l + 122 ≤
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) &&
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) <
            ArrayNative.arrBase l + 126) = false := by
          rw [Bool.and_eq_false_iff]; left
          exact decide_eq_false (by simp only [ArrayNative.arrBase, ArrayUniq.setUniqBase]; omega)
        have h3 : (ArrayUniq.setUniqBase l + 1 ≤
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) &&
            ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) <
            ArrayUniq.setUniqBase l + 5) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨Nat.add_le_add_left hk.1 _, Nat.add_lt_add_left hk.2 _⟩
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
        have hsub : ArrayUniq.setUniqBase l + ArrayUniq.elemKindIndex (.packed pw) -
            ArrayUniq.setUniqBase l = ArrayUniq.elemKindIndex (.packed pw) :=
          Nat.add_sub_cancel_left ..
        rw [hsub]
        cases pw <;> rfl
      exact map_isNone_getElem? hpw (by simpa [arrOpTagged, hlen] using hi)
  · cases k with
    | boxed => simp [ArrayNative.pushUniqId] at hpush
    | packed pw =>
      simp only [ArrayNative.pushUniqId, Option.some.injEq] at hpush; subst hpush
      simp only [Src.ArrOp.arity] at hlen
      have hpw : (ArrayNative.runtimeParamWidths l (ArrayNative.pushUniqWrapId l pw)).map
          Option.isNone = [true, false] := by
        dsimp only [ArrayNative.runtimeParamWidths, ArrayNative.pushUniqWrapId]
        have hpk : ArrayNative.packedKindIndex pw < 4 := by cases pw <;> decide
        have h1 : (ArrayNative.arrBase l + 67 ≤
            ArrayNative.arrBase l + 122 + ArrayNative.packedKindIndex pw &&
            ArrayNative.arrBase l + 122 + ArrayNative.packedKindIndex pw <
            ArrayNative.arrBase l + 67 + 40) = false := by
          rw [Bool.and_eq_false_iff]; right; exact decide_eq_false (by omega)
        have h2 : (ArrayNative.arrBase l + 122 ≤
            ArrayNative.arrBase l + 122 + ArrayNative.packedKindIndex pw &&
            ArrayNative.arrBase l + 122 + ArrayNative.packedKindIndex pw <
            ArrayNative.arrBase l + 126) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl
      exact map_isNone_getElem? hpw (by simpa [arrOpTagged, hlen] using hi)

/-- After `boxBind` on an array operation `x := op as` (`as.length = op.arity`), every operand of
the rewritten operation at a position that the positional gate considers tagged for the cells
wrapper `callee` is not word-defined in `c.W` (assuming fresh variables from `n` on are not in
`c.W`). -/
theorem boxBind_arr_tagged_not_isW (c : Ctx) (l : Native.Layout) (x : Var) (op : Src.ArrOp)
    (as : List Arg) (n : Nat) (hlen : as.length = op.arity)
    (hfresh : ∀ y, n ≤ y → c.W.mem c.f y = false)
    {callee : Nat}
    (hcallee :
      let k := ArrayNative.arrOpKind c.L c.f x op as true
      ArrayNative.arrStaticOpId l k op true = some callee ∨
        (op = .set ∧ callee = ArrayUniq.setUniqId l k) ∨
        (op = .push ∧ ArrayNative.pushUniqId l k = some callee)) :
    let k := ArrayNative.arrOpKind c.L c.f x op as true
    let (_, as1, n1) := boxArgs c (arrOpTagged k op as) as n
    let (_, as2, _) := arrUnbox c k op as1 n1
    ∀ (i : Nat) (a' : Arg), as2[i]? = some a' →
      ((ArrayNative.runtimeParamWidths l callee).getD i none).isNone = true →
      c.isW a' = false := by
  dsimp only
  intro i a' ha' htag
  generalize hk_def : ArrayNative.arrOpKind c.L c.f x op as true = k at hcallee ha'
  have hlen1 : (boxArgs c (arrOpTagged k op as) as n).2.1.length = as.length :=
    boxArgs_length c (arrOpTagged k op as) as n
  have hlen2 : (arrUnbox c k op (boxArgs c (arrOpTagged k op as) as n).2.1
      (boxArgs c (arrOpTagged k op as) as n).2.2).2.1.length = as.length := by
    rw [← hlen1]; unfold arrUnbox
    split
    · split <;> simp [*]
    · rfl
  have hi : i < as.length := hlen2 ▸ (List.getElem?_eq_some_iff.mp ha').1
  have hts : (arrOpTagged k op as)[i]? = some true := by
    rw [arrOpTagged_matches_runtime l k op as hlen hcallee hi, htag]
  have hsame : (arrUnbox c k op (boxArgs c (arrOpTagged k op as) as n).2.1
      (boxArgs c (arrOpTagged k op as) as n).2.2).2.1[i]? =
      (boxArgs c (arrOpTagged k op as) as n).2.1[i]? := by
    unfold arrUnbox
    split
    · next hk64 =>
      have hk : k = .packed .w64 := by simpa using hk64
      split
      · next a1 i1 v1 h1 =>
        have hts' : arrOpTagged k .set as = [true, false, false] := by simp [hk, arrOpTagged]
        match i with
        | 0 => simp [h1]
        | 1 | 2 => simp [hts'] at hts
        | _ + 3 => simp [hts'] at hts
      · next a1 v1 h1 =>
        have hts' : arrOpTagged k .push as = [true, false] := by simp [hk, arrOpTagged]
        match i with
        | 0 => simp [h1]
        | 1 => simp [hts'] at hts
        | _ + 2 => simp [hts'] at hts
      · next m1 v1 h1 =>
        have hts' : arrOpTagged k .replicate as = [false, false] := by simp [hk, arrOpTagged]
        match i with
        | 0 | 1 => simp [hts'] at hts
        | _ + 2 => simp [hts'] at hts
      · rfl
    · rfl
  rw [hsame] at ha'
  exact boxArgs_tagged_not_isW c (arrOpTagged k op as) as n hfresh i a' ha' hts

end IxCC.Cfg.Rc.NatCells.Box
