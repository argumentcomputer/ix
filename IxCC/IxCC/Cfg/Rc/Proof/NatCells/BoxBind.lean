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

theorem boxBind_ge {c : Ctx} {x : Var} {rhs : Rhs} {n : Nat} {bs : List (Var × Rhs)} {n' : Nat}
    (h : boxBind c x rhs n = (bs, n')) : n ≤ n' := by
  unfold boxBind at h
  repeat' split at h
  all_goals (try simp only at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try split at h)
  all_goals (try simp only [Prod.mk.injEq] at h)
  all_goals obtain ⟨-, rfl⟩ := h
  all_goals first
    | exact Nat.le_refl _
    | exact boxArgs_le ..
    | exact coerceIf_le ..
    | exact Nat.le_succ_of_le (boxArgs_le ..)
    | exact boxArgs_ge c (by assumption)
    | exact coerceIf_ge (by assumption)
    | exact Nat.le_succ_of_le (boxArgs_ge c (by assumption))
    | exact Nat.le_succ _

theorem boxBind_le (c : Ctx) (x : Var) (rhs : Rhs) (n : Nat) : n ≤ (boxBind c x rhs n).2 :=
  boxBind_ge (n' := (boxBind c x rhs n).2) rfl

/-! ## Evaluating the emitted bindings -/

/-- Every coerced operand that has a value in `ρ` has a literal below `2^64`. -/
def Bnd (c : Ctx) (ρ : Env) : Prop :=
  ∀ a, (c.isW a = true ∨ c.needsUnbox a = true) → ∀ v, a.eval ρ = some v →
    ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64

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
literals below `2^64` (`Bnd`), so do a coerced call result (`hret`) and a coerced packed element
read (`hget`), and the calls simulate (`hcall`). -/
theorem boxBind_sim (c : Ctx) {x : Var} {rhs : Rhs} {kk K : Code} {ρs ρt : Env} {b n : Nat}
    (hbn : b ≤ n) (hag : Agree b ρs ρt) (hr : maxRhsVar rhs < b) (hb : Bnd c ρs)
    (hcall : ∀ g as vs, rhs = .call g as → evalArgs ρs as = some vs →
      SoE (evalCall S k g vs) (evalCall T k g vs))
    (hret : ∀ g as vs v, rhs = .call g as → c.W.ret g = true → evalArgs ρs as = some vs →
      evalCall S k g vs = .ok v → ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64)
    (hget : ∀ a i v, rhs = .prim (.arr .get) [a, i] → c.getBoxed x a = true →
      evalRhs S ρs rhs = .ok v → ∃ m, v = .lit (.nat m) ∧ m < 2 ^ 64)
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
    fun v h => hb v (.inr h)
  unfold boxBind
  split
  · next ci as =>
    exact args_sim hR k Js Jt c (.ctor ci) _ as hbn hag hr hb (fun _ _ _ h => by cases h)
      (fun ρ ρ' as as' h => hctor ρ ρ' ci as as' h)
      (fun ρ as h => by simp only [Fir.evalRhs_ctor, h]; rfl) hk
  · next o as =>
    have has : maxArgsVar as < b := hr
    have hstuck : ∀ {need : Bool} {rhs : Arg → Rhs}, IdRhs T rhs → ∀ {op : Src.ArrOp}
        {pre : List Arg} {v : Arg}, as = pre ++ [v] →
        (need = true → ∀ w, v.eval ρs = some w → ∃ m, w = .lit (.nat m) ∧ m < 2 ^ 64) →
        (∀ w ρt', RhsStep S k ρs (.prim (.arr op) (pre ++ [v])) w →
          Agree b (ρs.insert x w) ρt' →
          SoE (eval S k (ρs.insert x w) Js kk) (eval T k ρt' Jt K)) →
        SoE (eval S k ρs Js (.bind x (.prim (.arr op) (pre ++ [v])) kk))
          (eval T k ρt Jt (wrap ((coerceIf need rhs v n).1 ++
            [(x, .prim (.arr op) (pre ++ [(coerceIf need rhs v n).2.1]))]) K)) := by
      intro need rhs hrhs op pre v e hb' hk'
      subst e
      exact store_sim hR k Js Jt hrhs hbn hag
        (fun a ha => maxArgsVar_lt has a (List.mem_append_left _ ha))
        (maxArgsVar_lt has v (List.mem_append_right _ List.mem_cons_self)) hb' hk'
    split
    · next a i v =>
      dsimp only
      split
      · exact hstuck (pre := [a, i]) (idRhs_toNat T) rfl (hbW v) hk
      · split
        · exact hstuck (pre := [a, i]) (idRhs_ofNat T) rfl (hbU v) hk
        · exact hstuck (pre := [a, i]) (need := false) (idRhs_toNat T) rfl
            (fun h => by cases h) hk
    · next a v =>
      dsimp only
      split
      · exact hstuck (pre := [a]) (idRhs_toNat T) rfl (hbW v) hk
      · split
        · exact hstuck (pre := [a]) (idRhs_ofNat T) rfl (hbU v) hk
        · exact hstuck (pre := [a]) (need := false) (idRhs_toNat T) rfl
            (fun h => by cases h) hk
    · next m v =>
      dsimp only
      split
      · exact hstuck (pre := [m]) (idRhs_toNat T) rfl (hbW v) hk
      · split
        · exact hstuck (pre := [m]) (idRhs_ofNat T) rfl (hbU v) hk
        · exact hstuck (pre := [m]) (need := false) (idRhs_toNat T) rfl
            (fun h => by cases h) hk
    · next a i =>
      dsimp only
      split
      · next hg =>
        rw [wrap_cons, wrap_cons, wrap_nil, Fir.eval_bind_prim, Fir.eval_bind_prim,
          evalRhs_agree hR hag (r := .prim (.arr .get) [a, i]) hr]
        cases hv : evalRhs S ρs (.prim (.arr .get) [a, i]) with
        | ok v =>
          simp only [Result.bind_ok]
          obtain ⟨m, rfl, hm⟩ := hget a i v rfl hg hv
          rw [Fir.eval_bindRhs _ _ _ _ _ _ _ (fun _ _ h => by cases h),
            evalRhs_toNat T _ (by simp [Fir.Arg.eval, Src.NatMap.get?_insert_self]) hm]
          simp only [Result.bind_ok]
          exact hk _ _ (rhsStep_of (fun _ _ h => by cases h) hv)
            ((hag.insert_fresh hbn _).insert x _)
        | _ => right; rfl
      · exact same _ hr (fun _ _ h => by cases h) hk
    · exact same _ hr (fun _ _ h => by cases h) hk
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

end IxCC.Cfg.Rc.NatCells.Box
