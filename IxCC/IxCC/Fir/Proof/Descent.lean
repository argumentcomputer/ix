import IxCC.Fir.Descent
import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import IxCC.Sem.ValModel

/-! # Fir: soundness of the descent checker

`Descent.check_sound`: when `Descent.check P lib cert` accepts, every function of `lib` ends
(returns, traps or is stuck) at some clock on every argument list.

The proof reads the walk's facts semantically. A *level* (`Lvl`) records one activation of a
recursion unit: its parameters, its arguments and the environment they were bound into. A fact
(`Sym.Holds`, `Lt.Holds`) is a statement about values relative to the level stack `σ`; it stays
true when `σ` grows (`Sym.Holds.append`). Under the invariant that the walk's facts hold of the
environment, the path and the join stack (`EnvOk`, `PathOk`, `StackOk`), every accepted code ends
(`walk_ends`): by induction on the size of the code, with a well-founded induction on the rule's
measure at each recursive join point. Every function then ends by strong induction on its rank,
then on its rule's measure (`fun_ends`). Sequenced parts meet at the larger of their clocks by
clock monotonicity (`Fir.eval_mono`, `Fir.evalCall_mono`). -/

set_option autoImplicit false

namespace IxCC.Fir.Descent

open IxCC.Sem (Result ClockMono later)

variable (P : Program)

/-- A computation that ends at some clock. -/
def Ends (r : Nat → Result Val) : Prop := ∃ k, r k ≠ .timeout

/-! ## Facts -/

/-- One activation of a recursion unit. -/
structure Lvl where
  params : List Var
  args : List Val
  env : Env

/-- The activation's environment binds each parameter to its argument. -/
def Lvl.Ok (l : Lvl) : Prop :=
  l.params.Nodup ∧ ∀ (d : Nat) (x : Var), l.params[d]? = some x → l.env.get? x = l.args[d]?

/-- The entry value of parameter `x` at level `ℓ`. -/
def pv (σ : List Lvl) (ℓ : Nat) (x : Var) : Option Val := (σ[ℓ]?).bind (·.env.get? x)

def STerm.den (σ : List Lvl) : STerm → Option Val
  | .param ℓ x => pv σ ℓ x
  | .succ ℓ x =>
    match pv σ ℓ x with
    | some (.lit (.nat n)) => some (.lit (.nat (n + 1)))
    | _ => none
  | .add ℓ x k =>
    match pv σ ℓ x with
    | some (.lit (.nat n)) => some (.lit (.nat (n + k)))
    | _ => none
  | .size ℓ x =>
    match pv σ ℓ x with
    | some v => v.asArr.map fun xs => .lit (.nat xs.length)
    | none => none

def Lt.Holds (σ : List Lvl) : Lt → Prop
  | .lt ℓ x b => ∃ a n, pv σ ℓ x = some (.lit (.nat a)) ∧ b.den σ = some (.lit (.nat n)) ∧ a < n
  | .ge2 ℓ x => ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧ 2 ≤ n
  | .mulCeilLt ℓ x c d =>
    2 ≤ d ∧ ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧ c * ((n + d - 1) / d) < n

def Sym.Holds (σ : List Lvl) : Sym → Val → Prop
  | .top, _ => True
  | .val t, v => t.den σ = some v
  | .below ℓ x, v => ∃ v₀, pv σ ℓ x = some v₀ ∧ sizeOf v < sizeOf v₀
  | .below2 ℓ x, v => ∃ v₀, pv σ ℓ x = some v₀ ∧ sizeOf v + 1 < sizeOf v₀
  | .natCeilDiv ℓ x d, v =>
    2 ≤ d ∧ ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧ v = .lit (.nat ((n + d - 1) / d))
  | .natCeilDivP1 ℓ x d, v =>
    2 ≤ d ∧ ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧ v = .lit (.nat ((n + d - 1) / d + 1))
  | .natMulCeil ℓ x c d, v =>
    2 ≤ d ∧ ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧ v = .lit (.nat (c * ((n + d - 1) / d)))
  | .natSubCeil ℓ x c d, v =>
    1 ≤ c ∧ 2 ≤ d ∧ ∃ n, pv σ ℓ x = some (.lit (.nat n)) ∧
      v = .lit (.nat (n - c * ((n + d - 1) / d)))
  | .blt ℓ x t, v => ∃ a b, pv σ ℓ x = some (.lit (.nat a)) ∧
      t.den σ = some (.lit (.nat b)) ∧ boolVal P (decide (a < b)) = some v
  | .bltAdd ℓ x k t, v => ∃ a b, pv σ ℓ x = some (.lit (.nat a)) ∧
      t.den σ = some (.lit (.nat b)) ∧ boolVal P (decide (a + k < b)) = some v
  | .bltConst ℓ x c, v => ∃ a, pv σ ℓ x = some (.lit (.nat a)) ∧
      boolVal P (decide (a < c)) = some v
  | .bltMulCeil ℓ x c d, v => 2 ≤ d ∧ ∃ a, pv σ ℓ x = some (.lit (.nat a)) ∧
      boolVal P (decide (c * ((a + d - 1) / d) < a)) = some v
  | .boolConst false, v => ∀ k fs, P.known.boolTrue = some k → v.asCtor P.known ≠ some (k, fs)
  | .boolConst true, v => ∀ k fs, P.known.boolFalse = some k → v.asCtor P.known ≠ some (k, fs)
  | .boolImpl pol f, v =>
      ∀ k fs, (if pol then P.known.boolTrue else P.known.boolFalse) = some k →
        v.asCtor P.known = some (k, fs) → f.Holds σ

def EnvOk (σ : List Lvl) (Γ : AEnv) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → (symOf Γ x).Holds P σ v

def PathOk (σ : List Lvl) (pf : List Lt) : Prop := ∀ f ∈ pf, f.Holds σ

theorem getElem?_append_of_some {α : Type} {σ : List α} {ℓ : Nat} {m : α} (τ : List α)
    (h : σ[ℓ]? = some m) : (σ ++ τ)[ℓ]? = some m := by
  have hl : ℓ < σ.length := by
    rcases Nat.lt_or_ge ℓ σ.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at h; cases h
  rw [List.getElem?_append_left hl, h]

theorem pv_append {σ : List Lvl} {ℓ : Nat} {x : Var} {v : Val} (τ : List Lvl)
    (h : pv σ ℓ x = some v) : pv (σ ++ τ) ℓ x = some v := by
  unfold pv at h ⊢
  cases hσ : σ[ℓ]? with
  | none => rw [hσ] at h; cases h
  | some m => rw [getElem?_append_of_some τ hσ]; rw [hσ] at h; exact h

theorem STerm.den_append {σ : List Lvl} {v : Val} (τ : List Lvl) :
    ∀ {t : STerm}, t.den σ = some v → t.den (σ ++ τ) = some v
  | .param _ _, h => pv_append τ h
  | .succ ℓ x, h => by
    simp only [STerm.den] at h ⊢
    cases hp : pv σ ℓ x with
    | none => rw [hp] at h; cases h
    | some w => rw [hp] at h; rw [pv_append τ hp]; exact h
  | .add ℓ x _, h => by
    simp only [STerm.den] at h ⊢
    cases hp : pv σ ℓ x with
    | none => rw [hp] at h; cases h
    | some w => rw [hp] at h; rw [pv_append τ hp]; exact h
  | .size ℓ x, h => by
    simp only [STerm.den] at h ⊢
    cases hp : pv σ ℓ x with
    | none => rw [hp] at h; cases h
    | some w => rw [hp] at h; rw [pv_append τ hp]; exact h

theorem Lt.Holds.append {σ : List Lvl} (τ : List Lvl) :
    ∀ {f : Lt}, f.Holds σ → f.Holds (σ ++ τ)
  | .lt _ _ _, ⟨a, b, h₁, h₂, h₃⟩ => ⟨a, b, pv_append τ h₁, STerm.den_append τ h₂, h₃⟩
  | .ge2 _ _, ⟨n, h₁, h₂⟩ => ⟨n, pv_append τ h₁, h₂⟩
  | .mulCeilLt _ _ _ _, ⟨hd, n, h₁, h₂⟩ => ⟨hd, n, pv_append τ h₁, h₂⟩

theorem Sym.Holds.append {σ : List Lvl} {v : Val} (τ : List Lvl) :
    ∀ {s : Sym}, s.Holds P σ v → s.Holds P (σ ++ τ) v
  | .top, _ => trivial
  | .val _, h => STerm.den_append τ h
  | .below _ _, ⟨v₀, h₁, h₂⟩ => ⟨v₀, pv_append τ h₁, h₂⟩
  | .below2 _ _, ⟨v₀, h₁, h₂⟩ => ⟨v₀, pv_append τ h₁, h₂⟩
  | .natCeilDiv _ _ _, ⟨hd, n, h₁, h₂⟩ => ⟨hd, n, pv_append τ h₁, h₂⟩
  | .natCeilDivP1 _ _ _, ⟨hd, n, h₁, h₂⟩ => ⟨hd, n, pv_append τ h₁, h₂⟩
  | .natMulCeil _ _ _ _, ⟨hd, n, h₁, h₂⟩ => ⟨hd, n, pv_append τ h₁, h₂⟩
  | .natSubCeil _ _ _ _, ⟨hc, hd, n, h₁, h₂⟩ => ⟨hc, hd, n, pv_append τ h₁, h₂⟩
  | .blt _ _ _, ⟨a, b, h₁, h₂, h₃⟩ => ⟨a, b, pv_append τ h₁, STerm.den_append τ h₂, h₃⟩
  | .bltAdd _ _ _ _, ⟨a, b, h₁, h₂, h₃⟩ => ⟨a, b, pv_append τ h₁, STerm.den_append τ h₂, h₃⟩
  | .bltConst _ _ _, ⟨a, h₁, h₂⟩ => ⟨a, pv_append τ h₁, h₂⟩
  | .bltMulCeil _ _ _ _, ⟨hd, a, h₁, h₂⟩ => ⟨hd, a, pv_append τ h₁, h₂⟩
  | .boolConst false, h => h
  | .boolConst true, h => h
  | .boolImpl _ _, h => fun k fs hk hv => (h k fs hk hv).append τ

theorem EnvOk.append {σ : List Lvl} {Γ : AEnv} {ρ : Env} (τ : List Lvl) (h : EnvOk P σ Γ ρ) :
    EnvOk P (σ ++ τ) Γ ρ :=
  fun x v hx => (h x v hx).append P τ

theorem PathOk.append {σ : List Lvl} {pf : List Lt} (τ : List Lvl) (h : PathOk σ pf) :
    PathOk (σ ++ τ) pf :=
  fun f hf => (h f hf).append τ

/-! ## Environments -/

theorem bindAll_get_notin {ρ : Env} {x : Var} :
    ∀ {xs : List Var} {ws : List Val}, x ∉ xs → (bindAll ρ xs ws).get? x = ρ.get? x
  | [], ws, _ => by cases ws <;> rfl
  | _ :: _, [], _ => rfl
  | y :: xs, w :: ws, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [bindAll]
    rw [bindAll_get_notin hx.2, Src.NatMap.get?_insert_ne _ _ hx.1]

theorem bindAll_get_mem {ρ : Env} :
    ∀ {xs : List Var} {ws : List Val} {j : Nat} {x : Var}, xs.Nodup → xs.length = ws.length →
      xs[j]? = some x → (bindAll ρ xs ws).get? x = ws[j]?
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | y :: xs, w :: ws, j, x, hn, hl, hj => by
    rw [List.nodup_cons] at hn
    simp only [bindAll]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [bindAll_get_notin hn.1, Src.NatMap.get?_insert_self]
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj ⊢
      exact bindAll_get_mem hn.2 (by simpa using hl) hj

/-- A parameter bound by `bindAll` over a list at least as long. -/
theorem bindAll_get_mem' {ρ : Env} :
    ∀ {xs : List Var} {ws : List Val} {x : Var}, xs.length = ws.length → x ∈ xs →
      ∃ v, (bindAll ρ xs ws).get? x = some v
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, hl, _ => by simp at hl
  | y :: xs, w :: ws, x, hl, hx => by
    simp only [bindAll]
    by_cases hxs : x ∈ xs
    · exact bindAll_get_mem' (by simpa using hl) hxs
    · rw [bindAll_get_notin hxs]
      have : x = y := by simpa [hxs] using hx
      subst this
      exact ⟨w, Src.NatMap.get?_insert_self _ _ _⟩

theorem symOf_insert (Γ : AEnv) (x y : Var) (s : Sym) :
    symOf (Γ.insert x s) y = if y = x then s else symOf Γ y := by
  unfold symOf
  by_cases h : y = x
  · subst h; simp [Src.NatMap.get?_insert_self]
  · simp [Src.NatMap.get?_insert_ne _ _ h, h]

theorem symOf_bindSyms (ℓ : Nat) (x : Var) :
    ∀ (ps : List Var) (Γ : AEnv),
      symOf (bindSyms Γ ℓ ps) x = if x ∈ ps then .val (.param ℓ x) else symOf Γ x
  | [], Γ => by simp [bindSyms]
  | p :: ps, Γ => by
    simp only [bindSyms, symOf_bindSyms ℓ x ps, symOf_insert, List.mem_cons]
    by_cases h₁ : x ∈ ps
    · simp [h₁]
    · by_cases h₂ : x = p
      · subst h₂; simp
      · simp [h₁, h₂]

theorem symOf_killAll (x : Var) :
    ∀ (ps : List Var) (Γ : AEnv), symOf (killAll Γ ps) x = if x ∈ ps then .top else symOf Γ x
  | [], Γ => by simp [killAll]
  | p :: ps, Γ => by
    simp only [killAll, symOf_killAll x ps, symOf_insert, List.mem_cons]
    by_cases h₁ : x ∈ ps
    · simp [h₁]
    · by_cases h₂ : x = p
      · subst h₂; simp
      · simp [h₁, h₂]

theorem EnvOk.insert {σ : List Lvl} {Γ : AEnv} {ρ : Env} (h : EnvOk P σ Γ ρ) (x : Var)
    {s : Sym} {v : Val} (hs : s.Holds P σ v) : EnvOk P σ (Γ.insert x s) (ρ.insert x v) := by
  intro y w hy
  rw [symOf_insert]
  by_cases hyx : y = x
  · subst hyx
    rw [Src.NatMap.get?_insert_self] at hy
    cases hy
    simpa using hs
  · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
    simpa [hyx] using h y w hy

theorem EnvOk.killAll {σ : List Lvl} {Γ : AEnv} {ρ : Env} (h : EnvOk P σ Γ ρ) (ps : List Var)
    (vs : List Val) : EnvOk P σ (Descent.killAll Γ ps) (bindAll ρ ps vs) := by
  intro y w hy
  rw [symOf_killAll]
  by_cases hy' : y ∈ ps
  · simp [hy', Sym.Holds]
  · rw [bindAll_get_notin hy'] at hy
    simpa [hy'] using h y w hy

/-! ## Evaluation facts -/

theorem evalArgs_getElem? {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val} {i : Nat} {a : Arg}, evalArgs ρ as = some vs →
      as[i]? = some a → vs[i]? = a.eval ρ
  | [], _, _, _, _, h => by simp at h
  | a :: as, vs, i, b, h, hi => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => rw [ha] at h; cases h
    | some v =>
      cases hs : evalArgs ρ as with
      | none => rw [ha, hs] at h; cases h
      | some ws =>
        rw [ha, hs] at h
        cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; simp [ha]
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact evalArgs_getElem? hs hi

theorem arrResult_ne_timeout (lc : Option (CtorInfo × CtorInfo)) (p : Lam.Prim) (vs : List Val) :
    arrResult lc p vs ≠ .timeout := by
  unfold arrResult
  split
  · exact Src.ArrOp.eval_ne_timeout _ _ _
  · simp

theorem ofOption_ne_timeout {α : Type} (o : Option α) : Result.ofOption o ≠ .timeout := by
  cases o <;> simp [Result.ofOption]

theorem primResult_ne_timeout (p : Lam.Prim) (vs : List Val) : primResult P p vs ≠ .timeout := by
  unfold primResult
  split
  · split
    · simp
    · exact ofOption_ne_timeout _
    · exact arrResult_ne_timeout _ _ _
  · exact arrResult_ne_timeout _ _ _

theorem bind_ofOption_ne_timeout {α β : Type} (o : Option α) (f : α → Result β)
    (hf : ∀ a, f a ≠ .timeout) : (Result.ofOption o).bind f ≠ .timeout := by
  cases o with
  | none => simp [Result.ofOption, Result.bind]
  | some a => exact hf a

theorem evalRhs_ne_timeout (ρ : Env) (r : Rhs) : evalRhs P ρ r ≠ .timeout := by
  cases r with
  | arg a => exact ofOption_ne_timeout _
  | ctor c as =>
    rw [evalRhs_ctor]
    exact bind_ofOption_ne_timeout _ _ fun _ => by split <;> simp
  | proj x c i =>
    rw [evalRhs_proj]
    refine bind_ofOption_ne_timeout _ _ fun v => ?_
    unfold projVal
    split
    · split
      · exact ofOption_ne_timeout _
      · simp
    · simp
  | prim op as =>
    rw [evalRhs_prim]
    exact bind_ofOption_ne_timeout _ _ fun _ => primResult_ne_timeout P _ _
  | call f as => simp [evalRhs]

/-- A successful projection is strictly smaller than its subject. -/
theorem projVal_lt {c : Key.CtorKey} {i : Nat} {u v : Val} (h : projVal P c i u = .ok v) :
    sizeOf v < sizeOf u := by
  unfold projVal at h
  split at h
  · next c' fs hu =>
    split at h
    · cases hf : fs[i]? with
      | none => rw [hf] at h; simp [Result.ofOption] at h
      | some w =>
        rw [hf] at h
        simp only [Result.ofOption, Result.ok.injEq] at h
        subst h
        have hm : w ∈ fs := List.mem_of_getElem? hf
        have := List.sizeOf_lt_of_mem hm
        unfold Val.asCtor at hu
        split at hu
        · simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨_, rfl⟩ := hu
          simp only [Val.ctor.sizeOf_spec]
          omega
        · cases hk : P.known.natZero <;> rw [hk] at hu <;> simp at hu
          obtain ⟨_, rfl⟩ := hu
          simp at hm
        · cases hk : P.known.natSucc <;> rw [hk] at hu <;> simp at hu
          obtain ⟨_, rfl⟩ := hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          subst hm
          simp
        · cases hu
    · cases h
  · cases h

theorem ofKey_key {t : List Lam.CtorInfo} {c : Key.CtorKey} {ci : CtorInfo}
    (h : CtorInfo.ofKey t c = some ci) : ci.key = c := by
  unfold CtorInfo.ofKey at h
  cases hf : t.find? (·.key == c) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h]

theorem primResult_natAdd {u w v : Val} (h : primResult P .natAdd [u, w] = .ok v) :
    ∃ a b, u = .lit (.nat a) ∧ w = .lit (.nat b) ∧ v = .lit (.nat (a + b)) := by
  rcases u with ⟨a | s⟩ | ⟨c, fs⟩ | _ <;> rcases w with ⟨b | t⟩ | ⟨d, gs⟩ | _ <;>
    simp [primResult, natArgs, arrResult, Lam.Prim.sem, Lam.Prim.sem.srcOp,
      Src.PrimOp.eval2] at h
  exact ⟨a, b, rfl, rfl, h.symm⟩

theorem primResult_natBlt {u w v : Val} (h : primResult P .natBlt [u, w] = .ok v) :
    ∃ a b, u = .lit (.nat a) ∧ w = .lit (.nat b) ∧ boolVal P (decide (a < b)) = some v := by
  rcases u with ⟨a | s⟩ | ⟨c, fs⟩ | _ <;> rcases w with ⟨b | t⟩ | ⟨d, gs⟩ | _ <;>
    simp [primResult, natArgs, arrResult, Lam.Prim.sem] at h
  refine ⟨a, b, rfl, rfl, ?_⟩
  cases hb : boolVal P (decide (a < b)) with
  | none => rw [hb] at h; simp [Result.ofOption] at h
  | some v' => rw [hb] at h; simp only [Result.ofOption, Result.ok.injEq] at h; rw [h]

theorem primResult_size {u v : Val} (h : primResult P (.arr .size) [u] = .ok v) :
    ∃ xs, u.asArr = some xs ∧ v = .lit (.nat xs.length) := by
  rw [primResult_arr] at h
  simp only [Src.ArrOp.eval, modelOf] at h
  cases hu : u.asArr with
  | none => rw [hu] at h; cases h
  | some xs => rw [hu] at h; simp only [Result.ok.injEq] at h; exact ⟨xs, rfl, h.symm⟩

theorem primResult_natSub {u w v : Val} (h : primResult P .natSub [u, w] = .ok v) :
    ∃ a b, u = .lit (.nat a) ∧ w = .lit (.nat b) ∧ v = .lit (.nat (a - b)) := by
  rcases u with ⟨a | s⟩ | ⟨c, fs⟩ | _ <;> rcases w with ⟨b | t⟩ | ⟨d, gs⟩ | _ <;>
    simp [primResult, natArgs, arrResult, Lam.Prim.sem, Lam.Prim.sem.srcOp,
      Src.PrimOp.eval2] at h
  exact ⟨a, b, rfl, rfl, h.symm⟩

theorem primResult_natMul {u w v : Val} (h : primResult P .natMul [u, w] = .ok v) :
    ∃ a b, u = .lit (.nat a) ∧ w = .lit (.nat b) ∧ v = .lit (.nat (a * b)) := by
  rcases u with ⟨a | s⟩ | ⟨c, fs⟩ | _ <;> rcases w with ⟨b | t⟩ | ⟨d, gs⟩ | _ <;>
    simp [primResult, natArgs, arrResult, Lam.Prim.sem, Lam.Prim.sem.srcOp,
      Src.PrimOp.eval2] at h
  exact ⟨a, b, rfl, rfl, h.symm⟩

theorem primResult_natDiv {u w v : Val} (h : primResult P .natDiv [u, w] = .ok v) :
    ∃ a b, u = .lit (.nat a) ∧ w = .lit (.nat b) ∧ v = .lit (.nat (a / b)) := by
  rcases u with ⟨a | s⟩ | ⟨c, fs⟩ | _ <;> rcases w with ⟨b | t⟩ | ⟨d, gs⟩ | _ <;>
    simp [primResult, natArgs, arrResult, Lam.Prim.sem, Lam.Prim.sem.srcOp,
      Src.PrimOp.eval2] at h
  refine ⟨a, b, rfl, rfl, ?_⟩
  by_cases hb : b = 0
  · subst hb; simpa using h.symm
  · simpa [hb] using h.symm

theorem addConst?_eq {as : List Arg} {y : Var} {c : Nat} (h : addConst? as = some (y, c)) :
    as = [.var y, .lit (.nat c)] ∨ as = [.lit (.nat c), .var y] := by
  unfold addConst? at h
  split at h <;> simp_all

theorem mulConst?_eq {as : List Arg} {y : Var} {c : Nat} (h : mulConst? as = some (y, c)) :
    as = [.lit (.nat c), .var y] ∨ as = [.var y, .lit (.nat c)] := by
  unfold mulConst? at h
  split at h <;> simp_all

theorem addOne?_eq {as : List Arg} {y : Var} (h : addOne? as = some y) :
    as = [.var y, .lit (.nat 1)] ∨ as = [.lit (.nat 1), .var y] := by
  unfold addOne? at h
  split at h <;> simp_all

theorem evalArgs_pair {ρ : Env} {a b : Arg} {vs : List Val} (h : evalArgs ρ [a, b] = some vs) :
    ∃ u w, a.eval ρ = some u ∧ b.eval ρ = some w ∧ vs = [u, w] := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [evalArgs, ha, hb] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem evalArgs_one {ρ : Env} {a : Arg} {vs : List Val} (h : evalArgs ρ [a] = some vs) :
    ∃ u, a.eval ρ = some u ∧ vs = [u] := by
  cases ha : a.eval ρ <;> simp [evalArgs, ha] at h
  exact ⟨_, rfl, h.symm⟩

theorem evalRhs_prim_ok {ρ : Env} {op : Lam.Prim} {as : List Arg} {v : Val}
    (h : evalRhs P ρ (.prim op as) = .ok v) :
    ∃ vs, evalArgs ρ as = some vs ∧ primResult P op vs = .ok v := by
  rw [evalRhs_prim] at h
  cases hs : evalArgs ρ as with
  | none => rw [hs] at h; simp [Result.ofOption, Result.bind] at h
  | some vs => rw [hs] at h; exact ⟨vs, rfl, h⟩

private theorem evalRhs_natAdd_const {σ : List Lvl} {Γ : AEnv} {ρ : Env}
    (hΓ : EnvOk P σ Γ ρ) {as : List Arg} {y : Var} {k : Nat} {v : Val}
    (hac : addConst? as = some (y, k))
    (h : evalRhs P ρ (.prim .natAdd as) = .ok v) :
    ∃ a, (symOf Γ y).Holds P σ (.lit (.nat a)) ∧ v = .lit (.nat (a + k)) := by
  obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
  rcases addConst?_eq hac with rfl | rfl
  · obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natAdd P hp
    simp only [Arg.eval, Option.some.injEq] at hu hw
    cases hw
    exact ⟨a, hΓ y _ hu, rfl⟩
  · obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natAdd P hp
    simp only [Arg.eval, Option.some.injEq] at hu hw
    cases hu
    exact ⟨b, hΓ y _ hw, by rw [Nat.add_comm]⟩

private theorem evalRhs_natMul_const {σ : List Lvl} {Γ : AEnv} {ρ : Env}
    (hΓ : EnvOk P σ Γ ρ) {as : List Arg} {y : Var} {c : Nat} {v : Val}
    (hmc : mulConst? as = some (y, c))
    (h : evalRhs P ρ (.prim .natMul as) = .ok v) :
    ∃ a, (symOf Γ y).Holds P σ (.lit (.nat a)) ∧ v = .lit (.nat (c * a)) := by
  obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
  rcases mulConst?_eq hmc with rfl | rfl
  · obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natMul P hp
    simp only [Arg.eval, Option.some.injEq] at hu hw
    cases hu
    exact ⟨b, hΓ y _ hw, rfl⟩
  · obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natMul P hp
    simp only [Arg.eval, Option.some.injEq] at hu hw
    cases hw
    exact ⟨a, hΓ y _ hu, by rw [Nat.mul_comm]⟩

private theorem sizeOf_nat_lit (n : Nat) : sizeOf (Val.lit (.nat n)) = n + 2 := by
  simp [Val.lit.sizeOf_spec, Lam.Lit.nat.sizeOf_spec]; omega

theorem absPrim_holds {σ : List Lvl} {Γ : AEnv} {ρ : Env} (hΓ : EnvOk P σ Γ ρ)
    {op : Lam.Prim} {as : List Arg} {v : Val} (h : evalRhs P ρ (.prim op as) = .ok v) :
    (absPrim Γ op as).Holds P σ v := by
  unfold absPrim
  split
  · next as =>
    split
    · next y k hac =>
      split
      · trivial
      · next hk =>
        obtain ⟨a, hh, rfl⟩ := evalRhs_natAdd_const P hΓ hac h
        split
        · next ℓ x hy =>
          rw [hy] at hh
          simp only [Sym.Holds, STerm.den] at hh
          split
          · next hk1 => subst hk1; simp only [Sym.Holds, STerm.den, hh]
          · simp only [Sym.Holds, STerm.den, hh]
        · next ℓ x hy =>
          rw [hy] at hh
          obtain ⟨v₀, h₁, h₂⟩ := hh
          split
          · next hk1 =>
            subst hk1
            refine ⟨v₀, h₁, ?_⟩
            rw [sizeOf_nat_lit] at h₂ ⊢
            omega
          · trivial
        · next ℓ x d hy =>
          rw [hy] at hh
          obtain ⟨hd, n, h₁, heq⟩ := hh
          cases heq
          split
          · next hk1 => subst hk1; exact ⟨hd, n, h₁, rfl⟩
          · trivial
        · trivial
    · trivial
  · next y d =>
    obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natDiv P hp
    simp only [Arg.eval, Option.some.injEq] at hu hw
    cases hw
    have hh := hΓ y _ hu
    split
    · next hd =>
      split
      · next ℓ x hy =>
        rw [hy] at hh
        simp only [Sym.Holds, STerm.den] at hh
        cases hpv : pv σ ℓ x with
        | none => simp [hpv] at hh
        | some v₀ =>
          cases v₀ with
          | lit l =>
            cases l with
            | nat n =>
              simp only [hpv, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at hh
              subst hh
              split
              · next hd2 => subst hd2; exact ⟨hd, n, hpv, by simp⟩
              · trivial
            | str _ => simp [hpv] at hh
          | _ => simp [hpv] at hh
      · next ℓ x k hy =>
        rw [hy] at hh
        simp only [Sym.Holds, STerm.den] at hh
        cases hpv : pv σ ℓ x with
        | none => simp [hpv] at hh
        | some v₀ =>
          cases v₀ with
          | lit l =>
            cases l with
            | nat n =>
              simp only [hpv, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at hh
              subst hh
              split
              · next hkd => exact ⟨hd, n, hpv, by simp [show n + k = n + d - 1 by omega]⟩
              · trivial
            | str _ => simp [hpv] at hh
          | _ => simp [hpv] at hh
      · trivial
    · trivial
  · next as =>
    split
    · next y c hmc =>
      obtain ⟨a, hh, rfl⟩ := evalRhs_natMul_const P hΓ hmc h
      split
      · next ℓ x d hy =>
        rw [hy] at hh
        obtain ⟨hd, n, h₁, heq⟩ := hh
        cases heq
        exact ⟨hd, n, h₁, rfl⟩
      · trivial
    · trivial
  · next y z =>
    obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, rfl⟩ := primResult_natSub P hp
    have h₁ := hΓ y _ hu
    have h₂ := hΓ z _ hw
    split
    · next ℓ x ℓ' x' d hy hz =>
      split
      · next hcond =>
        obtain ⟨rfl, rfl, hd⟩ := hcond
        rw [hy] at h₁
        rw [hz] at h₂
        obtain ⟨_, n, hpn, heq⟩ := h₂
        cases heq
        simp only [Sym.Holds, STerm.den] at h₁
        rw [hpn] at h₁
        cases h₁
        exact ⟨Nat.le_refl 1, hd, a, hpn, by simp⟩
      · trivial
    · next ℓ x ℓ' x' c d hy hz =>
      split
      · next hcond =>
        obtain ⟨rfl, rfl, hc, hd⟩ := hcond
        rw [hy] at h₁
        rw [hz] at h₂
        obtain ⟨_, n, hpn, heq⟩ := h₂
        cases heq
        simp only [Sym.Holds, STerm.den] at h₁
        rw [hpn] at h₁
        cases h₁
        exact ⟨hc, hd, a, hpn, rfl⟩
      · trivial
    · trivial
  · next y z =>
    obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, hb⟩ := primResult_natBlt P hp
    have h₁ := hΓ y _ hu
    have h₂ := hΓ z _ hw
    split
    · next ℓ x t hy hz =>
      rw [hy] at h₁; rw [hz] at h₂
      exact ⟨a, b, h₁, h₂, hb⟩
    · next ℓ x t hy hz =>
      rw [hy] at h₁; rw [hz] at h₂
      simp only [Sym.Holds, STerm.den] at h₁
      cases hpv : pv σ ℓ x with
      | none => simp [hpv] at h₁
      | some v₀ =>
        cases v₀ with
        | lit l =>
          cases l with
          | nat n =>
            simp only [hpv, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at h₁
            subst h₁
            exact ⟨n, b, hpv, h₂, hb⟩
          | str _ => simp [hpv] at h₁
        | _ => simp [hpv] at h₁
    · next ℓ x k t hy hz =>
      rw [hy] at h₁; rw [hz] at h₂
      simp only [Sym.Holds, STerm.den] at h₁
      cases hpv : pv σ ℓ x with
      | none => simp [hpv] at h₁
      | some v₀ =>
        cases v₀ with
        | lit l =>
          cases l with
          | nat n =>
            simp only [hpv, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at h₁
            subst h₁
            exact ⟨n, b, hpv, h₂, hb⟩
          | str _ => simp [hpv] at h₁
        | _ => simp [hpv] at h₁
    · next ℓ x c d ℓ' x' hy hz =>
      split
      · next hcond =>
        obtain ⟨rfl, rfl, hd⟩ := hcond
        rw [hy] at h₁; rw [hz] at h₂
        obtain ⟨_, n, hpn, heq⟩ := h₁
        cases heq
        simp only [Sym.Holds, STerm.den] at h₂
        rw [hpn] at h₂
        cases h₂
        exact ⟨hd, b, hpn, hb⟩
      · trivial
    · trivial
  · next y c =>
    obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
    obtain ⟨u, w, hu, hw, rfl⟩ := evalArgs_pair hvs
    obtain ⟨a, b, rfl, rfl, hb⟩ := primResult_natBlt P hp
    simp only [Arg.eval, Option.some.injEq] at hw
    cases hw
    have h₁ := hΓ y _ hu
    split
    · next ℓ x hy =>
      rw [hy] at h₁
      exact ⟨a, h₁, hb⟩
    · trivial
  · next y =>
    obtain ⟨vs, hvs, hp⟩ := evalRhs_prim_ok P h
    split
    · next ℓ x hy =>
      obtain ⟨u, hu, rfl⟩ := evalArgs_one hvs
      obtain ⟨xs, hxs, rfl⟩ := primResult_size P hp
      have h₁ := hΓ y _ hu
      rw [hy] at h₁
      simp only [Sym.Holds, STerm.den] at h₁ ⊢
      rw [h₁]
      simp [hxs]
    · trivial
  · trivial

theorem absRhs_holds {σ : List Lvl} {Γ : AEnv} {ρ : Env} (hΓ : EnvOk P σ Γ ρ)
    {r : Rhs} {v : Val} (h : evalRhs P ρ r = .ok v) : (absRhs P.known Γ r).Holds P σ v := by
  cases r with
  | arg a =>
    cases a with
    | var y =>
      simp only [evalRhs, Arg.eval] at h
      cases hy : ρ.get? y with
      | none => rw [hy] at h; cases h
      | some u =>
        rw [hy] at h
        simp only [Result.ofOption, Result.ok.injEq] at h
        subst h
        exact hΓ y u hy
    | lit _ => trivial
    | erased => trivial
  | ctor c as =>
    cases as with
    | nil =>
      simp only [absRhs]
      split
      · next hk =>
        simp only [evalRhs, evalArgs] at h
        split at h
        · simp only [Result.ok.injEq] at h
          subst h
          intro k fs hkt hvc
          simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hvc
          exact hk.2 (by rw [hvc.1, hkt])
        · cases h
      · split
        · next hk =>
          simp only [evalRhs, evalArgs] at h
          split at h
          · simp only [Result.ok.injEq] at h
            subst h
            intro k fs hkf hvc
            simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hvc
            exact hk.2 (by rw [hvc.1, hkf])
          · cases h
        · trivial
    | cons _ _ => trivial
  | call _ _ => trivial
  | prim op as => exact absPrim_holds P hΓ h
  | proj y c i =>
    rw [evalRhs_proj] at h
    cases hy : ρ.get? y with
    | none => rw [hy] at h; cases h
    | some u =>
      rw [hy] at h
      have hlt := projVal_lt P h
      have hh := hΓ y u hy
      simp only [absRhs]
      split
      · next ℓ x hs =>
        rw [hs] at hh
        exact ⟨u, hh, hlt⟩
      · next ℓ x hs =>
        rw [hs] at hh
        obtain ⟨v₀, h₁, h₂⟩ := hh
        exact ⟨v₀, h₁, by omega⟩
      · next ℓ x hs =>
        rw [hs] at hh
        obtain ⟨v₀, h₁, h₂⟩ := hh
        exact ⟨v₀, h₁, by omega⟩
      · trivial

private theorem boolVal_false_of_asCtor {b : Bool} {key : Key.CtorKey} {fs : List Val} {v : Val}
    (_hbt : P.known.boolTrue = some key) (hbf : P.known.boolFalse ≠ some key)
    (hb : boolVal P b = some v) (hv : v.asCtor P.known = some (key, fs)) : b = true := by
  cases b with
  | true => rfl
  | false =>
    exfalso
    simp only [boolVal, Bool.false_eq_true, ↓reduceIte] at hb
    cases hf : P.known.boolFalse with
    | none => rw [hf] at hb; cases hb
    | some c =>
      rw [hf] at hb
      cases hc : P.ctorInfo? c with
      | none => simp [hc] at hb
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at hb
        subst hb
        have hck := ofKey_key hc
        simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hv
        rw [← hv.1, hck] at hbf
        exact hbf hf

private theorem boolVal_true_of_asCtor {b : Bool} {key : Key.CtorKey} {fs : List Val} {v : Val}
    (_hbf : P.known.boolFalse = some key) (hbt : P.known.boolTrue ≠ some key)
    (hb : boolVal P b = some v) (hv : v.asCtor P.known = some (key, fs)) : b = false := by
  cases b with
  | false => rfl
  | true =>
    exfalso
    simp only [boolVal, ↓reduceIte] at hb
    cases ht : P.known.boolTrue with
    | none => rw [ht] at hb; cases hb
    | some c =>
      rw [ht] at hb
      cases hc : P.ctorInfo? c with
      | none => simp [hc] at hb
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at hb
        subst hb
        have hck := ofKey_key hc
        simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hv
        rw [← hv.1, hck] at hbt
        exact hbt ht

theorem PathOk.arm {σ : List Lvl} {Γ : AEnv} {ρ : Env} {pf : List Lt} {x : Var} {v : Val}
    {key : Key.CtorKey} {fs : List Val} (hΓ : EnvOk P σ Γ ρ) (hp : PathOk σ pf)
    (hx : ρ.get? x = some v) (hv : v.asCtor P.known = some (key, fs)) :
    PathOk σ (armPath P.known Γ x key pf) := by
  unfold armPath
  dsimp only
  split
  · next ℓ y t hs =>
    split
    · next htrue =>
      obtain ⟨hbt, hbf⟩ := of_decide_eq_true htrue
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · have hh := hΓ x v hx; rw [hs] at hh
        obtain ⟨a, b, h₁, h₂, h₃⟩ := hh
        have hb := boolVal_false_of_asCtor P hbt hbf h₃ hv
        exact ⟨a, b, h₁, h₂, of_decide_eq_true hb⟩
      · exact hp f hf
    · exact hp
  · next ℓ y k t hs =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hbt, hbf⟩, hk⟩ := hcond
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · have hh := hΓ x v hx; rw [hs] at hh
        obtain ⟨a, b, h₁, h₂, h₃⟩ := hh
        have hb := boolVal_false_of_asCtor P hbt hbf h₃ hv
        have hab := of_decide_eq_true hb
        exact ⟨a, b, h₁, h₂, by omega⟩
      · exact hp f hf
    · exact hp
  · next ℓ y c hs =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hbf, hbt⟩, hc⟩ := hcond
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · have hh := hΓ x v hx; rw [hs] at hh
        obtain ⟨a, h₁, h₂⟩ := hh
        have hb := boolVal_true_of_asCtor P hbf hbt h₂ hv
        have hab := of_decide_eq_false hb
        exact ⟨a, h₁, by omega⟩
      · exact hp f hf
    · exact hp
  · next ℓ y c d hs =>
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hbt, hbf⟩, hd⟩ := hcond
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · have hh := hΓ x v hx; rw [hs] at hh
        obtain ⟨hd', a, h₁, h₂⟩ := hh
        have hb := boolVal_false_of_asCtor P hbt hbf h₂ hv
        exact ⟨hd', a, h₁, of_decide_eq_true hb⟩
      · exact hp f hf
    · exact hp
  · next pol fact hs =>
    cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · split
      · next hbf =>
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · have hh := hΓ x v hx; rw [hs] at hh
          exact hh key fs hbf hv
        · exact hp f hf
      · exact hp
    · split
      · next hbt =>
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · have hh := hΓ x v hx; rw [hs] at hh
          exact hh key fs hbt hv
        · exact hp f hf
      · exact hp
  · exact hp

/-! ## Measures -/

/-- The measure a rule decreases at every recursive site. -/
noncomputable def Rule.measure : Rule → List Val → Nat
  | .struct d, vs =>
    match vs[d]? with
    | some v => sizeOf v
    | none => 0
  | .upto d b, vs =>
    match vs[d]?, vs[b]? with
    | some (.lit (.nat a)), some (.lit (.nat n)) => n - a
    | _, _ => 0
  | .uptoSize d q, vs =>
    match vs[d]?, vs[q]? with
    | some (.lit (.nat a)), some v =>
      match v.asArr with
      | some xs => xs.length - a
      | none => 0
    | _, _ => 0

noncomputable def mes : Option Rule → List Val → Nat
  | some r, vs => r.measure vs
  | none, _ => 0

theorem argSym_holds {σ : List Lvl} {Γ : AEnv} {ρ : Env} (hΓ : EnvOk P σ Γ ρ) {as : List Arg}
    {vs : List Val} (hvs : evalArgs ρ as = some vs) {d : Nat} {s : Sym}
    (h : argSym Γ as d = s) (hs : s ≠ .top) : ∃ v, vs[d]? = some v ∧ s.Holds P σ v := by
  unfold argSym at h
  cases ha : as[d]? with
  | none => rw [ha] at h; exact absurd h.symm hs
  | some a =>
    rw [ha] at h
    cases a with
    | var y =>
      have hv := evalArgs_getElem? hvs ha
      have hd : d < vs.length := by
        rw [evalArgs_length ρ hvs]
        rcases Nat.lt_or_ge d as.length with hl | hl
        · exact hl
        · rw [List.getElem?_eq_none hl] at ha; cases ha
      obtain ⟨u, hu⟩ : ∃ u, vs[d]? = some u := ⟨vs[d], List.getElem?_eq_getElem hd⟩
      rw [hu] at hv
      simp only [Arg.eval] at hv
      exact ⟨u, hu, by rw [← h]; exact hΓ y u hv.symm⟩
    | lit _ => exact absurd h.symm hs
    | erased => exact absurd h.symm hs

theorem pv_of_lvl {σ : List Lvl} {ℓ : Nat} {l : Lvl} (hl : σ[ℓ]? = some l) (hok : l.Ok)
    {d : Nat} {x : Var} (hx : l.params[d]? = some x) : pv σ ℓ x = l.args[d]? := by
  unfold pv
  rw [hl]
  exact hok.2 d x hx

private theorem ceilDiv_pos {n d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    1 ≤ (n + d - 1) / d :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

private theorem ceilDiv_lt {n d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (n + d - 1) / d < n := by
  apply Nat.div_lt_of_lt_mul
  have h1 : 1 * 1 ≤ (n - 1) * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : n * d = (n - 1) * (d - 1) + n + d - 1 := by
    have : (n - 1) * (d - 1) + (n - 1) + (d - 1) + 1 = n * d := by
      calc (n - 1) * (d - 1) + (n - 1) + (d - 1) + 1
          = (n - 1) * (d - 1 + 1) + d := by rw [Nat.mul_add, Nat.mul_one]; omega
        _ = (n - 1) * d + d := by rw [Nat.sub_add_cancel (by omega)]
        _ = (n - 1 + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
        _ = n * d := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [Nat.mul_comm] at h2
  omega

private theorem hasMulCeilFor_sound {σ : List Lvl} {pf : List Lt} (hp : PathOk σ pf)
    {ℓ : Nat} {x : Var} {d : Nat} (h : hasMulCeilFor ℓ x d pf = true) :
    ∃ c n, 2 ≤ c ∧ pv σ ℓ x = some (.lit (.nat n)) ∧ c * ((n + d - 1) / d) < n := by
  induction pf with
  | nil => cases h
  | cons f rest ih =>
    cases f with
    | lt _ _ _ => exact ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) (by simpa [hasMulCeilFor] using h)
    | ge2 _ _ => exact ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) (by simpa [hasMulCeilFor] using h)
    | mulCeilLt ℓ' x' c d' =>
      simp only [hasMulCeilFor, Bool.or_eq_true] at h
      rcases h with hh | hh
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
        obtain ⟨⟨⟨rfl, rfl⟩, hc⟩, rfl⟩ := hh
        obtain ⟨_, n, hpn, hlt⟩ := hp (.mulCeilLt ℓ' x' c d') (by simp)
        exact ⟨c, n, hc, hpn, hlt⟩
      · exact ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)) hh

private theorem structSymOk_lt {σ : List Lvl} {pf : List Lt} (hp : PathOk σ pf)
    {ℓ : Nat} {x : Var} {v v₀ : Val} (h0 : pv σ ℓ x = some v₀) {s : Sym}
    (hs : s.Holds P σ v) (hok : structSymOk ℓ x pf s = true) : sizeOf v < sizeOf v₀ := by
  cases s with
  | below ℓ' x' =>
    simp only [structSymOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    obtain ⟨w, hw, hlt⟩ := hs
    rw [h0] at hw; cases hw; exact hlt
  | below2 ℓ' x' =>
    simp only [structSymOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    obtain ⟨w, hw, hlt⟩ := hs
    rw [h0] at hw; cases hw; omega
  | natCeilDiv ℓ' x' d =>
    simp only [structSymOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem] at hok
    obtain ⟨⟨⟨rfl, rfl⟩, hd⟩, hge⟩ := hok
    obtain ⟨n, hpn, hn2⟩ := hp _ hge
    obtain ⟨_, n', hpn', rfl⟩ := hs
    rw [h0] at hpn hpn'; cases hpn; cases hpn'
    rw [sizeOf_nat_lit, sizeOf_nat_lit]
    have := ceilDiv_lt hn2 hd
    omega
  | natCeilDivP1 ℓ' x' d =>
    simp only [structSymOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hd⟩, hge⟩, hm⟩ := hok
    obtain ⟨n, hpn, hn2⟩ := hp _ hge
    obtain ⟨c, n2, hc, hpn2, hclt⟩ := hasMulCeilFor_sound hp hm
    obtain ⟨_, n', hpn', rfl⟩ := hs
    rw [h0] at hpn hpn2 hpn'; cases hpn; cases hpn2; cases hpn'
    rw [sizeOf_nat_lit, sizeOf_nat_lit]
    have hk1 := ceilDiv_pos hn2 hd
    have h2k : 2 * ((n + d - 1) / d) ≤ c * ((n + d - 1) / d) := Nat.mul_le_mul_right _ hc
    omega
  | natSubCeil ℓ' x' c d =>
    simp only [structSymOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hc⟩, hd⟩, hge⟩ := hok
    obtain ⟨n, hpn, hn2⟩ := hp _ hge
    obtain ⟨_, _, n', hpn', rfl⟩ := hs
    rw [h0] at hpn hpn'; cases hpn; cases hpn'
    rw [sizeOf_nat_lit, sizeOf_nat_lit]
    have hk1 := ceilDiv_pos hn2 hd
    have hck : 1 ≤ c * ((n + d - 1) / d) := Nat.mul_le_mul hc hk1
    omega
  | _ => simp [structSymOk] at hok

private theorem succSymOk_holds {σ : List Lvl} {ℓ : Nat} {x : Var} {a : Nat} {v : Val}
    (ha : pv σ ℓ x = some (.lit (.nat a))) {s : Sym} (hs : s.Holds P σ v)
    (hok : succSymOk ℓ x s = true) : ∃ k, 1 ≤ k ∧ v = .lit (.nat (a + k)) := by
  cases s with
  | val t =>
    cases t with
    | succ ℓ' x' =>
      simp only [succSymOk, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      simp only [Sym.Holds, STerm.den, ha, Option.some.injEq] at hs
      exact ⟨1, Nat.le_refl 1, hs.symm⟩
    | add ℓ' x' k =>
      simp only [succSymOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      obtain ⟨⟨rfl, rfl⟩, hk⟩ := hok
      simp only [Sym.Holds, STerm.den, ha, Option.some.injEq] at hs
      exact ⟨k, hk, hs.symm⟩
    | _ => simp [succSymOk] at hok
  | _ => simp [succSymOk] at hok

/-- **A recursive site decreases the rule's measure.** -/
theorem ruleOk_lt {σ : List Lvl} {Γ : AEnv} {ρ : Env} {pf : List Lt} (hΓ : EnvOk P σ Γ ρ)
    (hp : PathOk σ pf) {ℓ : Nat} {l : Lvl} (hl : σ[ℓ]? = some l) (hok : l.Ok) {as : List Arg}
    {vs : List Val} (hvs : evalArgs ρ as = some vs) :
    ∀ {r : Rule}, ruleOk ℓ l.params Γ pf as r = true → r.measure vs < r.measure l.args
  | .struct d, hr => by
    simp only [ruleOk] at hr
    split at hr
    · next x hx =>
      have hsne : argSym Γ as d ≠ .top := fun h => by rw [h] at hr; cases hr
      obtain ⟨v, hv, hs⟩ := argSym_holds P hΓ hvs rfl hsne
      have hpv := pv_of_lvl hl hok hx
      cases harg : l.args[d]? with
      | none =>
        rw [harg] at hpv
        cases hsx : argSym Γ as d <;> rw [hsx] at hr hs <;> simp [structSymOk] at hr
        · obtain ⟨rfl, rfl⟩ := hr; obtain ⟨w, hw, _⟩ := hs; rw [hpv] at hw; cases hw
        · obtain ⟨rfl, rfl⟩ := hr; obtain ⟨w, hw, _⟩ := hs; rw [hpv] at hw; cases hw
        · obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hr; obtain ⟨_, n, hw, _⟩ := hs; rw [hpv] at hw; cases hw
        · obtain ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩ := hr; obtain ⟨_, n, hw, _⟩ := hs; rw [hpv] at hw; cases hw
        · obtain ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩ := hr; obtain ⟨_, _, n, hw, _⟩ := hs; rw [hpv] at hw; cases hw
      | some v₀ =>
        rw [harg] at hpv
        simp only [Rule.measure, hv, harg]
        exact structSymOk_lt P hp hpv hs hr
    · cases hr
  | .upto d b, hr => by
    simp only [ruleOk] at hr
    split at hr
    · next x xb hx hxb =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
      obtain ⟨⟨hsd, hsb⟩, hpf⟩ := hr
      have hsdne : argSym Γ as d ≠ .top := fun h => by rw [h] at hsd; cases hsd
      obtain ⟨v, hv, hvs'⟩ := argSym_holds P hΓ hvs rfl hsdne
      obtain ⟨w, hw, hws⟩ := argSym_holds P hΓ hvs hsb (by simp)
      obtain ⟨a, n, ha, hn, han⟩ := hp _ hpf
      obtain ⟨k, hk, rfl⟩ := succSymOk_holds P ha hvs' hsd
      simp only [Sym.Holds, STerm.den] at hws hn
      rw [hws] at hn
      cases hn
      rw [pv_of_lvl hl hok hx] at ha
      rw [pv_of_lvl hl hok hxb] at hws
      simp only [Rule.measure, hv, hw, ha, hws]
      omega
    · cases hr
  | .uptoSize d q, hr => by
    simp only [ruleOk] at hr
    split at hr
    · next x xq hx hxq =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
      obtain ⟨⟨hsd, hsq⟩, hpf⟩ := hr
      have hsdne : argSym Γ as d ≠ .top := fun h => by rw [h] at hsd; cases hsd
      obtain ⟨v, hv, hvs'⟩ := argSym_holds P hΓ hvs rfl hsdne
      obtain ⟨w, hw, hws⟩ := argSym_holds P hΓ hvs hsq (by simp)
      obtain ⟨a, n, ha, hn, han⟩ := hp _ hpf
      obtain ⟨k, hk, rfl⟩ := succSymOk_holds P ha hvs' hsd
      simp only [Sym.Holds, STerm.den] at hws hn
      rw [hws] at hn
      cases hxs : w.asArr with
      | none => simp [hxs] at hn
      | some xs =>
        simp only [hxs, Option.map_some, Option.some.injEq, Val.lit.injEq, Lam.Lit.nat.injEq] at hn
        subst hn
        rw [pv_of_lvl hl hok hx] at ha
        rw [pv_of_lvl hl hok hxq] at hws
        simp only [Rule.measure, hv, hw, ha, hws, hxs]
        omega
    · cases hr

theorem siteOk_lt {σ : List Lvl} {Γ : AEnv} {ρ : Env} {pf : List Lt} (hΓ : EnvOk P σ Γ ρ)
    (hp : PathOk σ pf) {ℓ : Nat} {l : Lvl} (hl : σ[ℓ]? = some l) (hok : l.Ok) {as : List Arg}
    {vs : List Val} (hvs : evalArgs ρ as = some vs) {r : Option Rule}
    (h : siteOk ℓ l.params r Γ pf as = true) : mes r vs < mes r l.args := by
  cases r with
  | none => cases h
  | some r => exact ruleOk_lt P hΓ hp hl hok hvs h

/-! ## Ending computations -/

theorem ends_of {r : Nat → Result Val} (h : ∀ k, r k ≠ .timeout) : Ends r := ⟨0, h 0⟩

theorem ends_congr {r r' : Nat → Result Val} (h : ∀ k, r k = r' k) (h' : Ends r') : Ends r :=
  let ⟨k, hk⟩ := h'
  ⟨k, by rw [h]; exact hk⟩

theorem ends_later {f : Nat → Result Val} (h : Ends f) : Ends fun k => later k f :=
  let ⟨k, hk⟩ := h
  ⟨k + 1, by simpa using hk⟩

theorem ends_ofOption_bind {α : Type} (o : Option α) {f : α → Nat → Result Val}
    (h : ∀ a, o = some a → Ends (f a)) : Ends fun k => (Result.ofOption o).bind fun a => f a k := by
  cases o with
  | none => exact ends_of fun _ => by simp [Result.ofOption, Result.bind]
  | some a => exact h a rfl

theorem ends_bind {r : Nat → Result Val} {f : Val → Nat → Result Val} (hr : ClockMono r)
    (hf : ∀ v, ClockMono (f v)) (h₁ : Ends r) (h₂ : ∀ v k, r k = .ok v → Ends (f v)) :
    Ends fun k => (r k).bind fun v => f v k := by
  obtain ⟨k₁, hk₁⟩ := h₁
  cases hres : r k₁ with
  | ok v =>
    obtain ⟨k₂, hk₂⟩ := h₂ v k₁ hres
    refine ⟨max k₁ k₂, ?_⟩
    have e₁ : r (max k₁ k₂) = .ok v := hr.ok (Nat.le_max_left _ _) hres
    have e₂ : f v (max k₁ k₂) = f v k₂ := hf v (Nat.le_max_right _ _) hk₂
    simp only [e₁, Result.bind, e₂]
    exact hk₂
  | timeout => exact absurd hres hk₁
  | resource e => exact ⟨k₁, by simp [hres, Result.bind]⟩
  | trap => exact ⟨k₁, by simp [hres, Result.bind]⟩
  | stuck => exact ⟨k₁, by simp [hres, Result.bind]⟩

theorem wf_ind {α : Type} (μ : α → Nat) {Q : α → Prop}
    (h : ∀ a, (∀ b, μ b < μ a → Q b) → Q a) (a : α) : Q a := by
  have : ∀ n, ∀ a, μ a < n → Q a := by
    intro n
    induction n with
    | zero => intro a ha; exact absurd ha (Nat.not_lt_zero _)
    | succ n ih => intro a ha; exact h a fun b hb => ih b (by omega)
  exact this _ a (Nat.lt_succ_self _)

/-! ## The join stack -/

/-- Whether a list of jump arguments satisfies a non-recursive entry's optional boolean guard. -/
def GuardSat (σ : List Lvl) (g : Option (Nat × Bool × Lt)) (vs : List Val) : Prop :=
  match g with
  | none => True
  | some (i, pol, f) =>
    ∀ v k fs, vs[i]? = some v → (if pol then P.known.boolTrue else P.known.boolFalse) = some k →
      v.asCtor P.known = some (k, fs) → f.Holds σ

/-- What a jump to an entry may rely on: a charged entry ends on arguments of smaller measure
than its level's, an uncharged one on arguments satisfying its optional boolean guard under any
future extension of `σ`. -/
def EntryOk (σ : List Lvl) (a : AEntry) (e : JEntry) (rest : List JEntry) : Prop :=
  (a.charged = true → ∃ l, σ[a.lvl]? = some l ∧ l.params = a.params ∧ l.Ok ∧
      ∀ vs, mes a.rule vs < mes a.rule l.args → Ends fun k => jumpTo P k e rest vs) ∧
    (a.charged = false → ∀ τ vs, GuardSat P (σ ++ τ) a.guard vs → Ends fun k => jumpTo P k e rest vs)

def StackOk (σ : List Lvl) : List AEntry → List JEntry → Prop
  | [], [] => True
  | a :: AJ, e :: J => a.id = e.id ∧ EntryOk P σ a e J ∧ StackOk σ AJ J
  | _, _ => False

private theorem pv_of_append {σ : List Lvl} {τ : List Lvl} {ℓ : Nat} {x : Var}
    (hℓ : ℓ < σ.length) : pv (σ ++ τ) ℓ x = pv σ ℓ x := by
  unfold pv
  rw [List.getElem?_append_left hℓ]

private theorem STerm.den_of_append {σ τ : List Lvl} :
    ∀ {t : STerm}, t.lvlBelow σ.length = true → t.den (σ ++ τ) = t.den σ
  | .param ℓ x, h => pv_of_append (of_decide_eq_true h)
  | .succ ℓ x, h => by simp only [STerm.den, pv_of_append (of_decide_eq_true h)]
  | .add ℓ x _, h => by simp only [STerm.den, pv_of_append (of_decide_eq_true h)]
  | .size ℓ x, h => by simp only [STerm.den, pv_of_append (of_decide_eq_true h)]

private theorem Lt.Holds.of_append {σ τ : List Lvl} :
    ∀ {f : Lt}, f.lvlBelow σ.length = true → f.Holds (σ ++ τ) → f.Holds σ
  | .lt ℓ x b, hb, h => by
    simp only [Lt.lvlBelow, Bool.and_eq_true, decide_eq_true_eq] at hb
    simpa only [Lt.Holds, pv_of_append hb.1, STerm.den_of_append hb.2] using h
  | .ge2 ℓ x, hb, h => by
    simp only [Lt.lvlBelow, decide_eq_true_eq] at hb
    simpa only [Lt.Holds, pv_of_append hb] using h
  | .mulCeilLt ℓ x c d, hb, h => by
    simp only [Lt.lvlBelow, decide_eq_true_eq] at hb
    simpa only [Lt.Holds, pv_of_append hb] using h

private theorem GuardSat.of_append {σ τ : List Lvl} {g : Option (Nat × Bool × Lt)} {vs : List Val}
    (hb : ∀ i pol f, g = some (i, pol, f) → f.lvlBelow σ.length = true)
    (h : GuardSat P (σ ++ τ) g vs) : GuardSat P σ g vs := by
  cases g with
  | none => trivial
  | some p =>
    obtain ⟨i, pol, f⟩ := p
    exact fun v k fs hv hkt hvc => Lt.Holds.of_append (hb i pol f rfl) (h v k fs hv hkt hvc)

theorem EntryOk.append {σ : List Lvl} {a : AEntry} {e : JEntry} {rest : List JEntry}
    (τ : List Lvl) (h : EntryOk P σ a e rest) : EntryOk P (σ ++ τ) a e rest := by
  refine ⟨fun hc => ?_, fun hnc τ' vs hgs => ?_⟩
  · obtain ⟨l, hl, h₁, h₂, h₃⟩ := h.1 hc
    exact ⟨l, getElem?_append_of_some τ hl, h₁, h₂, h₃⟩
  · exact h.2 hnc (τ ++ τ') vs (by rwa [← List.append_assoc])

private theorem guardOk_sound {σ : List Lvl} {Γ : AEnv} {ρ : Env} {pf : List Lt}
    (hΓ : EnvOk P σ Γ ρ) (hp : PathOk σ pf) {as : List Arg} {vs : List Val}
    (hvs : evalArgs ρ as = some vs) {g : Option (Nat × Bool × Lt)}
    (hg : guardOk P.known Γ pf as g = true) : GuardSat P σ g vs := by
  cases g with
  | none => trivial
  | some p =>
    obtain ⟨i, pol, f⟩ := p
    simp only [guardOk, Bool.or_eq_true, List.contains_iff_mem] at hg
    intro v k fs hv hkt hvc
    rcases hg with hf | hsym
    · exact hp f hf
    · cases hs : argSym Γ as i with
      | boolConst b =>
        simp only [hs, symImpliesFact, beq_iff_eq] at hsym
        subst hsym
        obtain ⟨u, hu, hholds⟩ := argSym_holds P hΓ hvs hs (by simp)
        rw [hv] at hu; cases hu
        cases pol <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Sym.Holds] at hkt hholds <;> exact absurd hvc (hholds k fs hkt)
      | boolImpl p' f' =>
        simp only [hs, symImpliesFact, Bool.and_eq_true, beq_iff_eq] at hsym
        obtain ⟨rfl, rfl⟩ := hsym
        obtain ⟨u, hu, hholds⟩ := argSym_holds P hΓ hvs hs (by simp)
        rw [hv] at hu; cases hu
        exact hholds k fs hkt hvc
      | bltMulCeil ℓ x c d =>
        simp only [hs, symImpliesFact, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          bne_iff_ne] at hsym
        obtain ⟨⟨⟨rfl, rfl⟩, hd⟩, hne⟩ := hsym
        obtain ⟨u, hu, hholds⟩ := argSym_holds P hΓ hvs hs (by simp)
        rw [hv] at hu; cases hu
        obtain ⟨hd', a, h₁, h₂⟩ := hholds
        simp only [↓reduceIte] at hkt
        have hbf : P.known.boolFalse ≠ some k := fun hf => hne (hkt.trans hf.symm)
        have hb := boolVal_false_of_asCtor P hkt hbf h₂ hvc
        exact ⟨hd', a, h₁, of_decide_eq_true hb⟩
      | bltConst ℓ x c =>
        simp only [hs, symImpliesFact, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          bne_iff_ne] at hsym
        obtain ⟨⟨⟨hnpol, rfl⟩, hc⟩, hne⟩ := hsym
        cases pol <;> simp at hnpol
        obtain ⟨u, hu, hholds⟩ := argSym_holds P hΓ hvs hs (by simp)
        rw [hv] at hu; cases hu
        obtain ⟨a, h₁, h₂⟩ := hholds
        simp only [Bool.false_eq_true, ↓reduceIte] at hkt
        have hbt : P.known.boolTrue ≠ some k := fun ht => hne (ht.trans hkt.symm)
        have hb := boolVal_true_of_asCtor P hkt hbt h₂ hvc
        have hab := of_decide_eq_false hb
        exact ⟨a, h₁, by omega⟩
      | _ => simp [hs, symImpliesFact] at hsym

private theorem envOk_bindGuard {σ : List Lvl} {Γ : AEnv} {ρ : Env} (hΓ : EnvOk P σ Γ ρ)
    {ps : List Var} {vs : List Val} (hl : vs.length = ps.length) (hnd : ps.Nodup)
    {g : Option (Nat × Bool × Lt)} (hgs : GuardSat P σ g vs) :
    EnvOk P σ (bindGuard Γ ps g) (bindAll ρ ps vs) := by
  cases g with
  | none => exact hΓ.killAll P ps vs
  | some q =>
    obtain ⟨i, pol, f⟩ := q
    simp only [bindGuard]
    cases hp : ps[i]? with
    | none => exact hΓ.killAll P ps vs
    | some p =>
      intro x v hx
      by_cases hxp : x = p
      · subst hxp
        rw [symOf_insert]
        simp only [↓reduceIte]
        have hget := bindAll_get_mem (ρ := ρ) hnd hl.symm hp
        rw [hx] at hget
        intro k fs hkt hvc
        exact hgs v k fs hget.symm hkt hvc
      · rw [symOf_insert]
        simp only [hxp, ↓reduceIte]
        exact hΓ.killAll P ps vs x v hx

theorem StackOk.append {σ : List Lvl} (τ : List Lvl) :
    ∀ {AJ : List AEntry} {J : List JEntry}, StackOk P σ AJ J → StackOk P (σ ++ τ) AJ J
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂.append P τ, StackOk.append τ h₃⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem StackOk.lookup {σ : List Lvl} (j : JoinId) :
    ∀ {AJ : List AEntry} {J : List JEntry}, StackOk P σ AJ J →
      (alookup j AJ = none → lookupJ j J = none) ∧
      (∀ a, alookup j AJ = some a → ∃ e rest, lookupJ j J = some (e, rest) ∧ EntryOk P σ a e rest)
  | [], [], _ => ⟨fun _ => rfl, fun _ h => by simp [alookup] at h⟩
  | a :: AJ, e :: J, ⟨hid, he, hs⟩ => by
    have ih := StackOk.lookup j hs
    simp only [alookup, lookupJ, ← hid]
    by_cases hj : a.id = j
    · simp only [hj, ↓reduceIte, reduceCtorEq, false_implies, Option.some.injEq, true_and]
      intro a' ha'
      subst ha'
      exact ⟨e, J, rfl, he⟩
    · simp only [hj, ↓reduceIte]
      exact ih
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- A jump to the charged copy of a recursive entry at clock `k + 1` is the jump to the entry
at clock `k`. -/
theorem jumpTo_charge (k : Nat) (e : JEntry) (he : e.isRec = true) (rest : List JEntry)
    (vs : List Val) :
    jumpTo P (k + 1) { e with charged := true } rest vs = jumpTo P k { e with charged := false } rest vs := by
  unfold jumpTo JEntry.after
  simp [he]

/-! ## Accepted code ends -/

theorem walkAlts_mem {C : Ctx} {lvl : Nat} {Γ : AEnv} {pf : List Lt} {AJ : List AEntry}
    {x : Var} {key : Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, walkAlts C lvl Γ pf AJ x alts = [] → Alt.mk key b ∈ alts →
      walk C lvl Γ (armPath C.known Γ x key pf) AJ b = []
  | [], _, hm => by simp at hm
  | .mk key' b' :: rest, hw, hm => by
    simp only [walkAlts, List.append_eq_nil_iff] at hw
    simp only [List.mem_cons, Alt.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact hw.1
    · exact walkAlts_mem hw.2 hm

theorem size_mem {key : Key.CtorKey} {b : Code} :
    ∀ {alts : List Alt}, Alt.mk key b ∈ alts → b.size ≤ Code.altsSize alts
  | [], hm => by simp at hm
  | .mk key' b' :: rest, hm => by
    simp only [List.mem_cons, Alt.mk.injEq] at hm
    simp only [Code.altsSize]
    rcases hm with ⟨rfl, rfl⟩ | hm
    · omega
    · have := size_mem hm; omega

theorem alts_ends {ρ : Env} {J : List JEntry} {key : Key.CtorKey} {d : Option Code}
    (hd : ∀ c, d = some c → Ends fun k => eval P k ρ J c) :
    ∀ {alts : List Alt}, (∀ b, Alt.mk key b ∈ alts → Ends fun k => eval P k ρ J b) →
      Ends fun k => evalAlts P k ρ J key alts d
  | [], _ => by
    cases d with
    | none => exact ends_of fun k => by rw [evalAlts_nil]; simp
    | some c => exact ends_congr (fun k => by rw [evalAlts_nil]) (hd c rfl)
  | .mk key' b :: rest, h => by
    by_cases hk : key' = key
    · subst hk
      exact ends_congr (fun k => by rw [evalAlts_cons]; simp) (h b (by simp))
    · refine ends_congr (r' := fun k => evalAlts P k ρ J key rest d)
        (fun k => by simp only [evalAlts_cons, hk, ↓reduceIte]) ?_
      exact alts_ends hd fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

section Walk

variable (C : Ctx) (hK : C.known = P.known) (l₀ : Lvl) (hl₀ : l₀.params = C.params)
  (hok₀ : l₀.Ok)
  (hself : ∀ vs, mes (C.cert.fnRule.get? C.self) vs < mes (C.cert.fnRule.get? C.self) l₀.args →
    Ends fun k => evalCall P k C.self vs)
  (hcalls : ∀ g, C.lib.contains g = true → C.cert.rankOf g < C.cert.rankOf C.self →
    ∀ vs, Ends fun k => evalCall P k g vs)

include hl₀ hok₀ hself hcalls in
theorem call_ends {σ : List Lvl} {Γ : AEnv} {ρ : Env} {pf : List Lt} (hΓ : EnvOk P σ Γ ρ)
    (hp : PathOk σ pf) (h0 : σ[0]? = some l₀) {g : FunId} {as : List Arg} {vs : List Val}
    (hc : C.callFails Γ pf g as = []) (hvs : evalArgs ρ as = some vs) :
    Ends fun k => evalCall P k g vs := by
  unfold Ctx.callFails at hc
  split at hc
  · next hg =>
    subst hg
    split at hc
    · next hs =>
      rw [← hl₀] at hs
      exact hself vs (siteOk_lt P hΓ hp h0 hok₀ hvs hs)
    · cases hc
  · split at hc
    · next hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      exact hcalls g hl.1 hl.2 vs
    · cases hc

include hK hl₀ hok₀ hself hcalls in
/-- **Accepted code ends** under the walk's invariant. -/
theorem walk_ends : ∀ (n : Nat) (c : Code), c.size ≤ n → ∀ (lvl : Nat) (σ : List Lvl) (Γ : AEnv)
    (pf : List Lt) (AJ : List AEntry) (ρ : Env) (J : List JEntry), σ[0]? = some l₀ →
    σ.length = lvl → walk C lvl Γ pf AJ c = [] → EnvOk P σ Γ ρ → PathOk σ pf →
    StackOk P σ AJ J → Ends fun k => eval P k ρ J c := by
  intro n
  induction n with
  | zero => intro c hc; exact absurd hc (Nat.not_le.mpr (Code.size_pos c))
  | succ n ih =>
    intro c hc lvl σ Γ pf AJ ρ J h0 hlen hw hΓ hp hJ
    cases c with
    | bind x r c' =>
      simp only [walk, List.append_eq_nil_iff] at hw
      have hc' : c'.size ≤ n := by simp only [Code.size] at hc; omega
      by_cases hcall : ∃ g as, r = .call g as
      · obtain ⟨g, as, rfl⟩ := hcall
        refine ends_congr (fun k => eval_bindCall P k ρ J x g as c') ?_
        refine ends_ofOption_bind _ fun vs hvs => ?_
        refine ends_bind (evalCall_mono P g vs) (fun v => eval_mono P _ J c')
          (call_ends P C l₀ hl₀ hok₀ hself hcalls hΓ hp h0 hw.1 hvs) fun v _ _ => ?_
        exact ih c' hc' lvl σ _ pf AJ _ J h0 hlen hw.2 (hΓ.insert P x (s := .top) trivial) hp hJ
      · have hr : ∀ f as, r ≠ .call f as := fun f as he => hcall ⟨f, as, he⟩
        refine ends_congr (fun k => eval_bindRhs P k ρ J x r c' hr) ?_
        cases hv : evalRhs P ρ r with
        | ok v =>
          refine ends_congr (r' := fun k => eval P k (ρ.insert x v) J c')
            (fun k => by simp only [Result.bind]) ?_
          exact ih c' hc' lvl σ _ pf AJ _ J h0 hlen hw.2
            (hΓ.insert P x (hK ▸ absRhs_holds P hΓ hv)) hp hJ
        | timeout => exact absurd hv (evalRhs_ne_timeout P ρ r)
        | resource e => exact ends_of fun _ => by simp [Result.bind]
        | trap => exact ends_of fun _ => by simp [Result.bind]
        | stuck => exact ends_of fun _ => by simp [Result.bind]
    | jp j ps r b c' =>
      have hb : b.size ≤ n := by simp only [Code.size] at hc; omega
      have hc' : c'.size ≤ n := by simp only [Code.size] at hc; omega
      refine ends_congr (fun k => eval_jp P k ρ J j ps r b c') ?_
      cases r with
      | false =>
        simp only [walk, Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at hw
        refine ih c' hc' lvl σ Γ pf _ ρ _ h0 hlen hw.2 hΓ hp ⟨rfl, ⟨nofun, fun _ τ vs hgs => ?_⟩, hJ⟩
        by_cases hl : vs.length = ps.length
        · refine ends_congr (r' := fun k => eval P k (bindAll ρ ps vs) J b)
            (fun k => by unfold jumpTo JEntry.after; simp [hl]) ?_
          by_cases hnd : ps.Nodup
          · simp only [hnd, ↓reduceIte] at hw hgs ⊢
            cases hcg : C.cert.jpGuardOf C.self j with
            | none =>
              simp only [hcg] at hw hgs
              exact ih b hb lvl σ _ pf AJ _ J h0 hlen hw.1 (hΓ.killAll P ps vs) hp hJ
            | some q =>
              obtain ⟨gi, gp, gf⟩ := q
              by_cases hlb : gf.lvlBelow lvl = true
              · simp only [hcg, hlb, ↓reduceIte] at hw hgs
                have hgs' : GuardSat P σ (some (gi, gp, gf)) vs :=
                  GuardSat.of_append P (fun _ _ _ heq => by cases heq; rwa [hlen]) hgs
                exact ih b hb lvl σ _ pf AJ _ J h0 hlen hw.1
                  (envOk_bindGuard P hΓ hl hnd hgs') hp hJ
              · simp only [hcg, hlb, Bool.false_eq_true, ↓reduceIte] at hw hgs
                exact ih b hb lvl σ _ pf AJ _ J h0 hlen hw.1 (hΓ.killAll P ps vs) hp hJ
          · simp only [hnd, ↓reduceIte] at hw hgs ⊢
            exact ih b hb lvl σ _ pf AJ _ J h0 hlen hw.1 (hΓ.killAll P ps vs) hp hJ
        · exact ends_of fun k => by unfold jumpTo; simp [hl]
      | true =>
        simp only [walk, ↓reduceIte, List.append_eq_nil_iff] at hw
        obtain ⟨⟨hnd, hwb⟩, hwk⟩ := hw
        have hnd : ps.Nodup := by
          by_cases h : ps.Nodup
          · exact h
          · simp [h] at hnd
        let R := C.cert.jpRuleOf C.self j
        let ue : JEntry := { id := j, charged := false, env := ρ, params := ps, body := b, isRec := true }
        have key : ∀ vs, Ends fun k => jumpTo P k ue J vs := by
          refine wf_ind (mes R) fun vs IH => ?_
          by_cases hl : vs.length = ps.length
          · let l : Lvl := ⟨ps, vs, bindAll ρ ps vs⟩
            have hσl : (σ ++ [l])[lvl]? = some l := by
              rw [← hlen, List.getElem?_append_right (Nat.le_refl _)]; simp
            have hlok : l.Ok := ⟨hnd, fun d x hx => bindAll_get_mem hnd hl.symm hx⟩
            refine ends_congr
              (r' := fun k => eval P k (bindAll ρ ps vs) ({ ue with charged := true } :: J) b)
              (fun k => by unfold jumpTo JEntry.after; simp [hl, ue]) ?_
            refine ih b hb (lvl + 1) (σ ++ [l]) _ pf _ _ ({ ue with charged := true } :: J)
              (getElem?_append_of_some _ h0) (by simp [hlen]) hwb ?_ (hp.append [l]) ?_
            · intro x v hx
              rw [symOf_bindSyms]
              by_cases hxp : x ∈ ps
              · simp only [hxp, ↓reduceIte, Sym.Holds, STerm.den, pv, hσl, Option.bind_some]
                exact hx
              · simp only [hxp, ↓reduceIte]
                rw [bindAll_get_notin hxp] at hx
                exact (hΓ x v hx).append P [l]
            · refine ⟨rfl, ⟨fun _ => ⟨l, hσl, rfl, hlok, fun vs' hlt => ?_⟩, nofun⟩,
                hJ.append P [l]⟩
              obtain ⟨k, hk⟩ := IH vs' hlt
              refine ⟨k + 1, ?_⟩
              show jumpTo P (k + 1) { ue with charged := true } J vs' ≠ .timeout
              rw [jumpTo_charge P k ue rfl]
              exact hk
          · exact ends_of fun k => by unfold jumpTo; simp [ue, hl]
        exact ih c' hc' lvl σ Γ pf _ ρ _ h0 hlen hwk hΓ hp ⟨rfl, ⟨nofun, fun _ _ vs _ => key vs⟩, hJ⟩
    | jmp j as =>
      refine ends_congr (fun k => eval_jmp P k ρ J j as) ?_
      have hl := StackOk.lookup P j hJ
      simp only [walk] at hw
      cases ha : alookup j AJ with
      | none =>
        rw [hl.1 ha]
        exact ends_of fun _ => by simp [Result.ofOption, Result.bind]
      | some a =>
        obtain ⟨e, rest, hlk, he⟩ := hl.2 a ha
        rw [ha] at hw
        rw [hlk]
        refine ends_ofOption_bind _ fun p hpe => ?_
        cases hpe
        refine ends_ofOption_bind _ fun vs hvs => ?_
        cases hc : a.charged with
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw
          split at hw
          · next hg =>
            have hgs : GuardSat P (σ ++ []) a.guard vs := by
              simpa only [List.append_nil] using guardOk_sound P hΓ hp hvs (hK ▸ hg)
            exact he.2 hc [] vs hgs
          · cases hw
        | true =>
          simp only [hc, ↓reduceIte] at hw
          obtain ⟨l, hσ, hpar, hok, hall⟩ := he.1 hc
          split at hw
          · next hs =>
            rw [← hpar] at hs
            exact hall vs (siteOk_lt P hΓ hp hσ hok hvs hs)
          · cases hw
    | case x alts d =>
      simp only [walk, List.append_eq_nil_iff] at hw
      have hsz : Code.altsSize alts + Code.optSize d + 2 ≤ n + 1 := by
        simpa only [Code.size] using hc
      refine ends_congr (fun k => eval_case P k ρ J x alts d) ?_
      refine ends_ofOption_bind _ fun v hx => ?_
      cases hv : v.asCtor P.known with
      | none => exact ends_of fun _ => by simp
      | some p =>
        obtain ⟨key, fs⟩ := p
        refine ends_congr (r' := fun k => evalAlts P k ρ J key alts d) (fun k => rfl) ?_
        refine alts_ends P (fun c' hd => ?_) fun b hb => ?_
        · subst hd
          have : c'.size ≤ n := by simp only [Code.optSize] at hsz; omega
          exact ih c' this lvl σ Γ pf AJ ρ J h0 hlen (by simpa [walkOpt] using hw.2) hΓ hp hJ
        · have hbs := size_mem hb
          have hwb := walkAlts_mem hw.1 hb
          rw [hK] at hwb
          exact ih b (by omega) lvl σ Γ _ AJ ρ J h0 hlen hwb hΓ (hp.arm P hΓ hx hv) hJ
    | ret a => exact ends_of fun k => by rw [eval_ret]; exact ofOption_ne_timeout _
    | trap => exact ends_of fun k => by rw [eval_trap]; simp
    | tcall g as =>
      simp only [walk] at hw
      refine ends_congr (fun k => eval_tcall P k ρ J g as) ?_
      exact ends_ofOption_bind _ fun vs hvs =>
        call_ends P C l₀ hl₀ hok₀ hself hcalls hΓ hp h0 hw hvs

end Walk

/-! ## Every library function ends -/

theorem funFails_nil {lib : List FunId} {cert : Cert} (h : check P lib cert = true) {f : FunId}
    (hf : f ∈ lib) : funFails P lib cert f = [] := by
  unfold check at h
  simpa using List.all_eq_true.mp h f hf

theorem fun_ends {lib : List FunId} {cert : Cert} (h : check P lib cert = true) :
    ∀ n f, f ∈ lib → cert.rankOf f < n → ∀ vs, Ends fun k => evalCall P k f vs := by
  intro n
  induction n with
  | zero => intro f _ hr; exact absurd hr (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf hr
    have hff := funFails_nil P h hf
    unfold funFails at hff
    cases hfd : P.fun? f with
    | none => rw [hfd] at hff; cases hff
    | some fd =>
      rw [hfd] at hff
      simp only [List.append_eq_nil_iff] at hff
      obtain ⟨hnd, hw⟩ := hff
      have hnd : (fd.params.map (·.1)).Nodup := by
        by_cases hx : (fd.params.map (·.1)).Nodup
        · exact hx
        · simp [hx] at hnd
      refine wf_ind (mes (cert.fnRule.get? f)) fun vs IH => ?_
      refine ends_congr (fun k => evalCall_of P k hfd vs) ?_
      by_cases hl : vs.length = fd.params.length
      · let xs := fd.params.map (·.1)
        let l₀ : Lvl := ⟨xs, vs, bindAll .leaf xs vs⟩
        have hxl : xs.length = vs.length := by simp [xs, hl]
        refine ends_congr
          (r' := fun k => later k fun k => eval P k (bindAll .leaf xs vs) [] fd.body)
          (fun k => by simp only [callFun, hl, ↓reduceIte]; rfl) ?_
        refine ends_later ?_
        refine walk_ends P { lib, cert, known := P.known, self := f, params := xs } rfl l₀ rfl
          ⟨hnd, fun d x hx => bindAll_get_mem hnd hxl hx⟩ (fun vs' hlt => IH vs' hlt) ?_
          _ fd.body (Nat.le_refl _) 1 [l₀] _ [] [] _ [] rfl rfl hw ?_
          (fun _ h => by simp at h) trivial
        · intro g hg hrg vs'
          have hrg' : cert.rankOf g < cert.rankOf f := hrg
          exact ih g (by simpa using hg) (by omega) vs'
        · intro x v hx
          rw [symOf_bindSyms]
          by_cases hxp : x ∈ fd.params.map (·.1)
          · simp only [hxp, ↓reduceIte, Sym.Holds, STerm.den, pv, List.getElem?_cons_zero,
              Option.bind_some]
            exact hx
          · rw [bindAll_get_notin hxp] at hx
            cases hx
      · exact ends_of fun k => by simp [callFun, hl]

/-- **Soundness of the descent check**: every function of an accepted library ends at some clock
on every argument list. -/
theorem check_sound {lib : List FunId} {cert : Cert} (h : check P lib cert = true) :
    ∀ g ∈ lib, ∀ args, ∃ k, run P k g args ≠ .timeout :=
  fun g hg args => fun_ends P h _ g hg (Nat.lt_succ_self _) args

/-! ## The slow-path entries -/

/-- `Nat` literals. -/
def lits (ns : List Nat) : List Val := ns.map fun n => .lit (.nat n)

/-- The entry `g` of primitive `op` ends at some clock on every list of `op.arity` literals. -/
def EntryTerminatesFir (F : Program) (op : Lam.Prim) (g : FunId) : Prop :=
  ∀ ns : List Nat, ns.length = op.arity → ∃ k, run F k g (lits ns) ≠ .timeout

/-- Every slow-path entry (`entry`, the `entry` field of `Rt.NatCells.NatSlow`) ends. -/
def SlowTerminatesFir (F : Program) (entry : Lam.Prim → Option FunId) : Prop :=
  ∀ op g, entry op = some g → EntryTerminatesFir F op g

theorem slowTerminates_of_check {F : Program} {lib : List FunId} {cert : Cert}
    {entry : Lam.Prim → Option FunId} (h : check F lib cert = true)
    (hlib : ∀ op g, entry op = some g → g ∈ lib) : SlowTerminatesFir F entry :=
  fun op g he ns _ => check_sound F h g (hlib op g he) (lits ns)

end IxCC.Fir.Descent
