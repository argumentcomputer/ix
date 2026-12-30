import Ix.Cert.MultiStarkSource.Mirrors.LibBase
import Ix.Cert.MultiStark.FieldModel
import Aiur.Generic.Refinement.Obs

set_option autoImplicit false

/-! # The aggregator's Goldilocks field operations

The aggregator's field is Goldilocks itself, so the base operations `Goldilocks::gl_add`,
`gl_sub`, `gl_mul` are single field operations and the cubic extension
`K = Fp[X] / (X^3 - X - 1)` (`Ix.Cert.MultiStark.K`, CertiFRI's `Fp3Model`) is held as the
triple of its coefficients (`egV`). The contracts state each operation against `Fp` and `K`:

* `gl_add_spec`, `gl_sub_spec`, `gl_mul_spec`: the field operation;
* `gl_inverse_spec`: `x⁻¹` (`0` at `0`), from the hinted value `iv` and the two checks
  `x * (x * iv - 1) = 0` and `iv * (x * iv - 1) = 0`: for `x ≠ 0` the first makes
  `x * iv = 1`, for `x = 0` the second makes `iv = 0`;
* `gl_inv_nonzero_spec`: `x ≠ 0` and `x⁻¹`, from the check `x * iv = 1`;
* `eg_add_spec`, `eg_sub_spec`, `eg_mul_spec` (Karatsuba with `X^3 = X + 1`),
  `eg_inverse_spec` (the adjugate scaled by the inverse norm, which is `a⁻¹` in `K`).

Every derivation leaves the heap. The bodies are read through `Pure`: an expression that,
under given locals, every derivation evaluates to a given value without touching the heap. -/

namespace MultiStarkSource.Aggregate.Field

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open Ix.Cert.MultiStark (K)
open Cryptix.CertiFRI.P3 (Fp3Model)

/-- An extension element as a value: its three coefficients. -/
def egV (x : K) : SourceValue F :=
  .tuple [.field (Fp3Model.c0 x), .field (Fp3Model.c1 x), .field (Fp3Model.c2 x)]

/-! ## Pure expressions -/

/-- Every derivation of `e` under `locals` returns `v` and leaves the heap. -/
def Pure (locals : Environment F Nat) (e : Generic.Expr F) (v : SourceValue F) : Prop :=
  ∀ {h r h' : _}, EvalExpr W [] locals e h r h' → r = v ∧ h' = h

theorem Pure.congr {locals : Environment F Nat} {e : Generic.Expr F} {v w : SourceValue F}
    (p : Pure locals e v) (hvw : v = w) : Pure locals e w := hvw ▸ p

theorem pure_var {locals : Environment F Nat} {n : String} {v : SourceValue F}
    (hl : locals.find? (·.1 == n) = some (n, v)) : Pure locals (.var n) v := by
  intro h r h' ev
  obtain ⟨l, rfl⟩ := ev.var_inv
  rw [hl] at l
  obtain ⟨-, hv⟩ := Prod.mk.inj (Option.some.inj l)
  exact ⟨hv.symm, rfl⟩

theorem pure_literal {locals : Environment F Nat} (x : F) :
    Pure locals (.literal x) (.field x) := by
  intro h r h' ev
  exact ev.literal_inv

theorem pure_index {locals : Environment F Nat} {e : Generic.Expr F} {vs : List (SourceValue F)}
    {i : Nat} {v : SourceValue F} (p : Pure locals e (.tuple vs)) (hi : vs[i]? = some v) :
    Pure locals (.index e i) v := by
  intro h r h' ev
  obtain ⟨input, de, hp⟩ := ev.index_inv
  obtain ⟨rfl, rfl⟩ := p de
  have hv : projectValue (.tuple vs : SourceValue F) i = .ok v := by
    simp [projectValue, hi, pure, Except.pure]
  rw [hv] at hp
  exact ⟨(Except.ok.inj hp).symm, rfl⟩

theorem pure_binary {locals : Environment F Nat} {op : BinOp} {e₁ e₂ : Generic.Expr F}
    {a b : F} {v : SourceValue F} (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b))
    (hop : evalBinOp op (.field a : SourceValue F) (.field b) = .ok v) :
    Pure locals (.binary op e₁ e₂) v := by
  intro h r h' ev
  obtain ⟨x, y, m, dx, dy, op'⟩ := ev.binary_inv
  obtain ⟨rfl, rfl⟩ := p₁ dx
  obtain ⟨rfl, rfl⟩ := p₂ dy
  rw [hop] at op'
  exact ⟨(Except.ok.inj op').symm, rfl⟩

/-- A call of a two-argument field operation `nm` whose contract is `op`. -/
theorem pure_call2 {nm : String} {op : F → F → F}
    (spec : ∀ {a b : F} {r : SourceValue F} {h h' : Heap F},
      EvalFn W nm [.field a, .field b] h r h' → r = .field (op a b) ∧ h' = h)
    {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.call nm (some []) [e₁, e₂]) (.field (op a b)) := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p₁ d1
  obtain ⟨v2, vs2, m2, rfl, d2, args2⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := p₂ d2
  obtain ⟨rfl, rfl⟩ := args2.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

theorem pure_array3 {locals : Environment F Nat} {e₀ e₁ e₂ : Generic.Expr F}
    {v₀ v₁ v₂ : SourceValue F} (p₀ : Pure locals e₀ v₀) (p₁ : Pure locals e₁ v₁)
    (p₂ : Pure locals e₂ v₂) : Pure locals (.array [e₀, e₁, e₂]) (.tuple [v₀, v₁, v₂]) := by
  intro h r h' ev
  obtain ⟨ws, wargs, rfl⟩ := ev.array_inv
  obtain ⟨_, _, _, rfl, d0, w0⟩ := wargs.cons_inv
  obtain ⟨rfl, rfl⟩ := p₀ d0
  obtain ⟨_, _, _, rfl, d1, w1⟩ := w0.cons_inv
  obtain ⟨rfl, rfl⟩ := p₁ d1
  obtain ⟨_, _, _, rfl, d2, w2⟩ := w1.cons_inv
  obtain ⟨rfl, rfl⟩ := p₂ d2
  obtain ⟨rfl, rfl⟩ := w2.nil_inv
  exact ⟨rfl, rfl⟩

theorem pure_let {locals : Environment F Nat} {n : String} {e b : Generic.Expr F}
    {v w : SourceValue F} (p : Pure locals e v) (k : Pure ((n, v) :: locals) b w) :
    Pure locals (.letValue (.bind n) e b) w := by
  intro h r h' ev
  obtain ⟨input, middle, bs, de, mt, db⟩ := ev.letValue_inv
  obtain ⟨rfl, rfl⟩ := p de
  rw [matchPattern_bind] at mt
  simp only [Except.ok.injEq, Option.some.injEq] at mt
  subst mt
  exact k db

/-- An index of a local extension element. -/
theorem pure_coeff {locals : Environment F Nat} {n : String} {x : K}
    (hl : locals.find? (·.1 == n) = some (n, egV x)) :
    Pure locals (.index (.var n) 0) (.field x.c0) ∧ Pure locals (.index (.var n) 1) (.field x.c1) ∧
      Pure locals (.index (.var n) 2) (.field x.c2) :=
  ⟨pure_index (pure_var hl) rfl, pure_index (pure_var hl) rfl, pure_index (pure_var hl) rfl⟩

/-! ## Base field -/

theorem gl_add_spec {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_add" [.field a, .field b] h r h') :
    r = .field (a + b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_add.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_add, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_add] at body
  exact pure_binary (pure_var (by simp)) (pure_var (by simp)) rfl body

theorem gl_sub_spec {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_sub" [.field a, .field b] h r h') :
    r = .field (a - b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_sub.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_sub, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_sub] at body
  exact pure_binary (pure_var (by simp)) (pure_var (by simp)) rfl body

theorem gl_mul_spec {a b : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_mul" [.field a, .field b] h r h') :
    r = .field (a * b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_mul.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_mul, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_mul] at body
  exact pure_binary (pure_var (by simp)) (pure_var (by simp)) rfl body

/-- A field value that `evalBinOp .mul` accepts beside a field is a field. -/
theorem mul_field_inv {x : F} {v r : SourceValue F}
    (h : evalBinOp .mul (.field x : SourceValue F) v = .ok r) :
    ∃ y, v = .field y ∧ r = .field (x * y) := by
  cases v with
  | field y => exact ⟨y, rfl, (Except.ok.inj h).symm⟩
  | _ => simp [evalBinOp] at h

/-- **`Goldilocks::gl_inverse(x)`** returns `x⁻¹` (`0` for `x = 0`), whatever the hint. -/
theorem gl_inverse_spec {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_inverse" [.field x] h r h') :
    r = .field x⁻¹ ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_inverse.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_inverse, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_inverse] at body
  obtain ⟨iv, m1, bs1, dh, mt1, d1⟩ := body.letValue_inv
  obtain ⟨inp, c, dk, -, rfl⟩ := dh.hint_inv
  obtain ⟨-, rfl⟩ := dk.var_inv
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  obtain ⟨t, m2, bs2, dt, mt2, d2⟩ := d1.letValue_inv
  obtain ⟨u, one, m3, dmul, done, opsub⟩ := dt.binary_inv
  obtain ⟨xv, ivv, m4, dx, div, opmul⟩ := dmul.binary_inv
  obtain ⟨lx, rfl⟩ := dx.var_inv
  obtain ⟨liv, rfl⟩ := div.var_inv
  simp at lx liv
  subst lx liv
  obtain ⟨rfl, rfl⟩ := done.literal_inv
  obtain ⟨y, hy, rfl⟩ := mul_field_inv opmul
  rw [hy] at d2
  have hsub : t = .field (x * y - 1) := (Except.ok.inj opsub).symm
  subst hsub
  rw [matchPattern_bind] at mt2
  simp only [Except.ok.injEq, Option.some.injEq] at mt2
  subst mt2
  -- `assert_eq!(x * t, 0)`
  obtain ⟨u1, m5, bs3, da1, mt3, d3⟩ := d2.letValue_inv
  obtain ⟨vals1, args1, happ1⟩ := da1.builtin_inv
  obtain ⟨p1, vs1, m6, rfl, dp1, args1'⟩ := args1.cons_inv
  obtain ⟨xa, ta, m7, dxa, dta, op1⟩ := dp1.binary_inv
  obtain ⟨l1, rfl⟩ := dxa.var_inv
  obtain ⟨l2, rfl⟩ := dta.var_inv
  simp at l1 l2
  subst l1 l2
  obtain ⟨z1, vs1', m8, rfl, dz1, args1''⟩ := args1'.cons_inv
  obtain ⟨rfl, rfl⟩ := dz1.literal_inv
  obtain ⟨rfl, rfl⟩ := args1''.nil_inv
  obtain ⟨e1, rfl⟩ := SourceSemantics.Builtin.assertEq_inv happ1
  rw [(Except.ok.inj op1).symm] at e1
  rw [matchPattern_wildcard] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  -- `assert_eq!(iv * t, 0)`
  obtain ⟨u2, m9, bs4, da2, mt4, d4⟩ := d3.letValue_inv
  obtain ⟨vals2, args2, happ2⟩ := da2.builtin_inv
  obtain ⟨p2, vs2, m10, rfl, dp2, args2'⟩ := args2.cons_inv
  obtain ⟨ya, tb, m11, dya, dtb, op2⟩ := dp2.binary_inv
  obtain ⟨l3, rfl⟩ := dya.var_inv
  obtain ⟨l4, rfl⟩ := dtb.var_inv
  simp at l3 l4
  subst l3 l4
  obtain ⟨z2, vs2', m12, rfl, dz2, args2''⟩ := args2'.cons_inv
  obtain ⟨rfl, rfl⟩ := dz2.literal_inv
  obtain ⟨rfl, rfl⟩ := args2''.nil_inv
  obtain ⟨e2, rfl⟩ := SourceSemantics.Builtin.assertEq_inv happ2
  rw [(Except.ok.inj op2).symm] at e2
  rw [matchPattern_wildcard] at mt4
  simp only [Except.ok.injEq, Option.some.injEq] at mt4
  subst mt4
  obtain ⟨lr, rfl⟩ := d4.var_inv
  simp at lr
  subst lr
  refine ⟨?_, rfl⟩
  have h1 : x * (x * y - 1) = 0 := Value.field.inj e1
  have h2 : y * (x * y - 1) = 0 := Value.field.inj e2
  congr 1
  by_cases hx : x = 0
  · subst hx
    simp at h2
    rw [ZMod.inv_zero]
    linear_combination h2
  · have hxy : x * y = 1 := by
      have := mul_eq_zero.mp h1
      rcases this with h0 | h0
      · exact absurd h0 hx
      · linear_combination h0
    exact (eq_inv_of_mul_eq_one_right hxy)

/-- **`Goldilocks::gl_inv_nonzero(x)`** fails at `0` and otherwise returns `x⁻¹`, whatever
the hint. -/
theorem gl_inv_nonzero_spec {x : F} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::gl_inv_nonzero" [.field x] h r h') :
    x ≠ 0 ∧ r = .field x⁻¹ ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.gl_inv_nonzero.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.gl_inv_nonzero, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.gl_inv_nonzero] at body
  obtain ⟨iv, m1, bs1, dh, mt1, d1⟩ := body.letValue_inv
  obtain ⟨inp, c, dk, -, rfl⟩ := dh.hint_inv
  obtain ⟨-, rfl⟩ := dk.var_inv
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  obtain ⟨u1, m5, bs3, da1, mt3, d3⟩ := d1.letValue_inv
  obtain ⟨vals1, args1, happ1⟩ := da1.builtin_inv
  obtain ⟨p1, vs1, m6, rfl, dp1, args1'⟩ := args1.cons_inv
  obtain ⟨xa, ya, m7, dxa, dya, op1⟩ := dp1.binary_inv
  obtain ⟨l1, rfl⟩ := dxa.var_inv
  obtain ⟨l2, rfl⟩ := dya.var_inv
  simp at l1 l2
  subst l1 l2
  obtain ⟨y, hy, rfl⟩ := mul_field_inv op1
  obtain ⟨z1, vs1', m8, rfl, dz1, args1''⟩ := args1'.cons_inv
  obtain ⟨rfl, rfl⟩ := dz1.literal_inv
  obtain ⟨rfl, rfl⟩ := args1''.nil_inv
  obtain ⟨e1, rfl⟩ := SourceSemantics.Builtin.assertEq_inv happ1
  rw [matchPattern_wildcard] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  obtain ⟨lr, rfl⟩ := d3.var_inv
  simp at lr
  subst lr
  have hxy : x * y = 1 := Value.field.inj e1
  exact ⟨left_ne_zero_of_mul_eq_one hxy,
    by rw [hy]; exact congrArg Value.field (eq_inv_of_mul_eq_one_right hxy), rfl⟩

/-! ## Cubic extension -/

theorem pure_add {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.call "Goldilocks::gl_add" (some []) [e₁, e₂]) (.field (a + b)) :=
  pure_call2 (op := (· + ·)) gl_add_spec p₁ p₂

theorem pure_sub {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.call "Goldilocks::gl_sub" (some []) [e₁, e₂]) (.field (a - b)) :=
  pure_call2 (op := (· - ·)) gl_sub_spec p₁ p₂

theorem pure_mul {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : F}
    (p₁ : Pure locals e₁ (.field a)) (p₂ : Pure locals e₂ (.field b)) :
    Pure locals (.call "Goldilocks::gl_mul" (some []) [e₁, e₂]) (.field (a * b)) :=
  pure_call2 (op := (· * ·)) gl_mul_spec p₁ p₂

/-- A local looked up by evaluation. -/
local macro "lk%" : term => `(pure_var (by first | rfl | simp))

/-- A coefficient of a local extension element. -/
local macro "cf%" : term => `(pure_index (pure_var (by first | rfl | simp)) (by rfl))

/-- **`Goldilocks::eg_add(a, b)`** is `a + b` in `K`. -/
theorem eg_add_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_add" [egV a, egV b] h r h') :
    r = egV (a + b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_add.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_add, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_add] at body
  exact Pure.congr (pure_array3 (pure_add cf% cf%) (pure_add cf% cf%) (pure_add cf% cf%)) (by rfl) body

/-- **`Goldilocks::eg_sub(a, b)`** is `a - b` in `K`. -/
theorem eg_sub_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_sub" [egV a, egV b] h r h') :
    r = egV (a - b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_sub.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_sub, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_sub] at body
  exact Pure.congr (pure_array3 (pure_sub cf% cf%) (pure_sub cf% cf%) (pure_sub cf% cf%)) (by rfl) body

/-! ## Coefficients in `K` -/

theorem mul_c0_karatsuba (a b : K) :
    Fp3Model.c0 (a * b) = Fp3Model.c0 a * Fp3Model.c0 b +
      ((Fp3Model.c1 a + Fp3Model.c2 a) * (Fp3Model.c1 b + Fp3Model.c2 b) -
        Fp3Model.c1 a * Fp3Model.c1 b - Fp3Model.c2 a * Fp3Model.c2 b) := by
  rw [Fp3Model.mul_c0]
  ring

theorem mul_c1_karatsuba (a b : K) :
    Fp3Model.c1 (a * b) = (Fp3Model.c0 a + Fp3Model.c1 a) * (Fp3Model.c0 b + Fp3Model.c1 b) -
      Fp3Model.c0 a * Fp3Model.c0 b - Fp3Model.c1 a * Fp3Model.c1 b +
      ((Fp3Model.c1 a + Fp3Model.c2 a) * (Fp3Model.c1 b + Fp3Model.c2 b) -
        Fp3Model.c1 a * Fp3Model.c1 b - Fp3Model.c2 a * Fp3Model.c2 b) +
      Fp3Model.c2 a * Fp3Model.c2 b := by
  rw [Fp3Model.mul_c1]
  ring

theorem mul_c2_karatsuba (a b : K) :
    Fp3Model.c2 (a * b) = (Fp3Model.c0 a + Fp3Model.c2 a) * (Fp3Model.c0 b + Fp3Model.c2 b) -
      Fp3Model.c0 a * Fp3Model.c0 b - Fp3Model.c2 a * Fp3Model.c2 b +
      Fp3Model.c1 a * Fp3Model.c1 b + Fp3Model.c2 a * Fp3Model.c2 b := by
  rw [Fp3Model.mul_c2]
  ring

theorem egV_mul (a b : K) :
    egV (a * b) = .tuple
      [.field (Fp3Model.c0 a * Fp3Model.c0 b +
        ((Fp3Model.c1 a + Fp3Model.c2 a) * (Fp3Model.c1 b + Fp3Model.c2 b) -
          Fp3Model.c1 a * Fp3Model.c1 b - Fp3Model.c2 a * Fp3Model.c2 b)),
      .field ((Fp3Model.c0 a + Fp3Model.c1 a) * (Fp3Model.c0 b + Fp3Model.c1 b) -
        Fp3Model.c0 a * Fp3Model.c0 b - Fp3Model.c1 a * Fp3Model.c1 b +
        ((Fp3Model.c1 a + Fp3Model.c2 a) * (Fp3Model.c1 b + Fp3Model.c2 b) -
          Fp3Model.c1 a * Fp3Model.c1 b - Fp3Model.c2 a * Fp3Model.c2 b) +
        Fp3Model.c2 a * Fp3Model.c2 b),
      .field ((Fp3Model.c0 a + Fp3Model.c2 a) * (Fp3Model.c0 b + Fp3Model.c2 b) -
        Fp3Model.c0 a * Fp3Model.c0 b - Fp3Model.c2 a * Fp3Model.c2 b +
        Fp3Model.c1 a * Fp3Model.c1 b + Fp3Model.c2 a * Fp3Model.c2 b)] := by
  rw [egV, mul_c0_karatsuba, mul_c1_karatsuba, mul_c2_karatsuba]

/-- A coefficient of `a⁻¹`: the adjugate's, scaled by the inverse norm (`0` at `0`). -/
theorem inv_coeff (a : K) :
    Fp3Model.c0 a⁻¹ = (Fp3Model.adjugate a).c0 * (Fp3Model.norm a)⁻¹ ∧
      Fp3Model.c1 a⁻¹ = (Fp3Model.adjugate a).c1 * (Fp3Model.norm a)⁻¹ ∧
      Fp3Model.c2 a⁻¹ = (Fp3Model.adjugate a).c2 * (Fp3Model.norm a)⁻¹ := by
  show Fp3Model.c0 (Fp3Model.inv a) = _ ∧ Fp3Model.c1 (Fp3Model.inv a) = _ ∧
    Fp3Model.c2 (Fp3Model.inv a) = _
  unfold Fp3Model.inv
  by_cases hn : Fp3Model.norm a = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), hn, ZMod.inv_zero]
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
    simp only [Fp3Model.mul_c0, Fp3Model.mul_c1, Fp3Model.mul_c2, Fp3Model.embedHom_apply,
      Fp3Model.embed_c0, Fp3Model.embed_c1, Fp3Model.embed_c2]
    refine ⟨by ring, by ring, by ring⟩

theorem egV_inv (a : K) :
    egV a⁻¹ = .tuple
      [.field ((Fp3Model.adjugate a).c0 * (Fp3Model.norm a)⁻¹),
        .field ((Fp3Model.adjugate a).c1 * (Fp3Model.norm a)⁻¹),
        .field ((Fp3Model.adjugate a).c2 * (Fp3Model.norm a)⁻¹)] := by
  obtain ⟨e0, e1, e2⟩ := inv_coeff a
  rw [egV, e0, e1, e2]

/-- **`Goldilocks::eg_mul(a, b)`** is `a * b` in `K`: Karatsuba's three products and three
cross terms, reduced with `X^3 = X + 1`. -/
theorem eg_mul_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_mul" [egV a, egV b] h r h') :
    r = egV (a * b) ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_mul.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_mul, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_mul] at body
  refine Pure.congr
    (pure_let (pure_mul cf% cf%) <|
      pure_let (pure_mul cf% cf%) <|
      pure_let (pure_mul cf% cf%) <|
      pure_let (pure_sub (pure_sub (pure_mul (pure_add cf% cf%) (pure_add cf% cf%)) lk%) lk%) <|
      pure_let (pure_sub (pure_sub (pure_mul (pure_add cf% cf%) (pure_add cf% cf%)) lk%) lk%) <|
      pure_let (pure_sub (pure_sub (pure_mul (pure_add cf% cf%) (pure_add cf% cf%)) lk%) lk%) <|
      pure_array3 (pure_add lk% lk%) (pure_add (pure_add lk% lk%) lk%) (pure_add (pure_add lk% lk%) lk%))
    ?_ body
  exact (egV_mul a b).symm

/-- A call of `Goldilocks::gl_inverse`. -/
theorem pure_inv {locals : Environment F Nat} {e : Generic.Expr F} {x : F}
    (p : Pure locals e (.field x)) :
    Pure locals (.call "Goldilocks::gl_inverse" (some []) [e]) (.field x⁻¹) := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p d1
  obtain ⟨rfl, rfl⟩ := args1.nil_inv
  rw [instanceName_plain_some] at callee
  exact gl_inverse_spec callee

/-- **`Goldilocks::eg_inverse(a)`** is `a⁻¹` in `K` (`0` at `0`): the adjugate column scaled
by the inverse of the norm. -/
theorem eg_inverse_spec {a : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Goldilocks::eg_inverse" [egV a] h r h') :
    r = egV a⁻¹ ∧ h' = h := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Goldilocks.eg_inverse.lookup
    (by simp [MultiStarkSource.Aggregate.Goldilocks.eg_inverse, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Goldilocks.eg_inverse] at body
  refine Pure.congr
    (pure_let (pure_add cf% cf%) <|
      pure_let (Pure.congr (w := .field (Fp3Model.adjugate a).c0)
        (pure_sub (pure_mul lk% lk%) (pure_mul cf% (pure_add cf% cf%)))
        (by rfl)) <|
      pure_let (Pure.congr (w := .field (Fp3Model.adjugate a).c1)
        (pure_sub (pure_mul cf% cf%) (pure_mul cf% cf%))
        (by rfl)) <|
      pure_let (Pure.congr (w := .field (Fp3Model.adjugate a).c2)
        (pure_sub (pure_mul cf% cf%) (pure_mul cf% lk%))
        (by rfl)) <|
      pure_let (Pure.congr (w := .field (Fp3Model.norm a))
        (pure_add (pure_add (pure_mul cf% lk%) (pure_mul cf% lk%)) (pure_mul cf% lk%))
        (by rfl)) <|
      pure_let (pure_inv lk%) <|
      pure_array3 (pure_mul lk% lk%) (pure_mul lk% lk%) (pure_mul lk% lk%))
    ?_ body
  exact (egV_inv a).symm

end MultiStarkSource.Aggregate.Field
