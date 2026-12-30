import Ix.Cert.MultiStarkSource.Goldilocks
import Ix.Cert.MultiStarkSource.Obs.Gadgets
import Ix.Cert.MultiStarkSource.ByteStream
import IxVM_A_Refinement.Ingress.Stream
import CryptixProofs.CertiFRI.Theory.Compiled.Verifier
import CryptixProofs.CertiFRI.P3.Goldilocks

set_option autoImplicit false

/-! # The binary FRI fold `Pcs::fri_fold2`

`Pcs::fri_fold2(index_bits, log_height, beta, e0, e1)` folds the row `(e0, e1)` of the evaluations
at the points `x` and `-x` of the domain of size `2^(log_height + 1)`, `x` the generator `g` of
that domain raised to the index bits read most significant first:

* `two_adic_gen_spec`: `StarkVerifier::two_adic_gen(k)` is Plonky3's generator `tg k` of the
  subgroup of order `2^k`, for `k ≤ 32`;
* `glist_rev_spec`, `exp_by_bits_spec`: the reversal of the bit list, and square-and-multiply
  over it (`expBits`, which is `base ^ bitsVal bits`);
* `fri_fold2_spec`: the result is `(e0 + e1) / 2 + β (e0 - e1) / (2x)` in `K`, the inverse of
  `2x` being checked by `gl_inv_nonzero`; `fold_eq_foldRow` makes this CertiFRI's `foldRow`,
  the value at `β` of the line through `(x, e0)` and `(-x, e1)`.

A list of field elements (`Lists::List<Field>`) is held as `FList`. -/

namespace MultiStarkSource.Aggregate.FriFold

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open Ix.Cert.MultiStark (K)
open Cryptix.CertiFRI.P3 (Fp3Model GoldilocksField)
open MultiStarkSource.Aggregate.Field (egV Pure Pure.congr pure_var pure_literal pure_index pure_let
  pure_add pure_sub pure_mul pure_array3 gl_add_spec gl_mul_spec gl_inv_nonzero_spec eg_add_spec
  eg_mul_spec)
open IxVM.Refinement.Ingress (load_cell cell_extend loadValue_extend)

/-! ## The field model -/

/-- Plonky3's generator of the subgroup of order `2^k` (`Goldilocks::two_adic_generator`). -/
def tg (k : Nat) : GoldilocksField :=
  Cryptix.CertiFRI.P3.Goldilocks.toZMod (Cryptix.CertiFRI.P3.Goldilocks.twoAdicGenerator k)

theorem tg_zero : tg 0 = 1 := by decide +kernel

theorem tg_32 : tg 32 = 1753635133440165772 := by decide +kernel

theorem tg_step (k : Nat) (hk : k < 32) : tg (k + 1) * tg (k + 1) = tg k := by
  rw [← pow_two]
  exact Cryptix.CertiFRI.P3.goldilocks_twoAdicGenerator_sq k hk

/-- `Pcs::exp_by_bits(base, bits)`: square-and-multiply over the bits, least significant first; a
bit is set when it is not zero. -/
def expBits (base : F) : List F → F
  | [] => 1
  | b :: rest => if b = 0 then expBits (base * base) rest else base * expBits (base * base) rest

/-- The number whose binary digits, least significant first, are the nonzero entries. -/
def bitsVal : List F → Nat
  | [] => 0
  | b :: rest => (if b = 0 then 0 else 1) + 2 * bitsVal rest

theorem expBits_eq_pow (base : F) :
    ∀ bs : List F, expBits base bs = base ^ bitsVal bs
  | [] => by simp [expBits, bitsVal]
  | b :: rest => by
    rw [expBits, bitsVal, expBits_eq_pow (base * base) rest, ← pow_two, ← pow_mul]
    split_ifs <;> ring

theorem inv_two : (9223372034707292161 : GoldilocksField) = (2 : GoldilocksField)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by decide)

theorem two_ne_zero_K : (2 : K) ≠ 0 := by
  intro h
  have := congrArg Fp3Model.c0 h
  exact absurd this (by decide)

theorem embed_two : Fp3Model.embedHom (2 : GoldilocksField) = 2 := map_ofNat _ 2

/-- **The fold the gadget computes is CertiFRI's `foldRow`**: `(e₀ + e₁) / 2 + β (e₀ - e₁) / (2x)`
is the value at `β` of the line through `(x, e₀)` and `(-x, e₁)`, for `x ≠ 0`. -/
theorem fold_eq_foldRow (β e₀ e₁ : K) {s : GoldilocksField} (hs : s ≠ 0) :
    (e₀ + e₁) * Fp3Model.embedHom (2 : GoldilocksField)⁻¹ +
        β * ((e₀ - e₁) * Fp3Model.embedHom (s + s)⁻¹) =
      Cryptix.CertiFRI.Compiled.foldRow β (Fp3Model.embedHom s) e₀ e₁ := by
  have hx : Fp3Model.embedHom s ≠ 0 := by
    intro h
    exact hs (Fp3Model.embedHom_injective (h.trans (map_zero _).symm))
  have h2 := two_ne_zero_K
  unfold Cryptix.CertiFRI.Compiled.foldRow
  rw [map_inv₀, map_inv₀, map_add, embed_two]
  set x := Fp3Model.embedHom s
  have hxx : x + x ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero h2 hx
  have ht : (x + x) * (x + x)⁻¹ = 1 := mul_inv_cancel₀ hxx
  have h2' : (2 : K)⁻¹ = x * (x + x)⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← ht]
    ring
  rw [h2', show -x - x = -(x + x) by ring, div_neg, div_eq_mul_inv]
  linear_combination e₀ * ht

/-- Scaling by a base element is coefficientwise. -/
theorem egV_scale (a : K) (c : GoldilocksField) :
    egV (a * Fp3Model.embedHom c) =
      .tuple [.field (Fp3Model.c0 a * c), .field (Fp3Model.c1 a * c),
        .field (Fp3Model.c2 a * c)] := by
  simp only [egV, Fp3Model.mul_c0, Fp3Model.mul_c1, Fp3Model.mul_c2, Fp3Model.embedHom_apply,
    Fp3Model.embed_c0, Fp3Model.embed_c1, Fp3Model.embed_c2, mul_zero, add_zero, zero_add]

/-! ## Lists of field elements -/

/-- The instance name of `Lists::Node<Field>`. -/
abbrev fieldNode : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»

/-- **A list of field elements** (`Lists::List<Field>`) holding `xs` in `h`. -/
inductive FList (h : Heap F) : List F → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct fieldNode "Nil" [])) :
      FList h [] (.ptr (.enum fieldNode) addr)
  | cons {addr : Nat} {x : F} {xs : List F} {p : SourceValue F}
      (cell : h[addr]? = some (.construct fieldNode "Cons" [.field x, p])) (rest : FList h xs p) :
      FList h (x :: xs) (.ptr (.enum fieldNode) addr)

theorem FList.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {xs : List F} {p : SourceValue F}, FList h xs p → FList h' xs p
  | _, _, .nil cell => .nil (cell_extend ext cell)
  | _, _, .cons cell rest => .cons (cell_extend ext cell) (rest.mono ext)

theorem FList.inv {h : Heap F} {xs : List F} {p v : SourceValue F} (hs : FList h xs p)
    (hl : loadValue h p = .ok v) :
    (xs = [] ∧ v = .construct fieldNode "Nil" []) ∨
    (∃ x xs' q, xs = x :: xs' ∧ v = .construct fieldNode "Cons" [.field x, q] ∧ FList h xs' q) := by
  cases hs with
  | nil cell =>
    rw [load_cell cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell rest =>
    rw [load_cell cell] at hl
    cases hl
    exact .inr ⟨_, _, _, rfl, rfl, rest⟩

theorem FList.nil_snoc (h : Heap F) :
    FList (h ++ [.construct fieldNode "Nil" []]) [] (.ptr (.enum fieldNode) h.length) :=
  .nil (by simp)

theorem FList.cons_snoc {h : Heap F} {x : F} {xs : List F} {p : SourceValue F}
    (hs : FList h xs p) :
    FList (h ++ [.construct fieldNode "Cons" [.field x, p]]) (x :: xs)
      (.ptr (.enum fieldNode) h.length) :=
  .cons (by simp) (hs.mono (Heap.Extends.snoc h _))

/-! ## `StarkVerifier::two_adic_gen` -/

theorem natCast_small_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : (a : F) = (b : F)) : a = b :=
  Leaf.cast_inj ha hb h

theorem two_adic_gen_le : ∀ (n k : Nat), 32 - k = n → k ≤ 32 →
    ∀ {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkVerifier::two_adic_gen" [.field (k : F)] h r h' cs →
    r = .field (tg k) ∧ h' = h
  | n, k, hn, hk, r, h, h', cs, ev => by
    rcases Obs.«StarkVerifier::two_adic_gen».obs ev with
      ⟨hb, hr, hh, -⟩ | ⟨-, hb, hr, hh, -⟩ | ⟨g, m, cs1, v, cs2, h0, h32, hop, ev1, ev2, -⟩
    · have : k = 0 := natCast_small_inj (by omega) (by omega)
        (by simpa using Value.field.inj hb)
      subst this hr hh
      exact ⟨by rw [tg_zero]; rfl, rfl⟩
    · have : k = 32 := natCast_small_inj (by omega) (by omega)
        (by simpa using Value.field.inj hb)
      subst this hr hh
      exact ⟨by rw [tg_32]; rfl, rfl⟩
    · have k0 : k ≠ 0 := by rintro rfl; exact h0 (by simp)
      have k32 : k ≠ 32 := by rintro rfl; exact h32 (by simp)
      have hv : v = .field ((k + 1 : Nat) : F) := by
        rw [IxVM.Refinement.Ingress.binop_add hop]
        push_cast
        rfl
      subst hv
      match n, hn with
      | 0, hn => omega
      | n + 1, hn =>
        obtain ⟨rfl, rfl⟩ := two_adic_gen_le n (k + 1) (by omega) (by omega) ev1
        obtain ⟨rfl, rfl⟩ := gl_mul_spec ev2.erase
        exact ⟨congrArg Value.field (tg_step k (by omega)), rfl⟩

/-- **`StarkVerifier::two_adic_gen(k)`** is Plonky3's generator of the subgroup of order `2^k`,
for `k ≤ 32`, and leaves the heap. -/
theorem two_adic_gen_spec {k : Nat} (hk : k ≤ 32) {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkVerifier::two_adic_gen" [.field (k : F)] h r h') :
    r = .field (tg k) ∧ h' = h :=
  let ⟨_, ob⟩ := ev.observe
  two_adic_gen_le _ k rfl hk ob

/-! ## `Pcs::glist_rev` and `Pcs::exp_by_bits` -/

/-- **`Pcs::glist_rev(l, acc)`** on lists holding `xs` and `acc` returns a list holding
`xs.reverse ++ acc`, in an extension of the heap. -/
theorem glist_rev_obs : ∀ (xs : List F) {acc : List F} {lp ap r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, FList h xs lp → FList h acc ap →
    ObsFn W "Pcs::glist_rev" [lp, ap] h r h' cs →
    Heap.Extends h h' ∧ FList h' (xs.reverse ++ acc) r
  | xs, acc, lp, ap, r, h, h', cs, hl, ha, ev => by
    rcases Obs.«Pcs::glist_rev».obs ev with ⟨ld, hr, hh, -⟩ | ⟨b, rest, cs1, m, ld, hm, ev1, -⟩
    · rcases hl.inv ld with ⟨rfl, -⟩ | ⟨x, xs', q, rfl, he, -⟩
      · subst hr hh
        exact ⟨Heap.Extends.refl _, by simpa using ha⟩
      · simp at he
    · rcases hl.inv ld with ⟨rfl, he⟩ | ⟨x, xs', q, rfl, he, hq⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        subst hm
        have ext0 := Heap.Extends.snoc h (.construct fieldNode "Cons" [.field x, ap])
        obtain ⟨ext1, hr'⟩ := glist_rev_obs xs' (hq.mono ext0) (FList.cons_snoc ha) ev1
        refine ⟨ext0.trans ext1, ?_⟩
        simpa using hr'

/-- **`Pcs::exp_by_bits(base, bits)`** on a list holding `bs` returns `expBits base bs` and
leaves the heap. -/
theorem exp_by_bits_obs : ∀ (bs : List F) {base : F} {bp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, FList h bs bp →
    ObsFn W "Pcs::exp_by_bits" [.field base, bp] h r h' cs →
    r = .field (expBits base bs) ∧ h' = h
  | bs, base, bp, r, h, h', cs, hb, ev => by
    rcases Obs.«Pcs::exp_by_bits».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨rest, v, m, cs1, sq, m2, cs2, ld, ev1, ev2, hr, hh, -⟩ |
      ⟨b, rest, v, m, cs1, sq, m2, cs2, cs3, ld, ev1, ev2, hb0, ev3, -⟩
    · rcases hb.inv ld with ⟨rfl, -⟩ | ⟨x, xs', q, rfl, he, -⟩
      · subst hr hh
        exact ⟨rfl, rfl⟩
      · simp at he
    · rcases hb.inv ld with ⟨rfl, he⟩ | ⟨x, xs', q, rfl, he, hq⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨hx, rfl⟩ := he
        have hx0 : x = 0 := (Value.field.inj hx).symm
        subst hx0
        obtain ⟨rfl, rfl⟩ := gl_mul_spec ev1.erase
        obtain ⟨rfl, rfl⟩ := exp_by_bits_obs xs' hq ev2
        subst hr hh
        exact ⟨by simp [expBits], rfl⟩
    · rcases hb.inv ld with ⟨rfl, he⟩ | ⟨x, xs', q, rfl, he, hq⟩
      · simp at he
      · simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        have hx0 : x ≠ 0 := fun e => hb0 (by rw [e])
        obtain ⟨rfl, rfl⟩ := gl_mul_spec ev1.erase
        obtain ⟨rfl, rfl⟩ := exp_by_bits_obs xs' hq ev2
        obtain ⟨rfl, rfl⟩ := gl_mul_spec ev3.erase
        exact ⟨by simp [expBits, hx0], rfl⟩

/-! ## `Pcs::eg3_add`, `Pcs::eg3_mul` -/

theorem eg3_add_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_add" [egV a, egV b] h r h') : r = egV (a + b) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨cs, ev1, -⟩ := Obs.«Pcs::eg3_add».obs ob
  exact eg_add_spec ev1.erase

theorem eg3_mul_spec {a b : K} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::eg3_mul" [egV a, egV b] h r h') : r = egV (a * b) ∧ h' = h := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨cs, ev1, -⟩ := Obs.«Pcs::eg3_mul».obs ob
  exact eg_mul_spec ev1.erase

/-- A call of a two-argument operation of `K` whose contract is `op`. -/
theorem pure_callK {nm : String} {op : K → K → K}
    (spec : ∀ {a b : K} {r : SourceValue F} {h h' : Heap F},
      EvalFn W nm [egV a, egV b] h r h' → r = egV (op a b) ∧ h' = h)
    {locals : Environment F Nat} {e₁ e₂ : Generic.Expr F} {a b : K}
    (p₁ : Pure locals e₁ (egV a)) (p₂ : Pure locals e₂ (egV b)) :
    Pure locals (.call nm (some []) [e₁, e₂]) (egV (op a b)) := by
  intro h r h' ev
  obtain ⟨vs, m, args, callee⟩ := ev.call_inv
  obtain ⟨v1, vs1, m1, rfl, d1, args1⟩ := args.cons_inv
  obtain ⟨rfl, rfl⟩ := p₁ d1
  obtain ⟨v2, vs2, m2, rfl, d2, args2⟩ := args1.cons_inv
  obtain ⟨rfl, rfl⟩ := p₂ d2
  obtain ⟨rfl, rfl⟩ := args2.nil_inv
  rw [instanceName_plain_some] at callee
  exact spec callee

/-! ## `Pcs::fri_fold2` -/

/-- A local looked up by evaluation. -/
local macro "lk%" : term => `(pure_var (by first | rfl | simp))

/-- A coefficient of a local extension element. -/
local macro "cf%" : term => `(pure_index (pure_var (by first | rfl | simp)) (by rfl))

/-- **`Pcs::fri_fold2(index_bits, log_height, beta, e0, e1)`**: on a list holding the index bits
`bits` (least significant first) and `log_height = k` with `k + 1 ≤ 32`, the point is
`x = tg (k + 1) ^ (bits reversed)`, it is not zero, and the result is
`(e0 + e1) / 2 + β (e0 - e1) / (2x)`, CertiFRI's `foldRow β x e0 e1`; the heap is extended. -/
theorem fri_fold2_spec {bits : List F} {k : Nat} (hk : k + 1 ≤ 32) {β e₀ e₁ : K}
    {ip r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "Pcs::fri_fold2" [ip, .field (k : F), egV β, egV e₀, egV e₁] h r h')
    (hb : FList h bits ip) :
    expBits (tg (k + 1)) bits.reverse ≠ 0 ∧ Heap.Extends h h' ∧
      r = egV (Cryptix.CertiFRI.Compiled.foldRow β
        (Fp3Model.embedHom (expBits (tg (k + 1)) bits.reverse)) e₀ e₁) := by
  have body := ev.function_inv MultiStarkSource.Aggregate.Pcs.fri_fold2.lookup
    (by simp [MultiStarkSource.Aggregate.Pcs.fri_fold2, ControlLower.hasControl])
  simp only [MultiStarkSource.Aggregate.Pcs.fri_fold2] at body
  -- `g = two_adic_gen(log_height + 1)`
  obtain ⟨gv, m1, bs1, dg, mt1, d1⟩ := body.letValue_inv
  obtain ⟨vs0, m0, args0, cg⟩ := dg.call_inv
  obtain ⟨a0, vs0', m0', rfl, da0, args0'⟩ := args0.cons_inv
  obtain ⟨rfl, rfl⟩ := args0'.nil_inv
  obtain ⟨x, y, m00, dx, dy, hop⟩ := da0.binary_inv
  obtain ⟨lx, rfl⟩ := dx.var_inv
  simp at lx
  subst lx
  obtain ⟨rfl, rfl⟩ := dy.literal_inv
  have ha0 : a0 = .field ((k + 1 : Nat) : F) := by
    rw [IxVM.Refinement.Ingress.binop_add hop]
    push_cast
    rfl
  subst ha0
  rw [instanceName_plain_some] at cg
  obtain ⟨rfl, rfl⟩ := two_adic_gen_spec hk cg
  rw [matchPattern_bind] at mt1
  simp only [Except.ok.injEq, Option.some.injEq] at mt1
  subst mt1
  -- `s = exp_by_bits(g, glist_rev(index_bits, Nil))`
  obtain ⟨sv, m2, bs2, ds, mt2, d2⟩ := d1.letValue_inv
  obtain ⟨vs1, m3, args1, ce⟩ := ds.call_inv
  obtain ⟨a1, vs1', m4, rfl, da1, args1'⟩ := args1.cons_inv
  obtain ⟨la1, rfl⟩ := da1.var_inv
  simp at la1
  subst la1
  obtain ⟨a2, vs2', m5, rfl, da2, args2'⟩ := args1'.cons_inv
  obtain ⟨rfl, rfl⟩ := args2'.nil_inv
  obtain ⟨vs3, m6, args3, cr⟩ := da2.call_inv
  obtain ⟨a3, vs3', m7, rfl, da3, args3'⟩ := args3.cons_inv
  obtain ⟨la3, rfl⟩ := da3.var_inv
  simp at la3
  subst la3
  obtain ⟨a4, vs4', m8, rfl, da4, args4'⟩ := args3'.cons_inv
  obtain ⟨rfl, rfl⟩ := args4'.nil_inv
  obtain ⟨nv, m9, dn, rfl, rfl⟩ := da4.store_inv
  obtain ⟨vs5, args5, rfl⟩ := dn.construct_inv
  obtain ⟨rfl, rfl⟩ := args5.nil_inv
  rw [instanceName_plain_some] at cr ce
  rw [show instanceName [] "Lists::Node" (some [Ty.field]) = fieldNode from Leaf.node_instance]
    at cr
  obtain ⟨_, crObs⟩ := cr.observe
  simp only [IxVM.Refinement.Ingress.type_construct] at crObs
  obtain ⟨-, hrev⟩ := glist_rev_obs bits (hb.mono (Heap.Extends.snoc _ _)) (FList.nil_snoc _) crObs
  obtain ⟨_, ceObs⟩ := ce.observe
  rw [List.append_nil] at hrev
  obtain ⟨rfl, rfl⟩ := exp_by_bits_obs _ (base := tg (k + 1)) hrev ceObs
  rw [matchPattern_bind] at mt2
  simp only [Except.ok.injEq, Option.some.injEq] at mt2
  subst mt2
  set s := expBits (tg (k + 1)) bits.reverse with hs_def
  -- `inv_2s = gl_inv_nonzero(gl_add(s, s))`
  obtain ⟨iv, m10, bs3, di, mt3, d3⟩ := d2.letValue_inv
  obtain ⟨vs6, m11, args6, cinv⟩ := di.call_inv
  obtain ⟨a6, vs6', m12, rfl, da6, args6'⟩ := args6.cons_inv
  obtain ⟨rfl, rfl⟩ := args6'.nil_inv
  obtain ⟨rfl, rfl⟩ := (pure_add (lk%) (lk%) : Pure _ _ (.field (s + s))) da6
  rw [instanceName_plain_some] at cinv
  obtain ⟨hss, rfl, rfl⟩ := gl_inv_nonzero_spec cinv
  have hs0 : s ≠ 0 := by
    intro e
    exact hss (by rw [e]; ring)
  rw [matchPattern_bind] at mt3
  simp only [Except.ok.injEq, Option.some.injEq] at mt3
  subst mt3
  -- the fold, read as a pure expression
  have hhalf : (9223372034707292161 : F) = (2 : GoldilocksField)⁻¹ := inv_two
  obtain ⟨rfl, rfl⟩ := (Pure.congr
    (pure_let (Pure.congr (pure_array3 (pure_mul (pure_add cf% cf%) (pure_literal _))
        (pure_mul (pure_add cf% cf%) (pure_literal _))
        (pure_mul (pure_add cf% cf%) (pure_literal _)))
        (w := egV ((e₀ + e₁) * Fp3Model.embedHom (2 : GoldilocksField)⁻¹))
        (by rw [egV_scale, ← hhalf]; rfl)) <|
      pure_let (Pure.congr (pure_array3 (pure_mul (pure_sub cf% cf%) lk%)
        (pure_mul (pure_sub cf% cf%) lk%) (pure_mul (pure_sub cf% cf%) lk%))
        (w := egV ((e₀ - e₁) * Fp3Model.embedHom (s + s)⁻¹))
        (by rw [egV_scale]; rfl)) <|
      pure_callK (op := (· + ·)) eg3_add_spec lk% (pure_callK (op := (· * ·)) eg3_mul_spec lk% lk%))
    (w := egV (Cryptix.CertiFRI.Compiled.foldRow β (Fp3Model.embedHom s) e₀ e₁))
    (congrArg egV (fold_eq_foldRow β e₀ e₁ hs0))) d3
  exact ⟨hs0, ev.heap_extends, rfl⟩

end MultiStarkSource.Aggregate.FriFold
