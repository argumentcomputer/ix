import Aiur.Optimized.Grouping.Selection

/-!
# Certified Booleanity, Mutual Exclusion, and Zero-When-Off Checks (`C2`)

Executable, proved-sound checkers over a physical `Chip`'s actual constraint
list `cs : List (Polynomial F)`. Used by `Grouping.certify` to certify
intra-chip mutually-exclusive raw-packet compaction without trusting the
compiler's choice metadata or heuristics.

`ExclCtx.ofConstraints` normalizes and fingerprints `cs` once per member and
extracts certified choice-tree `(child, parent)` edges once per member, so
checking every compacted slot and argument word is fast even on large chips.

Zero `sorry`, standard axioms only.
-/

namespace Aiur.Optimized.Grouping
open Circuit
variable {F : Type} [Field F] [DecidableEq F]

/-- Structural polynomial fingerprint ignoring coefficients (same design as
`equationKey` in `Certificate.lean`). Collisions still undergo exact normal-form
equality and have no effect on soundness. -/
def polyKey : Polynomial F → UInt64
  | .const _ => 1
  | .var v => v.toUInt64 * 1099511628211 + 3
  | .add a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 5
  | .sub a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 7
  | .mul a b => ((polyKey a * 1099511628211) ^^^ polyKey b) + 11

private theorem poly_eq_of_beq {p q : Polynomial F} (h : (p == q) = true) : p = q :=
  (Polynomial.beq_eq p q).mp h

private theorem denote_eq_of_nf_beq {p q : Polynomial F}
    (h : (Polynomial.normalForm p == Polynomial.normalForm q) = true) (a : Nat → F) :
    p.denote a = q.denote a := by
  have hd := congrArg (fun x : Polynomial F => x.denote a) (poly_eq_of_beq h)
  simpa [Polynomial.eval_normalForm] using hd

/-- Pre-normalized constraint, direct boolean, equality-parent, and choice-parent
context for one member chip. -/
structure ExclCtx (F : Type) where
  zeroNF : Polynomial F
  oneNF : Polynomial F
  normCs : List (UInt64 × Polynomial F)
  bools : List (UInt64 × Polynomial F)
  eqParents : List (Polynomial F × Polynomial F)
  parents : List (Polynomial F × Polynomial F)

/-- Soundness invariant of an `ExclCtx` relative to a constraint list `cs`. -/
def ExclCtx.Valid (ctx : ExclCtx F) (cs : List (Polynomial F)) : Prop :=
  ctx.zeroNF = Polynomial.normalForm (.const (0 : F)) ∧
  ctx.oneNF = Polynomial.normalForm (.const (1 : F)) ∧
  (∀ pair ∈ ctx.normCs, ∀ a, Satisfies cs a → pair.2.denote a = 0) ∧
  (∀ pair ∈ ctx.bools, ∀ a, Satisfies cs a → pair.2.denote a = 0 ∨ pair.2.denote a = 1) ∧
  (∀ pair ∈ ctx.eqParents, ∀ a, Satisfies cs a → pair.1.denote a ≠ 0 → pair.1.denote a = pair.2.denote a) ∧
  (∀ pair ∈ ctx.parents, ∀ a, Satisfies cs a → pair.1.denote a ≠ 0 → pair.2.denote a ≠ 0)

/-- Executable check that `p` vanishes on every assignment satisfying `cs`. -/
def ExclCtx.isZeroOf (ctx : ExclCtx F) (p : Polynomial F) : Bool :=
  let n := Polynomial.normalForm p
  if n == ctx.zeroNF then true
  else
    let k := polyKey n
    ctx.normCs.any fun (qk, qn) => qk == k && qn == n

theorem ExclCtx.isZeroOf_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {p : Polynomial F} (h : ctx.isZeroOf p = true)
    {a : Nat → F} (valid : Satisfies cs a) : p.denote a = 0 := by
  unfold ExclCtx.isZeroOf at h
  dsimp only at h
  split at h
  · rename_i hz
    have heq : Polynomial.normalForm p = Polynomial.normalForm (.const (0 : F)) :=
      (poly_eq_of_beq hz).trans hctx.1
    have hd := congrArg (fun x : Polynomial F => x.denote a) heq
    simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
  · obtain ⟨pair, hmem, hmatch⟩ := List.any_eq_true.mp h
    have heq : pair.2 = Polynomial.normalForm p :=
      poly_eq_of_beq (Bool.and_eq_true_iff.mp hmatch).2
    have hqz : pair.2.denote a = 0 := hctx.2.2.1 pair hmem a valid
    have hd := congrArg (fun x : Polynomial F => x.denote a) heq.symm
    simpa [Polynomial.eval_normalForm, hqz] using hd

/-- Direct check that `e` is boolean (`0` or `1`) from `ctx`. -/
def ExclCtx.isDirectBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  let n := Polynomial.normalForm e
  let k := polyKey n
  n == ctx.zeroNF ||
  n == ctx.oneNF ||
  ctx.bools.any (fun (bk, bn) => bk == k && bn == n) ||
  ctx.isZeroOf (.mul e (.sub e (.const 1))) ||
  ctx.isZeroOf (.mul (.sub e (.const 1)) e) ||
  ctx.isZeroOf (.mul e (.add e (.const (-1)))) ||
  ctx.isZeroOf (.mul (.add e (.const (-1))) e) ||
  ctx.isZeroOf (.mul e (.sub (.const 1) e)) ||
  ctx.isZeroOf (.mul (.sub (.const 1) e) e)

theorem ExclCtx.isDirectBool_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e : Polynomial F} (h : ctx.isDirectBool e = true)
    {a : Nat → F} (valid : Satisfies cs a) : e.denote a = 0 ∨ e.denote a = 1 := by
  unfold ExclCtx.isDirectBool at h
  dsimp only at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((((((h0 | h1) | hb) | h2) | h3) | h4) | h5) | h6) | h7)
  · left
    have hd := congrArg (fun x : Polynomial F => x.denote a) ((poly_eq_of_beq h0).trans hctx.1)
    simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
  · right
    have hd := congrArg (fun x : Polynomial F => x.denote a) ((poly_eq_of_beq h1).trans hctx.2.1)
    simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
  · obtain ⟨pair, hmem, hmatch⟩ := List.any_eq_true.mp hb
    have heq : pair.2 = Polynomial.normalForm e :=
      poly_eq_of_beq (Bool.and_eq_true_iff.mp hmatch).2
    have hqb := hctx.2.2.2.1 pair hmem a valid
    have hd : e.denote a = pair.2.denote a := by
      have h := congrArg (fun x : Polynomial F => x.denote a) heq.symm
      simpa [Polynomial.eval_normalForm] using h
    rw [hd]
    exact hqb
  · have hz := ctx.isZeroOf_sound hctx h2 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at hz
    exact hz
  · have hz := ctx.isZeroOf_sound hctx h3 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at hz
    exact hz.symm
  · have hz := ctx.isZeroOf_sound hctx h4 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero] at hz
    rcases hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1))
  · have hz := ctx.isZeroOf_sound hctx h5 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero] at hz
    rcases hz with h1 | h0
    · exact Or.inr (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1))
    · exact Or.inl h0
  · have hz := ctx.isZeroOf_sound hctx h6 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1.symm
  · have hz := ctx.isZeroOf_sound hctx h7 valid
    simp only [Scalar.Circuit.ArithExpr.denote, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with h1 | h0
    · exact Or.inr h1.symm
    · exact Or.inl h0

/-- Direct check that `e₁ * e₂ = 0` follows immediately from `ctx`. -/
def ExclCtx.isDirectExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  ctx.isZeroOf (.mul e₁ e₂) || ctx.isZeroOf (.mul e₂ e₁)

theorem ExclCtx.isDirectExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : ctx.isDirectExcl e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 := by
  unfold ExclCtx.isDirectExcl at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · simpa [Scalar.Circuit.ArithExpr.denote] using ctx.isZeroOf_sound hctx h1 valid
  · have hz := ctx.isZeroOf_sound hctx h2 valid
    simpa [Scalar.Circuit.ArithExpr.denote, mul_comm] using hz

/-- Flatten a sum tree into its non-zero summands. -/
def flattenAdd : Polynomial F → List (Polynomial F)
  | .const c => if c = 0 then [] else [.const c]
  | .add a b => flattenAdd a ++ flattenAdd b
  | p => [p]

theorem flattenAdd_sum (p : Polynomial F) (a : Nat → F) :
    ((flattenAdd p).map fun q => q.denote a).sum = p.denote a := by
  induction p with
  | const c =>
      unfold flattenAdd
      split
      · rename_i hc; simp [Scalar.Circuit.ArithExpr.denote, hc]
      · simp [Scalar.Circuit.ArithExpr.denote]
  | add x y ihx ihy =>
      simp [flattenAdd, List.map_append, List.sum_append, ihx, ihy, Scalar.Circuit.ArithExpr.denote]
  | var _ | sub _ _ | mul _ _ => simp [flattenAdd]

/-- Check pairwise direct exclusion across every distinct pair in `ts`. -/
def allPairwiseDirectExcl (ctx : ExclCtx F) : List (Polynomial F) → Bool
  | [] => true
  | x :: xs => xs.all (ctx.isDirectExcl x) && allPairwiseDirectExcl ctx xs

theorem pairwise_direct_excl_sum_eq {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {ts : List (Polynomial F)}
    (hpw : allPairwiseDirectExcl ctx ts = true) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ t ∈ ts, t.denote a ≠ 0 → (ts.map fun q => q.denote a).sum = t.denote a := by
  induction ts with
  | nil => intro _ ht; cases ht
  | cons x xs ih =>
      simp only [allPairwiseDirectExcl, Bool.and_eq_true, List.all_eq_true] at hpw
      intro t ht hne
      rcases List.mem_cons.mp ht with rfl | ht'
      · have hxs : (xs.map fun q => q.denote a).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          have hmul := ctx.isDirectExcl_sound hctx (hpw.1 y hy) valid
          rcases mul_eq_zero.mp hmul with hx0 | hy0
          · exact absurd hx0 hne
          · exact hy0
        simp [hxs]
      · have hx0 : x.denote a = 0 := by
          have hmul := ctx.isDirectExcl_sound hctx (hpw.1 t ht') valid
          rcases mul_eq_zero.mp hmul with hx0 | ht0
          · exact hx0
          · exact absurd ht0 hne
        simp [hx0, ih hpw.2 t ht' hne]

/-- Extract certified `(child, parent)` activation edges from coverage equations
`total - parent = 0` (or `parent - total = 0`) in `cs` where `total` is a sum of
pairwise directly-exclusive terms (as emitted by `Control.Certificate`). -/
def extractParents (ctx : ExclCtx F) (cs : List (Polynomial F)) :
    List (Polynomial F × Polynomial F) :=
  cs.flatMap fun q =>
    match q with
    | .sub lhs rhs =>
        let tsL := flattenAdd lhs
        let fromL :=
          if tsL.length ≥ 2 && allPairwiseDirectExcl ctx tsL then
            tsL.map fun child => (child, rhs)
          else []
        let tsR := flattenAdd rhs
        let fromR :=
          if tsR.length ≥ 2 && allPairwiseDirectExcl ctx tsR then
            tsR.map fun child => (child, lhs)
          else []
        fromL ++ fromR
    | _ => []

theorem extractParents_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {child parent : Polynomial F}
    (hmem : (child, parent) ∈ extractParents ctx cs) {a : Nat → F} (valid : Satisfies cs a)
    (hactive : child.denote a ≠ 0) : parent.denote a ≠ 0 := by
  obtain ⟨q, hq, hmemq⟩ := List.mem_flatMap.mp hmem
  cases q with
  | sub lhs rhs =>
      simp only [] at hmemq
      have hqz : lhs.denote a - rhs.denote a = 0 := valid (.sub lhs rhs) hq
      have heq : lhs.denote a = rhs.denote a := sub_eq_zero.mp hqz
      rcases List.mem_append.mp hmemq with hL | hR
      · split at hL
        · rename_i hcond
          have hpw := (Bool.and_eq_true_iff.mp hcond).2
          obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hL
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have hsum := pairwise_direct_excl_sum_eq hctx hpw valid c hc hactive
          rw [flattenAdd_sum] at hsum
          intro hr
          exact hactive (hsum.symm.trans (heq.trans hr))
        · cases hL
      · split at hR
        · rename_i hcond
          have hpw := (Bool.and_eq_true_iff.mp hcond).2
          obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hR
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have hsum := pairwise_direct_excl_sum_eq hctx hpw valid c hc hactive
          rw [flattenAdd_sum] at hsum
          intro hl
          exact hactive (hsum.symm.trans (heq.symm.trans hl))
        · cases hR
  | const _ | var _ | add _ _ | mul _ _ => simp at hmemq

/-- Check whether `a` and `b` satisfy `b = a - 1` (covering all affine forms
emitted by `simplifyConstraints`, including `(x + 1) * x = 0` and
`x * (x + (-1)) = 0`). -/
private def isPlusOne (a b : Polynomial F) : Bool :=
  let na := Polynomial.normalForm a
  let nb := Polynomial.normalForm b
  na == Polynomial.normalForm (.add nb (.const 1)) ||
  na == Polynomial.normalForm (.add (.const 1) nb) ||
  nb == Polynomial.normalForm (.add na (.const (-1))) ||
  nb == Polynomial.normalForm (.add (.const (-1)) na) ||
  nb == Polynomial.normalForm (.sub na (.const 1))

private theorem isPlusOne_sound {a b : Polynomial F} (h : isPlusOne a b = true) (x : Nat → F) :
    b.denote x = a.denote x - 1 := by
  unfold isPlusOne at h
  dsimp only at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((h1 | h2) | h3) | h4) | h5)
  · have hd := congrArg (fun p : Polynomial F => p.denote x) (poly_eq_of_beq h1)
    simp only [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] at hd
    exact eq_sub_of_add_eq hd.symm
  · have hd := congrArg (fun p : Polynomial F => p.denote x) (poly_eq_of_beq h2)
    simp only [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] at hd
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hd.symm)
  · have hd := congrArg (fun p : Polynomial F => p.denote x) (poly_eq_of_beq h3)
    simp only [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] at hd
    simpa [sub_eq_add_neg] using hd
  · have hd := congrArg (fun p : Polynomial F => p.denote x) (poly_eq_of_beq h4)
    simp only [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] at hd
    simpa [sub_eq_add_neg, add_comm] using hd
  · have hd := congrArg (fun p : Polynomial F => p.denote x) (poly_eq_of_beq h5)
    simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd

/-- Extract certified boolean expressions directly from `u * v = 0` constraints
in `cs` where `u = v + 1` or `v = u + 1`. -/
def extractDirectBools (cs : List (Polynomial F)) : List (UInt64 × Polynomial F) :=
  cs.flatMap fun q =>
    match q with
    | .mul u v =>
        let fromU :=
          if isPlusOne u v then
            let nu := Polynomial.normalForm u
            [(polyKey nu, nu)]
          else []
        let fromV :=
          if isPlusOne v u then
            let nv := Polynomial.normalForm v
            [(polyKey nv, nv)]
          else []
        fromU ++ fromV
    | _ => []

theorem extractDirectBools_sound {cs : List (Polynomial F)} {pair : UInt64 × Polynomial F}
    (hmem : pair ∈ extractDirectBools cs) {a : Nat → F} (valid : Satisfies cs a) :
    pair.2.denote a = 0 ∨ pair.2.denote a = 1 := by
  obtain ⟨q, hq, hmemq⟩ := List.mem_flatMap.mp hmem
  cases q with
  | mul u v =>
      simp only [] at hmemq
      have hqz : Scalar.Circuit.ArithExpr.denote a u * Scalar.Circuit.ArithExpr.denote a v = 0 :=
        valid (.mul u v) hq
      rcases List.mem_append.mp hmemq with hU | hV
      · by_cases hcond : isPlusOne u v = true
        · rw [if_pos hcond] at hU
          simp only [List.mem_singleton] at hU
          subst hU
          have hsub : Scalar.Circuit.ArithExpr.denote a v = Scalar.Circuit.ArithExpr.denote a u - 1 :=
            isPlusOne_sound hcond a
          rw [hsub, mul_eq_zero, sub_eq_zero] at hqz
          simpa [Polynomial.eval_normalForm] using hqz
        · rw [if_neg hcond] at hU; cases hU
      · by_cases hcond : isPlusOne v u = true
        · rw [if_pos hcond] at hV
          simp only [List.mem_singleton] at hV
          subst hV
          have hsub : Scalar.Circuit.ArithExpr.denote a u = Scalar.Circuit.ArithExpr.denote a v - 1 :=
            isPlusOne_sound hcond a
          rw [hsub, mul_eq_zero, sub_eq_zero] at hqz
          rcases hqz with h1 | h0
          · right; simpa [Polynomial.eval_normalForm] using h1
          · left; simpa [Polynomial.eval_normalForm] using h0
        · rw [if_neg hcond] at hV; cases hV
  | const _ | var _ | add _ _ | sub _ _ => simp at hmemq

/-- Check that `t ≠ 0 → t = E` holds on every satisfying assignment:
when `E` is `1`, this holds for every direct boolean `t`; otherwise check `ctx.eqParents`. -/
def ExclCtx.impliesEq (ctx : ExclCtx F) (t E : Polynomial F) : Bool :=
  let nE := Polynomial.normalForm E
  if nE == ctx.oneNF then
    ctx.isDirectBool t
  else
    let nt := Polynomial.normalForm t
    ctx.eqParents.any fun (c, p) =>
      Polynomial.normalForm c == nt && Polynomial.normalForm p == nE

theorem ExclCtx.impliesEq_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {t E : Polynomial F} (h : ctx.impliesEq t E = true)
    {a : Nat → F} (valid : Satisfies cs a) (ht : t.denote a ≠ 0) :
    t.denote a = E.denote a := by
  unfold ExclCtx.impliesEq at h
  dsimp only at h
  split at h
  · rename_i h1
    have hE1 : E.denote a = 1 := by
      have hd := congrArg (fun x : Polynomial F => x.denote a) ((poly_eq_of_beq h1).trans hctx.2.1)
      simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
    rcases ctx.isDirectBool_sound hctx h valid with ht0 | ht1
    · exact absurd ht0 ht
    · exact ht1.trans hE1.symm
  · obtain ⟨⟨c, p⟩, hmem, hmatch⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hmatch
    have hct : c.denote a = t.denote a := denote_eq_of_nf_beq hmatch.1 a
    have hpE : p.denote a = E.denote a := denote_eq_of_nf_beq hmatch.2 a
    have hcp := hctx.2.2.2.2.1 (c, p) hmem a valid (by rwa [hct])
    rw [← hct, ← hpE]
    exact hcp

/-- Flatten a sum/difference/negation tree into signed summands `(isNeg, term)`. -/
def flattenSigned : Polynomial F → List (Bool × Polynomial F)
  | .const c =>
      if c = 0 then []
      else if c = 1 then [(false, .const 1)]
      else if c = -1 then [(true, .const 1)]
      else [(false, .const c)]
  | .var v => [(false, .var v)]
  | .add x y => flattenSigned x ++ flattenSigned y
  | .sub x y => flattenSigned x ++ (flattenSigned y).map fun (neg, t) => (!neg, t)
  | .mul x y =>
      match x, y with
      | .const c, _ =>
          if c = 0 then []
          else if c = 1 then flattenSigned y
          else if c = -1 then (flattenSigned y).map fun (neg, t) => (!neg, t)
          else [(false, .mul (.const c) y)]
      | _, .const c =>
          if c = 0 then []
          else if c = 1 then flattenSigned x
          else if c = -1 then (flattenSigned x).map fun (neg, t) => (!neg, t)
          else [(false, .mul x (.const c))]
      | _, _ => [(false, .mul x y)]

def signedDenote (a : Nat → F) (entry : Bool × Polynomial F) : F :=
  if entry.1 then -entry.2.denote a else entry.2.denote a

private theorem signedDenote_neg_map (ss : List (Bool × Polynomial F)) (a : Nat → F) :
    ((ss.map fun (neg, t) => (!neg, t)).map (signedDenote a)).sum =
      -(ss.map (signedDenote a)).sum := by
  induction ss with
  | nil => simp
  | cons hd tl ih =>
      rcases hd with ⟨neg, t⟩
      cases neg
      · simp only [List.map_cons, List.sum_cons, Bool.not_false, signedDenote, ↓reduceIte,
          Bool.false_eq_true, ih]
        rw [neg_add_rev, add_comm]
      · simp only [List.map_cons, List.sum_cons, Bool.not_true, signedDenote, ↓reduceIte,
          Bool.false_eq_true, ih]
        rw [neg_add_rev, neg_neg, add_comm]

private theorem flattenSigned_denote (p : Polynomial F) (a : Nat → F) :
    ((flattenSigned p).map (signedDenote a)).sum = p.denote a := by
  induction p with
  | const c =>
      unfold flattenSigned
      by_cases hc0 : c = 0
      · rw [if_pos hc0, hc0]; simp [Scalar.Circuit.ArithExpr.denote]
      · by_cases hc1 : c = 1
        · rw [if_neg hc0, if_pos hc1, hc1]; simp [signedDenote, Scalar.Circuit.ArithExpr.denote]
        · by_cases hcm1 : c = -1
          · rw [if_neg hc0, if_neg hc1, if_pos hcm1, hcm1]
            simp [signedDenote, Scalar.Circuit.ArithExpr.denote]
          · rw [if_neg hc0, if_neg hc1, if_neg hcm1]
            simp [signedDenote]
  | var _ =>
      simp [flattenSigned, signedDenote]
  | add x y ihx ihy =>
      simp [flattenSigned, List.map_append, List.sum_append, ihx, ihy, Scalar.Circuit.ArithExpr.denote]
  | sub x y ihx ihy =>
      rw [flattenSigned, List.map_append, List.sum_append, signedDenote_neg_map, ihx, ihy]
      exact (sub_eq_add_neg _ _).symm
  | mul x y ihx ihy =>
      unfold flattenSigned
      cases x with
      | const c =>
          dsimp only
          by_cases hc0 : c = 0
          · rw [if_pos hc0, hc0]; simp [Scalar.Circuit.ArithExpr.denote]
          · by_cases hc1 : c = 1
            · rw [if_neg hc0, if_pos hc1, hc1, ihy]; exact (one_mul _).symm
            · by_cases hcm1 : c = -1
              · rw [if_neg hc0, if_neg hc1, if_pos hcm1, hcm1, signedDenote_neg_map, ihy]
                exact (neg_one_mul _).symm
              · rw [if_neg hc0, if_neg hc1, if_neg hcm1]
                simp [signedDenote]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases y with
          | const c =>
              dsimp only
              by_cases hc0 : c = 0
              · rw [if_pos hc0, hc0]; simp [Scalar.Circuit.ArithExpr.denote]
              · by_cases hc1 : c = 1
                · rw [if_neg hc0, if_pos hc1, hc1, ihx]; exact (mul_one _).symm
                · by_cases hcm1 : c = -1
                  · rw [if_neg hc0, if_neg hc1, if_pos hcm1, hcm1, signedDenote_neg_map, ihx]
                    change -_ = _ * (-1 : F)
                    rw [mul_comm, neg_one_mul]
                  · rw [if_neg hc0, if_neg hc1, if_neg hcm1]
                    simp [signedDenote]
          | var _ | add _ _ | sub _ _ | mul _ _ =>
              simp [signedDenote]

def splitSigned (ss : List (Bool × Polynomial F)) : List (Polynomial F) × List (Polynomial F) :=
  ((ss.filter fun x => !x.1).map Prod.snd, (ss.filter fun x => x.1).map Prod.snd)

private theorem splitSigned_denote (ss : List (Bool × Polynomial F)) (a : Nat → F) :
    ((splitSigned ss).1.map (·.denote a)).sum - ((splitSigned ss).2.map (·.denote a)).sum =
      (ss.map (signedDenote a)).sum := by
  induction ss with
  | nil => simp [splitSigned]
  | cons hd tl ih =>
      rcases hd with ⟨neg, t⟩
      simp only [splitSigned] at ih ⊢
      cases neg
      · simp only [List.filter_cons, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, List.sum_cons, signedDenote]
        rw [← ih, sub_eq_add_neg, sub_eq_add_neg, add_assoc]
      · simp only [List.filter_cons, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, List.sum_cons, signedDenote]
        rw [← ih, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, ← add_assoc, add_comm (-t.denote a)]

private def removeFirstNF (targetNF : Polynomial F) :
    List (Polynomial F) → Option (List (Polynomial F))
  | [] => none
  | x :: xs =>
      if Polynomial.normalForm x == targetNF then some xs
      else (removeFirstNF targetNF xs).map (x :: ·)

private theorem removeFirstNF_sum {targetNF u : Polynomial F}
    (hu : targetNF = Polynomial.normalForm u) :
    ∀ {xs rest : List (Polynomial F)},
      removeFirstNF targetNF xs = some rest →
      ∀ a, (xs.map (·.denote a)).sum = u.denote a + (rest.map (·.denote a)).sum
  | [], _, h => by simp [removeFirstNF] at h
  | x :: xs, rest, h => by
      unfold removeFirstNF at h
      split at h
      · rename_i heq
        injection h with hrest
        subst hrest
        intro a
        rw [hu] at heq
        have hx : x.denote a = u.denote a := denote_eq_of_nf_beq heq a
        simp [hx]
      · cases hrec : removeFirstNF targetNF xs with
        | none => simp [hrec] at h
        | some rest' =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h
            subst h
            intro a
            simp only [List.map_cons, List.sum_cons, removeFirstNF_sum hu hrec a]
            rw [add_left_comm]

private def removeAllNF : List (Polynomial F) → List (Polynomial F) → Option (List (Polynomial F))
  | [], terms => some terms
  | u :: us, terms =>
      match removeFirstNF (Polynomial.normalForm u) terms with
      | some rest => removeAllNF us rest
      | none => none

private theorem removeAllNF_sum :
    ∀ {us terms rest : List (Polynomial F)},
      removeAllNF us terms = some rest →
      ∀ a, (terms.map (·.denote a)).sum =
        (us.map (·.denote a)).sum + (rest.map (·.denote a)).sum
  | [], _, _, h, a => by
      simp only [removeAllNF, Option.some.injEq] at h
      subst h
      simp
  | u :: us, terms, rest, h, a => by
      unfold removeAllNF at h
      cases h1 : removeFirstNF (Polynomial.normalForm u) terms with
      | none => simp [h1] at h
      | some mid =>
          simp only [h1] at h
          rw [removeFirstNF_sum rfl h1 a, removeAllNF_sum h a]
          simp only [List.map_cons, List.sum_cons, add_assoc]

private def removeExprNF (u : Polynomial F) (terms : List (Polynomial F)) :
    Option (List (Polynomial F)) :=
  match removeFirstNF (Polynomial.normalForm u) terms with
  | some rest => some rest
  | none =>
      let us := flattenAdd u
      if us.length ≥ 2 then removeAllNF us terms else none

private theorem removeExprNF_sum {u : Polynomial F} {terms rest : List (Polynomial F)}
    (h : removeExprNF u terms = some rest) (a : Nat → F) :
    (terms.map (·.denote a)).sum = u.denote a + (rest.map (·.denote a)).sum := by
  unfold removeExprNF at h
  cases h1 : removeFirstNF (Polynomial.normalForm u) terms with
  | some r =>
      simp only [h1, Option.some.injEq] at h
      subst h
      exact removeFirstNF_sum rfl h1 a
  | none =>
      simp only [h1] at h
      split at h
      · rw [removeAllNF_sum h a, flattenAdd_sum]
      · cases h

/-- Master triangular-exclusion lemma (valid in every field, including char 2):
if `u` is boolean, `vs` are pairwise mutually exclusive, every `v ∈ vs` satisfies
`v ≠ 0 → v = E`, and `u * (E - (u + ∑ vs)) = 0`, then:
1. `u * v = 0` for every `v ∈ vs`,
2. `u ≠ 0 → u = E`,
3. `(E - (u + ∑ vs)) * v = 0` for every `v ∈ vs`, and
4. `(E - (u + ∑ vs)) ≠ 0 → E - (u + ∑ vs) = E`. -/
private theorem triangular_excl_core {u E : F} {vs : List F}
    (hu : u = 0 ∨ u = 1)
    (hpw : ∀ v ∈ vs, v ≠ 0 → vs.sum = v)
    (heqE : ∀ v ∈ vs, v ≠ 0 → v = E)
    (hmul : u * (E - (u + vs.sum)) = 0) :
    (∀ v ∈ vs, u * v = 0) ∧
    (u ≠ 0 → u = E) ∧
    (∀ v ∈ vs, (E - (u + vs.sum)) * v = 0) ∧
    (E - (u + vs.sum) ≠ 0 → E - (u + vs.sum) = E) := by
  have hut : ∀ v ∈ vs, u * v = 0 := by
    intro v hv
    by_cases h0 : u * v = 0
    · exact h0
    · exfalso
      have hu0 : u ≠ 0 := left_ne_zero_of_mul h0
      have hv0 : v ≠ 0 := right_ne_zero_of_mul h0
      have hu1 : u = 1 := hu.resolve_left hu0
      have hsum : vs.sum = v := hpw v hv hv0
      have hvE : v = E := heqE v hv hv0
      have hrhs : E - (u + vs.sum) = 0 := (mul_eq_zero.mp hmul).resolve_left hu0
      rw [hu1, hsum, hvE] at hrhs
      have hsub : E - (1 + E) = -1 := by
        rw [sub_eq_add_neg, neg_add_rev, ← add_assoc, add_comm E (-E), neg_add_cancel, zero_add]
      rw [hsub] at hrhs
      exact one_ne_zero (neg_eq_zero.mp hrhs)
  have huE : u ≠ 0 → u = E := by
    intro hu0
    have hvs0 : vs.sum = 0 := List.sum_eq_zero fun v hv =>
      (mul_eq_zero.mp (hut v hv)).resolve_left hu0
    have hrhs : E - (u + vs.sum) = 0 := (mul_eq_zero.mp hmul).resolve_left hu0
    rw [hvs0, add_zero] at hrhs
    exact (sub_eq_zero.mp hrhs).symm
  have hrhs_v : ∀ v ∈ vs, (E - (u + vs.sum)) * v = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hu0 : u = 0 := (mul_eq_zero.mp (hut v hv)).resolve_right hv0
      have hsum : vs.sum = v := hpw v hv hv0
      have hvE : v = E := heqE v hv hv0
      simp [hu0, hsum, hvE]
  have hrhs_E : E - (u + vs.sum) ≠ 0 → E - (u + vs.sum) = E := by
    intro hrne
    have hu0 : u = 0 := (mul_eq_zero.mp hmul).resolve_right hrne
    have hvs0 : vs.sum = 0 := List.sum_eq_zero fun v hv =>
      (mul_eq_zero.mp (hrhs_v v hv)).resolve_left hrne
    simp [hu0, hvs0]
  exact ⟨hut, huE, hrhs_v, hrhs_E⟩

private def ExclCtx.addZeroProd (ctx : ExclCtx F) (u v : Polynomial F) : ExclCtx F × Bool :=
  if ctx.isDirectExcl u v then (ctx, false)
  else
    let n1 := Polynomial.normalForm (.mul u v)
    let n2 := Polynomial.normalForm (.mul v u)
    ({ ctx with normCs := (polyKey n1, n1) :: (polyKey n2, n2) :: ctx.normCs }, true)

private theorem ExclCtx.addZeroProd_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {u v : Polynomial F}
    (huv : ∀ a, Satisfies cs a → u.denote a * v.denote a = 0) :
    (ctx.addZeroProd u v).1.Valid cs := by
  unfold ExclCtx.addZeroProd
  split
  · exact hctx
  · dsimp only
    refine ⟨hctx.1, hctx.2.1, ?_, hctx.2.2.2.1, hctx.2.2.2.2.1, hctx.2.2.2.2.2⟩
    intro pair hmem a valid
    rcases List.mem_cons.mp hmem with rfl | hmem1
    · simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using huv a valid
    · rcases List.mem_cons.mp hmem1 with rfl | htail
      · have h := huv a valid
        simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote, mul_comm] using h
      · exact hctx.2.2.1 pair htail a valid

private def ExclCtx.addZeroProds (ctx : ExclCtx F) (u : Polynomial F) :
    List (Polynomial F) → ExclCtx F × Bool
  | [] => (ctx, false)
  | t :: ts =>
      let r1 := ctx.addZeroProd u t
      let r2 := r1.1.addZeroProds u ts
      (r2.1, r1.2 || r2.2)

private theorem ExclCtx.addZeroProds_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {u : Polynomial F} :
    ∀ {ts : List (Polynomial F)},
      (∀ t ∈ ts, ∀ a, Satisfies cs a → u.denote a * t.denote a = 0) →
      (ctx.addZeroProds u ts).1.Valid cs
  | [], _ => hctx
  | t :: ts, hall => by
      unfold ExclCtx.addZeroProds
      dsimp only
      have h1 : (ctx.addZeroProd u t).1.Valid cs :=
        addZeroProd_valid hctx (hall t List.mem_cons_self)
      exact addZeroProds_valid h1 (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))

private def ExclCtx.addZeroProdGrid (ctx : ExclCtx F) :
    List (Polynomial F) → List (Polynomial F) → ExclCtx F × Bool
  | [], _ => (ctx, false)
  | u :: us, vs =>
      let r1 := ctx.addZeroProds u vs
      let r2 := r1.1.addZeroProdGrid us vs
      (r2.1, r1.2 || r2.2)

private theorem ExclCtx.addZeroProdGrid_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) :
    ∀ {us vs : List (Polynomial F)},
      (∀ u ∈ us, ∀ v ∈ vs, ∀ a, Satisfies cs a → u.denote a * v.denote a = 0) →
      (ctx.addZeroProdGrid us vs).1.Valid cs
  | [], _, _ => hctx
  | u :: us, vs, hall => by
      unfold ExclCtx.addZeroProdGrid
      dsimp only
      have h1 : (ctx.addZeroProds u vs).1.Valid cs :=
        addZeroProds_valid hctx (fun v hv => hall u List.mem_cons_self v hv)
      exact addZeroProdGrid_valid h1 (fun u' hu' v hv => hall u' (List.mem_cons_of_mem _ hu') v hv)

private def ExclCtx.addEqParent (ctx : ExclCtx F) (c p : Polynomial F) : ExclCtx F × Bool :=
  let np := Polynomial.normalForm p
  if np == ctx.oneNF then
    if ctx.isDirectBool c then (ctx, false)
    else
      let nc := Polynomial.normalForm c
      ({ ctx with bools := (polyKey nc, nc) :: ctx.bools }, true)
  else if ctx.impliesEq c p then (ctx, false)
  else
    ({ ctx with eqParents := (c, p) :: ctx.eqParents, parents := (c, p) :: ctx.parents }, true)

private theorem ExclCtx.addEqParent_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {c p : Polynomial F}
    (hcp : ∀ a, Satisfies cs a → c.denote a ≠ 0 → c.denote a = p.denote a) :
    (ctx.addEqParent c p).1.Valid cs := by
  unfold ExclCtx.addEqParent
  dsimp only
  split
  · rename_i h1
    split
    · exact hctx
    · dsimp only
      refine ⟨hctx.1, hctx.2.1, hctx.2.2.1, ?_, hctx.2.2.2.2.1, hctx.2.2.2.2.2⟩
      intro pair hmem a valid
      rcases List.mem_cons.mp hmem with rfl | htail
      · have hp1 : p.denote a = 1 := by
          have hd := congrArg (fun x : Polynomial F => x.denote a)
            ((poly_eq_of_beq h1).trans hctx.2.1)
          simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
        by_cases hc0 : c.denote a = 0
        · left; simpa [Polynomial.eval_normalForm] using hc0
        · right; simpa [Polynomial.eval_normalForm, hp1] using hcp a valid hc0
      · exact hctx.2.2.2.1 pair htail a valid
  · split
    · exact hctx
    · dsimp only
      refine ⟨hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, ?_, ?_⟩
      · intro pair hmem a valid hne
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact hcp a valid hne
        · exact hctx.2.2.2.2.1 pair htail a valid hne
      · intro pair hmem a valid hne
        rcases List.mem_cons.mp hmem with rfl | htail
        · rw [← hcp a valid hne]; exact hne
        · exact hctx.2.2.2.2.2 pair htail a valid hne

private def deriveFromTriangular (ctx : ExclCtx F) (u rhs E : Polynomial F)
    (terms : List (Polynomial F)) (keepRhsParent : Bool) : ExclCtx F × Bool :=
  match removeExprNF u terms with
  | some rest =>
      if ctx.isDirectBool u && allPairwiseDirectExcl ctx rest &&
          rest.all (fun t => ctx.impliesEq t E) then
        let r1 := ctx.addZeroProds u rest
        let r2 := r1.1.addEqParent u E
        let r3 := r2.1.addZeroProds rhs rest
        let us := flattenAdd u
        let r3b :=
          if us.length ≥ 2 && allPairwiseDirectExcl ctx us then
            r3.1.addZeroProdGrid us rest
          else (r3.1, false)
        if keepRhsParent then
          let r4 := r3b.1.addEqParent rhs E
          (r4.1, r1.2 || r2.2 || r3.2 || r3b.2 || r4.2)
        else
          (r3b.1, r1.2 || r2.2 || r3.2 || r3b.2)
      else (ctx, false)
  | none => (ctx, false)

private theorem deriveFromTriangular_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {u rhs E : Polynomial F} {terms : List (Polynomial F)}
    {keepRhsParent : Bool}
    (hmul : ∀ a, Satisfies cs a → u.denote a * rhs.denote a = 0)
    (hrhs : ∀ a, (keepRhsParent = true →
        rhs.denote a = E.denote a - (terms.map (·.denote a)).sum) ∧
      (keepRhsParent = false →
        rhs.denote a = (terms.map (·.denote a)).sum - E.denote a)) :
    (deriveFromTriangular ctx u rhs E terms keepRhsParent).1.Valid cs := by
  unfold deriveFromTriangular
  cases hrem : removeExprNF u terms with
  | none => exact hctx
  | some rest =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        obtain ⟨⟨hbool, hpw⟩, hallE⟩ := hcond
        have hcore : ∀ a, Satisfies cs a →
            (∀ v ∈ rest.map (·.denote a), u.denote a * v = 0) ∧
            (u.denote a ≠ 0 → u.denote a = E.denote a) ∧
            (∀ v ∈ rest.map (·.denote a),
              (E.denote a - (u.denote a + (rest.map (·.denote a)).sum)) * v = 0) ∧
            (E.denote a - (u.denote a + (rest.map (·.denote a)).sum) ≠ 0 →
              E.denote a - (u.denote a + (rest.map (·.denote a)).sum) = E.denote a) := by
          intro a valid
          have hu := ctx.isDirectBool_sound hctx hbool valid
          have hpw' : ∀ v ∈ rest.map (·.denote a), v ≠ 0 → (rest.map (·.denote a)).sum = v := by
            intro v hv hne
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
            exact pairwise_direct_excl_sum_eq hctx hpw valid t ht hne
          have heqE : ∀ v ∈ rest.map (·.denote a), v ≠ 0 → v = E.denote a := by
            intro v hv hne
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
            exact ctx.impliesEq_sound hctx (hallE t ht) valid hne
          have hterms := removeExprNF_sum hrem a
          have hmulCore : u.denote a * (E.denote a - (u.denote a + (rest.map (·.denote a)).sum)) = 0 := by
            cases keepRhsParent
            · have h0 := (hrhs a).2 rfl
              rw [hterms] at h0
              have hm := hmul a valid
              rw [h0] at hm
              rcases mul_eq_zero.mp hm with hu0 | hsub0
              · rw [hu0, zero_mul]
              · rw [sub_eq_zero.mp hsub0, sub_self, mul_zero]
            · have h0 := (hrhs a).1 rfl
              rw [hterms] at h0
              have hm := hmul a valid
              rwa [h0] at hm
          exact triangular_excl_core hu hpw' heqE hmulCore
        have hv1 : (ctx.addZeroProds u rest).1.Valid cs :=
          ExclCtx.addZeroProds_valid hctx fun t ht a valid =>
            (hcore a valid).1 (t.denote a) (List.mem_map.mpr ⟨t, ht, rfl⟩)
        have hv2 : ((ctx.addZeroProds u rest).1.addEqParent u E).1.Valid cs :=
          ExclCtx.addEqParent_valid hv1 fun a valid => (hcore a valid).2.1
        have hv3 : (((ctx.addZeroProds u rest).1.addEqParent u E).1.addZeroProds rhs rest).1.Valid cs :=
          ExclCtx.addZeroProds_valid hv2 fun t ht a valid => by
            have hrt := (hcore a valid).2.2.1 (t.denote a) (List.mem_map.mpr ⟨t, ht, rfl⟩)
            have hterms := removeExprNF_sum hrem a
            cases keepRhsParent
            · have h0 := (hrhs a).2 rfl
              rw [h0, hterms]
              rcases mul_eq_zero.mp hrt with hsub0 | ht0
              · rw [sub_eq_zero.mp hsub0, sub_self, zero_mul]
              · rw [ht0, mul_zero]
            · have h0 := (hrhs a).1 rfl
              rwa [h0, hterms]
        have hv3b : (if (flattenAdd u).length ≥ 2 && allPairwiseDirectExcl ctx (flattenAdd u) then
            (((ctx.addZeroProds u rest).1.addEqParent u E).1.addZeroProds rhs rest).1.addZeroProdGrid
              (flattenAdd u) rest
          else ((((ctx.addZeroProds u rest).1.addEqParent u E).1.addZeroProds rhs rest).1, false)).1.Valid cs := by
          split
          · rename_i hpwU
            have hpwU' := (Bool.and_eq_true_iff.mp hpwU).2
            refine ExclCtx.addZeroProdGrid_valid hv3 fun x hx t ht a valid => ?_
            by_cases hx0 : x.denote a = 0
            · simp [hx0]
            · have hsum := pairwise_direct_excl_sum_eq hctx hpwU' valid x hx hx0
              rw [flattenAdd_sum] at hsum
              rw [← hsum]
              exact (hcore a valid).1 (t.denote a) (List.mem_map.mpr ⟨t, ht, rfl⟩)
          · exact hv3
        cases keepRhsParent
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hv3b
        · simp only [↓reduceIte]
          exact ExclCtx.addEqParent_valid hv3b fun a valid => by
            have h0 := (hrhs a).1 rfl
            rw [removeExprNF_sum hrem a] at h0
            simpa only [h0] using (hcore a valid).2.2.2
      · exact hctx

/-- Extract derived pairwise exclusions and parent edges from one product
constraint `u * rhs = 0` in `cs`:
1. Uneliminated `O(K)` prefix-sum exclusion: `u * (t_0 + ... + t_{k-1}) = 0`
   (or negated) with `t_i` pairwise exclusive implies `u * t_j = 0`.
2. Eliminated upper-triangular exclusion: `u * (E - u - ∑ rest) = 0` (or
   `u * (u + ∑ rest - E) = 0`) with boolean `u`, pairwise exclusive `rest`, and
   `t ≠ 0 → t = E` for all `t ∈ rest`. -/
private def deriveFromProduct (ctx : ExclCtx F) (u rhs : Polynomial F) : ExclCtx F × Bool :=
  let sp := splitSigned (flattenSigned rhs)
  let pos := sp.1
  let neg := sp.2
  if neg.isEmpty && pos.length ≥ 2 && allPairwiseDirectExcl ctx pos then
    ctx.addZeroProds u pos
  else if pos.isEmpty && neg.length ≥ 2 && allPairwiseDirectExcl ctx neg then
    ctx.addZeroProds u neg
  else
    let r1 := match pos with
      | [E] => deriveFromTriangular ctx u rhs E neg true
      | _ => (ctx, false)
    let r2 := match neg with
      | [E] => deriveFromTriangular r1.1 u rhs E pos false
      | _ => (r1.1, false)
    (r2.1, r1.2 || r2.2)

private theorem deriveFromProduct_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {u rhs : Polynomial F}
    (hmul : ∀ a, Satisfies cs a → u.denote a * rhs.denote a = 0) :
    (deriveFromProduct ctx u rhs).1.Valid cs := by
  unfold deriveFromProduct
  dsimp only
  cases hsplit : splitSigned (flattenSigned rhs) with
  | mk pos neg =>
      dsimp only
      have hrhsEq : ∀ a, (pos.map (·.denote a)).sum - (neg.map (·.denote a)).sum = rhs.denote a := by
        intro a
        have hs := splitSigned_denote (flattenSigned rhs) a
        rw [hsplit, flattenSigned_denote] at hs
        dsimp only at hs
        exact hs
      split
      · rename_i h1
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨hneg, _⟩, hpw⟩ := h1
        cases neg with
        | cons _ _ => simp at hneg
        | nil =>
            refine ExclCtx.addZeroProds_valid hctx fun t ht a valid => ?_
            by_cases hz : u.denote a * t.denote a = 0
            · exact hz
            · exfalso
              have htne : t.denote a ≠ 0 := right_ne_zero_of_mul hz
              have hsum := pairwise_direct_excl_sum_eq hctx hpw valid t ht htne
              have hr : rhs.denote a = t.denote a := by
                have h := hrhsEq a
                simp only [List.map_nil, List.sum_nil, sub_zero, hsum] at h
                exact h.symm
              rw [← hr] at hz
              exact hz (hmul a valid)
      · split
        · rename_i h2
          simp only [Bool.and_eq_true] at h2
          obtain ⟨⟨hpos, _⟩, hpw⟩ := h2
          cases pos with
          | cons _ _ => simp at hpos
          | nil =>
              refine ExclCtx.addZeroProds_valid hctx fun t ht a valid => ?_
              by_cases hz : u.denote a * t.denote a = 0
              · exact hz
              · exfalso
                have htne : t.denote a ≠ 0 := right_ne_zero_of_mul hz
                have hsum := pairwise_direct_excl_sum_eq hctx hpw valid t ht htne
                have hr : rhs.denote a = -t.denote a := by
                  have h := hrhsEq a
                  simp only [List.map_nil, List.sum_nil, zero_sub, hsum] at h
                  exact h.symm
                have hm := hmul a valid
                rw [hr] at hm
                rcases mul_eq_zero.mp hm with hu0 | htn
                · exact hz (by rw [hu0, zero_mul])
                · exact hz (by rw [neg_eq_zero.mp htn, mul_zero])
        · dsimp only
          have hv1 : (match pos with
              | [E] => deriveFromTriangular ctx u rhs E neg true
              | _ => (ctx, false)).1.Valid cs := by
            cases pos with
            | nil => exact hctx
            | cons E restPos =>
                cases restPos with
                | cons _ _ => exact hctx
                | nil =>
                    refine deriveFromTriangular_valid hctx hmul fun a => ⟨fun _ => ?_, fun h => by cases h⟩
                    have h := hrhsEq a
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
                    exact h.symm
          cases neg with
          | nil => exact hv1
          | cons E restNeg =>
              cases restNeg with
              | cons _ _ => exact hv1
              | nil =>
                  refine deriveFromTriangular_valid hv1 hmul fun a => ⟨(fun h => nomatch h), fun _ => ?_⟩
                  have h := hrhsEq a
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
                  exact h.symm

private def derivePass (ctx : ExclCtx F) : List (Polynomial F) → ExclCtx F × Bool
  | [] => (ctx, false)
  | q :: qs =>
      let r1 := match q with
        | .mul a b =>
            let p1 := deriveFromProduct ctx a b
            let p2 := deriveFromProduct p1.1 b a
            (p2.1, p1.2 || p2.2)
        | _ => (ctx, false)
      let r2 := derivePass r1.1 qs
      (r2.1, r1.2 || r2.2)

private theorem derivePass_valid {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) :
    ∀ {qs : List (Polynomial F)}, (∀ q ∈ qs, q ∈ cs) → (derivePass ctx qs).1.Valid cs
  | [], _ => hctx
  | q :: qs, hsub => by
      unfold derivePass
      dsimp only
      have hq : q ∈ cs := hsub q List.mem_cons_self
      have hqs : ∀ q' ∈ qs, q' ∈ cs := fun q' h' => hsub q' (List.mem_cons_of_mem _ h')
      cases q with
      | mul a b =>
          dsimp only
          have h1 : (deriveFromProduct ctx a b).1.Valid cs :=
            deriveFromProduct_valid hctx fun _ valid => valid (.mul a b) hq
          have h2 : (deriveFromProduct (deriveFromProduct ctx a b).1 b a).1.Valid cs :=
            deriveFromProduct_valid h1 fun _ valid => by
              rw [mul_comm]; exact valid (.mul a b) hq
          exact derivePass_valid h2 hqs
      | const _ | var _ | add _ _ | sub _ _ =>
          dsimp only
          exact derivePass_valid hctx hqs

private def deriveLoop (cs csRev : List (Polynomial F)) : Nat → ExclCtx F → ExclCtx F
  | 0, ctx => ctx
  | fuel + 1, ctx =>
      let r1 := derivePass ctx cs
      let r2 := derivePass r1.1 csRev
      if r1.2 || r2.2 then deriveLoop cs csRev fuel r2.1 else r2.1

private theorem deriveLoop_valid {cs csRev : List (Polynomial F)}
    (hrev : ∀ q ∈ csRev, q ∈ cs) :
    ∀ (fuel : Nat) {ctx : ExclCtx F}, ctx.Valid cs → (deriveLoop cs csRev fuel ctx).Valid cs
  | 0, _, hctx => hctx
  | fuel + 1, ctx, hctx => by
      unfold deriveLoop
      dsimp only
      have h1 : (derivePass ctx cs).1.Valid cs := derivePass_valid hctx fun _ h => h
      have h2 : (derivePass (derivePass ctx cs).1 csRev).1.Valid cs := derivePass_valid h1 hrev
      split
      · exact deriveLoop_valid hrev fuel h2
      · exact h2

/-- Build the pre-normalized exclusion context once for a chip's constraints `cs`,
deriving pairwise exclusions from `O(K)` prefix-sum and eliminated upper-triangular
choice equations before extracting choice-parent edges. -/
def ExclCtx.ofConstraints (cs : List (Polynomial F)) : ExclCtx F :=
  let zeroNF := Polynomial.normalForm (.const (0 : F))
  let oneNF := Polynomial.normalForm (.const (1 : F))
  let normCs := cs.flatMap fun q =>
    let n1 := Polynomial.normalForm q
    let n2 := Polynomial.normalForm (.sub (.const 0) q)
    [(polyKey n1, n1), (polyKey n2, n2)]
  let bools := extractDirectBools cs
  let base0 : ExclCtx F := ⟨zeroNF, oneNF, normCs, bools, [], []⟩
  let base := deriveLoop cs cs.reverse 8 base0
  { base with parents := extractParents base cs ++ base.parents }

theorem ExclCtx.ofConstraints_valid (cs : List (Polynomial F)) :
    (ExclCtx.ofConstraints cs).Valid cs := by
  let normCs := cs.flatMap fun q =>
    let n1 := Polynomial.normalForm q
    let n2 := Polynomial.normalForm (.sub (.const 0) q)
    [(polyKey n1, n1), (polyKey n2, n2)]
  have hnorm : ∀ pair ∈ normCs, ∀ a, Satisfies cs a → pair.2.denote a = 0 := by
    intro pair hmem a valid
    obtain ⟨q, hq, hpair⟩ := List.mem_flatMap.mp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl
    · simpa [Polynomial.eval_normalForm] using valid q hq
    · have hqz := valid q hq
      simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote, hqz]
  have hbools : ∀ pair ∈ extractDirectBools cs, ∀ a, Satisfies cs a →
      pair.2.denote a = 0 ∨ pair.2.denote a = 1 :=
    fun pair hmem a valid => extractDirectBools_sound hmem valid
  have hbase0 : (ExclCtx.mk (Polynomial.normalForm (.const (0 : F)))
      (Polynomial.normalForm (.const (1 : F))) normCs (extractDirectBools cs) [] []).Valid cs :=
    ⟨rfl, rfl, hnorm, hbools, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hbase : (deriveLoop cs cs.reverse 8
      (ExclCtx.mk (Polynomial.normalForm (.const (0 : F)))
        (Polynomial.normalForm (.const (1 : F))) normCs (extractDirectBools cs) [] [])).Valid cs :=
    deriveLoop_valid (fun _ h => List.mem_reverse.mp h) 8 hbase0
  unfold ExclCtx.ofConstraints
  dsimp only
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
    fun pair hmem a valid hne => ?_⟩
  rcases List.mem_append.mp hmem with h1 | h2
  · exact extractParents_sound hbase h1 valid hne
  · exact hbase.2.2.2.2.2 pair h2 a valid hne

/-- Walk up certified parent edges from `e` up to `fuel` steps, returning `e`
and all reached ancestors (every one is nonzero whenever `e` is nonzero). -/
def ExclCtx.ancestors (ctx : ExclCtx F) : Nat → Polynomial F → List (Polynomial F)
  | 0, e => [e]
  | fuel + 1, e =>
      let en := Polynomial.normalForm e
      let next := ctx.parents.filterMap fun (c, p) =>
        if Polynomial.normalForm c == en then some p else none
      e :: next.flatMap (ctx.ancestors fuel)

theorem ExclCtx.ancestors_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ (fuel : Nat) (e anc : Polynomial F),
      anc ∈ ctx.ancestors fuel e → e.denote a ≠ 0 → anc.denote a ≠ 0
  | 0, e, anc, hmem, hne => by
      simp only [ExclCtx.ancestors, List.mem_singleton] at hmem
      rwa [hmem]
  | fuel + 1, e, anc, hmem, hne => by
      simp only [ExclCtx.ancestors, List.mem_cons, List.mem_flatMap] at hmem
      rcases hmem with rfl | ⟨p, hp, hanc⟩
      · exact hne
      · obtain ⟨⟨c, p'⟩, hcp, hfilt⟩ := List.mem_filterMap.mp hp
        split at hfilt
        · rename_i hcn
          injection hfilt with hpp
          subst hpp
          have hce : c.denote a = e.denote a := denote_eq_of_nf_beq hcn a
          have hpne : p'.denote a ≠ 0 :=
            hctx.2.2.2.2.2 (c, p') hcp a valid (by rwa [hce])
          exact ctx.ancestors_sound hctx valid fuel p' anc hanc hpne
        · cases hfilt

/-- Recursive structural decomposition step of `isExclWith`. -/
def ExclCtx.isExclStep (ctx : ExclCtx F) (rec : Polynomial F → Polynomial F → Bool) :
    Polynomial F → Polynomial F → Bool
  | .add x y, e₂ => rec x e₂ && rec y e₂
  | e₁, .add x y => rec e₁ x && rec e₁ y
  | .mul x y, e₂ => rec x e₂ || rec y e₂
  | e₁, .mul x y => rec e₁ x || rec e₁ y
  | .sub (.const c) x, y =>
      c == 1 && Polynomial.normalForm x == Polynomial.normalForm y && ctx.isDirectBool y
  | y, .sub (.const c) x =>
      c == 1 && Polynomial.normalForm x == Polynomial.normalForm y && ctx.isDirectBool y
  | _, _ => false

private theorem ExclCtx.isExclStep_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a)
    {rec : Polynomial F → Polynomial F → Bool}
    (hrec : ∀ u v, rec u v = true → u.denote a * v.denote a = 0) :
    ∀ e₁ e₂, ctx.isExclStep rec e₁ e₂ = true → e₁.denote a * e₂.denote a = 0
  | .add x y, e₂, h => by
      simp only [ExclCtx.isExclStep, Bool.and_eq_true] at h
      change (x.denote a + y.denote a) * e₂.denote a = 0
      rw [add_mul, hrec x e₂ h.1, hrec y e₂ h.2, add_zero]
  | .const c, .add x y, h | .var c, .add x y, h | .sub c _, .add x y, h | .mul c _, .add x y, h => by
      simp only [ExclCtx.isExclStep, Bool.and_eq_true] at h
      change _ * (x.denote a + y.denote a) = 0
      rw [mul_add, hrec _ x h.1, hrec _ y h.2, add_zero]
  | .mul x y, .const c, h | .mul x y, .var c, h | .mul x y, .sub c _, h | .mul x y, .mul c _, h => by
      simp only [ExclCtx.isExclStep, Bool.or_eq_true] at h
      change (x.denote a * y.denote a) * _ = 0
      rcases h with h1 | h2
      · rw [mul_right_comm, hrec x _ h1, zero_mul]
      · rw [mul_assoc, hrec y _ h2, mul_zero]
  | .const c, .mul x y, h | .var c, .mul x y, h | .sub c _, .mul x y, h => by
      simp only [ExclCtx.isExclStep, Bool.or_eq_true] at h
      change _ * (x.denote a * y.denote a) = 0
      rcases h with h1 | h2
      · rw [← mul_assoc, hrec _ x h1, zero_mul]
      · rw [mul_comm (x.denote a) (y.denote a), ← mul_assoc, hrec _ y h2, zero_mul]
  | .sub (.const c) x, .const k, h | .sub (.const c) x, .var k, h | .sub (.const c) x, .sub k _, h => by
      simp only [ExclCtx.isExclStep, Bool.and_eq_true] at h
      obtain ⟨⟨hc1, hxy⟩, hbool⟩ := h
      have hcEq : c = 1 := beq_iff_eq.mp hc1
      subst hcEq
      have hx : Scalar.Circuit.ArithExpr.denote a x = Scalar.Circuit.ArithExpr.denote a _ :=
        denote_eq_of_nf_beq hxy a
      change (1 - Scalar.Circuit.ArithExpr.denote a x) * Scalar.Circuit.ArithExpr.denote a _ = 0
      rw [hx]
      rcases ctx.isDirectBool_sound hctx hbool valid with hb | hb
      · change Scalar.Circuit.ArithExpr.denote a _ = 0 at hb; simp [hb]
      · change Scalar.Circuit.ArithExpr.denote a _ = 1 at hb; simp [hb]
  | .const k, .sub (.const c) x, h | .var k, .sub (.const c) x, h
  | .sub (.var _) _, .sub (.const c) x, h | .sub (.add _ _) _, .sub (.const c) x, h
  | .sub (.sub _ _) _, .sub (.const c) x, h | .sub (.mul _ _) _, .sub (.const c) x, h => by
      simp only [ExclCtx.isExclStep, Bool.and_eq_true] at h
      obtain ⟨⟨hc1, hxy⟩, hbool⟩ := h
      have hcEq : c = 1 := beq_iff_eq.mp hc1
      subst hcEq
      have hx : Scalar.Circuit.ArithExpr.denote a x = Scalar.Circuit.ArithExpr.denote a _ :=
        denote_eq_of_nf_beq hxy a
      change Scalar.Circuit.ArithExpr.denote a _ * (1 - Scalar.Circuit.ArithExpr.denote a x) = 0
      rw [hx]
      rcases ctx.isDirectBool_sound hctx hbool valid with hb | hb
      · change Scalar.Circuit.ArithExpr.denote a _ = 0 at hb; simp [hb]
      · change Scalar.Circuit.ArithExpr.denote a _ = 1 at hb; simp [hb]
  | .sub (.var _) _, .const _, h | .sub (.var _) _, .var _, h
  | .sub (.var _) _, .sub (.var _) _, h | .sub (.var _) _, .sub (.add _ _) _, h
  | .sub (.var _) _, .sub (.sub _ _) _, h | .sub (.var _) _, .sub (.mul _ _) _, h
  | .sub (.add _ _) _, .const _, h | .sub (.add _ _) _, .var _, h
  | .sub (.add _ _) _, .sub (.var _) _, h | .sub (.add _ _) _, .sub (.add _ _) _, h
  | .sub (.add _ _) _, .sub (.sub _ _) _, h | .sub (.add _ _) _, .sub (.mul _ _) _, h
  | .sub (.sub _ _) _, .const _, h | .sub (.sub _ _) _, .var _, h
  | .sub (.sub _ _) _, .sub (.var _) _, h | .sub (.sub _ _) _, .sub (.add _ _) _, h
  | .sub (.sub _ _) _, .sub (.sub _ _) _, h | .sub (.sub _ _) _, .sub (.mul _ _) _, h
  | .sub (.mul _ _) _, .const _, h | .sub (.mul _ _) _, .var _, h
  | .sub (.mul _ _) _, .sub (.var _) _, h | .sub (.mul _ _) _, .sub (.add _ _) _, h
  | .sub (.mul _ _) _, .sub (.sub _ _) _, h | .sub (.mul _ _) _, .sub (.mul _ _) _, h
  | .const _, .const _, h | .const _, .var _, h
  | .const _, .sub (.var _) _, h | .const _, .sub (.add _ _) _, h
  | .const _, .sub (.sub _ _) _, h | .const _, .sub (.mul _ _) _, h
  | .var _, .const _, h | .var _, .var _, h
  | .var _, .sub (.var _) _, h | .var _, .sub (.add _ _) _, h
  | .var _, .sub (.sub _ _) _, h | .var _, .sub (.mul _ _) _, h => by
      simp [ExclCtx.isExclStep] at h

/-- Recognize a syntactic complement `1 - x` in any form produced by the
compiler (`1 - x`, `(-1) * x + 1`, `1 + (-1) * x`, `x * (-1) + 1`, `1 + x * (-1)`). -/
def complementOf : Polynomial F → Option (Polynomial F)
  | .sub (.const c) x => if c = 1 then some x else none
  | .add (.mul (.const c) x) (.const d) => if c = -1 && d = 1 then some x else none
  | .add (.mul x (.const c)) (.const d) => if c = -1 && d = 1 then some x else none
  | .add (.const d) (.mul (.const c) x) => if c = -1 && d = 1 then some x else none
  | .add (.const d) (.mul x (.const c)) => if c = -1 && d = 1 then some x else none
  | _ => none

theorem complementOf_sound {e x : Polynomial F} (h : complementOf e = some x) (a : Nat → F) :
    e.denote a = 1 - x.denote a := by
  unfold complementOf at h
  split at h
  · split at h
    · rename_i hc; injection h with hx; subst hc; subst hx; rfl
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with hx; subst hx
      simp [Scalar.Circuit.ArithExpr.denote, hc.1, hc.2, sub_eq_add_neg, add_comm]
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with hx; subst hx
      simp [Scalar.Circuit.ArithExpr.denote, hc.1, hc.2, sub_eq_add_neg, add_comm]
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with hx; subst hx
      simp [Scalar.Circuit.ArithExpr.denote, hc.1, hc.2, sub_eq_add_neg]
    · cases h
  · split at h
    · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with hx; subst hx
      simp [Scalar.Circuit.ArithExpr.denote, hc.1, hc.2, sub_eq_add_neg]
    · cases h
  · cases h

private def isComplementExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  match complementOf e₁ with
  | some x => Polynomial.normalForm x == Polynomial.normalForm e₂ && ctx.isDirectBool e₂
  | none => false

private theorem isComplementExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : isComplementExcl ctx e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 := by
  unfold isComplementExcl at h
  cases hc : complementOf e₁ with
  | none => simp [hc] at h
  | some x =>
      simp only [hc, Bool.and_eq_true] at h
      rw [complementOf_sound hc a, denote_eq_of_nf_beq h.1 a]
      rcases ctx.isDirectBool_sound hctx h.2 valid with hb | hb <;> simp [hb]

/-- Multi-term complement exclusion: `e₁ = E - (e₂ + ∑ rest)` where `e₂ ≠ 0 → e₂ = E`
and `e₂` is directly exclusive with every `t ∈ rest`, so `e₁ * e₂ = 0`. -/
private def isSignedComplementExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  let sp := splitSigned (flattenSigned e₁)
  match sp.1 with
  | [E] =>
      match removeExprNF e₂ sp.2 with
      | some rest =>
          ctx.impliesEq e₂ E && rest.all (ctx.isDirectExcl e₂)
      | none => false
  | _ => false

private theorem isSignedComplementExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : isSignedComplementExcl ctx e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 := by
  unfold isSignedComplementExcl at h
  dsimp only at h
  cases hsplit : splitSigned (flattenSigned e₁) with
  | mk pos neg =>
      rw [hsplit] at h
      dsimp only at h
      cases pos with
      | nil => simp at h
      | cons E restPos =>
          cases restPos with
          | cons _ _ => simp at h
          | nil =>
              dsimp only at h
              cases hrem : removeExprNF e₂ neg with
              | none => rw [hrem] at h; simp at h
              | some rest =>
                  rw [hrem] at h
                  simp only [Bool.and_eq_true, List.all_eq_true] at h
                  obtain ⟨himp, hall⟩ := h
                  by_cases h2 : e₂.denote a = 0
                  · simp [h2]
                  · have hE : e₂.denote a = E.denote a := ctx.impliesEq_sound hctx himp valid h2
                    have hrest0 : (rest.map (·.denote a)).sum = 0 := by
                      apply List.sum_eq_zero
                      intro v hv
                      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
                      exact (mul_eq_zero.mp (ctx.isDirectExcl_sound hctx (hall t ht) valid)).resolve_left h2
                    have hneg : (neg.map (·.denote a)).sum =
                        e₂.denote a + (rest.map (·.denote a)).sum := removeExprNF_sum hrem a
                    have he1 : e₁.denote a = E.denote a - (neg.map (·.denote a)).sum := by
                      have hs := splitSigned_denote (flattenSigned e₁) a
                      rw [hsplit, flattenSigned_denote] at hs
                      dsimp only at hs
                      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hs.symm
                    rw [he1, hneg, hrest0, add_zero, hE, sub_self, zero_mul]

/-- Check mutual exclusion (`e₁ * e₂ = 0`) using direct constraints, certified
choice-tree ancestry, complement, sum decomposition, and product inheritance. -/
def ExclCtx.isExclWith (ctx : ExclCtx F) : Nat → Polynomial F → Polynomial F → Bool
  | 0, e₁, e₂ => ctx.isDirectExcl e₁ e₂
  | fuel + 1, e₁, e₂ =>
      if ctx.isDirectExcl e₁ e₂ then true
      else if isComplementExcl ctx e₁ e₂ || isComplementExcl ctx e₂ e₁ ||
              isSignedComplementExcl ctx e₁ e₂ || isSignedComplementExcl ctx e₂ e₁ then true
      else
        let a₁ := ctx.ancestors 8 e₁
        let a₂ := ctx.ancestors 8 e₂
        if a₁.any (fun x => a₂.any (ctx.isDirectExcl x)) then true
        else ctx.isExclStep (ctx.isExclWith fuel) e₁ e₂

theorem ExclCtx.isExclWith_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ (fuel : Nat) (e₁ e₂ : Polynomial F),
      ctx.isExclWith fuel e₁ e₂ = true → e₁.denote a * e₂.denote a = 0
  | 0, e₁, e₂, h => ctx.isDirectExcl_sound hctx h valid
  | fuel + 1, e₁, e₂, h => by
      unfold ExclCtx.isExclWith at h
      by_cases hdir : ctx.isDirectExcl e₁ e₂ = true
      · exact ctx.isDirectExcl_sound hctx hdir valid
      rw [if_neg hdir] at h
      by_cases hcomp : (isComplementExcl ctx e₁ e₂ || isComplementExcl ctx e₂ e₁ ||
          isSignedComplementExcl ctx e₁ e₂ || isSignedComplementExcl ctx e₂ e₁) = true
      · simp only [Bool.or_eq_true] at hcomp
        rcases hcomp with ((h1 | h2) | h3) | h4
        · exact isComplementExcl_sound hctx h1 valid
        · rw [mul_comm]; exact isComplementExcl_sound hctx h2 valid
        · exact isSignedComplementExcl_sound hctx h3 valid
        · rw [mul_comm]; exact isSignedComplementExcl_sound hctx h4 valid
      rw [if_neg hcomp] at h
      dsimp only at h
      by_cases hanc : ((ctx.ancestors 8 e₁).any
          (fun x => (ctx.ancestors 8 e₂).any (ctx.isDirectExcl x))) = true
      · obtain ⟨x, hx, hya⟩ := List.any_eq_true.mp hanc
        obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hya
        by_contra hmul
        have h1 : e₁.denote a ≠ 0 := left_ne_zero_of_mul hmul
        have h2 : e₂.denote a ≠ 0 := right_ne_zero_of_mul hmul
        have hxne := ctx.ancestors_sound hctx valid 8 e₁ x hx h1
        have hyne := ctx.ancestors_sound hctx valid 8 e₂ y hy h2
        exact mul_ne_zero hxne hyne (ctx.isDirectExcl_sound hctx hxy valid)
      rw [if_neg hanc] at h
      exact ctx.isExclStep_sound hctx valid (ctx.isExclWith_sound hctx valid fuel) e₁ e₂ h

def ExclCtx.isExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  ctx.isExclWith 8 e₁ e₂

theorem ExclCtx.isExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : ctx.isExcl e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 :=
  ctx.isExclWith_sound hctx valid 8 e₁ e₂ h

private def isSignedComplementBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  let sp := splitSigned (flattenSigned e)
  match sp.1 with
  | [E] =>
      !sp.2.isEmpty && Polynomial.normalForm E == ctx.oneNF &&
        sp.2.all ctx.isDirectBool && allPairwiseDirectExcl ctx sp.2
  | _ => false

private theorem pairwise_bool_sum_zero_or_one {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ {ts : List (Polynomial F)},
      (∀ t ∈ ts, ctx.isDirectBool t = true) →
      allPairwiseDirectExcl ctx ts = true →
      (ts.map (·.denote a)).sum = 0 ∨ (ts.map (·.denote a)).sum = 1
  | [], _, _ => Or.inl rfl
  | t :: ts, hbool, hpw => by
      simp only [allPairwiseDirectExcl, Bool.and_eq_true, List.all_eq_true] at hpw
      rcases ctx.isDirectBool_sound hctx (hbool t List.mem_cons_self) valid with ht0 | ht1
      · have ih := pairwise_bool_sum_zero_or_one hctx valid
          (fun y hy => hbool y (List.mem_cons_of_mem _ hy)) hpw.2
        simpa [ht0] using ih
      · have hts0 : (ts.map (·.denote a)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
          have hm := ctx.isDirectExcl_sound hctx (hpw.1 y hy) valid
          simpa [ht1] using hm
        right
        simp [ht1, hts0]

private theorem isSignedComplementBool_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e : Polynomial F} (h : isSignedComplementBool ctx e = true)
    {a : Nat → F} (valid : Satisfies cs a) : e.denote a = 0 ∨ e.denote a = 1 := by
  unfold isSignedComplementBool at h
  dsimp only at h
  cases hsplit : splitSigned (flattenSigned e) with
  | mk pos neg =>
      rw [hsplit] at h
      dsimp only at h
      cases pos with
      | nil => simp at h
      | cons E restPos =>
          cases restPos with
          | cons _ _ => simp at h
          | nil =>
              dsimp only at h
              simp only [Bool.and_eq_true, List.all_eq_true] at h
              obtain ⟨⟨⟨_, hE1⟩, hbools⟩, hpw⟩ := h
              have hE : E.denote a = 1 := by
                have hd := congrArg (fun x : Polynomial F => x.denote a)
                  ((poly_eq_of_beq hE1).trans hctx.2.1)
                simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
              have he : e.denote a = 1 - (neg.map (·.denote a)).sum := by
                have hs := splitSigned_denote (flattenSigned e) a
                rw [hsplit, flattenSigned_denote] at hs
                dsimp only at hs
                simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hE] using hs.symm
              rw [he]
              rcases pairwise_bool_sum_zero_or_one hctx valid hbools hpw with h0 | h1
              · right; simp [h0]
              · left; simp [h1]

/-- Check that `e` is boolean (`0` or `1`) on every assignment satisfying `cs`. -/
def ExclCtx.isBoolWith (ctx : ExclCtx F) : Nat → Polynomial F → Bool
  | 0, e => ctx.isDirectBool e
  | fuel + 1, e =>
      if ctx.isDirectBool e || isSignedComplementBool ctx e then true
      else match complementOf e with
      | some x => ctx.isBoolWith fuel x
      | none => match e with
        | .add x y =>
            ctx.isBoolWith fuel x && ctx.isBoolWith fuel y && ctx.isExclWith 8 x y
        | .mul x y =>
            ctx.isBoolWith fuel x && ctx.isBoolWith fuel y
        | _ => false

theorem ExclCtx.isBoolWith_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ (fuel : Nat) (e : Polynomial F),
      ctx.isBoolWith fuel e = true → e.denote a = 0 ∨ e.denote a = 1
  | 0, e, h => ctx.isDirectBool_sound hctx h valid
  | fuel + 1, e, h => by
      unfold ExclCtx.isBoolWith at h
      by_cases hdir : (ctx.isDirectBool e || isSignedComplementBool ctx e) = true
      · rcases Bool.or_eq_true_iff.mp hdir with hd | hs
        · exact ctx.isDirectBool_sound hctx hd valid
        · exact isSignedComplementBool_sound hctx hs valid
      rw [if_neg hdir] at h
      cases hcomp : complementOf e with
      | some x =>
          simp only [hcomp] at h
          rw [complementOf_sound hcomp a]
          rcases ctx.isBoolWith_sound hctx valid fuel x h with hx0 | hx1
          · right; simp [hx0]
          · left; simp [hx1]
      | none =>
          simp only [hcomp] at h
          cases e with
          | add x y =>
              simp only [Bool.and_eq_true] at h
              obtain ⟨⟨hx, hy⟩, hex⟩ := h
              have hbx := ctx.isBoolWith_sound hctx valid fuel x hx
              have hby := ctx.isBoolWith_sound hctx valid fuel y hy
              have hmul := ctx.isExclWith_sound hctx valid 8 x y hex
              change x.denote a + y.denote a = 0 ∨ x.denote a + y.denote a = 1
              rcases hbx with hx0 | hx1 <;> rcases hby with hy0 | hy1
              · left; simp [hx0, hy0]
              · right; simp [hx0, hy1]
              · right; simp [hx1, hy0]
              · simp [hx1, hy1] at hmul
          | mul x y =>
              simp only [Bool.and_eq_true] at h
              change x.denote a * y.denote a = 0 ∨ x.denote a * y.denote a = 1
              rcases ctx.isBoolWith_sound hctx valid fuel x h.1 with hx | hx <;>
                rcases ctx.isBoolWith_sound hctx valid fuel y h.2 with hy | hy <;>
                simp [hx, hy]
          | const _ | var _ | sub _ _ => simp at h

def ExclCtx.isBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  ctx.isBoolWith 8 e

theorem ExclCtx.isBool_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e : Polynomial F} (h : ctx.isBool e = true)
    {a : Nat → F} (valid : Satisfies cs a) : e.denote a = 0 ∨ e.denote a = 1 :=
  ctx.isBoolWith_sound hctx valid 8 e h

private def isZeroWhenCompOn (ctx : ExclCtx F) (e p : Polynomial F) : Bool :=
  match complementOf e with
  | some c => ctx.isExcl c p
  | none => false

private theorem isZeroWhenCompOn_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e p : Polynomial F} (h : isZeroWhenCompOn ctx e p = true)
    {a : Nat → F} (valid : Satisfies cs a) (he0 : e.denote a = 0) : p.denote a = 0 := by
  unfold isZeroWhenCompOn at h
  cases hc : complementOf e with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      have hce : 1 - c.denote a = 0 := (complementOf_sound hc a).symm.trans he0
      have hc1 : c.denote a = 1 := (sub_eq_zero.mp hce).symm
      have hmul := ctx.isExcl_sound hctx h valid
      simpa [hc1] using hmul

/-- Check that `p` vanishes whenever `e` vanishes (`e = 0 → p = 0`) on every
assignment satisfying `cs`. Lets already-gated deg-2 lookup arguments avoid an
extra multiplication by `e` during `C2` compaction. -/
def ExclCtx.isZeroWhenOffWith (ctx : ExclCtx F) : Nat → Polynomial F → Polynomial F → Bool
  | 0, _, p => Polynomial.normalForm p == ctx.zeroNF
  | fuel + 1, e, p =>
      if Polynomial.normalForm p == ctx.zeroNF then true
      else if Polynomial.normalForm p == Polynomial.normalForm e then true
      else if isZeroWhenCompOn ctx e p then true
      else if ctx.isZeroOf (.mul (.sub (.const 1) e) p) ||
              ctx.isZeroOf (.mul p (.sub (.const 1) e)) then true
      else if (ctx.ancestors 8 p).any (fun anc => Polynomial.normalForm anc == Polynomial.normalForm e) then true
      else match p with
      | .mul x y =>
          ctx.isZeroWhenOffWith fuel e x || ctx.isZeroWhenOffWith fuel e y
      | .add x y =>
          ctx.isZeroWhenOffWith fuel e x && ctx.isZeroWhenOffWith fuel e y
      | .sub x y =>
          ctx.isZeroWhenOffWith fuel e x && ctx.isZeroWhenOffWith fuel e y
      | _ =>
          match e with
          | .add e₁ e₂ =>
              if ctx.isBoolWith 6 e₁ && ctx.isBoolWith 6 e₂ && ctx.isExclWith 8 e₁ e₂ then
                ctx.isZeroWhenOffWith fuel e₁ p || ctx.isZeroWhenOffWith fuel e₂ p
              else false
          | _ => false

theorem ExclCtx.isZeroWhenOffWith_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ (fuel : Nat) (e p : Polynomial F),
      ctx.isZeroWhenOffWith fuel e p = true → e.denote a = 0 → p.denote a = 0
  | 0, _, p, h, _ => by
      have hd := congrArg (fun x : Polynomial F => x.denote a) ((poly_eq_of_beq h).trans hctx.1)
      simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
  | fuel + 1, e, p, h, he0 => by
      unfold ExclCtx.isZeroWhenOffWith at h
      by_cases hp0 : (Polynomial.normalForm p == ctx.zeroNF) = true
      · have hd := congrArg (fun x : Polynomial F => x.denote a) ((poly_eq_of_beq hp0).trans hctx.1)
        simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
      rw [if_neg hp0] at h
      by_cases hpe : (Polynomial.normalForm p == Polynomial.normalForm e) = true
      · exact (denote_eq_of_nf_beq hpe a).trans he0
      rw [if_neg hpe] at h
      by_cases hcomp : isZeroWhenCompOn ctx e p = true
      · exact isZeroWhenCompOn_sound hctx hcomp valid he0
      rw [if_neg hcomp] at h
      by_cases hguard : (ctx.isZeroOf (.mul (.sub (.const 1) e) p) ||
          ctx.isZeroOf (.mul p (.sub (.const 1) e))) = true
      · rcases Bool.or_eq_true_iff.mp hguard with h1 | h2
        · have hz := ctx.isZeroOf_sound hctx h1 valid
          simpa [Scalar.Circuit.ArithExpr.denote, he0] using hz
        · have hz := ctx.isZeroOf_sound hctx h2 valid
          simpa [Scalar.Circuit.ArithExpr.denote, he0] using hz
      rw [if_neg hguard] at h
      by_cases hanc : ((ctx.ancestors 8 p).any
          (fun anc => Polynomial.normalForm anc == Polynomial.normalForm e)) = true
      · obtain ⟨anc, hmem, hEq⟩ := List.any_eq_true.mp hanc
        have hance : anc.denote a = e.denote a := denote_eq_of_nf_beq hEq a
        by_contra hpne
        exact ctx.ancestors_sound hctx valid 8 p anc hmem hpne (hance.trans he0)
      rw [if_neg hanc] at h
      cases p with
      | mul x y =>
          simp only [Bool.or_eq_true] at h
          change ArithExpr.denote a x * ArithExpr.denote a y = 0
          rcases h with hx | hy
          · rw [ctx.isZeroWhenOffWith_sound hctx valid fuel e x hx he0, zero_mul]
          · rw [ctx.isZeroWhenOffWith_sound hctx valid fuel e y hy he0, mul_zero]
      | add x y =>
          simp only [Bool.and_eq_true] at h
          change ArithExpr.denote a x + ArithExpr.denote a y = 0
          rw [ctx.isZeroWhenOffWith_sound hctx valid fuel e x h.1 he0,
              ctx.isZeroWhenOffWith_sound hctx valid fuel e y h.2 he0, add_zero]
      | sub x y =>
          simp only [Bool.and_eq_true] at h
          change ArithExpr.denote a x - ArithExpr.denote a y = 0
          rw [ctx.isZeroWhenOffWith_sound hctx valid fuel e x h.1 he0,
              ctx.isZeroWhenOffWith_sound hctx valid fuel e y h.2 he0, sub_zero]
      | const _ | var _ =>
          cases e with
          | add e₁ e₂ =>
              by_cases hcond : (ctx.isBoolWith 6 e₁ && ctx.isBoolWith 6 e₂ && ctx.isExclWith 8 e₁ e₂) = true
              · simp only [hcond, ↓reduceIte, Bool.false_eq_true] at h
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨⟨hb1, hb2⟩, hex⟩ := hcond
                have h1 : Scalar.Circuit.ArithExpr.denote a e₁ = 0 ∨ Scalar.Circuit.ArithExpr.denote a e₁ = 1 :=
                  ctx.isBoolWith_sound hctx valid 6 e₁ hb1
                have h2 : Scalar.Circuit.ArithExpr.denote a e₂ = 0 ∨ Scalar.Circuit.ArithExpr.denote a e₂ = 1 :=
                  ctx.isBoolWith_sound hctx valid 6 e₂ hb2
                have hmul : Scalar.Circuit.ArithExpr.denote a e₁ * Scalar.Circuit.ArithExpr.denote a e₂ = 0 :=
                  ctx.isExclWith_sound hctx valid 8 e₁ e₂ hex
                have hsum0 : Scalar.Circuit.ArithExpr.denote a e₁ + Scalar.Circuit.ArithExpr.denote a e₂ = 0 := he0
                have ⟨he1, he2⟩ : Scalar.Circuit.ArithExpr.denote a e₁ = 0 ∧ Scalar.Circuit.ArithExpr.denote a e₂ = 0 := by
                  rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
                  · exact ⟨h10, h20⟩
                  · rw [h10, h21, zero_add] at hsum0; exact absurd hsum0 one_ne_zero
                  · rw [h11, h20, add_zero] at hsum0; exact absurd hsum0 one_ne_zero
                  · rw [h11, h21, one_mul] at hmul; exact absurd hmul one_ne_zero
                rcases Bool.or_eq_true_iff.mp h with hleft | hright
                · exact ctx.isZeroWhenOffWith_sound hctx valid fuel e₁ _ hleft he1
                · exact ctx.isZeroWhenOffWith_sound hctx valid fuel e₂ _ hright he2
              · simp [hcond] at h
          | const _ | var _ | sub _ _ | mul _ _ => simp at h

def ExclCtx.isZeroWhenOff (ctx : ExclCtx F) (e p : Polynomial F) : Bool :=
  ctx.isZeroWhenOffWith 8 e p

theorem ExclCtx.isZeroWhenOff_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e p : Polynomial F} (h : ctx.isZeroWhenOff e p = true)
    {a : Nat → F} (valid : Satisfies cs a) (he0 : e.denote a = 0) : p.denote a = 0 :=
  ctx.isZeroWhenOffWith_sound hctx valid 8 e p h he0

/-- Canonical gated argument word for intra-chip raw-packet compaction (`C2`):
leaves `p` unmultiplied when `isZeroWhenOff` already proves `e = 0 → p = 0`,
and otherwise gates by `e * p`. -/
def ExclCtx.gatedWord (ctx : ExclCtx F) (e p : Polynomial F) : Polynomial F :=
  if ctx.isZeroWhenOff e p then p else Polynomial.simplify (.mul e p)

theorem ExclCtx.gatedWord_active {ctx : ExclCtx F} {e p : Polynomial F} {a : Nat → F}
    (he1 : e.denote a = 1) :
    (ctx.gatedWord e p).denote a = p.denote a := by
  unfold ExclCtx.gatedWord
  split
  · rfl
  · simp [Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote, he1]

theorem ExclCtx.gatedWord_inactive {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e p : Polynomial F} {a : Nat → F}
    (valid : Satisfies cs a) (he0 : e.denote a = 0) :
    (ctx.gatedWord e p).denote a = 0 := by
  unfold ExclCtx.gatedWord
  split
  · exact ctx.isZeroWhenOff_sound hctx (by assumption) valid he0
  · simp [Polynomial.denote_simplify, Scalar.Circuit.ArithExpr.denote, he0]

/-- Check pairwise mutual exclusion across every distinct pair using `ctx.isExcl`. -/
def ExclCtx.allPairwiseExcl (ctx : ExclCtx F) : List (Polynomial F) → Bool
  | [] => true
  | x :: xs => xs.all (ctx.isExcl x) && ctx.allPairwiseExcl xs

private theorem sum_map_cons_denote (f : Nat → Polynomial F) (k : Nat) (ks : List Nat) (a : Nat → F) :
    (sum ((k :: ks).map f)).denote a = (f k).denote a + (sum (ks.map f)).denote a := by
  simp only [sum_denote, List.map_cons, List.sum_cons]

private theorem sum_map_eq_zero_of_all {f : Nat → Polynomial F} {ks : List Nat} {a : Nat → F}
    (h : ∀ k ∈ ks, (f k).denote a = 0) : (sum (ks.map f)).denote a = 0 := by
  rw [sum_denote]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  exact h k hk

/-- Master bucket-superposition theorem for `C2` intra-chip raw-packet compaction:
if every lookup in `B` has a certified boolean enable and all pairs in `B` are
certified mutually exclusive under `cs`, then on any satisfying assignment `a`,
either all enables in `B` vanish (and the summed enable and every summed
`gatedWord` vanish), or a unique `k ∈ B` has enable `1` (and the summed enable
is `1` and every summed `gatedWord` equals `f k`). -/
theorem ExclCtx.allPairwiseExcl_cases {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {enables : Nat → Polynomial F} {B : List Nat}
    (hbool : ∀ k ∈ B, ctx.isBool (enables k) = true)
    (hexcl : ctx.allPairwiseExcl (B.map enables) = true)
    {a : Nat → F} (valid : Satisfies cs a) :
    ((∀ k ∈ B, (enables k).denote a = 0) ∧
      (sum (B.map enables)).denote a = 0 ∧
      ∀ (f : Nat → Polynomial F),
        (sum (B.map fun k => ctx.gatedWord (enables k) (f k))).denote a = 0) ∨
    (∃ k ∈ B,
      (enables k).denote a = 1 ∧
      (∀ k' ∈ B, k' ≠ k → (enables k').denote a = 0) ∧
      (sum (B.map enables)).denote a = 1 ∧
      ∀ (f : Nat → Polynomial F),
        (sum (B.map fun k => ctx.gatedWord (enables k) (f k))).denote a = (f k).denote a) := by
  induction B with
  | nil =>
      left
      refine ⟨(fun _ h => by cases h), ?_, fun _ => ?_⟩ <;>
        simp [sum_denote]
  | cons k ks ih =>
      simp only [List.map_cons, ExclCtx.allPairwiseExcl, Bool.and_eq_true, List.all_eq_true,
        List.mem_map] at hexcl
      have hhead : ∀ k' ∈ ks, ctx.isExcl (enables k) (enables k') = true := fun k' hk' =>
        hexcl.1 _ ⟨k', hk', rfl⟩
      have hbk := ctx.isBool_sound hctx (hbool k List.mem_cons_self) valid
      rcases hbk with hk0 | hk1
      · have hih := ih (fun k' hk' => hbool k' (List.mem_cons_of_mem _ hk')) hexcl.2
        rcases hih with ⟨hall0, hsum0, hgate0⟩ | ⟨k0, hk0mem, hk01, hrest0, hsum1, hgate1⟩
        · left
          refine ⟨?_, ?_, ?_⟩
          · intro k' hk'
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exact hk0
            · exact hall0 k' hk'
          · rw [sum_map_cons_denote, hk0, hsum0, zero_add]
          · intro f
            rw [sum_map_cons_denote, ctx.gatedWord_inactive hctx valid hk0, hgate0 f, zero_add]
        · right
          refine ⟨k0, List.mem_cons_of_mem _ hk0mem, hk01, ?_, ?_, ?_⟩
          · intro k' hk' hne
            rcases List.mem_cons.mp hk' with rfl | hk'
            · exact hk0
            · exact hrest0 k' hk' hne
          · rw [sum_map_cons_denote, hk0, hsum1, zero_add]
          · intro f
            rw [sum_map_cons_denote, ctx.gatedWord_inactive hctx valid hk0, hgate1 f, zero_add]
      · right
        have hks0 : ∀ k' ∈ ks, (enables k').denote a = 0 := by
          intro k' hk'
          have hmul := ctx.isExcl_sound hctx (hhead k' hk') valid
          simpa [hk1] using hmul
        refine ⟨k, List.mem_cons_self, hk1, ?_, ?_, ?_⟩
        · intro k' hk' hne
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact absurd rfl hne
          · exact hks0 k' hk'
        · rw [sum_map_cons_denote, hk1, sum_map_eq_zero_of_all hks0, add_zero]
        · intro f
          rw [sum_map_cons_denote, ctx.gatedWord_active hk1,
            sum_map_eq_zero_of_all (fun k' hk' => ctx.gatedWord_inactive hctx valid (hks0 k' hk')),
            add_zero]

end Aiur.Optimized.Grouping
