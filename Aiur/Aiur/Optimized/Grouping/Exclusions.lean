import Aiur.Optimized.Grouping.Selection

/-!
# Certified Booleanity, Mutual Exclusion, and Zero-When-Off Checks (`C2`)

Executable, proved-sound checkers over a physical `Chip`'s actual constraint
list `cs : List (Polynomial F)`. Used by `Grouping.certify` to certify
intra-chip mutually-exclusive raw-packet compaction without trusting the
compiler's choice metadata or heuristics.

`ExclCtx.ofConstraints` normalizes and fingerprints `cs` once per member and
extracts certified prefix-sum exclusion cliques and choice-tree `(child, parent)`
edges once per member, so checking every compacted slot and argument word is
fast even on large chips.

Zero `sorry`, standard axioms only (`[propext, Quot.sound]` for definitions).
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

/-! ### Constructive Structurally-Recursive Linear Normalizer

Matches `Aiur.Optimized.LinearNormalization.normalize` bit-for-bit on maximal
affine subexpressions without pulling `WellFounded`/Mathlib tactics into the
definitional closure of `Grouping.Plan`. -/

private def mergeTermWith (lid : Nat) (lv : F)
    (recTail : List (Nat × F) → List (Nat × F)) : List (Nat × F) → List (Nat × F)
  | [] => (lid, lv) :: recTail []
  | (rid, rv) :: rs =>
      if lid = rid then
        if lv + rv = 0 then recTail rs
        else (lid, lv + rv) :: recTail rs
      else if lid < rid then
        (lid, lv) :: recTail ((rid, rv) :: rs)
      else
        (rid, rv) :: mergeTermWith lid lv recTail rs

private def mergeTerms : List (Nat × F) → List (Nat × F) → List (Nat × F)
  | [], right => right
  | (lid, lv) :: ls, right => mergeTermWith lid lv (mergeTerms ls) right

private def termsDenote (terms : List (Nat × F)) (a : Nat → F) : F :=
  (terms.map fun (id, c) => c * a id).sum

private theorem termsDenote_nil (a : Nat → F) : termsDenote ([] : List (Nat × F)) a = 0 := rfl

private theorem termsDenote_cons (id : Nat) (c : F) (rest : List (Nat × F)) (a : Nat → F) :
    termsDenote ((id, c) :: rest) a = c * a id + termsDenote rest a := rfl

private theorem mergeTermWith_denote (lid : Nat) (lv : F)
    (recTail : List (Nat × F) → List (Nat × F)) (tailVal : F) (a : Nat → F)
    (hrec : ∀ rs, termsDenote (recTail rs) a = tailVal + termsDenote rs a) :
    ∀ rs, termsDenote (mergeTermWith lid lv recTail rs) a =
      lv * a lid + tailVal + termsDenote rs a
  | [] => by
      simp only [mergeTermWith, termsDenote_cons, termsDenote_nil, hrec [], add_zero]
  | (rid, rv) :: rs => by
      unfold mergeTermWith
      by_cases hEq : lid = rid
      · rw [if_pos hEq]
        subst hEq
        by_cases hz : lv + rv = 0
        · rw [if_pos hz, hrec rs, termsDenote_cons]
          have h0 : lv * a lid + rv * a lid = 0 := by rw [← add_mul, hz, zero_mul]
          rw [add_assoc (lv * a lid) tailVal, add_left_comm tailVal (rv * a lid),
              ← add_assoc (lv * a lid) (rv * a lid), h0, zero_add]
        · rw [if_neg hz, termsDenote_cons, termsDenote_cons, hrec rs, add_mul]
          exact add_add_add_comm (lv * a lid) (rv * a lid) tailVal (termsDenote rs a)
      · rw [if_neg hEq]
        by_cases hlt : lid < rid
        · rw [if_pos hlt, termsDenote_cons, hrec ((rid, rv) :: rs), add_assoc]
        · rw [if_neg hlt, termsDenote_cons, termsDenote_cons,
              mergeTermWith_denote lid lv recTail tailVal a hrec rs]
          exact add_left_comm (rv * a rid) (lv * a lid + tailVal) (termsDenote rs a)

private theorem mergeTerms_denote (ls rs : List (Nat × F)) (a : Nat → F) :
    termsDenote (mergeTerms ls rs) a = termsDenote ls a + termsDenote rs a := by
  induction ls generalizing rs with
  | nil => simp [mergeTerms, termsDenote]
  | cons head rest ih =>
      rcases head with ⟨lid, lv⟩
      unfold mergeTerms
      rw [mergeTermWith_denote lid lv (mergeTerms rest) (termsDenote rest a) a ih rs,
          termsDenote_cons, add_assoc]

private def scaleTerms (c : F) (terms : List (Nat × F)) : List (Nat × F) :=
  if c = 0 then [] else terms.map fun (id, v) => (id, c * v)

private theorem scaleTerms_denote (c : F) (terms : List (Nat × F)) (a : Nat → F) :
    termsDenote (scaleTerms c terms) a = c * termsDenote terms a := by
  by_cases hc : c = 0
  · simp [scaleTerms, termsDenote, hc]
  · simp only [scaleTerms, if_neg hc]
    induction terms with
    | nil => simp [termsDenote]
    | cons hd tl ih =>
        rcases hd with ⟨id, v⟩
        simp only [List.map_cons, termsDenote, List.sum_cons] at ih ⊢
        rw [ih, mul_add, mul_assoc]

private def termsExpr : List (Nat × F) → Polynomial F
  | [] => .const 0
  | (id, c) :: rest => .add (.mul (.const c) (.var id)) (termsExpr rest)

private theorem termsExpr_denote (terms : List (Nat × F)) (a : Nat → F) :
    (termsExpr terms).denote a = termsDenote terms a := by
  induction terms with
  | nil => simp [termsExpr, termsDenote, Scalar.Circuit.ArithExpr.denote]
  | cons hd tl ih =>
      rcases hd with ⟨id, c⟩
      simpa [termsExpr, termsDenote, Scalar.Circuit.ArithExpr.denote] using
        congrArg (c * a id + ·) ih

private structure LinAffine (F : Type) where
  constant : F
  terms : List (Nat × F)

private def LinAffine.denote (f : LinAffine F) (a : Nat → F) : F :=
  termsDenote f.terms a + f.constant

private def LinAffine.add (l r : LinAffine F) : LinAffine F :=
  ⟨l.constant + r.constant, mergeTerms l.terms r.terms⟩

private def LinAffine.scale (c : F) (f : LinAffine F) : LinAffine F :=
  ⟨c * f.constant, scaleTerms c f.terms⟩

private def LinAffine.expr (f : LinAffine F) : Polynomial F :=
  Polynomial.simplify (.add (termsExpr f.terms) (.const f.constant))

private theorem LinAffine.denote_add (l r : LinAffine F) (a : Nat → F) :
    (l.add r).denote a = l.denote a + r.denote a := by
  simp only [LinAffine.add, LinAffine.denote, mergeTerms_denote]
  exact add_add_add_comm (termsDenote l.terms a) (termsDenote r.terms a) l.constant r.constant

private theorem LinAffine.denote_scale (c : F) (f : LinAffine F) (a : Nat → F) :
    (f.scale c).denote a = c * f.denote a := by
  simp only [LinAffine.scale, LinAffine.denote, scaleTerms_denote]
  exact (mul_add c (termsDenote f.terms a) f.constant).symm

private theorem LinAffine.expr_denote (f : LinAffine F) (a : Nat → F) :
    f.expr.denote a = f.denote a := by
  simp [LinAffine.expr, LinAffine.denote, Polynomial.denote_simplify, termsExpr_denote,
    Scalar.Circuit.ArithExpr.denote]

private inductive LinRes (F : Type) where
  | affine (f : LinAffine F)
  | nonlinear (e : Polynomial F)

private def LinRes.expr : LinRes F → Polynomial F
  | .affine f => f.expr
  | .nonlinear e => e

private def LinRes.denote (r : LinRes F) (a : Nat → F) : F :=
  r.expr.denote a

private def LinRes.add : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r => .affine (l.add r)
  | l, r => .nonlinear (.add l.expr r.expr)

private def LinRes.sub : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r => .affine (l.add (r.scale (-1)))
  | l, r => .nonlinear (.sub l.expr r.expr)

private def LinRes.mul : LinRes F → LinRes F → LinRes F
  | .affine l, .affine r =>
      if l.terms.isEmpty then .affine (r.scale l.constant)
      else if r.terms.isEmpty then .affine (l.scale r.constant)
      else .nonlinear (.mul l.expr r.expr)
  | l, r => .nonlinear (.mul l.expr r.expr)

private theorem LinRes.denote_add (l r : LinRes F) (a : Nat → F) :
    (l.add r).denote a = l.denote a + r.denote a := by
  cases l <;> cases r <;>
    simp [LinRes.add, LinRes.denote, LinRes.expr, LinAffine.expr_denote,
      LinAffine.denote_add, Scalar.Circuit.ArithExpr.denote]

private theorem LinRes.denote_sub (l r : LinRes F) (a : Nat → F) :
    (l.sub r).denote a = l.denote a - r.denote a := by
  cases l <;> cases r <;>
    simp [LinRes.sub, LinRes.denote, LinRes.expr, LinAffine.expr_denote,
      LinAffine.denote_add, LinAffine.denote_scale, Scalar.Circuit.ArithExpr.denote,
      neg_one_mul, sub_eq_add_neg]

private theorem LinRes.denote_mul (l r : LinRes F) (a : Nat → F) :
    (l.mul r).denote a = l.denote a * r.denote a := by
  cases l with
  | nonlinear l => cases r <;> rfl
  | affine l =>
      cases r with
      | nonlinear r => rfl
      | affine r =>
          simp only [LinRes.mul]
          split
          · rename_i hempty
            have hnil : l.terms = [] := List.isEmpty_iff.mp hempty
            simp only [LinRes.denote, LinRes.expr, LinAffine.expr_denote, LinAffine.denote_scale]
            simp [LinAffine.denote, termsDenote, hnil]
          · split
            · rename_i hempty
              have hnil : r.terms = [] := List.isEmpty_iff.mp hempty
              simp only [LinRes.denote, LinRes.expr, LinAffine.expr_denote, LinAffine.denote_scale]
              simp [LinAffine.denote, termsDenote, hnil, mul_comm]
            · rfl

private def linNormalize : Polynomial F → LinRes F
  | .const c => .affine ⟨c, []⟩
  | .var id => .affine ⟨0, [(id, 1)]⟩
  | .add l r => (linNormalize l).add (linNormalize r)
  | .sub l r => (linNormalize l).sub (linNormalize r)
  | .mul l r => (linNormalize l).mul (linNormalize r)

/-- Constructive linear normal form matching `Polynomial.normalizeLinear`
bit-for-bit without introducing `Classical.choice`. -/
def linearNorm (p : Polynomial F) : Polynomial F :=
  (linNormalize p).expr

theorem linearNorm_denote (p : Polynomial F) (a : Nat → F) :
    (linearNorm p).denote a = p.denote a := by
  unfold linearNorm
  change (linNormalize p).denote a = p.denote a
  induction p with
  | const c =>
      simp [linNormalize, LinRes.denote, LinRes.expr, LinAffine.expr_denote,
        LinAffine.denote, termsDenote, Scalar.Circuit.ArithExpr.denote]
  | var id =>
      simp [linNormalize, LinRes.denote, LinRes.expr, LinAffine.expr_denote,
        LinAffine.denote, termsDenote, Scalar.Circuit.ArithExpr.denote]
  | add l r ihl ihr =>
      simpa [linNormalize, LinRes.denote_add, Scalar.Circuit.ArithExpr.denote] using
        congrArg₂ (· + ·) ihl ihr
  | sub l r ihl ihr =>
      simpa [linNormalize, LinRes.denote_sub, Scalar.Circuit.ArithExpr.denote] using
        congrArg₂ (· - ·) ihl ihr
  | mul l r ihl ihr =>
      simpa [linNormalize, LinRes.denote_mul, Scalar.Circuit.ArithExpr.denote] using
        congrArg₂ (· * ·) ihl ihr

private theorem denote_eq_of_nl_beq {p q : Polynomial F}
    (h : (linearNorm p == linearNorm q) = true) (a : Nat → F) :
    p.denote a = q.denote a := by
  have hd := congrArg (fun x : Polynomial F => x.denote a) (poly_eq_of_beq h)
  simpa [linearNorm_denote] using hd

/-- Fixed-size power-of-two bucketed array map (`[propext, Quot.sound]`-only,
zero `Classical.choice`, O(1) lookup and update). -/
private abbrev bucketCount : Nat := 1024

private def bucketIdx (k : UInt64) : Nat :=
  k.toNat % bucketCount

private abbrev KeyMap (α : Type) := Array (List α)

private def emptyKeyMap {α : Type} : KeyMap α :=
  Array.replicate bucketCount []

private def keyMapGet {α : Type} (m : KeyMap α) (k : UInt64) : List α :=
  m[bucketIdx k]?.getD []

private def keyMapInsert {α : Type} (m : KeyMap α) (k : UInt64) (v : α) : KeyMap α :=
  let i := bucketIdx k
  m.setIfInBounds i (v :: m[i]?.getD [])

private def buildKeyMap {α : Type} (entries : List (UInt64 × α)) : KeyMap α :=
  entries.foldl (init := emptyKeyMap) fun acc (k, v) =>
    keyMapInsert acc k v

private theorem mem_keyMapGet_empty {α : Type} (k : UInt64) (v : α) :
    ¬ (v ∈ keyMapGet (emptyKeyMap (α := α)) k) := by
  unfold keyMapGet emptyKeyMap
  rw [Array.getElem?_replicate]
  split <;> simp

private theorem mem_keyMapGet_insert {α : Type} (m : KeyMap α) (ek k : UInt64) (ev v : α)
    (h : v ∈ keyMapGet (keyMapInsert m ek ev) k) :
    v = ev ∨ v ∈ keyMapGet m k := by
  unfold keyMapGet at h ⊢
  unfold keyMapInsert at h
  dsimp only at h
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · rename_i hEq
    split at h
    · simp only [Option.getD_some, List.mem_cons] at h
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (hEq ▸ h')
    · simp at h
  · exact Or.inr h

private theorem mem_buildKeyMap_aux {α : Type} :
    ∀ (entries : List (UInt64 × α)) (acc : KeyMap α) (k : UInt64) (v : α),
      v ∈ keyMapGet (entries.foldl (init := acc) fun m (ek, ev) => keyMapInsert m ek ev) k →
      v ∈ keyMapGet acc k ∨ ∃ ek, (ek, v) ∈ entries
  | [], _, _, _, h => Or.inl h
  | (ek, ev) :: rest, acc, k, v, h => by
      simp only [List.foldl_cons] at h
      rcases mem_buildKeyMap_aux rest (keyMapInsert acc ek ev) k v h with h1 | ⟨ek', h2⟩
      · rcases mem_keyMapGet_insert acc ek k ev v h1 with rfl | h1'
        · exact Or.inr ⟨ek, List.mem_cons_self⟩
        · exact Or.inl h1'
      · exact Or.inr ⟨ek', List.mem_cons_of_mem _ h2⟩

private theorem mem_buildKeyMap {α : Type} (entries : List (UInt64 × α))
    {k : UInt64} {v : α} (h : v ∈ keyMapGet (buildKeyMap entries) k) :
    ∃ ek, (ek, v) ∈ entries := by
  rcases mem_buildKeyMap_aux entries emptyKeyMap k v h with h0 | h1
  · exact False.elim (mem_keyMapGet_empty k v h0)
  · exact h1

/-- Pre-normalized constraint, direct boolean, choice-parent, and certified
prefix-sum clique context for one member chip, backed by `KeyMap` hash
buckets for O(1) lookup on large chips without introducing `Classical.choice`. -/
structure ExclCtx (F : Type) where
  zeroNF : Polynomial F
  oneNF : Polynomial F
  normCs : KeyMap (Polynomial F)
  bools : KeyMap (Polynomial F)
  parents : KeyMap (Polynomial F × Polynomial F)
  cliques : List (List (UInt64 × Polynomial F))

/-- Soundness invariant of an `ExclCtx` relative to a constraint list `cs`. -/
def ExclCtx.Valid (ctx : ExclCtx F) (cs : List (Polynomial F)) : Prop :=
  ctx.zeroNF = Polynomial.normalForm (.const (0 : F)) ∧
  ctx.oneNF = Polynomial.normalForm (.const (1 : F)) ∧
  (∀ k q, q ∈ keyMapGet ctx.normCs k → ∀ a, Satisfies cs a → q.denote a = 0) ∧
  (∀ k q, q ∈ keyMapGet ctx.bools k → ∀ a, Satisfies cs a → q.denote a = 0 ∨ q.denote a = 1) ∧
  (∀ k pair, pair ∈ keyMapGet ctx.parents k → ∀ a, Satisfies cs a → pair.1.denote a ≠ 0 → pair.2.denote a ≠ 0) ∧
  (∀ clique ∈ ctx.cliques, ∀ a, Satisfies cs a →
    ∀ i j : Fin clique.length, i ≠ j →
      (clique[i]).2.denote a * (clique[j]).2.denote a = 0)

/-- Executable check that `p` vanishes on every assignment satisfying `cs`. -/
def ExclCtx.isZeroOf (ctx : ExclCtx F) (p : Polynomial F) : Bool :=
  let n := Polynomial.normalForm p
  if n == ctx.zeroNF then true
  else
    let k := polyKey n
    if (keyMapGet ctx.normCs k).any fun qn => qn == n then true
    else
      let nl := linearNorm p
      if nl == ctx.zeroNF then true
      else
        let kl := polyKey nl
        (keyMapGet ctx.normCs kl).any fun qn => qn == nl

theorem ExclCtx.isZeroOf_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {p : Polynomial F} (h : ctx.isZeroOf p = true)
    {a : Nat → F} (valid : Satisfies cs a) : p.denote a = 0 := by
  unfold ExclCtx.isZeroOf at h
  dsimp only at h
  by_cases hz1 : (Polynomial.normalForm p == ctx.zeroNF) = true
  · have heq : Polynomial.normalForm p = Polynomial.normalForm (.const (0 : F)) :=
      (poly_eq_of_beq hz1).trans hctx.1
    have hd := congrArg (fun x : Polynomial F => x.denote a) heq
    simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote] using hd
  · rw [if_neg hz1] at h
    by_cases hm1 : ((keyMapGet ctx.normCs (polyKey (Polynomial.normalForm p))).any
        fun qn => qn == Polynomial.normalForm p) = true
    · obtain ⟨qn, hmem, hmatch⟩ := List.any_eq_true.mp hm1
      have heq : qn = Polynomial.normalForm p := poly_eq_of_beq hmatch
      have hqz : qn.denote a = 0 := hctx.2.2.1 _ qn hmem a valid
      have hd := congrArg (fun x : Polynomial F => x.denote a) heq.symm
      simpa [Polynomial.eval_normalForm, hqz] using hd
    · rw [if_neg hm1] at h
      by_cases hz2 : (linearNorm p == ctx.zeroNF) = true
      · have heq : linearNorm p = Polynomial.normalForm (.const (0 : F)) :=
          (poly_eq_of_beq hz2).trans hctx.1
        have hd := congrArg (fun x : Polynomial F => x.denote a) heq
        simpa [linearNorm_denote, Polynomial.eval_normalForm,
          Scalar.Circuit.ArithExpr.denote] using hd
      · rw [if_neg hz2] at h
        obtain ⟨qn, hmem, hmatch⟩ := List.any_eq_true.mp h
        have heq : qn = linearNorm p := poly_eq_of_beq hmatch
        have hqz : qn.denote a = 0 := hctx.2.2.1 _ qn hmem a valid
        have hd := congrArg (fun x : Polynomial F => x.denote a) heq.symm
        simpa [linearNorm_denote, hqz] using hd

/-- Direct check that `e` is boolean (`0` or `1`) from `ctx`. -/
def ExclCtx.isDirectBool (ctx : ExclCtx F) (e : Polynomial F) : Bool :=
  let n := Polynomial.normalForm e
  let k := polyKey n
  n == ctx.zeroNF ||
  n == ctx.oneNF ||
  (keyMapGet ctx.bools k).any (fun bn => bn == n) ||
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
  · obtain ⟨bn, hmem, hmatch⟩ := List.any_eq_true.mp hb
    have heq : bn = Polynomial.normalForm e := poly_eq_of_beq hmatch
    have hqb := hctx.2.2.2.1 _ bn hmem a valid
    have hd : e.denote a = bn.denote a := by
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

/-- Check whether `e₁` and `e₂` appear as distinct linearly-normalized members
of a certified mutually-exclusive clique in `ctx.cliques`. -/
def ExclCtx.isCliqueExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  if ctx.cliques.isEmpty then false
  else
    let n₁ := linearNorm e₁
    let n₂ := linearNorm e₂
    if n₁ == n₂ then false
    else
      let k₁ := polyKey n₁
      let k₂ := polyKey n₂
      ctx.cliques.any fun clique =>
        clique.any (fun (k, n) => k == k₁ && n == n₁) &&
        clique.any (fun (k, n) => k == k₂ && n == n₂)

theorem ExclCtx.isCliqueExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : ctx.isCliqueExcl e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 := by
  unfold ExclCtx.isCliqueExcl at h
  by_cases hempty : ctx.cliques.isEmpty = true
  · rw [if_pos hempty] at h; cases h
  · rw [if_neg hempty] at h
    dsimp only at h
    by_cases hsame : (linearNorm e₁ == linearNorm e₂) = true
    · rw [if_pos hsame] at h; cases h
    · rw [if_neg hsame] at h
      obtain ⟨clique, hcmem, hboth⟩ := List.any_eq_true.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hboth
      obtain ⟨p₁, hp₁mem, hp₁eq⟩ := List.any_eq_true.mp h1
      obtain ⟨p₂, hp₂mem, hp₂eq⟩ := List.any_eq_true.mp h2
      have hEq1 : p₁.2 = linearNorm e₁ :=
        poly_eq_of_beq (Bool.and_eq_true_iff.mp hp₁eq).2
      have hEq2 : p₂.2 = linearNorm e₂ :=
        poly_eq_of_beq (Bool.and_eq_true_iff.mp hp₂eq).2
      obtain ⟨i, hi, hp₁idx⟩ := List.mem_iff_getElem.mp hp₁mem
      obtain ⟨j, hj, hp₂idx⟩ := List.mem_iff_getElem.mp hp₂mem
      have hEq1' : (clique[i]'hi).2 = linearNorm e₁ := by rw [hp₁idx]; exact hEq1
      have hEq2' : (clique[j]'hj).2 = linearNorm e₂ := by rw [hp₂idx]; exact hEq2
      have hij : (⟨i, hi⟩ : Fin clique.length) ≠ ⟨j, hj⟩ := by
        intro heq
        have hijVal : i = j := congrArg Fin.val heq
        subst hijVal
        have hnf : linearNorm e₁ = linearNorm e₂ := hEq1'.symm.trans hEq2'
        exact hsame ((Polynomial.beq_eq _ _).mpr hnf)
      have hmul := hctx.2.2.2.2.2 clique hcmem a valid ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.getElem_fin, hEq1', hEq2', linearNorm_denote] at hmul
      exact hmul

/-- Direct check that `e₁ * e₂ = 0` follows immediately from `ctx` (either a
direct constraint or a certified prefix-sum clique). -/
def ExclCtx.isDirectExcl (ctx : ExclCtx F) (e₁ e₂ : Polynomial F) : Bool :=
  ctx.isZeroOf (.mul e₁ e₂) || ctx.isZeroOf (.mul e₂ e₁) || ctx.isCliqueExcl e₁ e₂

theorem ExclCtx.isDirectExcl_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e₁ e₂ : Polynomial F} (h : ctx.isDirectExcl e₁ e₂ = true)
    {a : Nat → F} (valid : Satisfies cs a) : e₁.denote a * e₂.denote a = 0 := by
  unfold ExclCtx.isDirectExcl at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h1 | h2) | h3
  · simpa [Scalar.Circuit.ArithExpr.denote] using ctx.isZeroOf_sound hctx h1 valid
  · have hz := ctx.isZeroOf_sound hctx h2 valid
    simpa [Scalar.Circuit.ArithExpr.denote, mul_comm] using hz
  · exact ctx.isCliqueExcl_sound hctx h3 valid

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

/-- Decompose an additive/subtractive polynomial into positive and negative
summands `(pos, neg)` with `(pos.map denote).sum - (neg.map denote).sum = p.denote a`
over every field `F` (including characteristic 2). -/
def splitSignedAdd : Polynomial F → List (Polynomial F) × List (Polynomial F)
  | .const c => if c = 0 then ([], []) else ([.const c], [])
  | .add a b =>
      let (pa, na) := splitSignedAdd a
      let (pb, nb) := splitSignedAdd b
      (pa ++ pb, na ++ nb)
  | .sub a b =>
      let (pa, na) := splitSignedAdd a
      let (pb, nb) := splitSignedAdd b
      (pa ++ nb, na ++ pb)
  | .mul a b =>
      match a, b with
      | .const c, x => if c = -1 then ([], [x]) else ([.mul (.const c) x], [])
      | x, .const c => if c = -1 then ([], [x]) else ([.mul x (.const c)], [])
      | x, y => ([.mul x y], [])
  | .var v => ([.var v], [])

theorem splitSignedAdd_denote (p : Polynomial F) (a : Nat → F) :
    ((splitSignedAdd p).1.map fun q => q.denote a).sum -
      ((splitSignedAdd p).2.map fun q => q.denote a).sum = p.denote a := by
  induction p with
  | const c =>
      unfold splitSignedAdd
      split
      · rename_i hc; simp [Scalar.Circuit.ArithExpr.denote, hc]
      · simp [Scalar.Circuit.ArithExpr.denote]
  | var v =>
      simp [splitSignedAdd, Scalar.Circuit.ArithExpr.denote]
  | add x y ihx ihy =>
      simp only [splitSignedAdd, List.map_append, List.sum_append]
      calc _ = (((splitSignedAdd x).1.map fun q => q.denote a).sum -
                ((splitSignedAdd x).2.map fun q => q.denote a).sum) +
               (((splitSignedAdd y).1.map fun q => q.denote a).sum -
                ((splitSignedAdd y).2.map fun q => q.denote a).sum) := by
                simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm]
        _ = x.denote a + y.denote a := congrArg₂ (· + ·) ihx ihy
        _ = _ := rfl
  | sub x y ihx ihy =>
      simp only [splitSignedAdd, List.map_append, List.sum_append]
      calc _ = (((splitSignedAdd x).1.map fun q => q.denote a).sum -
                ((splitSignedAdd x).2.map fun q => q.denote a).sum) -
               (((splitSignedAdd y).1.map fun q => q.denote a).sum -
                ((splitSignedAdd y).2.map fun q => q.denote a).sum) := by
                simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm, add_comm]
        _ = x.denote a - y.denote a := congrArg₂ (· - ·) ihx ihy
        _ = _ := rfl
  | mul x y _ _ =>
      cases x with
      | const c =>
          simp only [splitSignedAdd]
          split
          · rename_i hc
            subst hc
            simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]
            change 0 - y.denote a = (-1 : F) * y.denote a
            rw [zero_sub, neg_one_mul]
          · simp [Scalar.Circuit.ArithExpr.denote]
      | var _ | add _ _ | sub _ _ | mul _ _ =>
          cases y with
          | const c =>
              simp only [splitSignedAdd]
              split
              · rename_i hc
                subst hc
                simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero]
                change 0 - _ = _ * (-1 : F)
                rw [zero_sub, mul_neg_one]
              · simp [Scalar.Circuit.ArithExpr.denote]
          | var _ | add _ _ | sub _ _ | mul _ _ =>
              simp [splitSignedAdd]

/-- Either every polynomial in `ts` vanishes at `a`, or a unique index evaluates to `1`
while every other index evaluates to `0`. -/
private def AtMostOneActive (a : Nat → F) (ts : List (Polynomial F)) : Prop :=
  (∀ t ∈ ts, t.denote a = 0) ∨
  (∃ i : Fin ts.length, (ts[i]).denote a = 1 ∧
    ∀ j : Fin ts.length, j ≠ i → (ts[j]).denote a = 0)

private theorem sum_map_eq_one_of_unique {ts : List (Polynomial F)} {a : Nat → F}
    {i : Fin ts.length} (hi : (ts[i]).denote a = 1)
    (hrest : ∀ j : Fin ts.length, j ≠ i → (ts[j]).denote a = 0) :
    (ts.map fun p => p.denote a).sum = 1 := by
  induction ts with
  | nil => exact i.elim0
  | cons x xs ih =>
      rcases i with ⟨iVal, hiLt⟩
      cases iVal with
      | zero =>
          have hx1 : x.denote a = 1 := hi
          have hxs0 : (xs.map fun p => p.denote a).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
            exact hrest ⟨k + 1, Nat.succ_lt_succ hk⟩ (by intro h; cases h)
          simp [hx1, hxs0]
      | succ k =>
          have hx0 : x.denote a = 0 :=
            hrest ⟨0, Nat.zero_lt_succ _⟩ (by intro h; cases h)
          have hkLt : k < xs.length := Nat.lt_of_succ_lt_succ hiLt
          have hxs1 : (xs.map fun p => p.denote a).sum = 1 :=
            ih (i := ⟨k, hkLt⟩) hi (fun j hj =>
              hrest ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
                (fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
          simp [hx0, hxs1]

private theorem AtMostOneActive.cons_of_zero {a : Nat → F} {x : Polynomial F}
    {xs : List (Polynomial F)} (hx0 : x.denote a = 0) (h : AtMostOneActive a xs) :
    AtMostOneActive a (x :: xs) := by
  rcases h with hall0 | ⟨i, hi1, hrest⟩
  · left
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hx0
    · exact hall0 t ht'
  · right
    refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi1, fun ⟨jv, jlt⟩ hj => ?_⟩
    cases jv with
    | zero => exact hx0
    | succ k =>
        exact hrest ⟨k, Nat.lt_of_succ_lt_succ jlt⟩
          (fun heq => hj (Fin.ext (congrArg (· + 1) (congrArg Fin.val heq))))

private theorem AtMostOneActive.of_cons_zero {a : Nat → F} {x : Polynomial F}
    {xs : List (Polynomial F)} (hx0 : x.denote a = 0) (h : AtMostOneActive a (x :: xs)) :
    AtMostOneActive a xs := by
  rcases h with hall0 | ⟨⟨iv, ilt⟩, hi1, hrest⟩
  · exact Or.inl fun t ht => hall0 t (List.mem_cons_of_mem _ ht)
  · cases iv with
    | zero => exact False.elim (one_ne_zero (hi1.symm.trans hx0))
    | succ k =>
        refine Or.inr ⟨⟨k, Nat.lt_of_succ_lt_succ ilt⟩, hi1, fun j hj => ?_⟩
        exact hrest ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          (fun heq => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val heq))))

private theorem AtMostOneActive.cons_of_one {a : Nat → F} {x : Polynomial F}
    {xs : List (Polynomial F)} (hx1 : x.denote a = 1)
    (hall0 : ∀ t ∈ xs, t.denote a = 0) : AtMostOneActive a (x :: xs) := by
  refine Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, hx1, fun ⟨jv, jlt⟩ hj => ?_⟩
  cases jv with
  | zero => exact absurd rfl hj
  | succ k => exact hall0 _ (List.getElem_mem (Nat.lt_of_succ_lt_succ jlt))

private theorem AtMostOneActive.swap {a : Nat → F} {x y : Polynomial F}
    {zs : List (Polynomial F)} (h : AtMostOneActive a (x :: y :: zs)) :
    AtMostOneActive a (y :: x :: zs) := by
  rcases h with hall0 | ⟨⟨iv, ilt⟩, hi1, hrest⟩
  · left
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | hz
    · exact hall0 t (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hall0 t List.mem_cons_self
    · exact hall0 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  · right
    match iv, ilt, hi1, hrest with
    | 0, _, hi1, hrest =>
        refine ⟨⟨1, by simp⟩, hi1, fun ⟨jv, jlt⟩ hj => ?_⟩
        match jv, jlt, hj with
        | 0, _, _ => exact hrest ⟨1, by simp⟩ (by intro heq; cases heq)
        | 1, _, hj => exact absurd rfl hj
        | k + 2, jlt, _ =>
            exact hrest ⟨k + 2, by simpa using jlt⟩ (by intro heq; cases heq)
    | 1, _, hi1, hrest =>
        refine ⟨⟨0, by simp⟩, hi1, fun ⟨jv, jlt⟩ hj => ?_⟩
        match jv, jlt, hj with
        | 0, _, hj => exact absurd rfl hj
        | 1, _, _ => exact hrest ⟨0, by simp⟩ (by intro heq; cases heq)
        | k + 2, jlt, _ =>
            exact hrest ⟨k + 2, by simpa using jlt⟩ (by intro heq; cases heq)
    | k + 2, ilt, hi1, hrest =>
        refine ⟨⟨k + 2, by simpa using ilt⟩, hi1, fun ⟨jv, jlt⟩ hj => ?_⟩
        match jv, jlt, hj with
        | 0, _, _ => exact hrest ⟨1, by simp⟩ (by intro heq; cases heq)
        | 1, _, _ => exact hrest ⟨0, by simp⟩ (by intro heq; cases heq)
        | m + 2, jlt, hj =>
            exact hrest ⟨m + 2, by simpa using jlt⟩
              (fun heq => hj (Fin.ext (congrArg Fin.val heq)))

private theorem AtMostOneActive.of_perm {a : Nat → F} {l₁ l₂ : List (Polynomial F)}
    (hp : l₁.Perm l₂) : AtMostOneActive a l₁ → AtMostOneActive a l₂ := by
  induction hp with
  | nil => exact id
  | @cons x l₁ l₂ hperm ih =>
      intro h
      by_cases hx0 : x.denote a = 0
      · exact AtMostOneActive.cons_of_zero hx0 (ih (AtMostOneActive.of_cons_zero hx0 h))
      · rcases h with hall0 | ⟨⟨iv, ilt⟩, hi1, hrest⟩
        · exact absurd (hall0 x List.mem_cons_self) hx0
        · match iv, ilt, hi1, hrest with
          | 0, _, hi1, hrest =>
              have hall1 : ∀ t ∈ l₁, t.denote a = 0 := by
                intro t ht
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
                exact hrest ⟨k + 1, Nat.succ_lt_succ hk⟩ (by intro heq; cases heq)
              have hall2 : ∀ t ∈ l₂, t.denote a = 0 := fun t ht =>
                hall1 t (hperm.mem_iff.mpr ht)
              exact AtMostOneActive.cons_of_one hi1 hall2
          | k + 1, _, _, hrest =>
              exact absurd (hrest ⟨0, Nat.zero_lt_succ _⟩ (by intro heq; cases heq)) hx0
  | swap _ _ _ => exact AtMostOneActive.swap
  | trans _ _ ih₁ ih₂ => exact fun h => ih₂ (ih₁ h)

private theorem AtMostOneActive.pairwise {a : Nat → F} {ts : List (Polynomial F)}
    (h : AtMostOneActive a ts) :
    ∀ i j : Fin ts.length, i ≠ j → (ts[i]).denote a * (ts[j]).denote a = 0 := by
  intro i j hij
  rcases h with hall0 | ⟨k, _, hrest⟩
  · have hi0 : (ts[i]).denote a = 0 := hall0 _ (List.getElem_mem i.isLt)
    rw [hi0, zero_mul]
  · by_cases hi : i = k
    · have hj : j ≠ k := fun hjk => hij (hi.trans hjk.symm)
      rw [hrest j hj, mul_zero]
    · rw [hrest i hi, zero_mul]

private theorem AtMostOneActive.sum_eq_of_ne_zero {a : Nat → F} {ts : List (Polynomial F)}
    (h : AtMostOneActive a ts) :
    ∀ t ∈ ts, t.denote a ≠ 0 → (ts.map fun q => q.denote a).sum = t.denote a := by
  intro t ht hne
  rcases h with hall0 | ⟨i, hi1, hrest⟩
  · exact absurd (hall0 t ht) hne
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have hki : (⟨k, hk⟩ : Fin ts.length) = i :=
      Decidable.byContradiction fun hne' => hne (hrest ⟨k, hk⟩ hne')
    have ht1 : (ts[k]'hk).denote a = 1 := by
      rcases i with ⟨iv, ilt⟩
      have hkEq : k = iv := Fin.mk.inj hki
      subst hkEq
      exact hi1
    rw [sum_map_eq_one_of_unique hi1 hrest, ht1]

private theorem atMostOneActive_peel_head {a : Nat → F} {e : Polynomial F}
    {rest : List (Polynomial F)}
    (he : e.denote a = 0 ∨ e.denote a = 1)
    (hrest : AtMostOneActive a rest)
    (hexcl : e.denote a * (sum rest).denote a = 0 ∨ ∀ r ∈ rest, e.denote a * r.denote a = 0) :
    AtMostOneActive a (e :: rest) := by
  rcases he with he0 | he1
  · exact AtMostOneActive.cons_of_zero he0 hrest
  · have hall0 : ∀ r ∈ rest, r.denote a = 0 := by
      rcases hexcl with hsum | hpair
      · rw [he1, one_mul, sum_denote] at hsum
        rcases hrest with hall | ⟨i, hi1, hi0⟩
        · exact hall
        · exact False.elim (one_ne_zero ((sum_map_eq_one_of_unique hi1 hi0).symm.trans hsum))
      · intro r hr
        simpa [he1] using hpair r hr
    exact AtMostOneActive.cons_of_one he1 hall0

/-- Single scan step for right-peel prefix-sum / pairwise exclusion: find an
element `e` in `suf` certified exclusive with either `sum rest` (prefix-sum
encoding `e * ∑ rest = 0`) or every element of `rest`, and run `cont` on `rest`. -/
def peelExclScan (excl : Polynomial F → Polynomial F → Bool)
    (cont : List (Polynomial F) → Bool) :
    List (Polynomial F) → List (Polynomial F) → Bool
  | _, [] => false
  | preRev, e :: suf =>
      let rest := preRev.reverse ++ suf
      if excl e (sum rest) || rest.all (excl e) then
        cont rest
      else
        peelExclScan excl cont (e :: preRev) suf

/-- Repeatedly peel an element certified exclusive with the sum of all remaining
elements (linear `O(K)` prefix-sum exclusion, sound over every `[Field F]`
including `F₂`) or pairwise with every remaining element. -/
def peelExclWith (excl : Polynomial F → Polynomial F → Bool) :
    Nat → List (Polynomial F) → Bool
  | _, [] => true
  | _, [_] => true
  | 0, _ => false
  | fuel + 1, ts => peelExclScan excl (peelExclWith excl fuel) [] ts

private theorem peelExclScan_sound {excl : Polynomial F → Polynomial F → Bool}
    {cont : List (Polynomial F) → Bool} {a : Nat → F}
    (hexcl : ∀ u v, excl u v = true → u.denote a * v.denote a = 0)
    (hcont : ∀ rest, (∀ t ∈ rest, t.denote a = 0 ∨ t.denote a = 1) →
      cont rest = true → AtMostOneActive a rest) :
    ∀ (preRev suf : List (Polynomial F)),
      (∀ t ∈ preRev.reverse ++ suf, t.denote a = 0 ∨ t.denote a = 1) →
      peelExclScan excl cont preRev suf = true →
      AtMostOneActive a (preRev.reverse ++ suf)
  | _, [], _, h => by simp [peelExclScan] at h
  | preRev, e :: suf, hbool, h => by
      unfold peelExclScan at h
      dsimp only at h
      by_cases hcond : (excl e (sum (preRev.reverse ++ suf)) ||
          (preRev.reverse ++ suf).all (excl e)) = true
      · rw [if_pos hcond] at h
        have hrestBool : ∀ t ∈ preRev.reverse ++ suf, t.denote a = 0 ∨ t.denote a = 1 := by
          intro t ht
          apply hbool t
          rcases List.mem_append.mp ht with hp | hs
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
        have hrestAMO : AtMostOneActive a (preRev.reverse ++ suf) := hcont _ hrestBool h
        have heBool : e.denote a = 0 ∨ e.denote a = 1 :=
          hbool e (List.mem_append_right _ List.mem_cons_self)
        have heExcl : e.denote a * (sum (preRev.reverse ++ suf)).denote a = 0 ∨
            ∀ r ∈ preRev.reverse ++ suf, e.denote a * r.denote a = 0 := by
          rcases Bool.or_eq_true_iff.mp hcond with hs | ha
          · exact Or.inl (hexcl e _ hs)
          · exact Or.inr fun r hr => hexcl e r (List.all_eq_true.mp ha r hr)
        have hhead : AtMostOneActive a (e :: (preRev.reverse ++ suf)) :=
          atMostOneActive_peel_head heBool hrestAMO heExcl
        exact AtMostOneActive.of_perm List.perm_middle.symm hhead
      · rw [if_neg hcond] at h
        have hEq : (e :: preRev).reverse ++ suf = preRev.reverse ++ (e :: suf) := by
          simp [List.reverse_cons, List.append_assoc]
        have hbool' : ∀ t ∈ (e :: preRev).reverse ++ suf, t.denote a = 0 ∨ t.denote a = 1 := by
          rw [hEq]; exact hbool
        have hrec := peelExclScan_sound hexcl hcont (e :: preRev) suf hbool' h
        rwa [hEq] at hrec

private theorem peelExclWith_sound {excl : Polynomial F → Polynomial F → Bool} {a : Nat → F}
    (hexcl : ∀ u v, excl u v = true → u.denote a * v.denote a = 0) :
    ∀ (fuel : Nat) (ts : List (Polynomial F)),
      (∀ t ∈ ts, t.denote a = 0 ∨ t.denote a = 1) →
      peelExclWith excl fuel ts = true →
      AtMostOneActive a ts
  | _, [], _, _ => Or.inl (fun _ h => by cases h)
  | _, [x], hbool, _ => by
      rcases hbool x List.mem_cons_self with hx0 | hx1
      · exact Or.inl (fun t ht => by simp only [List.mem_singleton] at ht; rwa [ht])
      · refine Or.inr ⟨⟨0, Nat.zero_lt_succ 0⟩, hx1, fun j hj => ?_⟩
        rcases j with ⟨jv, jlt⟩
        simp only [List.length_singleton] at jlt
        have : jv = 0 := by omega
        exact absurd (Fin.ext this) hj
  | 0, _ :: _ :: _, _, h => by simp [peelExclWith] at h
  | fuel + 1, x :: y :: rest, hbool, h => by
      have hscan : peelExclScan excl (peelExclWith excl fuel) [] (x :: y :: rest) = true := h
      simpa using peelExclScan_sound hexcl (peelExclWith_sound hexcl fuel) [] (x :: y :: rest)
        (by simpa using hbool) hscan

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

private def isConstPoly : Polynomial F → Bool
  | .const _ => true
  | _ => false

private def isNonConstSum (ps : List (Polynomial F)) : Bool :=
  match ps with
  | [] => false
  | [p] => !isConstPoly p
  | _ => true

/-- Check that `ts` (length ≥ 2) is mutually exclusive by either direct pairwise
products or certified boolean prefix-sum right-peeling. -/
private def isExclGroup (ctx : ExclCtx F) (ts : List (Polynomial F)) : Bool :=
  ts.length ≥ 2 &&
    (allPairwiseDirectExcl ctx ts ||
      (ts.all ctx.isDirectBool && peelExclWith ctx.isDirectExcl ts.length ts.reverse))

private theorem isExclGroup_sum_eq {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {ts : List (Polynomial F)}
    (hgrp : isExclGroup ctx ts = true) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ t ∈ ts, t.denote a ≠ 0 → (ts.map fun q => q.denote a).sum = t.denote a := by
  unfold isExclGroup at hgrp
  have hdisj := (Bool.and_eq_true_iff.mp hgrp).2
  rcases Bool.or_eq_true_iff.mp hdisj with hpw | hpeel
  · exact pairwise_direct_excl_sum_eq hctx hpw valid
  · obtain ⟨hbool, hpl⟩ := Bool.and_eq_true_iff.mp hpeel
    have hboolRev : ∀ t ∈ ts.reverse, t.denote a = 0 ∨ t.denote a = 1 := fun t ht =>
      ctx.isDirectBool_sound hctx (List.all_eq_true.mp hbool t (List.mem_reverse.mp ht)) valid
    have hamoRev : AtMostOneActive a ts.reverse :=
      peelExclWith_sound (fun _ _ h => ctx.isDirectExcl_sound hctx h valid)
        ts.length ts.reverse hboolRev hpl
    exact (AtMostOneActive.of_perm (List.reverse_perm ts) hamoRev).sum_eq_of_ne_zero

/-- Untrusted proposal generator for candidate prefix-sum cliques of size ≥ 3
from linear coverage equations and `.mul` choice constraints. Every accepted
clique is certified by `addCertifiedClique`. -/
private def rawCliqueCandidates (cs : List (Polynomial F)) : List (List (Polynomial F)) :=
  cs.flatMap fun q =>
    let (pos, neg) := splitSignedAdd q
    let fromLin :=
      (if pos.length ≥ 3 then [pos] else []) ++
      (if neg.length ≥ 3 then [neg] else [])
    let fromMul :=
      match q with
      | .mul u v =>
          let fu := flattenAdd u
          let fv := flattenAdd v
          let c1 := if fu.length ≥ 2 then [fu ++ [v]] else []
          let c2 := if fv.length ≥ 2 then [fv ++ [u]] else []
          let (_, nu) := splitSignedAdd u
          let (_, nv) := splitSignedAdd v
          let c3 := if nu.length ≥ 2 then [u :: nu] else []
          let c4 := if nv.length ≥ 2 then [v :: nv] else []
          c1 ++ c2 ++ c3 ++ c4
      | _ => []
    fromLin ++ fromMul

private def addCertifiedClique (base : ExclCtx F)
    (acc : List (List (UInt64 × Polynomial F))) (ts : List (Polynomial F)) :
    List (List (UInt64 × Polynomial F)) :=
  if ts.length ≥ 3 && ts.all base.isDirectBool then
    let norm := ts.map fun t =>
      let n := linearNorm t
      (polyKey n, n)
    let subsumed := acc.any fun c =>
      norm.all fun (k, n) => c.any fun (ck, cn) => ck == k && cn == n
    if subsumed then acc
    else if peelExclWith base.isDirectExcl ts.length ts.reverse then
      norm :: acc
    else acc
  else acc

private theorem addCertifiedClique_sound {base : ExclCtx F} {cs : List (Polynomial F)}
    (hbase : base.Valid cs) {acc : List (List (UInt64 × Polynomial F))}
    (hacc : ∀ clique ∈ acc, ∀ a, Satisfies cs a →
      ∀ i j : Fin clique.length, i ≠ j → (clique[i]).2.denote a * (clique[j]).2.denote a = 0)
    (ts : List (Polynomial F)) :
    ∀ clique ∈ addCertifiedClique base acc ts, ∀ a, Satisfies cs a →
      ∀ i j : Fin clique.length, i ≠ j → (clique[i]).2.denote a * (clique[j]).2.denote a = 0 := by
  unfold addCertifiedClique
  by_cases hpre : (ts.length ≥ 3 && ts.all base.isDirectBool) = true
  · rw [if_pos hpre]
    dsimp only
    split
    · exact hacc
    · by_cases hpeel : peelExclWith base.isDirectExcl ts.length ts.reverse = true
      · rw [if_pos hpeel]
        intro clique hmem a valid i j hij
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hbool : ts.all base.isDirectBool = true := (Bool.and_eq_true_iff.mp hpre).2
          have hboolRev : ∀ t ∈ ts.reverse, t.denote a = 0 ∨ t.denote a = 1 := fun t ht =>
            base.isDirectBool_sound hbase
              (List.all_eq_true.mp hbool t (List.mem_reverse.mp ht)) valid
          have hamoRev : AtMostOneActive a ts.reverse :=
            peelExclWith_sound (fun _ _ h => base.isDirectExcl_sound hbase h valid)
              ts.length ts.reverse hboolRev hpeel
          have hamo : AtMostOneActive a ts :=
            AtMostOneActive.of_perm (List.reverse_perm ts) hamoRev
          have hiTs : i.val < ts.length := by simpa using i.isLt
          have hjTs : j.val < ts.length := by simpa using j.isLt
          have hijTs : (⟨i.val, hiTs⟩ : Fin ts.length) ≠ ⟨j.val, hjTs⟩ :=
            fun heq => hij (Fin.ext (Fin.mk.inj heq))
          have hmul := hamo.pairwise ⟨i.val, hiTs⟩ ⟨j.val, hjTs⟩ hijTs
          simpa [linearNorm_denote] using hmul
        · exact hacc clique hrest a valid i j hij
      · rw [if_neg hpeel]
        exact hacc
  · rw [if_neg hpre]
    exact hacc

private def insertByLenDesc (x : List (Polynomial F)) :
    List (List (Polynomial F)) → List (List (Polynomial F))
  | [] => [x]
  | y :: ys => if x.length ≥ y.length then x :: y :: ys else y :: insertByLenDesc x ys

private def sortByLenDesc : List (List (Polynomial F)) → List (List (Polynomial F))
  | [] => []
  | x :: xs => insertByLenDesc x (sortByLenDesc xs)

/-- Extract maximal certified prefix-sum mutually-exclusive cliques of size ≥ 3
from `cs`. -/
def extractCliques (base : ExclCtx F) (cs : List (Polynomial F)) :
    List (List (UInt64 × Polynomial F)) :=
  (sortByLenDesc (rawCliqueCandidates cs)).foldl (addCertifiedClique base) []

theorem extractCliques_sound {base : ExclCtx F} {cs : List (Polynomial F)}
    (hbase : base.Valid cs) :
    ∀ clique ∈ extractCliques base cs, ∀ a, Satisfies cs a →
      ∀ i j : Fin clique.length, i ≠ j → (clique[i]).2.denote a * (clique[j]).2.denote a = 0 := by
  have hfold : ∀ (cands : List (List (Polynomial F))) (acc : List (List (UInt64 × Polynomial F))),
      (∀ clique ∈ acc, ∀ a, Satisfies cs a →
        ∀ i j : Fin clique.length, i ≠ j → (clique[i]).2.denote a * (clique[j]).2.denote a = 0) →
      ∀ clique ∈ cands.foldl (addCertifiedClique base) acc, ∀ a, Satisfies cs a →
        ∀ i j : Fin clique.length, i ≠ j → (clique[i]).2.denote a * (clique[j]).2.denote a = 0 := by
    intro cands
    induction cands with
    | nil => intro acc hacc; exact hacc
    | cons ts rest ih =>
        intro acc hacc
        exact ih (addCertifiedClique base acc ts) (addCertifiedClique_sound hbase hacc ts)
  exact hfold _ [] (fun _ h => by cases h)

private def extractFactorParents (ctx : ExclCtx F) (e : Polynomial F) :
    List (Polynomial F × Polynomial F) :=
  let (pe, ne) := splitSignedAdd e
  if ne.length ≥ 2 && isNonConstSum pe then
    let ts := e :: ne
    if isExclGroup ctx ts then
      let parent := sum pe
      ts.map fun c => (c, parent)
    else []
  else []

/-- Extract certified `(child, parent)` activation edges from coverage equations
(`.sub`, linearized `splitSignedAdd`, and eliminated-selector factors in `.mul`)
in `cs` where the sibling terms form a certified pairwise or prefix-sum exclusive
group. -/
def extractParents (ctx : ExclCtx F) (cs : List (Polynomial F)) :
    List (Polynomial F × Polynomial F) :=
  cs.flatMap fun q =>
    let fromSub :=
      match q with
      | .sub lhs rhs =>
          let tsL := flattenAdd lhs
          let fromL := if isExclGroup ctx tsL then tsL.map fun c => (c, rhs) else []
          let tsR := flattenAdd rhs
          let fromR := if isExclGroup ctx tsR then tsR.map fun c => (c, lhs) else []
          fromL ++ fromR
      | _ => []
    let (pos, neg) := splitSignedAdd q
    let fromLinPos :=
      if !neg.isEmpty && isExclGroup ctx pos then
        let parent := sum neg
        pos.map fun c => (c, parent)
      else []
    let fromLinNeg :=
      if !pos.isEmpty && isExclGroup ctx neg then
        let parent := sum pos
        neg.map fun c => (c, parent)
      else []
    let fromElim :=
      match q with
      | .mul u v => extractFactorParents ctx u ++ extractFactorParents ctx v
      | _ => []
    fromSub ++ fromLinPos ++ fromLinNeg ++ fromElim

private theorem extractParents_fromFactor_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {e child parent : Polynomial F} {a : Nat → F} (valid : Satisfies cs a)
    (hmem : (child, parent) ∈ extractFactorParents ctx e)
    (hactive : child.denote a ≠ 0) : parent.denote a ≠ 0 := by
  unfold extractFactorParents at hmem
  dsimp only at hmem
  split at hmem
  · split at hmem
    · rename_i hgrp
      obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hsum := isExclGroup_sum_eq hctx hgrp valid c hc hactive
      have hsplit := splitSignedAdd_denote e a
      have htot : ((e :: (splitSignedAdd e).2).map fun q => q.denote a).sum =
          (sum (splitSignedAdd e).1).denote a := by
        rw [List.map_cons, List.sum_cons, sum_denote, ← hsplit, sub_add_cancel]
      intro hp0
      exact hactive (hsum.symm.trans (htot.trans hp0))
    · cases hmem
  · cases hmem

theorem extractParents_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {child parent : Polynomial F}
    (hmem : (child, parent) ∈ extractParents ctx cs) {a : Nat → F} (valid : Satisfies cs a)
    (hactive : child.denote a ≠ 0) : parent.denote a ≠ 0 := by
  obtain ⟨q, hq, hmemq⟩ := List.mem_flatMap.mp hmem
  dsimp only at hmemq
  rcases List.mem_append.mp hmemq with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · cases q with
        | sub lhs rhs =>
            dsimp only at h1
            have hqz : lhs.denote a - rhs.denote a = 0 := valid (.sub lhs rhs) hq
            have heq : lhs.denote a = rhs.denote a := sub_eq_zero.mp hqz
            rcases List.mem_append.mp h1 with hL | hR
            · split at hL
              · rename_i hgrp
                obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hL
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                have hsum := isExclGroup_sum_eq hctx hgrp valid c hc hactive
                rw [flattenAdd_sum] at hsum
                intro hr
                exact hactive (hsum.symm.trans (heq.trans hr))
              · cases hL
            · split at hR
              · rename_i hgrp
                obtain ⟨c, hc, hpair⟩ := List.mem_map.mp hR
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                have hsum := isExclGroup_sum_eq hctx hgrp valid c hc hactive
                rw [flattenAdd_sum] at hsum
                intro hl
                exact hactive (hsum.symm.trans (heq.symm.trans hl))
              · cases hR
        | const _ | var _ | add _ _ | mul _ _ => simp at h1
      · split at h2
        · rename_i hcond
          have hgrp := (Bool.and_eq_true_iff.mp hcond).2
          obtain ⟨c, hc, hpair⟩ := List.mem_map.mp h2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have hsum := isExclGroup_sum_eq hctx hgrp valid c hc hactive
          have hsplit := splitSignedAdd_denote q a
          have hqz : q.denote a = 0 := valid q hq
          have heq : ((splitSignedAdd q).1.map fun p => p.denote a).sum =
              (sum (splitSignedAdd q).2).denote a := by
            rw [sum_denote]
            exact sub_eq_zero.mp (hsplit.trans hqz)
          intro hp0
          exact hactive (hsum.symm.trans (heq.trans hp0))
        · cases h2
    · split at h3
      · rename_i hcond
        have hgrp := (Bool.and_eq_true_iff.mp hcond).2
        obtain ⟨c, hc, hpair⟩ := List.mem_map.mp h3
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hsum := isExclGroup_sum_eq hctx hgrp valid c hc hactive
        have hsplit := splitSignedAdd_denote q a
        have hqz : q.denote a = 0 := valid q hq
        have heq : ((splitSignedAdd q).2.map fun p => p.denote a).sum =
            (sum (splitSignedAdd q).1).denote a := by
          rw [sum_denote]
          exact (sub_eq_zero.mp (hsplit.trans hqz)).symm
        intro hp0
        exact hactive (hsum.symm.trans (heq.trans hp0))
      · cases h3
  · cases q with
    | mul u v =>
        dsimp only at h4
        rcases List.mem_append.mp h4 with hU | hV
        · exact extractParents_fromFactor_sound hctx valid hU hactive
        · exact extractParents_fromFactor_sound hctx valid hV hactive
    | const _ | var _ | add _ _ | sub _ _ => simp at h4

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

private def normEntriesFor (q : Polynomial F) : List (UInt64 × Polynomial F) :=
  let n1 := Polynomial.normalForm q
  let n2 := Polynomial.normalForm (.sub (.const 0) q)
  let nl := linearNorm q
  let base :=
    if nl == n1 then [(polyKey n1, n1), (polyKey n2, n2)]
    else [(polyKey n1, n1), (polyKey n2, n2), (polyKey nl, nl)]
  match nl with
  | .mul u v =>
      let nu := linearNorm (.mul (.const (-1)) u)
      let nv := linearNorm (.mul (.const (-1)) v)
      let m1 := linearNorm (.mul nu v)
      let m2 := linearNorm (.mul u nv)
      base ++ [(polyKey m1, m1), (polyKey m2, m2)]
  | _ =>
      let nNeg := linearNorm (.mul (.const (-1)) nl)
      base ++ [(polyKey nNeg, nNeg)]

private theorem normEntriesFor_sound {q : Polynomial F} {a : Nat → F}
    (hq : q.denote a = 0) {pair : UInt64 × Polynomial F}
    (hmem : pair ∈ normEntriesFor q) : pair.2.denote a = 0 := by
  unfold normEntriesFor at hmem
  dsimp only at hmem
  have hbase : ∀ p ∈ (if linearNorm q == Polynomial.normalForm q then
      [(polyKey (Polynomial.normalForm q), Polynomial.normalForm q),
       (polyKey (Polynomial.normalForm (.sub (.const 0) q)),
        Polynomial.normalForm (.sub (.const 0) q))]
    else
      [(polyKey (Polynomial.normalForm q), Polynomial.normalForm q),
       (polyKey (Polynomial.normalForm (.sub (.const 0) q)),
        Polynomial.normalForm (.sub (.const 0) q)),
       (polyKey (linearNorm q), linearNorm q)]), p.2.denote a = 0 := by
    intro p hp
    split at hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simpa [Polynomial.eval_normalForm] using hq
      · simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote, hq]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [Polynomial.eval_normalForm] using hq
      · simpa [Polynomial.eval_normalForm, Scalar.Circuit.ArithExpr.denote, hq]
      · simpa [linearNorm_denote] using hq
  cases hnl : linearNorm q with
  | mul u v =>
      rw [hnl] at hmem
      rcases List.mem_append.mp hmem with hB | hM
      · exact hbase pair (by rwa [hnl])
      · have hmul : u.denote a * v.denote a = 0 := by
          have h := linearNorm_denote q a
          rw [hnl] at h
          simpa [Scalar.Circuit.ArithExpr.denote, hq] using h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl
        · rw [linearNorm_denote]
          change (linearNorm (.mul (.const (-1)) u)).denote a * v.denote a = 0
          rw [linearNorm_denote]
          change ((-1 : F) * u.denote a) * v.denote a = 0
          rw [neg_one_mul, neg_mul, hmul, neg_zero]
        · rw [linearNorm_denote]
          change u.denote a * (linearNorm (.mul (.const (-1)) v)).denote a = 0
          rw [linearNorm_denote]
          change u.denote a * ((-1 : F) * v.denote a) = 0
          rw [neg_one_mul, mul_neg, hmul, neg_zero]
  | const _ | var _ | add _ _ | sub _ _ =>
      rw [hnl] at hmem
      rcases List.mem_append.mp hmem with hB | hN
      · exact hbase pair (by rwa [hnl])
      · simp only [List.mem_singleton] at hN
        subst hN
        have hz : (linearNorm q).denote a = 0 := by
          simpa [linearNorm_denote] using hq
        have hmul : (-1 : F) * (linearNorm q).denote a = 0 := by rw [hz, mul_zero]
        rw [hnl] at hmul
        rw [linearNorm_denote]
        exact hmul

/-- Pre-normalize and index extracted `(child, parent)` activation edges by both
`Polynomial.normalForm child` and `linearNorm child` once per chip. -/
private def indexParentEdges (edges : List (Polynomial F × Polynomial F)) :
    List (UInt64 × (Polynomial F × Polynomial F)) :=
  edges.flatMap fun (c, p) =>
    let cn := Polynomial.normalForm c
    let cl := linearNorm c
    if cl == cn then [(polyKey cn, (cn, p))]
    else [(polyKey cn, (cn, p)), (polyKey cl, (cl, p))]

private theorem indexParentEdges_sound {edges : List (Polynomial F × Polynomial F)} {a : Nat → F}
    (hedges : ∀ pair ∈ edges, pair.1.denote a ≠ 0 → pair.2.denote a ≠ 0)
    {k : UInt64} {pair : Polynomial F × Polynomial F}
    (hmem : (k, pair) ∈ indexParentEdges edges)
    (hactive : pair.1.denote a ≠ 0) : pair.2.denote a ≠ 0 := by
  obtain ⟨⟨c, p⟩, hcp, hm⟩ := List.mem_flatMap.mp hmem
  dsimp only at hm
  split at hm
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨_, rfl⟩ := hm
    exact hedges (c, p) hcp (by simpa [Polynomial.eval_normalForm] using hactive)
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hedges (c, p) hcp (by simpa [Polynomial.eval_normalForm] using hactive)
    · exact hedges (c, p) hcp (by simpa [linearNorm_denote] using hactive)

/-- Build the pre-normalized exclusion context once for a chip's constraints `cs`. -/
@[nospecialize] def ExclCtx.ofConstraints (cs : List (Polynomial F)) : ExclCtx F :=
  let zeroNF := Polynomial.normalForm (.const (0 : F))
  let oneNF := Polynomial.normalForm (.const (1 : F))
  let normCs := buildKeyMap (cs.flatMap normEntriesFor)
  let bools := buildKeyMap (extractDirectBools cs)
  let base : ExclCtx F := ⟨zeroNF, oneNF, normCs, bools, emptyKeyMap, []⟩
  let cliques := extractCliques base cs
  let baseWithCliques : ExclCtx F := { base with cliques := cliques }
  let parentMap := buildKeyMap (indexParentEdges (extractParents baseWithCliques cs))
  { baseWithCliques with parents := parentMap }

theorem ExclCtx.ofConstraints_valid (cs : List (Polynomial F)) :
    (ExclCtx.ofConstraints cs).Valid cs := by
  let normEntries := cs.flatMap normEntriesFor
  let normCs := buildKeyMap normEntries
  have hnorm : ∀ k q, q ∈ keyMapGet normCs k → ∀ a, Satisfies cs a → q.denote a = 0 := by
    intro k q hmem a valid
    obtain ⟨ek, hm⟩ := mem_buildKeyMap normEntries hmem
    obtain ⟨p, hp, hpair⟩ := List.mem_flatMap.mp hm
    exact normEntriesFor_sound (valid p hp) hpair
  let boolEntries := extractDirectBools cs
  let bools := buildKeyMap boolEntries
  have hbools : ∀ k q, q ∈ keyMapGet bools k → ∀ a, Satisfies cs a → q.denote a = 0 ∨ q.denote a = 1 := by
    intro k q hmem a valid
    obtain ⟨ek, hm⟩ := mem_buildKeyMap boolEntries hmem
    exact extractDirectBools_sound hm valid
  let base : ExclCtx F :=
    ⟨Polynomial.normalForm (.const (0 : F)), Polynomial.normalForm (.const (1 : F)),
      normCs, bools, emptyKeyMap, []⟩
  have hbase : base.Valid cs :=
    ⟨rfl, rfl, hnorm, hbools, (fun k pair h => False.elim (mem_keyMapGet_empty k pair h)), (fun _ h => by cases h)⟩
  have hcliques := extractCliques_sound hbase
  let baseWithCliques : ExclCtx F := { base with cliques := extractCliques base cs }
  have hbaseC : baseWithCliques.Valid cs :=
    ⟨rfl, rfl, hnorm, hbools, (fun k pair h => False.elim (mem_keyMapGet_empty k pair h)), hcliques⟩
  refine ⟨rfl, rfl, hnorm, hbools, (fun k pair hmem a valid hne => ?_), hcliques⟩
  obtain ⟨ek, hm⟩ := mem_buildKeyMap _ hmem
  exact indexParentEdges_sound
    (fun ep hep hact => extractParents_sound hbaseC hep valid hact) hm hne

private def polySeenContains (seen : KeyMap (Polynomial F))
    (p : Polynomial F) : Bool :=
  (keyMapGet seen (polyKey p)).any (fun q => q == p)

private def polySeenInsert (seen : KeyMap (Polynomial F))
    (p : Polynomial F) : KeyMap (Polynomial F) :=
  keyMapInsert seen (polyKey p) p

private def ExclCtx.parentStep (ctx : ExclCtx F) (e : Polynomial F) : List (Polynomial F) :=
  let en := Polynomial.normalForm e
  let enl := linearNorm e
  let p1 := (keyMapGet ctx.parents (polyKey en)).filterMap fun (c, p) =>
    if c == en then some p else none
  if enl == en then p1
  else
    p1 ++ (keyMapGet ctx.parents (polyKey enl)).filterMap fun (c, p) =>
      if c == enl then some p else none

private theorem ExclCtx.parentStep_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a)
    {e p : Polynomial F} (hp : p ∈ ctx.parentStep e) (hne : e.denote a ≠ 0) :
    p.denote a ≠ 0 := by
  unfold ExclCtx.parentStep at hp
  dsimp only at hp
  have hlookup : ∀ (k : UInt64) (key : Polynomial F),
      key.denote a = e.denote a →
      p ∈ (keyMapGet ctx.parents k).filterMap (fun (c, p') => if c == key then some p' else none) →
      p.denote a ≠ 0 := by
    intro k key hkey hfm
    obtain ⟨⟨c, p'⟩, hcp, hf⟩ := List.mem_filterMap.mp hfm
    dsimp only at hf
    split at hf
    · rename_i hceq
      injection hf with hpp
      subst hpp
      have hce : c.denote a = e.denote a := by
        rw [poly_eq_of_beq hceq, hkey]
      exact hctx.2.2.2.2.1 k (c, p') hcp a valid (by rwa [hce])
    · cases hf
  split at hp
  · exact hlookup _ _ (Polynomial.eval_normalForm e a) hp
  · rcases List.mem_append.mp hp with h1 | h2
    · exact hlookup _ _ (Polynomial.eval_normalForm e a) h1
    · exact hlookup _ _ (linearNorm_denote e a) h2

private def ExclCtx.ancestorsBfs (ctx : ExclCtx F) :
    Nat → KeyMap (Polynomial F) → List (Polynomial F) →
    List (Polynomial F) → List (Polynomial F)
  | 0, _, _, acc => acc
  | _, _, [], acc => acc
  | fuel + 1, seen, frontier, acc =>
      let (seen', nextRev) := frontier.foldl (init := (seen, [])) fun (s, nxt) cur =>
        (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
          let pn := Polynomial.normalForm p
          if polySeenContains s' pn then (s', nxt')
          else (polySeenInsert s' pn, p :: nxt')
      let next := nextRev.reverse
      ctx.ancestorsBfs fuel seen' next (next ++ acc)

private theorem ExclCtx.ancestorsBfs_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a) :
    ∀ (fuel : Nat) (seen : KeyMap (Polynomial F))
      (frontier acc : List (Polynomial F)),
      (∀ x ∈ frontier, x.denote a ≠ 0) →
      (∀ x ∈ acc, x.denote a ≠ 0) →
      ∀ anc ∈ ctx.ancestorsBfs fuel seen frontier acc, anc.denote a ≠ 0
  | 0, _, _, _, _, hacc, anc, hmem => hacc anc hmem
  | _ + 1, _, [], _, _, hacc, anc, hmem => hacc anc hmem
  | fuel + 1, seen, f0 :: fs, acc, hfr, hacc, anc, hmem => by
      unfold ExclCtx.ancestorsBfs at hmem
      dsimp only at hmem
      have hinner : ∀ (cur : Polynomial F) (ps : List (Polynomial F))
          (st : KeyMap (Polynomial F) × List (Polynomial F)),
          (∀ p ∈ ps, p.denote a ≠ 0) →
          (∀ x ∈ st.2, x.denote a ≠ 0) →
          ∀ x ∈ (ps.foldl (init := st) fun (s', nxt') p =>
            let pn := Polynomial.normalForm p
            if polySeenContains s' pn then (s', nxt')
            else (polySeenInsert s' pn, p :: nxt')).2, x.denote a ≠ 0 := by
        intro cur ps
        induction ps with
        | nil => intro st _ hst x hx; exact hst x hx
        | cons p ps ih =>
            intro st hps hst x hx
            simp only [List.foldl_cons] at hx
            apply ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ x hx
            split
            · exact hst
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hps y List.mem_cons_self
              · exact hst y hy'
      have houter : ∀ (fr : List (Polynomial F))
          (st : KeyMap (Polynomial F) × List (Polynomial F)),
          (∀ cur ∈ fr, cur.denote a ≠ 0) →
          (∀ x ∈ st.2, x.denote a ≠ 0) →
          ∀ x ∈ (fr.foldl (init := st) fun (s, nxt) cur =>
            (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
              let pn := Polynomial.normalForm p
              if polySeenContains s' pn then (s', nxt')
              else (polySeenInsert s' pn, p :: nxt')).2, x.denote a ≠ 0 := by
        intro fr
        induction fr with
        | nil => intro st _ hst x hx; exact hst x hx
        | cons cur rest ih =>
            intro st hfr' hst x hx
            simp only [List.foldl_cons] at hx
            have hcur : cur.denote a ≠ 0 := hfr' cur List.mem_cons_self
            have hst' := hinner cur (ctx.parentStep cur) st
              (fun p hp => ctx.parentStep_sound hctx valid hp hcur) hst
            exact ih _ (fun c hc => hfr' c (List.mem_cons_of_mem _ hc)) hst' x hx
      have hnextRev : ∀ x ∈ ((f0 :: fs).foldl (init := (seen, [])) fun (s, nxt) cur =>
          (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
            let pn := Polynomial.normalForm p
            if polySeenContains s' pn then (s', nxt')
            else (polySeenInsert s' pn, p :: nxt')).2, x.denote a ≠ 0 :=
        houter (f0 :: fs) (seen, []) hfr (fun _ h => by cases h)
      have hnext : ∀ x ∈ ((f0 :: fs).foldl (init := (seen, [])) fun (s, nxt) cur =>
          (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
            let pn := Polynomial.normalForm p
            if polySeenContains s' pn then (s', nxt')
            else (polySeenInsert s' pn, p :: nxt')).2.reverse, x.denote a ≠ 0 :=
        fun x hx => hnextRev x (List.mem_reverse.mp hx)
      have hacc' : ∀ x ∈ ((f0 :: fs).foldl (init := (seen, [])) fun (s, nxt) cur =>
          (ctx.parentStep cur).foldl (init := (s, nxt)) fun (s', nxt') p =>
            let pn := Polynomial.normalForm p
            if polySeenContains s' pn then (s', nxt')
            else (polySeenInsert s' pn, p :: nxt')).2.reverse ++ acc, x.denote a ≠ 0 := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hnext x h1
        · exact hacc x h2
      exact ctx.ancestorsBfs_sound hctx valid fuel _ _ _ hnext hacc' anc hmem

/-- Walk up certified parent edges from `e` up to `fuel` BFS layers, deduplicating
visited nodes by `Polynomial.normalForm` so diamond DAGs and duplicate edges stay
linear instead of exponential. -/
def ExclCtx.ancestors (ctx : ExclCtx F) (fuel : Nat) (e : Polynomial F) : List (Polynomial F) :=
  let en := Polynomial.normalForm e
  ctx.ancestorsBfs fuel (polySeenInsert emptyKeyMap en) [e] [e]

theorem ExclCtx.ancestors_sound {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {a : Nat → F} (valid : Satisfies cs a)
    (fuel : Nat) (e anc : Polynomial F)
    (hmem : anc ∈ ctx.ancestors fuel e) (hne : e.denote a ≠ 0) :
    anc.denote a ≠ 0 := by
  unfold ExclCtx.ancestors at hmem
  have hsingle : ∀ x ∈ [e], x.denote a ≠ 0 := by
    intro x hx
    simp only [List.mem_singleton] at hx
    rwa [hx]
  exact ctx.ancestorsBfs_sound hctx valid fuel _ [e] [e] hsingle hsingle anc hmem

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

/-- Check mutual exclusion (`e₁ * e₂ = 0`) using direct constraints, certified
choice-tree ancestry, complement, sum decomposition, and product inheritance. -/
def ExclCtx.isExclWith (ctx : ExclCtx F) : Nat → Polynomial F → Polynomial F → Bool
  | 0, e₁, e₂ => ctx.isDirectExcl e₁ e₂
  | fuel + 1, e₁, e₂ =>
      if ctx.isDirectExcl e₁ e₂ then true
      else if isComplementExcl ctx e₁ e₂ || isComplementExcl ctx e₂ e₁ then true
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
      by_cases hcomp : (isComplementExcl ctx e₁ e₂ || isComplementExcl ctx e₂ e₁) = true
      · rcases Bool.or_eq_true_iff.mp hcomp with h1 | h2
        · exact isComplementExcl_sound hctx h1 valid
        · rw [mul_comm]; exact isComplementExcl_sound hctx h2 valid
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

/-- Check that `e` is boolean (`0` or `1`) on every assignment satisfying `cs`. -/
def ExclCtx.isBoolWith (ctx : ExclCtx F) : Nat → Polynomial F → Bool
  | 0, e => ctx.isDirectBool e
  | fuel + 1, e =>
      if ctx.isDirectBool e then true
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
      by_cases hdir : ctx.isDirectBool e = true
      · exact ctx.isDirectBool_sound hctx hdir valid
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
def ExclCtx.allPairwiseExclDirect (ctx : ExclCtx F) : List (Polynomial F) → Bool
  | [] => true
  | x :: xs => xs.all (ctx.isExcl x) && ctx.allPairwiseExclDirect xs

/-- Check mutual exclusion across `es`: either every distinct pair satisfies
`ctx.isExcl`, or `es` reduces by certified boolean prefix-sum / pairwise
right-peeling (`peelExclWith ctx.isExcl`). Sound over every field `F`
(including characteristic 2) whenever every element of `es` is boolean. -/
def ExclCtx.allPairwiseExcl (ctx : ExclCtx F) (es : List (Polynomial F)) : Bool :=
  ctx.allPairwiseExclDirect es || peelExclWith ctx.isExcl es.length es.reverse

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

private theorem sum_map_eq_at_unique {B : List Nat} {g : Nat → Polynomial F} {a : Nat → F}
    {i : Fin B.length} (hrest : ∀ j : Fin B.length, j ≠ i → (g B[j]).denote a = 0) :
    (sum (B.map g)).denote a = (g B[i]).denote a := by
  rw [sum_denote]
  induction B with
  | nil => exact i.elim0
  | cons k ks ih =>
      rcases i with ⟨iVal, hiLt⟩
      cases iVal with
      | zero =>
          have hks0 : ((ks.map g).map fun p => p.denote a).sum = 0 := by
            apply List.sum_eq_zero
            intro v hv
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
            exact hrest ⟨j + 1, Nat.succ_lt_succ hj⟩ (by intro h; cases h)
          simp only [List.map_cons, List.sum_cons, hks0, add_zero]
          rfl
      | succ n =>
          have hk0 : (g k).denote a = 0 :=
            hrest ⟨0, Nat.zero_lt_succ _⟩ (by intro h; cases h)
          have hnLt : n < ks.length := Nat.lt_of_succ_lt_succ hiLt
          have hih := ih (i := ⟨n, hnLt⟩) (fun j hj =>
            hrest ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              (fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
          simp only [List.map_cons, List.sum_cons, hk0, zero_add]
          exact hih

private theorem ExclCtx.allPairwiseExclDirect_cases {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {enables : Nat → Polynomial F} {B : List Nat}
    (hbool : ∀ k ∈ B, ctx.isBool (enables k) = true)
    (hexcl : ctx.allPairwiseExclDirect (B.map enables) = true)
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
      simp only [List.map_cons, ExclCtx.allPairwiseExclDirect, Bool.and_eq_true, List.all_eq_true,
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

private theorem atMostOneActive_to_cases {ctx : ExclCtx F} {cs : List (Polynomial F)}
    (hctx : ctx.Valid cs) {enables : Nat → Polynomial F} {B : List Nat}
    {a : Nat → F} (valid : Satisfies cs a)
    (hamo : AtMostOneActive a (B.map enables)) :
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
  rcases hamo with hall0 | ⟨i, hi1, hrest⟩
  · left
    have hB0 : ∀ k ∈ B, (enables k).denote a = 0 := fun k hk =>
      hall0 _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
    refine ⟨hB0, sum_map_eq_zero_of_all hB0, fun f =>
      sum_map_eq_zero_of_all (fun k hk => ctx.gatedWord_inactive hctx valid (hB0 k hk))⟩
  · right
    have hiB : i.val < B.length := by simpa using i.isLt
    let k0 := B[i.val]'hiB
    have hk0mem : k0 ∈ B := List.getElem_mem hiB
    have hk01 : (enables k0).denote a = 1 := by simpa [k0] using hi1
    have hotherIdx : ∀ j : Fin B.length, j ≠ ⟨i.val, hiB⟩ → (enables B[j]).denote a = 0 := by
      intro j hj
      have hj' : (⟨j.val, by simpa using j.isLt⟩ : Fin (B.map enables).length) ≠ i := by
        intro heq
        have hv : j.val = i.val := congrArg Fin.val heq
        exact hj (Fin.ext hv)
      simpa using hrest ⟨j.val, by simpa using j.isLt⟩ hj'
    have hrest0 : ∀ k' ∈ B, k' ≠ k0 → (enables k').denote a = 0 := by
      intro k' hk' hne
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk'
      exact hotherIdx ⟨j, hj⟩ (fun heq => hne (by
        have hv : j = i.val := Fin.mk.inj heq
        simp [k0, hv]))
    refine ⟨k0, hk0mem, hk01, hrest0, ?_, ?_⟩
    · rw [sum_map_eq_at_unique (i := ⟨i.val, hiB⟩) hotherIdx]
      exact hk01
    · intro f
      rw [sum_map_eq_at_unique (i := ⟨i.val, hiB⟩)
        (fun j hj => ctx.gatedWord_inactive hctx valid (hotherIdx j hj))]
      exact ctx.gatedWord_active hk01

/-- Master bucket-superposition theorem for `C2` intra-chip raw-packet compaction:
if every lookup in `B` has a certified boolean enable and all enables in `B` are
certified mutually exclusive under `cs` (via direct/ancestry pairwise checks or
certified prefix-sum right-peeling), then on any satisfying assignment `a`,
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
  unfold ExclCtx.allPairwiseExcl at hexcl
  rcases Bool.or_eq_true_iff.mp hexcl with hdir | hpeel
  · exact ctx.allPairwiseExclDirect_cases hctx hbool hdir valid
  · have hboolRev : ∀ t ∈ (B.map enables).reverse, t.denote a = 0 ∨ t.denote a = 1 := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact ctx.isBool_sound hctx (hbool k hk) valid
    have hamoRev : AtMostOneActive a (B.map enables).reverse :=
      peelExclWith_sound (fun _ _ h => ctx.isExcl_sound hctx h valid)
        (B.map enables).length (B.map enables).reverse hboolRev hpeel
    exact atMostOneActive_to_cases hctx valid
      (AtMostOneActive.of_perm (List.reverse_perm (B.map enables)) hamoRev)

end Aiur.Optimized.Grouping
