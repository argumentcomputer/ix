/-!
# Limb readings (`IxMP.Spec.Limbs`)

What a sequence of 64-bit limbs means. Every backend of IxMP states its representation of a
natural through these definitions: the x86 library's arrays (`IxCC.BigNat`), the two
representation primitives of the compiler (`IxCC.NatRep`), and, later, the circuit libraries.
This module imports nothing beyond Lean's prelude `Init`
(`IxCCTests.Fences.IxMPSpecClosed` checks the import closure of `IxMP.Spec`).

* `natOfLimbs`: the value of a little-endian limb list;
* `limbsOf`: the canonical limbs of a natural (`[]` for `0`, no most-significant zero limb);
* `Canonical`: the canonical-form predicate; the three round trips `natOfLimbs_limbsOf`,
  `canonical_limbsOf` and `limbsOf_natOfLimbs`;
* `limbAt` and `natOfWindow`: the readings the kernel layer works with, a window of `len` limbs
  of an array from index `off` (array, offset, length), limbs past the end reading as zero.

Statements write the radix as `2 ^ 64` (not through `base`), so that `omega` and the `Nat` lemmas
apply to them without unfolding anything.
-/

set_option autoImplicit false

namespace IxMP.Spec

/-- The limb radix, `2 ^ 64`. A name for reading; statements write `2 ^ 64`. -/
abbrev base : Nat := 2 ^ 64

theorem uint64_toNat_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

theorem uint64_toNat_lt (x : UInt64) : x.toNat < 2 ^ 64 := UInt64.toNat_lt x

/-! ## The value of a limb list -/

/-- **The value of a little-endian limb list**: `l₀ + 2^64 * (l₁ + 2^64 * (…))`. -/
def natOfLimbs : List UInt64 → Nat
  | [] => 0
  | l :: ls => l.toNat + 2 ^ 64 * natOfLimbs ls

@[simp] theorem natOfLimbs_nil : natOfLimbs [] = 0 := rfl

@[simp] theorem natOfLimbs_cons (l : UInt64) (ls : List UInt64) :
    natOfLimbs (l :: ls) = l.toNat + 2 ^ 64 * natOfLimbs ls := rfl

/-- **Canonical form**: the most significant limb is not zero (the empty list, for `0`, is
canonical). -/
def Canonical (ls : List UInt64) : Prop := ls.getLast? ≠ some 0

instance (ls : List UInt64) : Decidable (Canonical ls) :=
  inferInstanceAs (Decidable (¬ ls.getLast? = some 0))

theorem canonical_nil : Canonical [] := by
  unfold Canonical
  rw [List.getLast?_nil]
  intro h
  cases h

theorem canonical_tail {l : UInt64} {ls : List UInt64} (hc : Canonical (l :: ls)) :
    Canonical ls := by
  cases ls with
  | nil => exact canonical_nil
  | cons l' ls' =>
    unfold Canonical at hc ⊢
    rw [List.getLast?_cons_cons] at hc
    exact hc

/-- The value of a list is below `(2^64)^length`. -/
theorem natOfLimbs_lt : ∀ (ls : List UInt64), natOfLimbs ls < (2 ^ 64) ^ ls.length
  | [] => by
    rw [natOfLimbs_nil, List.length_nil, Nat.pow_zero]
    exact Nat.zero_lt_one
  | l :: ls => by
    have hl : l.toNat < 2 ^ 64 := uint64_toNat_lt l
    have ih := natOfLimbs_lt ls
    rw [natOfLimbs_cons, List.length_cons, Nat.pow_succ (2 ^ 64) ls.length, Nat.mul_comm ((2 ^ 64) ^ ls.length)]
    have h1 : 2 ^ 64 * (natOfLimbs ls + 1) ≤ 2 ^ 64 * (2 ^ 64) ^ ls.length :=
      Nat.mul_le_mul_left (2 ^ 64) ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

/-- A non-empty canonical list denotes a positive natural. -/
theorem natOfLimbs_pos : ∀ (ls : List UInt64), ls ≠ [] → Canonical ls → 0 < natOfLimbs ls
  | [], h, _ => absurd rfl h
  | [l], _, h => by
    have hl : l.toNat ≠ 0 := by
      intro h0
      apply h
      have hl0 : l = 0 := UInt64.toNat_inj.mp (h0.trans UInt64.toNat_zero.symm)
      rw [hl0, List.getLast?_singleton]
    rw [natOfLimbs_cons, natOfLimbs_nil, Nat.mul_zero, Nat.add_zero]
    exact Nat.pos_of_ne_zero hl
  | l :: l' :: ls, _, h => by
    have h' : Canonical (l' :: ls) := canonical_tail h
    have ih := natOfLimbs_pos (l' :: ls) (List.cons_ne_nil _ _) h'
    rw [natOfLimbs_cons]
    have hmul := Nat.mul_pos (Nat.two_pow_pos 64) ih
    omega

/-- A canonical list of length `k + 1` denotes at least `(2^64)^k`. -/
theorem le_natOfLimbs : ∀ (ls : List UInt64), ls ≠ [] → Canonical ls →
    (2 ^ 64) ^ (ls.length - 1) ≤ natOfLimbs ls
  | [], h, _ => absurd rfl h
  | [l], _, h => by
    have hpos := natOfLimbs_pos [l] (List.cons_ne_nil _ _) h
    show (2 ^ 64) ^ 0 ≤ natOfLimbs [l]
    rw [Nat.pow_zero]
    exact hpos
  | l :: l' :: ls, _, h => by
    have ih := le_natOfLimbs (l' :: ls) (List.cons_ne_nil _ _) (canonical_tail h)
    rw [natOfLimbs_cons]
    show (2 ^ 64) ^ ((l' :: ls).length - 1 + 1) ≤ _
    rw [Nat.pow_succ (2 ^ 64) ((l' :: ls).length - 1), Nat.mul_comm ((2 ^ 64) ^ ((l' :: ls).length - 1))]
    have h1 : 2 ^ 64 * (2 ^ 64) ^ ((l' :: ls).length - 1) ≤ 2 ^ 64 * natOfLimbs (l' :: ls) :=
      Nat.mul_le_mul_left (2 ^ 64) ih
    omega

/-- The value of a concatenation. -/
theorem natOfLimbs_append : ∀ (ls ms : List UInt64),
    natOfLimbs (ls ++ ms) = natOfLimbs ls + (2 ^ 64) ^ ls.length * natOfLimbs ms
  | [], ms => by
    rw [List.nil_append, natOfLimbs_nil, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | l :: ls, ms => by
    rw [List.cons_append, natOfLimbs_cons, natOfLimbs_cons, natOfLimbs_append ls ms,
      List.length_cons, Nat.pow_succ (2 ^ 64) ls.length, Nat.mul_add, Nat.add_assoc,
      Nat.mul_assoc ((2 ^ 64) ^ ls.length) (2 ^ 64) (natOfLimbs ms),
      Nat.mul_left_comm (2 ^ 64) ((2 ^ 64) ^ ls.length) (natOfLimbs ms)]

/-! ## The canonical limbs of a natural -/

/-- The limbs of `n`, least significant first, with `fuel` steps. -/
def limbsOfFuel : Nat → Nat → List UInt64
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else UInt64.ofNat n :: limbsOfFuel fuel (n / 2 ^ 64)

/-- **The canonical limbs of a natural**: least significant first, no most-significant zero
limb, `[]` for `0`. (`n` steps suffice: each divides by `2^64`.) -/
def limbsOf (n : Nat) : List UInt64 := limbsOfFuel n n

theorem limbsOfFuel_zero (n : Nat) : limbsOfFuel 0 n = [] := rfl

theorem limbsOfFuel_succ (fuel n : Nat) :
    limbsOfFuel (fuel + 1) n =
      if n = 0 then [] else UInt64.ofNat n :: limbsOfFuel fuel (n / 2 ^ 64) := rfl

theorem limbsOfFuel_zero_right (fuel : Nat) : limbsOfFuel fuel 0 = [] := by
  cases fuel with
  | zero => rfl
  | succ f => rw [limbsOfFuel_succ, ite_eq_left rfl]

theorem limbsOfFuel_succ_of_ne (fuel : Nat) {n : Nat} (h : n ≠ 0) :
    limbsOfFuel (fuel + 1) n = UInt64.ofNat n :: limbsOfFuel fuel (n / 2 ^ 64) := by
  rw [limbsOfFuel_succ, ite_eq_right h]

/-- One division by the radix uses one unit of fuel. -/
theorem div_base_le {n fuel : Nat} (h0 : n ≠ 0) (hf : n ≤ fuel + 1) : n / 2 ^ 64 ≤ fuel := by
  have hlt : n / 2 ^ 64 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
  omega

theorem natOfLimbs_limbsOfFuel : ∀ (fuel n : Nat), n ≤ fuel →
    natOfLimbs (limbsOfFuel fuel n) = n
  | 0, n, h => by
    have h0 : n = 0 := by omega
    subst h0
    rfl
  | fuel + 1, n, h => by
    by_cases h0 : n = 0
    · rw [h0, limbsOfFuel_zero_right, natOfLimbs_nil]
    · rw [limbsOfFuel_succ_of_ne fuel h0, natOfLimbs_cons,
        natOfLimbs_limbsOfFuel fuel (n / 2 ^ 64) (div_base_le h0 h), uint64_toNat_ofNat]
      exact Nat.mod_add_div n (2 ^ 64)

theorem limbsOfFuel_ne_nil {fuel m : Nat} (hm : m ≠ 0) (hle : m ≤ fuel) :
    limbsOfFuel fuel m ≠ [] := by
  cases fuel with
  | zero => omega
  | succ f =>
    rw [limbsOfFuel_succ_of_ne f hm]
    exact List.cons_ne_nil _ _

theorem canonical_limbsOfFuel : ∀ (fuel n : Nat), n ≤ fuel → Canonical (limbsOfFuel fuel n)
  | 0, _, _ => by
    rw [limbsOfFuel_zero]
    exact canonical_nil
  | fuel + 1, n, h => by
    by_cases h0 : n = 0
    · rw [h0, limbsOfFuel_zero_right]
      exact canonical_nil
    · rw [limbsOfFuel_succ_of_ne fuel h0]
      have hle : n / 2 ^ 64 ≤ fuel := div_base_le h0 h
      by_cases hq : n / 2 ^ 64 = 0
      · have hmod : n % 2 ^ 64 = n := by
          have h1 := Nat.mod_add_div n (2 ^ 64)
          rw [hq, Nat.mul_zero, Nat.add_zero] at h1
          exact h1
        rw [hq, limbsOfFuel_zero_right]
        unfold Canonical
        rw [List.getLast?_singleton]
        intro hc
        apply h0
        have h2 : (UInt64.ofNat n).toNat = (0 : UInt64).toNat :=
          congrArg UInt64.toNat (Option.some.inj hc)
        rw [uint64_toNat_ofNat, hmod, UInt64.toNat_zero] at h2
        exact h2
      · have ih := canonical_limbsOfFuel fuel (n / 2 ^ 64) hle
        have hne : limbsOfFuel fuel (n / 2 ^ 64) ≠ [] := limbsOfFuel_ne_nil hq hle
        unfold Canonical at ih ⊢
        rw [List.getLast?_cons]
        cases hl : (limbsOfFuel fuel (n / 2 ^ 64)).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
        | some x =>
          rw [hl] at ih
          exact ih

/-- **Round trip 1**: `limbsOf n` denotes `n`. -/
theorem natOfLimbs_limbsOf (n : Nat) : natOfLimbs (limbsOf n) = n :=
  natOfLimbs_limbsOfFuel n n (Nat.le_refl n)

/-- **Round trip 2**: `limbsOf n` is canonical. -/
theorem canonical_limbsOf (n : Nat) : Canonical (limbsOf n) :=
  canonical_limbsOfFuel n n (Nat.le_refl n)

theorem limbsOfFuel_natOfLimbs : ∀ (ls : List UInt64) (fuel : Nat), Canonical ls →
    natOfLimbs ls ≤ fuel → limbsOfFuel fuel (natOfLimbs ls) = ls
  | [], fuel, _, _ => limbsOfFuel_zero_right fuel
  | l :: ls, fuel, hc, hf => by
    have hl : l.toNat < 2 ^ 64 := uint64_toNat_lt l
    have hrest : Canonical ls := canonical_tail hc
    have hpos : natOfLimbs (l :: ls) ≠ 0 :=
      Nat.pos_iff_ne_zero.mp (natOfLimbs_pos (l :: ls) (List.cons_ne_nil _ _) hc)
    have hmod : natOfLimbs (l :: ls) % 2 ^ 64 = l.toNat := by
      rw [natOfLimbs_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have hdiv : natOfLimbs (l :: ls) / 2 ^ 64 = natOfLimbs ls := by
      rw [natOfLimbs_cons, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hl,
        Nat.zero_add]
    have hhead : UInt64.ofNat (natOfLimbs (l :: ls)) = l :=
      UInt64.toNat_inj.mp ((uint64_toNat_ofNat _).trans hmod)
    cases fuel with
    | zero => omega
    | succ f =>
      have hle : natOfLimbs ls ≤ f := by
        have h1 := div_base_le hpos hf
        rw [hdiv] at h1
        exact h1
      rw [limbsOfFuel_succ_of_ne f hpos, hdiv, limbsOfFuel_natOfLimbs ls f hrest hle, hhead]

/-- **Round trip 3**: on a canonical list, `limbsOf` inverts `natOfLimbs`. -/
theorem limbsOf_natOfLimbs {ls : List UInt64} (h : Canonical ls) :
    limbsOf (natOfLimbs ls) = ls :=
  limbsOfFuel_natOfLimbs ls (natOfLimbs ls) h (Nat.le_refl _)

/-- A canonical list is determined by its value. -/
theorem natOfLimbs_inj {ls ms : List UInt64} (hl : Canonical ls) (hm : Canonical ms)
    (h : natOfLimbs ls = natOfLimbs ms) : ls = ms := by
  rw [← limbsOf_natOfLimbs hl, ← limbsOf_natOfLimbs hm, h]

/-- Any sufficient fuel gives the canonical limbs. -/
theorem limbsOfFuel_eq_limbsOf {fuel m : Nat} (h : m ≤ fuel) : limbsOfFuel fuel m = limbsOf m := by
  have h2 := limbsOf_natOfLimbs (canonical_limbsOfFuel fuel m h)
  rw [natOfLimbs_limbsOfFuel fuel m h] at h2
  exact h2.symm

theorem limbsOf_zero : limbsOf 0 = [] := rfl

/-- The recursion equation of `limbsOf`: the low limb, then the limbs of the quotient. -/
theorem limbsOf_of_ne {n : Nat} (h : n ≠ 0) :
    limbsOf n = UInt64.ofNat n :: limbsOf (n / 2 ^ 64) := by
  cases n with
  | zero => exact absurd rfl h
  | succ f =>
    show limbsOfFuel (f + 1) (f + 1) = _
    rw [limbsOfFuel_succ_of_ne f h, limbsOfFuel_eq_limbsOf (div_base_le h (Nat.le_refl _))]

/-- The number of canonical limbs of `n` is its size in the radix: at most `k` limbs exactly when
`n < (2^64)^k`. -/
theorem length_limbsOf_le_iff (n k : Nat) : (limbsOf n).length ≤ k ↔ n < (2 ^ 64) ^ k := by
  constructor
  · intro h
    have h1 := natOfLimbs_lt (limbsOf n)
    rw [natOfLimbs_limbsOf] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (Nat.two_pow_pos 64) h)
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have hne : limbsOf n ≠ [] := by
      intro he
      rw [he, List.length_nil] at hlt
      exact Nat.not_lt_zero k hlt
    have h1 := le_natOfLimbs (limbsOf n) hne (canonical_limbsOf n)
    rw [natOfLimbs_limbsOf] at h1
    have h2 : (2 ^ 64) ^ k ≤ (2 ^ 64) ^ ((limbsOf n).length - 1) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
    omega

/-! ## Arrays: one limb, and a window of limbs -/

/-- **The limb of `a` at `i`**, `0` past the end. -/
def limbAt (a : Array UInt64) (i : Nat) : UInt64 :=
  if h : i < a.size then a[i] else 0

theorem limbAt_of_lt {a : Array UInt64} {i : Nat} (h : i < a.size) : limbAt a i = a[i] := by
  unfold limbAt
  rw [dite_eq_left h]

theorem limbAt_of_le {a : Array UInt64} {i : Nat} (h : a.size ≤ i) : limbAt a i = 0 := by
  unfold limbAt
  rw [dite_eq_right (Nat.not_lt.mpr h)]

theorem limbAt_set (a : Array UInt64) (i : Nat) (v : UInt64) (h : i < a.size) (j : Nat) :
    limbAt (a.set i v h) j = if i = j then v else limbAt a j := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set i v h).size := by rw [Array.size_set]; exact hj
    rw [limbAt_of_lt hj', Array.getElem_set, limbAt_of_lt hj]
  · have hj' : (a.set i v h).size ≤ j := by rw [Array.size_set]; omega
    have hij : i ≠ j := by omega
    rw [limbAt_of_le hj', limbAt_of_le (Nat.le_of_not_lt hj), ite_eq_right hij]

theorem limbAt_setIfInBounds (a : Array UInt64) (i : Nat) (v : UInt64) (j : Nat) :
    limbAt (a.setIfInBounds i v) j = if i = j ∧ i < a.size then v else limbAt a j := by
  rw [Array.setIfInBounds_def]
  by_cases hi : i < a.size
  · rw [dite_eq_left hi, limbAt_set]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left ⟨hij, hi⟩]
    · rw [ite_eq_right hij, ite_eq_right (fun hc => hij hc.1)]
  · rw [dite_eq_right hi, ite_eq_right (fun hc => hi hc.2)]

theorem limbAt_push (a : Array UInt64) (v : UInt64) (j : Nat) :
    limbAt (a.push v) j = if j = a.size then v else limbAt a j := by
  by_cases hj : j < a.size
  · have hj' : j < (a.push v).size := by rw [Array.size_push]; omega
    rw [limbAt_of_lt hj', Array.getElem_push, dite_eq_left hj, ite_eq_right (Nat.ne_of_lt hj),
      limbAt_of_lt hj]
  · by_cases he : j = a.size
    · subst he
      have hj' : a.size < (a.push v).size := by rw [Array.size_push]; omega
      rw [limbAt_of_lt hj', Array.getElem_push_eq, ite_eq_left rfl]
    · have hj' : (a.push v).size ≤ j := by rw [Array.size_push]; omega
      rw [limbAt_of_le hj', ite_eq_right he, limbAt_of_le (Nat.le_of_not_lt hj)]

/-- **The value of a window**: the `len` limbs of `a` from index `off`, least significant first,
limbs past the end reading as `0`. -/
def natOfWindow (a : Array UInt64) (off : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => (limbAt a off).toNat + 2 ^ 64 * natOfWindow a (off + 1) len

@[simp] theorem natOfWindow_zero (a : Array UInt64) (off : Nat) : natOfWindow a off 0 = 0 := rfl

/-- One more limb at the bottom of the window. -/
theorem natOfWindow_succ (a : Array UInt64) (off len : Nat) :
    natOfWindow a off (len + 1) = (limbAt a off).toNat + 2 ^ 64 * natOfWindow a (off + 1) len :=
  rfl

/-- **Splitting a window**: its low `m` limbs and the `n` limbs above them. -/
theorem natOfWindow_add (a : Array UInt64) : ∀ (off m n : Nat),
    natOfWindow a off (m + n) = natOfWindow a off m + (2 ^ 64) ^ m * natOfWindow a (off + m) n
  | off, 0, n => by
    rw [Nat.zero_add, natOfWindow_zero, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  | off, m + 1, n => by
    have e1 : m + 1 + n = (m + n) + 1 := by omega
    have e2 : off + 1 + m = off + (m + 1) := by omega
    rw [e1, natOfWindow_succ, natOfWindow_succ, natOfWindow_add a (off + 1) m n, e2]
    have hB : 2 ^ 64 * ((2 ^ 64) ^ m * natOfWindow a (off + (m + 1)) n) =
        (2 ^ 64) ^ (m + 1) * natOfWindow a (off + (m + 1)) n := by
      rw [Nat.pow_succ (2 ^ 64) m, ← Nat.mul_assoc, Nat.mul_comm (2 ^ 64) ((2 ^ 64) ^ m)]
    rw [Nat.mul_add, hB, Nat.add_assoc]

/-- One more limb at the top of the window (the step of a loop from low to high limbs). -/
theorem natOfWindow_succ_high (a : Array UInt64) (off len : Nat) :
    natOfWindow a off (len + 1) =
      natOfWindow a off len + (2 ^ 64) ^ len * (limbAt a (off + len)).toNat := by
  rw [natOfWindow_add a off len 1, natOfWindow_succ a (off + len) 0, natOfWindow_zero, Nat.mul_zero,
    Nat.add_zero]

/-- A window of `len` limbs is below `(2^64)^len`. -/
theorem natOfWindow_lt (a : Array UInt64) : ∀ (off len : Nat), natOfWindow a off len < (2 ^ 64) ^ len
  | _, 0 => by
    rw [natOfWindow_zero, Nat.pow_zero]
    exact Nat.zero_lt_one
  | off, len + 1 => by
    have hl : (limbAt a off).toNat < 2 ^ 64 := uint64_toNat_lt _
    have ih := natOfWindow_lt a (off + 1) len
    rw [natOfWindow_succ, Nat.pow_succ (2 ^ 64) len, Nat.mul_comm ((2 ^ 64) ^ len)]
    have h1 : 2 ^ 64 * (natOfWindow a (off + 1) len + 1) ≤ 2 ^ 64 * (2 ^ 64) ^ len :=
      Nat.mul_le_mul_left (2 ^ 64) ih
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

/-- Two windows whose limbs agree have the same value. -/
theorem natOfWindow_congr {a b : Array UInt64} {off off' len : Nat}
    (h : ∀ i, i < len → limbAt a (off + i) = limbAt b (off' + i)) :
    natOfWindow a off len = natOfWindow b off' len := by
  induction len generalizing off off' with
  | zero => rfl
  | succ len ih =>
    rw [natOfWindow_succ, natOfWindow_succ]
    have h0 : limbAt a off = limbAt b off' := by
      have h00 := h 0 (Nat.succ_pos len)
      rw [Nat.add_zero, Nat.add_zero] at h00
      exact h00
    have h1 : natOfWindow a (off + 1) len = natOfWindow b (off' + 1) len := by
      apply ih
      intro i hi
      have hi1 := h (i + 1) (Nat.succ_lt_succ hi)
      have e1 : off + 1 + i = off + (i + 1) := by omega
      have e2 : off' + 1 + i = off' + (i + 1) := by omega
      rw [e1, e2]
      exact hi1
    rw [h0, h1]

/-- A window entirely past the end of the array reads `0`. -/
theorem natOfWindow_of_size_le {a : Array UInt64} {off : Nat} (len : Nat) (h : a.size ≤ off) :
    natOfWindow a off len = 0 := by
  induction len generalizing off with
  | zero => rfl
  | succ len ih =>
    have h1 := ih (off := off + 1) (Nat.le_succ_of_le h)
    simp only [natOfWindow_succ, limbAt_of_le h, h1, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero]

/-- **A window is the value of a slice of the list of limbs.** -/
theorem natOfWindow_eq_natOfLimbs (a : Array UInt64) : ∀ (off len : Nat),
    natOfWindow a off len = natOfLimbs ((a.toList.drop off).take len)
  | _, 0 => by rw [natOfWindow_zero, List.take_zero, natOfLimbs_nil]
  | off, len + 1 => by
    rw [natOfWindow_succ, natOfWindow_eq_natOfLimbs a (off + 1) len]
    by_cases h : off < a.size
    · have h' : off < a.toList.length := by rw [Array.length_toList]; exact h
      rw [List.drop_eq_getElem_cons h', List.take_succ_cons, natOfLimbs_cons, limbAt_of_lt h,
        Array.getElem_toList]
    · have h1 : a.toList.length ≤ off := by rw [Array.length_toList]; omega
      have h2 : a.toList.length ≤ off + 1 := by omega
      simp only [List.drop_eq_nil_of_le h1, List.drop_eq_nil_of_le h2, List.take_nil,
        natOfLimbs_nil, limbAt_of_le (Nat.le_of_not_lt h), UInt64.toNat_zero, Nat.mul_zero,
        Nat.add_zero]

/-- **The whole array is the window from `0` of its size.** -/
theorem natOfLimbs_toList (a : Array UInt64) : natOfLimbs a.toList = natOfWindow a 0 a.size := by
  rw [natOfWindow_eq_natOfLimbs, List.drop_zero,
    List.take_of_length_le (Nat.le_of_eq Array.length_toList)]

/-- Canonical form of an array's limbs, read on the array: empty, or a non-zero top limb. -/
theorem canonical_toList_iff (a : Array UInt64) :
    Canonical a.toList ↔ a.size = 0 ∨ limbAt a (a.size - 1) ≠ 0 := by
  unfold Canonical
  rw [List.getLast?_eq_getElem?, Array.length_toList]
  by_cases h : a.size = 0
  · have e : a.toList[a.size - 1]? = none := by
      rw [List.getElem?_eq_none_iff, Array.length_toList]
      omega
    rw [e]
    exact ⟨fun _ => Or.inl h, fun _ hc => by cases hc⟩
  · have hlt : a.size - 1 < a.size := by omega
    have e : a.toList[a.size - 1]? = some a[a.size - 1] :=
      List.getElem?_eq_getElem (by rw [Array.length_toList]; exact hlt)
    rw [e, limbAt_of_lt hlt]
    constructor
    · intro hne
      right
      intro h0
      exact hne (by rw [h0])
    · intro hc
      cases hc with
      | inl h0 => exact absurd h0 h
      | inr hne =>
        intro hs
        exact hne (Option.some.inj hs)

end IxMP.Spec
