import IxCC.Nat.Entry
import IxCC.Nat.Proof.Basic
import IxMP.Nat
import IxMP.Mpn.Proof.Barrett
import IxMP.Mpn.Proof.Hgcd

/-! # The entries over `Nat` are the `Nat` operations (`IxCC.Nat.Proof.Entry`)

Design note: `plans/ONE-PIPELINE.md`, sections 4.3 and 4.6.

1. **The adapter layer.** The two representation primitives of `IxCC.Nat.Rep` against the
   library's own reading of a limb array: `ofLimbs a = NatLib.toNat a` for every array,
   `NatLib.toNat (toLimbs n) = n`, `NatLib.WF (toLimbs n)`, and the library's normal form `WF`
   is the specification's `CanonicalLimbs`.
2. **One equation per entry**: the entry is the `Nat` operation, for all arguments, with no
   side condition (`add_eq`, ..., `log2_eq`, `toDecimal_eq` with `toString`). Each is a
   corollary of the limb-level theorem of the library (`toNat_add`, ..., `toDecimal_eq_repr`),
   whose statement is unchanged, and of the adapter layer. The one partial entry, `ofDecimal`,
   is `Nat.ofDigitChars` under its side condition (a non-empty string of ASCII digits) and
   `none` otherwise (`ofDecimal_eq`).
3. **The equations collected** (`Spec`, proved by `spec`): the contract of the library as a
   proposition about Lean functions over `Nat`. The design's `NatLib.Spec` is this contract
   about the compiled image of these same functions at `Fir`'s evaluator; it stays a named
   hypothesis until grounding and progress cover the library (decision D6). The form indexed by
   the evaluators' primitive type is `IxCC.Nat.Proof.Prim`.

Every theorem depends on a subset of `[propext, Classical.choice, Quot.sound]`
(`IxCCTests.Fences.NatLib`).
-/

set_option autoImplicit false

namespace IxCC.NatEntry

open IxCC.NatLib
open IxCC.NatRep (toLimbs ofLimbs limbBase CanonicalLimbs)

/-! ## The adapter layer: limb arrays of the library and the representation primitives -/

theorem getLimb_mk_cons_zero (l : UInt64) (ls : List UInt64) :
    getLimb (Array.mk (l :: ls)) 0 = l :=
  getLimb_lt (show 0 < (Array.mk (l :: ls)).size from Nat.succ_pos ls.length)

theorem getLimb_mk_cons_succ (l : UInt64) (ls : List UInt64) (i : Nat) :
    getLimb (Array.mk (l :: ls)) (i + 1) = getLimb (Array.mk ls) i := by
  by_cases h : i < ls.length
  · have h1 : i + 1 < (Array.mk (l :: ls)).size := Nat.succ_lt_succ h
    have h2 : i < (Array.mk ls).size := h
    exact (getLimb_lt h1).trans (getLimb_lt h2).symm
  · have h1 : (Array.mk (l :: ls)).size ≤ i + 1 := Nat.succ_le_succ (Nat.le_of_not_lt h)
    have h2 : (Array.mk ls).size ≤ i := Nat.le_of_not_lt h
    exact (getLimb_ge h1).trans (getLimb_ge h2).symm

private theorem horner_step (a b p g q : Nat) :
    a + b * p + g * (q * b) = a + b * (p + g * q) := by
  rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm q b, Nat.mul_left_comm g b q]

theorem toNatPrefix_mk_cons (l : UInt64) (ls : List UInt64) : ∀ k : Nat,
    toNatPrefix (Array.mk (l :: ls)) (k + 1) =
      l.toNat + 2 ^ 64 * toNatPrefix (Array.mk ls) k
  | 0 => by
    rw [toNatPrefix_succ (Array.mk (l :: ls)) 0, toNatPrefix_zero, toNatPrefix_zero,
      getLimb_mk_cons_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
  | k + 1 => by
    have hp : (2 ^ 64 : Nat) ^ (k + 1) = (2 ^ 64) ^ k * 2 ^ 64 := Nat.pow_succ (2 ^ 64) k
    rw [toNatPrefix_succ (Array.mk (l :: ls)) (k + 1), toNatPrefix_mk_cons l ls k,
      getLimb_mk_cons_succ, toNatPrefix_succ (Array.mk ls) k, hp]
    exact horner_step _ _ _ _ _

/-- The library's value of a limb array, one limb at a time from the least significant. -/
theorem toNat_mk_cons (l : UInt64) (ls : List UInt64) :
    toNat (Array.mk (l :: ls)) = l.toNat + 2 ^ 64 * toNat (Array.mk ls) :=
  toNatPrefix_mk_cons l ls ls.length

/-- **`ofLimbs` is the library's `toNat`**, on every limb array (canonical or not). -/
theorem ofLimbs_eq_toNat (a : Array UInt64) : ofLimbs a = toNat a := by
  cases a with
  | mk ls =>
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      exact (IxCC.NatRep.ofLimbs_mk_cons l ls).trans
        ((congrArg (fun t => l.toNat + 2 ^ 64 * t) ih).trans (toNat_mk_cons l ls).symm)

theorem toLimbsFuel_eq_ofNatLoop : ∀ (fuel n : Nat) (acc : Array UInt64), n ≤ fuel →
    IxCC.NatRep.toLimbsFuel fuel n acc = ofNatLoop n acc
  | 0, n, acc, h => by
    have h0 : n = 0 := by omega
    subst h0
    unfold ofNatLoop
    rfl
  | fuel + 1, n, acc, h => by
    unfold ofNatLoop
    rw [IxCC.NatRep.toLimbsFuel_succ]
    by_cases h0 : n = 0
    · rw [ite_eq_left h0, dite_eq_left h0]
    · rw [ite_eq_right h0, dite_eq_right h0]
      have hs : n / limbBase = n >>> 64 := (Nat.shiftRight_eq_div_pow n 64).symm
      exact (toLimbsFuel_eq_ofNatLoop fuel (n / limbBase) (acc.push (UInt64.ofNat n))
        (IxCC.NatRep.div_limbBase_le h0 h)).trans
        (congrArg (fun m => ofNatLoop m (acc.push (UInt64.ofNat n))) hs)

/-- **`toLimbs` is the library's `ofNat`.** -/
theorem toLimbs_eq_ofNat (n : Nat) : toLimbs n = ofNat n :=
  toLimbsFuel_eq_ofNatLoop n n #[] (Nat.le_refl n)

/-- `toLimbs` returns the library's normal form. -/
theorem wf_toLimbs (n : Nat) : WF (toLimbs n) := by
  rw [toLimbs_eq_ofNat]
  exact wf_ofNat n

/-- The library reads `toLimbs n` as `n`. -/
theorem toNat_toLimbs (n : Nat) : toNat (toLimbs n) = n := by
  rw [toLimbs_eq_ofNat]
  exact toNat_ofNat n

/-- On the library's normal form, `toLimbs` inverts `toNat`. -/
theorem toLimbs_toNat {a : Array UInt64} (ha : WF a) : toLimbs (toNat a) = a :=
  toNat_inj (wf_toLimbs _) ha (toNat_toLimbs _)

/-- `toLimbs ∘ ofLimbs` is the library's `normalize`. -/
theorem toLimbs_ofLimbs_eq_normalize (a : Array UInt64) : toLimbs (ofLimbs a) = normalize a :=
  toNat_inj (wf_toLimbs _) (wf_normalize a)
    (by rw [toNat_toLimbs, ofLimbs_eq_toNat, toNat_normalize])

/-- The library's normal form is the specification's canonical form. -/
theorem canonical_of_wf {a : Array UInt64} (ha : WF a) :
    CanonicalLimbs (a.toList.map UInt64.toNat) := by
  have h := IxCC.NatRep.canonical_toLimbs (toNat a)
  rw [toLimbs_toNat ha] at h
  exact h

/-- ... and conversely. -/
theorem wf_of_canonical {a : Array UInt64} (h : CanonicalLimbs (a.toList.map UInt64.toNat)) :
    WF a := by
  have hw := wf_toLimbs (ofLimbs a)
  rw [IxCC.NatRep.toLimbs_ofLimbs a h] at hw
  exact hw

theorem wf_iff_canonical (a : Array UInt64) :
    WF a ↔ CanonicalLimbs (a.toList.map UInt64.toNat) :=
  Iff.intro canonical_of_wf wf_of_canonical

/-! ## The count test -/

/-- The low limb of `toLimbs n` (the library's total read, `0` past the end) is `n` modulo `2^64`. -/
theorem getLimb_toLimbs_zero (n : Nat) : getLimb (toLimbs n) 0 = UInt64.ofNat n := by
  by_cases h : n = 0
  · subst h
    rfl
  · have hl := IxCC.NatRep.toList_toLimbs_of_ne h
    have hsz : 0 < (toLimbs n).size := by
      rw [← Array.length_toList, hl]
      exact Nat.succ_pos _
    rw [getLimb_lt hsz, ← Array.getElem_toList]
    simp only [hl, List.getElem_cons_zero]
    exact IxCC.NatRep.ofNat_mod_limbBase n

/-- An operand of at most `k` limbs is below `2 ^ s` for every `s ≥ 64 k`. -/
theorem lt_two_pow_of_size {a s k : Nat} (hsz : (toLimbs a).size ≤ k) (hk : 64 * k ≤ s) :
    a < 2 ^ s := by
  have ha := (IxCC.NatRep.size_toLimbs_le_iff a k).mp hsz
  rw [show IxCC.NatRep.limbBase = 2 ^ 64 from rfl, ← Nat.pow_mul] at ha
  exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk)

/-- **`countBig` answers `true` only for counts of at least `2^63`.** -/
theorem le_of_countBig {s : Nat} (h : countBig s = true) : 2 ^ 63 ≤ s := by
  have h6364 : (2 : Nat) ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
  unfold countBig at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have hs : s ≠ 0 := by
      intro h0
      subst h0
      exact absurd h (by decide)
    have hp := IxCC.NatRep.pow_size_toLimbs_le hs
    have h1 : IxCC.NatRep.limbBase ^ 1 ≤ IxCC.NatRep.limbBase ^ ((toLimbs s).size - 1) :=
      Nat.pow_le_pow_right IxCC.NatRep.limbBase_pos (by omega)
    rw [Nat.pow_one] at h1
    exact Nat.le_trans h6364 (Nat.le_trans h1 hp)
  · rw [getLimb_toLimbs_zero] at h
    have h1 : 0 < (UInt64.ofNat s >>> 63).toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [IxMP.Word.toNat_shr _ 63 (by decide), UInt64.toNat_ofNat'] at h1
    rw [show (63 : UInt64).toNat = 63 from rfl] at h1
    have h2 : 2 ^ 63 ≤ s % 2 ^ 64 := by
      apply Nat.le_of_not_lt
      intro hlt
      rw [Nat.div_eq_of_lt hlt] at h1
      exact Nat.lt_irrefl 0 h1
    exact Nat.le_trans h2 (Nat.mod_le s _)

/-! ## One equation per entry -/

private theorem ofLimbs_eq_ixmp (a : Array UInt64) : ofLimbs a = IxMP.Spec.natOfLimbs a.toList := by
  cases a with
  | mk ls =>
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [IxCC.NatRep.ofLimbs_mk_cons, ih]
      rfl

private theorem ixmp_toNat_ofLimbs_toLimbs (n : Nat) :
    (IxMP.Natural.ofLimbs (toLimbs n)).toNat = n := by
  rw [IxMP.Natural.toNat_ofLimbs, ← ofLimbs_eq_ixmp, IxCC.NatRep.ofLimbs_toLimbs]

private theorem ofLimbs_ixmp_limbs (x : IxMP.Natural) : ofLimbs x.limbs = x.toNat :=
  ofLimbs_eq_ixmp x.limbs

theorem add_eq (a b : Nat) : add a b = a + b := by
  unfold add
  rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_add, ixmp_toNat_ofLimbs_toLimbs,
    ixmp_toNat_ofLimbs_toLimbs]

theorem sub_eq (a b : Nat) : sub a b = a - b := by
  unfold sub
  rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_sub, ixmp_toNat_ofLimbs_toLimbs,
    ixmp_toNat_ofLimbs_toLimbs]

theorem pred_eq (a : Nat) : pred a = a - 1 := by
  unfold pred
  rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_pred, ixmp_toNat_ofLimbs_toLimbs]

theorem mul_eq (a b : Nat) : mul a b = a * b := by
  unfold mul
  rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_mul, ixmp_toNat_ofLimbs_toLimbs,
    ixmp_toNat_ofLimbs_toLimbs]

theorem div_eq (a b : Nat) : div a b = a / b := by
  unfold div
  rw [ofLimbs_ixmp_limbs, (IxMP.Spec.divModOk_iff.mp (IxMP.Mpn.barrettDivMod_ok _ _)).1,
    ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]

theorem mod_eq (a b : Nat) : mod a b = a % b := by
  unfold mod
  rw [ofLimbs_ixmp_limbs, (IxMP.Spec.divModOk_iff.mp (IxMP.Mpn.barrettDivMod_ok _ _)).2,
    ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]

theorem pow_eq (a e : Nat) : pow a e = a ^ e := by
  unfold pow
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, hsz⟩, hl⟩ := h
    have he : 0 < e := Nat.lt_of_lt_of_le (Nat.two_pow_pos 63) (le_of_countBig hb)
    have ha : a < 2 ^ 64 := by
      have h1 := (IxCC.NatRep.size_toLimbs_le_iff a 1).mp hsz
      rwa [Nat.pow_one] at h1
    rw [getLimb_toLimbs_zero, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt ha] at hl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with h0 | h1
    · subst h0
      exact (Nat.zero_pow he).symm
    · subst h1
      exact (Nat.one_pow e).symm
  · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_pow, ixmp_toNat_ofLimbs_toLimbs]

theorem gcd_eq (a b : Nat) : gcd a b = Nat.gcd a b := by
  unfold gcd
  rw [ofLimbs_ixmp_limbs, IxMP.Mpn.toNat_gcdFast, ixmp_toNat_ofLimbs_toLimbs,
    ixmp_toNat_ofLimbs_toLimbs]

theorem cmp_eq (a b : Nat) : cmp a b = compare a b := by
  unfold cmp
  rw [IxMP.Natural.cmp_eq, ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]

theorem beq_eq (a b : Nat) : beq a b = (a == b) := by
  unfold beq
  rw [IxMP.Natural.beq_eq, ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]
  rfl

theorem ble_eq (a b : Nat) : ble a b = decide (a ≤ b) := by
  unfold ble
  rw [IxMP.Natural.ble_eq, ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]

theorem blt_eq (a b : Nat) : blt a b = decide (a < b) := by
  unfold blt
  rw [IxMP.Natural.blt_eq, ixmp_toNat_ofLimbs_toLimbs, ixmp_toNat_ofLimbs_toLimbs]

private theorem eq_zero_of_toLimbs_size_zero {n : Nat} (h : (toLimbs n).size = 0) : n = 0 := by
  have he : toLimbs n = #[] := Array.eq_empty_of_size_eq_zero h
  have hn := IxCC.NatRep.ofLimbs_toLimbs n
  rw [he] at hn
  exact hn.symm

theorem land_eq (a b : Nat) : land a b = a &&& b := by
  unfold land
  dsimp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ha | hb
    · rw [eq_zero_of_toLimbs_size_zero ha, Nat.zero_and]
    · rw [eq_zero_of_toLimbs_size_zero hb, Nat.and_zero]
  · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_land, ixmp_toNat_ofLimbs_toLimbs,
      ixmp_toNat_ofLimbs_toLimbs]

theorem lor_eq (a b : Nat) : lor a b = a ||| b := by
  unfold lor
  dsimp only
  split
  · rename_i hb
    rw [eq_zero_of_toLimbs_size_zero (beq_iff_eq.mp hb), Nat.or_zero]
  · split
    · rename_i ha
      rw [eq_zero_of_toLimbs_size_zero (beq_iff_eq.mp ha), Nat.zero_or]
    · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_lor, ixmp_toNat_ofLimbs_toLimbs,
        ixmp_toNat_ofLimbs_toLimbs]

theorem xor_eq (a b : Nat) : xor a b = a ^^^ b := by
  unfold xor
  dsimp only
  split
  · rename_i hb
    rw [eq_zero_of_toLimbs_size_zero (beq_iff_eq.mp hb), Nat.xor_zero]
  · split
    · rename_i ha
      rw [eq_zero_of_toLimbs_size_zero (beq_iff_eq.mp ha), Nat.zero_xor]
    · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_xor, ixmp_toNat_ofLimbs_toLimbs,
        ixmp_toNat_ofLimbs_toLimbs]

theorem shiftLeft_eq (a s : Nat) : shiftLeft a s = a <<< s := by
  unfold shiftLeft
  dsimp only
  split
  · rename_i ha
    rw [eq_zero_of_toLimbs_size_zero (beq_iff_eq.mp ha), Nat.shiftLeft_eq, Nat.zero_mul]
  · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_shiftLeft, ixmp_toNat_ofLimbs_toLimbs,
      Nat.shiftLeft_eq]

theorem shiftLeft_eq_mul (a s : Nat) : shiftLeft a s = a * 2 ^ s := by
  rw [shiftLeft_eq, Nat.shiftLeft_eq]

theorem shiftRight_eq (a s : Nat) : shiftRight a s = a >>> s := by
  unfold shiftRight
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, hsz⟩ := h
    have hlt : a < 2 ^ s :=
      lt_two_pow_of_size hsz (Nat.le_trans (by decide) (le_of_countBig hb))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  · rw [ofLimbs_ixmp_limbs, IxMP.Natural.toNat_shiftRight, ixmp_toNat_ofLimbs_toLimbs,
      Nat.shiftRight_eq_div_pow]

theorem shiftRight_eq_div (a s : Nat) : shiftRight a s = a / 2 ^ s := by
  rw [shiftRight_eq, Nat.shiftRight_eq_div_pow]

theorem log2_eq (a : Nat) : log2 a = Nat.log2 a := by
  unfold log2
  rw [IxMP.Natural.log2Nat_eq, ixmp_toNat_ofLimbs_toLimbs]

/-- **`toDecimal` is `toString`** (`Nat.repr`): the decimal digits, most significant first, with
no leading zero, `"0"` for `0`. -/
theorem toDecimal_eq (a : Nat) : toDecimal a = toString a :=
  (IxMP.Natural.toDecimal_eq_repr _).trans (congrArg Nat.repr (ixmp_toNat_ofLimbs_toLimbs a))

/-- **`ofDecimal` is `Nat.ofDigitChars`** on a non-empty string of ASCII digits, the side
condition under which it answers; on any other string it is `none`. (`String.toNat?` differs:
it also accepts `_` separators.) -/
theorem ofDecimal_eq (s : String) :
    ofDecimal s =
      if (s.toList.all Char.isDigit && !s.toList.isEmpty) then
        some (Nat.ofDigitChars 10 s.toList 0)
      else none := by
  unfold ofDecimal
  have hfn : (fun n : IxMP.Natural => ofLimbs n.limbs) = IxMP.Natural.toNat :=
    funext fun n => (ofLimbs_ixmp_limbs n)
  rw [hfn]
  exact IxMP.Natural.toNat_ofDecimal s

/-- Parsing the digits of a natural gives the natural back. -/
theorem ofDecimal_toDecimal (a : Nat) : ofDecimal (toDecimal a) = some a := by
  unfold ofDecimal toDecimal
  rw [IxMP.Natural.ofDecimal_toDecimal, Option.map_some, ofLimbs_ixmp_limbs,
    ixmp_toNat_ofLimbs_toLimbs]

/-! ## The equations, collected -/

/-- **The contract of the `Nat` library, about its Lean functions**: every entry is the `Nat`
operation it is the slow path of, on all arguments (`ofDecimal`: on the strings where it
answers, and it answers exactly on those). No limb, cell or tag occurs in it. -/
structure Spec : Prop where
  add : ∀ a b : Nat, NatEntry.add a b = a + b
  sub : ∀ a b : Nat, NatEntry.sub a b = a - b
  pred : ∀ a : Nat, NatEntry.pred a = a - 1
  mul : ∀ a b : Nat, NatEntry.mul a b = a * b
  div : ∀ a b : Nat, NatEntry.div a b = a / b
  mod : ∀ a b : Nat, NatEntry.mod a b = a % b
  pow : ∀ a e : Nat, NatEntry.pow a e = a ^ e
  gcd : ∀ a b : Nat, NatEntry.gcd a b = Nat.gcd a b
  cmp : ∀ a b : Nat, NatEntry.cmp a b = compare a b
  beq : ∀ a b : Nat, NatEntry.beq a b = (a == b)
  ble : ∀ a b : Nat, NatEntry.ble a b = decide (a ≤ b)
  blt : ∀ a b : Nat, NatEntry.blt a b = decide (a < b)
  land : ∀ a b : Nat, NatEntry.land a b = a &&& b
  lor : ∀ a b : Nat, NatEntry.lor a b = a ||| b
  xor : ∀ a b : Nat, NatEntry.xor a b = a ^^^ b
  shiftLeft : ∀ a s : Nat, NatEntry.shiftLeft a s = a <<< s
  shiftRight : ∀ a s : Nat, NatEntry.shiftRight a s = a >>> s
  log2 : ∀ a : Nat, NatEntry.log2 a = Nat.log2 a
  toDecimal : ∀ a : Nat, NatEntry.toDecimal a = toString a
  ofDecimal : ∀ s : String, NatEntry.ofDecimal s =
    if (s.toList.all Char.isDigit && !s.toList.isEmpty) then
      some (Nat.ofDigitChars 10 s.toList 0)
    else none
  decimal : ∀ a : Nat, NatEntry.ofDecimal (NatEntry.toDecimal a) = some a

/-- **The contract holds.** -/
theorem spec : Spec where
  add := add_eq
  sub := sub_eq
  pred := pred_eq
  mul := mul_eq
  div := div_eq
  mod := mod_eq
  pow := pow_eq
  gcd := gcd_eq
  cmp := cmp_eq
  beq := beq_eq
  ble := ble_eq
  blt := blt_eq
  land := land_eq
  lor := lor_eq
  xor := xor_eq
  shiftLeft := shiftLeft_eq
  shiftRight := shiftRight_eq
  log2 := log2_eq
  toDecimal := toDecimal_eq
  ofDecimal := ofDecimal_eq
  decimal := ofDecimal_toDecimal

end IxCC.NatEntry
