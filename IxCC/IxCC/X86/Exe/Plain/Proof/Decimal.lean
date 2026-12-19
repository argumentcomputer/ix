import IxCC.X86.Exe.Plain.Proof.Spec
import IxCC.Rt.Readback

/-! # Decimal numerals of naturals of any size

The arithmetic the executable shell's decimal reading and printing rest on, stated over the
shell's specification (`natDecimal`, `parseDigitsAux`) and over little-endian base-`2^64` limb
lists (`Rt.limbsToNatList`, the value a counted `Nat` cell holds):

* `natDecimal_eq_toDigits`: `natDecimal n` is Lean's own decimal numeral of `n`
  (`Nat.toDigits 10`, so `Nat.repr`), as bytes.
* `parseDigitsAux_natDecimal`: reading the numeral back gives `n`.
* `natDecimal_split`: the last `k` digits of a numeral of at least `k + 1` digits are the
  remainder modulo `10^k`, zero-padded (`digitsPad`); printing a large natural chunk by chunk of
  `19` digits, least significant chunk first, writes its numeral.
* `natDecimal_length_limbs`: a natural below `2^(64·k)` has at most `20·k` digits.
* `divLimbs_spec`: one pass of short division of a limb list, most significant limb first.
* `mulAddLimbs_spec`: `ls · m + c` on a limb list, least significant limb first. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Plain

open IxCC.X86 (Word)

/-! ## The numeral is Lean's -/

private theorem digitChar_toNat {r : Nat} (h : r < 10) : (Nat.digitChar r).toNat = r + 48 := by
  have all : ∀ r < 10, (Nat.digitChar r).toNat = r + 48 := by decide
  exact all r h

private theorem natDecimalAux_toDigitsCore :
    ∀ (fuel n : Nat) (acc : List Char),
      natDecimalAux fuel n (acc.map fun c => UInt8.ofNat c.toNat) =
        (Nat.toDigitsCore 10 fuel n acc).map fun c => UInt8.ofNat c.toNat
  | 0, _, _ => rfl
  | fuel + 1, n, acc => by
    have hd : UInt8.ofNat (n % 10 + 48) = UInt8.ofNat (Nat.digitChar (n % 10)).toNat := by
      rw [digitChar_toNat (Nat.mod_lt n (by decide))]
    unfold natDecimalAux Nat.toDigitsCore
    by_cases hq : n / 10 = 0
    · simp [hq, hd]
    · have ih := natDecimalAux_toDigitsCore fuel (n / 10) (Nat.digitChar (n % 10) :: acc)
      simp only [List.map_cons] at ih
      simp [hq, hd, ih]

/-- The shell's numeral of `n` is Lean's decimal numeral of `n`, byte for byte. -/
theorem natDecimal_eq_toDigits (n : Nat) :
    natDecimal n = (Nat.toDigits 10 n).map fun c => UInt8.ofNat c.toNat := by
  have h := natDecimalAux_toDigitsCore (n + 1) n []
  simpa [natDecimal, Nat.toDigits] using h

/-- The shell's numeral of `n` is `Nat.repr n`, byte for byte. -/
theorem natDecimal_eq_repr (n : Nat) :
    natDecimal n = (Nat.repr n).toList.map fun c => UInt8.ofNat c.toNat := by
  rw [natDecimal_eq_toDigits, Nat.repr]
  simp

/-! ## Reading the numeral back -/

theorem parseDigitsAux_append (acc : Nat) :
    ∀ (xs ys : List Nat),
      parseDigitsAux acc (xs ++ ys) = (parseDigitsAux acc xs).bind fun a => parseDigitsAux a ys
  | [], _ => rfl
  | b :: xs, ys => by
    simp only [List.cons_append, parseDigitsAux]
    split
    · exact parseDigitsAux_append _ xs ys
    · rfl

private theorem digit_toNat {r : Nat} (h : r < 10) : (UInt8.ofNat (r + 48)).toNat = r + 48 := by
  have all : ∀ r < 10, (UInt8.ofNat (r + 48)).toNat = r + 48 := by decide
  exact all r h

/-- Reading the shell's numeral of `n` as a numeral gives `n`. -/
theorem parseDigitsAux_natDecimal (n : Nat) :
    parseDigitsAux 0 ((natDecimal n).map UInt8.toNat) = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h10 : n < 10
    · rw [natDecimal_lt_ten h10]
      simp only [List.map_cons, List.map_nil, digit_toNat h10, parseDigitsAux]
      split
      · simp
      · omega
    · have hq : n / 10 ≠ 0 := by omega
      rw [natDecimal_eq_step n hq, List.map_append, parseDigitsAux_append,
        ih (n / 10) (Nat.div_lt_self (by omega) (by decide))]
      simp only [Option.bind_some, List.map_cons, List.map_nil,
        digit_toNat (Nat.mod_lt n (by decide)), parseDigitsAux]
      have := Nat.div_add_mod n 10
      have := Nat.mod_lt n (show 10 > 0 by decide)
      split
      · congr 1
        omega
      · omega

/-! ## Chunks of digits -/

/-- Exactly `k` decimal digits of `r` (its last `k`, zero-padded on the left). -/
def digitsPad : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, r => digitsPad k (r / 10) ++ [UInt8.ofNat (r % 10 + 48)]

theorem digitsPad_length : ∀ (k r : Nat), (digitsPad k r).length = k
  | 0, _ => rfl
  | k + 1, r => by simp [digitsPad, digitsPad_length k]

/-- A natural of at least `k + 1` digits: its numeral is the numeral of its quotient by `10^k`
followed by the `k` digits of its remainder. -/
theorem natDecimal_split : ∀ (k v : Nat), 10 ^ k ≤ v →
    natDecimal v = natDecimal (v / 10 ^ k) ++ digitsPad k (v % 10 ^ k)
  | 0, v, _ => by simp [digitsPad]
  | k + 1, v, h => by
    have hpos : 0 < 10 ^ k := Nat.pow_pos (show 0 < 10 by decide)
    have hp : 10 ^ (k + 1) = 10 * 10 ^ k := Nat.pow_succ'
    have hq : v / 10 ≠ 0 := by
      intro h0
      have : v < 10 := by omega
      have : 10 ≤ 10 ^ (k + 1) := by rw [hp]; exact Nat.le_mul_of_pos_right 10 hpos
      omega
    have hk : 10 ^ k ≤ v / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      rw [hp] at h
      rw [Nat.mul_comm]; exact h
    rw [natDecimal_eq_step v hq, natDecimal_split k (v / 10) hk, digitsPad, List.append_assoc]
    simp only [Nat.div_div_eq_div_mul, hp, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The chunk the shell prints for every quotient but the last: `19` digits. -/
theorem natDecimal_chunk {v : Nat} (h : 10 ^ 19 ≤ v) :
    natDecimal v = natDecimal (v / 10 ^ 19) ++ digitsPad 19 (v % 10 ^ 19) :=
  natDecimal_split 19 v h

/-! ## Length -/

theorem natDecimal_length_lt : ∀ (k m : Nat), m < 10 ^ k → 1 ≤ k → (natDecimal m).length ≤ k
  | 0, _, _, hk => by omega
  | k + 1, m, hm, _ => by
    by_cases h10 : m < 10
    · rw [natDecimal_lt_ten h10]; simp
    · have hq0 : m / 10 ≠ 0 := by omega
      rw [natDecimal_eq_step m hq0, List.length_append, List.length_singleton]
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => simp at hm; omega
        | succ _ => omega
      have hqm : m / 10 < 10 ^ k := by
        rw [Nat.pow_succ] at hm; omega
      have := natDecimal_length_lt k (m / 10) hqm hk1
      omega

/-- A natural held in `k ≥ 1` limbs has at most `20·k` digits. -/
theorem natDecimal_length_limbs {v k : Nat} (h : v < 2 ^ (64 * k)) (hk : 1 ≤ k) :
    (natDecimal v).length ≤ 20 * k := by
  have hb : 2 ^ (64 * k) ≤ 10 ^ (20 * k) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  exact natDecimal_length_lt (20 * k) v (by omega) (by omega)

/-! ## Limb lists -/

open IxCC.Rt (limbsToNatList)

/-- One pass of short division by `d` of the limbs `ls` (least significant first) with the
remainder `r` of the more significant limbs already divided: the quotient limbs and the
remainder. Each limb is divided most significant first. -/
def divLimbs (d : Nat) (r : Nat) : List Word → List Word × Nat
  | [] => ([], r)
  | w :: ws =>
    let p := divLimbs d r ws
    let x := p.2 * 2 ^ 64 + w.toNat
    (UInt64.ofNat (x / d) :: p.1, x % d)

theorem divLimbs_length (d r : Nat) : ∀ ls : List Word, (divLimbs d r ls).1.length = ls.length
  | [] => rfl
  | _ :: ws => by simp [divLimbs, divLimbs_length d r ws]

/-- **Short division of a limb list.** With `r < d`, the pass leaves a remainder below `d` and
quotient limbs whose value times `d`, plus the remainder, is the dividend `r·2^(64·n) + ls`. -/
theorem divLimbs_spec {d r : Nat} (hd : 0 < d) (hr : r < d) :
    ∀ ls : List Word,
      (divLimbs d r ls).2 < d ∧
      limbsToNatList (divLimbs d r ls).1 * d + (divLimbs d r ls).2 =
        r * 2 ^ (64 * ls.length) + limbsToNatList ls
  | [] => by simp [divLimbs, limbsToNatList, hr]
  | w :: ws => by
    obtain ⟨hr', heq⟩ := divLimbs_spec hd hr ws
    generalize hp : divLimbs d r ws = p at hr' heq
    obtain ⟨qs, r'⟩ := p
    simp only at hr' heq
    simp only [divLimbs, hp, limbsToNatList, List.length_cons]
    have hw := w.toNat_lt
    generalize w.toNat = wn at hw ⊢
    generalize hx : r' * 2 ^ 64 + wn = x
    have hxd : x < d * 2 ^ 64 := by
      subst hx
      have : r' * 2 ^ 64 + 2 ^ 64 ≤ d * 2 ^ 64 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr'
      omega
    have hq : x / d < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact hxd)
    rw [UInt64.toNat_ofNat_of_lt' hq]
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    have hdm := Nat.div_add_mod x d
    have e1 : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e1]
    generalize limbsToNatList qs = Q at heq ⊢
    generalize limbsToNatList ws = W at heq ⊢
    generalize 2 ^ (64 * ws.length) = P at heq ⊢
    generalize hq' : x / d = q at hdm ⊢
    generalize x % d = m at hdm ⊢
    calc (q + 2 ^ 64 * Q) * d + m = (d * q + m) + 2 ^ 64 * (Q * d) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q d]; omega
      _ = x + 2 ^ 64 * (Q * d) := by rw [hdm]
      _ = wn + 2 ^ 64 * (Q * d + r') := by rw [← hx, Nat.mul_add, Nat.mul_comm r']; omega
      _ = r * (2 ^ 64 * P) + (wn + 2 ^ 64 * W) := by
            rw [heq, Nat.mul_add, Nat.mul_left_comm r]; omega

/-- `ls · m + c` on the limbs `ls` (least significant first): each limb's product plus the
carry, the low word kept and the high word carried; a nonzero final carry is a new top limb. -/
def mulAddLimbs (m : Nat) : Nat → List Word → List Word
  | c, [] => if c = 0 then [] else [UInt64.ofNat c]
  | c, w :: ws =>
    let x := w.toNat * m + c
    UInt64.ofNat (x % 2 ^ 64) :: mulAddLimbs m (x / 2 ^ 64) ws

/-- **Multiply-add on a limb list.** With a multiplier and a carry below `2^64`, the limbs'
value becomes `ls · m + c`. -/
theorem mulAddLimbs_spec {m : Nat} (hm : m < 2 ^ 64) :
    ∀ (c : Nat) (ls : List Word), c < 2 ^ 64 →
      limbsToNatList (mulAddLimbs m c ls) = limbsToNatList ls * m + c
  | c, [], hc => by
    unfold mulAddLimbs
    split
    · simp [limbsToNatList, *]
    · simp [limbsToNatList, UInt64.toNat_ofNat_of_lt' hc]
  | c, w :: ws, hc => by
    simp only [mulAddLimbs, limbsToNatList]
    have hw := w.toNat_lt
    generalize w.toNat = wn at hw ⊢
    have hcarry : (wn * m + c) / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      have : wn * m ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have : (2 ^ 64 - 1) * (2 ^ 64 - 1) + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := by decide
      omega
    rw [mulAddLimbs_spec hm _ ws hcarry, UInt64.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
    have hdm := Nat.div_add_mod (wn * m + c) (2 ^ 64)
    generalize limbsToNatList ws = W
    generalize hq : (wn * m + c) / 2 ^ 64 = q at hdm ⊢
    generalize (wn * m + c) % 2 ^ 64 = lo at hdm ⊢
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

end IxCC.X86.Exe.Plain
