/-! # Binary codec primitives for checker inputs

The byte-level building blocks of the binary certificate codecs: shortest-form LEB128 naturals
with a byte cap, length-prefixed lists whose count may not exceed the remaining input, pairs,
booleans and options. A decoder is total and structural on its input; it returns the value and
the rest of the input, and refuses (returns `none`) on truncation, a non-shortest natural, a
natural longer than `maxNatBytes`, an out-of-range tag or a count larger than the bytes left.
Trailing bytes are refused by `decodeAll`.

Soundness of a checker never depends on these codecs: what decodes is what is checked.
`getNat_putNat` is the completeness half for naturals below `natBound`. -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

/-- The most bytes one encoded natural may take. -/
def maxNatBytes : Nat := 10

/-- Naturals below this bound encode in at most `maxNatBytes` bytes. -/
def natBound : Nat := 128 ^ maxNatBytes

/-! ## Encoding -/

def putNat (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: putNat (n / 128)
termination_by n
decreasing_by omega

def putBool (b : Bool) : List UInt8 := [if b then 1 else 0]

def putList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  putNat xs.length ++ xs.flatMap f

def putPair {α β : Type} (f : α → List UInt8) (g : β → List UInt8) (p : α × β) : List UInt8 :=
  f p.1 ++ g p.2

def putOption {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: f a

/-! ## Decoding -/

/-- A decoder: the value and the rest of the input. -/
abbrev Dec (α : Type) := List UInt8 → Option (α × List UInt8)

/-- The continuation digits of a natural, at most `k` more bytes. The last byte of a
multi-byte natural is nonzero (shortest form). -/
def getNatK : Nat → Dec Nat
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: rest =>
    if b.toNat < 128 then
      if b.toNat = 0 then none else some (b.toNat, rest)
    else match getNatK k rest with
      | some (m, rest') => some (b.toNat - 128 + 128 * m, rest')
      | none => none

/-- A shortest-form LEB128 natural of at most `maxNatBytes` bytes. -/
def getNat : Dec Nat
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else match getNatK (maxNatBytes - 1) rest with
      | some (m, rest') => some (b.toNat - 128 + 128 * m, rest')
      | none => none

def getBool : Dec Bool
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

/-- `n` elements after the ones already read, which `acc` holds in reverse. Tail-recursive, so a
long list does not grow the native stack. -/
def getListAcc {α : Type} (f : Dec α) : Nat → List α → Dec (List α)
  | 0, acc, bs => some (acc.reverse, bs)
  | n + 1, acc, bs => match f bs with
    | some (a, bs') => getListAcc f n (a :: acc) bs'
    | none => none

/-- Whether `bs` has at least `n` elements, inspecting at most `n` cons cells (`O(min n bs.length)`
instead of walking the entire remaining certificate input). -/
def hasAtLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: rest => hasAtLeast n rest

/-- A count, then that many elements. A count larger than the bytes left is refused before any
element is read: every element encoding takes at least one byte. -/
def getList {α : Type} (f : Dec α) : Dec (List α) := fun bs =>
  match getNat bs with
  | some (n, bs') => if hasAtLeast n bs' then getListAcc f n [] bs' else none
  | none => none

def getPair {α β : Type} (f : Dec α) (g : Dec β) : Dec (α × β) := fun bs =>
  match f bs with
  | some (a, bs') => match g bs' with
    | some (b, bs'') => some ((a, b), bs'')
    | none => none
  | none => none

def getOption {α : Type} (f : Dec α) : Dec (Option α)
  | 0 :: r => some (none, r)
  | 1 :: r => match f r with
    | some (a, r') => some (some a, r')
    | none => none
  | _ => none

/-- Decode the whole input, refusing trailing bytes. -/
def decodeAll {α : Type} (f : Dec α) (bs : ByteArray) : Option α :=
  match f bs.data.toList with
  | some (a, []) => some a
  | _ => none

/-! ## Round trip -/

private theorem toNat_small {n : Nat} (h : n < 128) : n.toUInt8.toNat = n := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem toNat_digit (n : Nat) : (n % 128 + 128).toUInt8.toNat = n % 128 + 128 := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem getNatK_putNat (k n : Nat) (r : List UInt8) (h1 : 0 < n) (h2 : n < 128 ^ k) :
    getNatK k (putNat n ++ r) = some (n, r) := by
  induction k generalizing n with
  | zero => simp at h2; omega
  | succ k ih =>
    rw [putNat]
    by_cases h : n < 128
    · simp only [h, ↓reduceIte, List.cons_append, List.nil_append, getNatK, toNat_small h]
      simp only [show n ≠ 0 by omega, ↓reduceIte]
    · have hk : n / 128 < 128 ^ k := by
        rw [Nat.pow_succ] at h2
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h2)
      simp only [h, ↓reduceIte, List.cons_append, getNatK, toNat_digit,
        show ¬ (n % 128 + 128 < 128) by omega, ih (n / 128) (by omega) hk, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega

theorem getNat_putNat (n : Nat) (r : List UInt8) (h : n < natBound) :
    getNat (putNat n ++ r) = some (n, r) := by
  rw [putNat]
  by_cases hs : n < 128
  · simp only [hs, ↓reduceIte, List.cons_append, List.nil_append, getNat, toNat_small hs]
  · have hk : n / 128 < 128 ^ (maxNatBytes - 1) := by
      have : natBound = 128 ^ (maxNatBytes - 1) * 128 := by
        simp [natBound, maxNatBytes]
      exact Nat.div_lt_of_lt_mul (by rw [this] at h; exact h)
    simp only [hs, ↓reduceIte, List.cons_append, getNat, toNat_digit,
      show ¬ (n % 128 + 128 < 128) by omega, getNatK_putNat _ (n / 128) r (by omega) hk,
      Option.some.injEq, Prod.mk.injEq, and_true]
    omega

theorem getBool_putBool (b : Bool) (r : List UInt8) : getBool (putBool b ++ r) = some (b, r) := by
  cases b <;> rfl

theorem getListAcc_putList {α : Type} {f : Dec α} {put : α → List UInt8} (xs : List α)
    (acc : List α) (r : List UInt8) (h : ∀ x ∈ xs, ∀ r, f (put x ++ r) = some (x, r)) :
    getListAcc f xs.length acc (xs.flatMap put ++ r) = some (acc.reverse ++ xs, r) := by
  induction xs generalizing acc with
  | nil => simp [getListAcc]
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, getListAcc,
      h x List.mem_cons_self, ih (x :: acc) (fun y hy => h y (List.mem_cons_of_mem x hy)),
      List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem length_le_flatMap {α : Type} {put : α → List UInt8} (xs : List α)
    (hne : ∀ x ∈ xs, put x ≠ []) : xs.length ≤ (xs.flatMap put).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : 0 < (put x).length := by
      cases hp : put x with
      | nil => exact absurd hp (hne x List.mem_cons_self)
      | cons _ _ => simp
    have h2 := ih (fun y hy => hne y (List.mem_cons_of_mem x hy))
    omega

theorem hasAtLeast_iff {α : Type} (n : Nat) (bs : List α) :
    hasAtLeast n bs = true ↔ n ≤ bs.length := by
  induction n generalizing bs with
  | zero => simp [hasAtLeast]
  | succ n ih =>
    cases bs with
    | nil => simp [hasAtLeast]
    | cons _ rest => simp [hasAtLeast, ih]

/-- A list round-trips when its count is below `natBound` and each element round-trips from a
nonempty encoding. -/
theorem getList_putList {α : Type} {f : Dec α} {put : α → List UInt8} (xs : List α)
    (r : List UInt8) (hlen : xs.length < natBound) (hne : ∀ x ∈ xs, put x ≠ [])
    (h : ∀ x ∈ xs, ∀ r, f (put x ++ r) = some (x, r)) :
    getList f (putList put xs ++ r) = some (xs, r) := by
  have hhas : hasAtLeast xs.length (xs.flatMap put ++ r) = true :=
    (hasAtLeast_iff _ _).2 (by
      have := length_le_flatMap xs hne
      simp only [List.length_append]
      omega)
  simp only [getList, putList, List.append_assoc, getNat_putNat _ _ hlen, hhas, ↓reduceIte,
    getListAcc_putList xs [] r h, List.reverse_nil, List.nil_append]

theorem getPair_putPair {α β : Type} {f : Dec α} {g : Dec β} {putA : α → List UInt8}
    {putB : β → List UInt8} (p : α × β) (r : List UInt8)
    (hf : ∀ r, f (putA p.1 ++ r) = some (p.1, r)) (hg : ∀ r, g (putB p.2 ++ r) = some (p.2, r)) :
    getPair f g (putPair putA putB p ++ r) = some (p, r) := by
  simp only [getPair, putPair, List.append_assoc, hf, hg]

theorem getOption_putOption {α : Type} {f : Dec α} {put : α → List UInt8} (o : Option α)
    (r : List UInt8) (h : ∀ a ∈ o, ∀ r, f (put a ++ r) = some (a, r)) :
    getOption f (putOption put o ++ r) = some (o, r) := by
  cases o with
  | none => rfl
  | some a => simp only [putOption, List.cons_append, getOption, h a rfl]

/-! ## Hostile inputs -/

#guard getNat [] == none
#guard getNat [0x80] == none
#guard getNat [0x80, 0x00] == none
#guard getNat [0xFF, 0x00] == none
#guard getNat [0x80, 0x01] == some (128, [])
#guard getNat (List.replicate 10 0xFF ++ [0x01]) == none
#guard getNat (List.replicate 9 0xFF ++ [0x01]) == some (2 * 128 ^ 9 - 1, [])
#guard getBool [2] == none
#guard getList getNat [3, 1, 2] == none
#guard getList getNat [200, 1] == none
#guard getList getNat [2, 1, 2] == some ([1, 2], [])
#guard decodeAll getNat ⟨#[5, 0]⟩ == none
#guard decodeAll getNat ⟨#[5]⟩ == some 5
#guard getOption getNat [2, 0] == none

end IxCC.Recheck.Codec
