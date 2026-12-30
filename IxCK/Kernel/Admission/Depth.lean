module

public import IxCK.Ixon.Codec

/-! # How deep a record nests

The executed kernel recurses on the native stack: the codec as it decodes an
expression or a universe, the reader as it expands shares, the typing core as
it walks a term. The depth limit (`Ix.Kernel.Admission.Limits.maxDepth`) bounds
the nesting of the input, in two places of the byte stage
(`Ix.Kernel.Admission.decodeWithin`):

* **before decoding**, `Depth.within` reads a record's bytes in the codec's
  v5 grammar (`Ixon.getConstantWithUnivs` and the readers it calls) without
  building anything, and stops at the first expression or universe nested past
  the limit. Shares are leaves here. It keeps its pending reads in an array of
  words, so it takes no native stack per level and allocates nothing per read;
  the codec then decodes only records whose stored nesting is within the limit.
* **after decoding**, `Depth.expandedWithin` measures each decoded record's
  expressions with their shares expanded, as the reader will build them: the
  sharing entries in order, each against the depths of the entries before it
  (the only ones the reader lets it use), then the payload. This walk recurses
  on the native stack, one call per stored level: no deeper than the stored
  nesting the scan has just admitted under the same limit, through which the
  decoder has just recursed with larger frames, and never past one level beyond
  the limit. A table in which an entry refers to itself or to a later entry
  (which the reader refuses) is measured by the general post-order
  (`expandedPost`: explicit stack, each entry memoised, a share that reaches
  itself past any limit).

Levels count as the kernel's terms nest, the root at level 1: an application of
`n` arguments has its head `n` levels below it and its `k`-th argument
`n - k + 1` levels below (the kernel's spine is binary), a telescope of `n`
binders its `k`-th binder type `k` levels below and its body `n` levels below,
every other child (a `let`'s three, a projection's value, a `max`'s or `imax`'s
two) one level below; a universe `succ^k u` has `u` `k` levels below it.

Both are coverage bounds, not validity checks: no theorem depends on what they
compute (they only add declines). Bytes the scan cannot read are left to the
decoder, which rejects them; the scan reads with the decoder's own readers
(its one- and two-byte integer headers read in place, equal to the codec's
reader: `tagAt_eq`) and validates less, so it reads at least as far into any
record as the decoder does.
-/

@[expose] public section

namespace Ix.Kernel.Admission.Depth

open Ixon

/-- Why the scan stopped before the end of a record. -/
inductive Stop where
  /-- an expression or a universe nested past the limit -/
  | deep
  /-- bytes the scan cannot read: left to the decoder, which rejects them -/
  | unreadable
  deriving Repr, DecidableEq

/-- The codec's reader `r` run at byte `i`: its value and the next index. -/
@[inline] def readAt {α : Type} (r : GetM α) (bytes : ByteArray) (i : Nat) : Option (α × Nat) :=
  match r.run { idx := i, bytes } with
  | .ok a s => some (a, s.idx)
  | .error _ _ => none

/-- `getU8` at byte `i`, read in place (`u8At_eq`). -/
@[inline] def u8At (bytes : ByteArray) (i : Nat) : Option (UInt8 × Nat) :=
  if h : i < bytes.size then some (bytes[i], i + 1) else none

/-- `getTagN f` at byte `i` (`tagAt_eq`): a one- or two-byte header read in place with the
codec's own arithmetic, a wider one by the codec's reader. Inlined at a literal `f`, its powers
fold to constants. -/
@[inline] def tagAt (f : Nat) (bytes : ByteArray) (i : Nat) : Option (TagN × Nat) :=
  if h : i < bytes.size then
    let b := bytes[i]
    let flag := (b.toNat / 2 ^ (8 - f)).toUInt8
    let p := b.toNat % 2 ^ (8 - f)
    if p < 2 ^ (8 - f - 1) then some (⟨flag, p.toUInt64⟩, i + 1)
    else if p - 2 ^ (8 - f - 1) < 2 ^ (8 - f - 2) then
      if h' : i + 1 < bytes.size then
        some (⟨flag, (2 ^ (8 - f - 1) + (p - 2 ^ (8 - f - 1)) * 256 + bytes[i + 1].toNat).toUInt64⟩,
          i + 1 + 1)
      else none
    else readAt (getTagN f) bytes i
  else none

/-- Skip `n` TagN integers with no flag bits from byte `i`. -/
def skipTagN0 (bytes : ByteArray) : Nat → Nat → Option Nat
  | 0, i => some i
  | n + 1, i =>
    match tagAt 0 bytes i with
    | some (_, i) => skipTagN0 bytes n i
    | none => none

theorem usize_lt_size {n : Nat} (h : n < 4294967296) : n < USize.size := by
  rcases USize.size_eq with hsz | hsz <;> omega

theorem toUSize_toNat {n : Nat} (h : n < 4294967296) : n.toUSize.toNat = n :=
  USize.toNat_ofNat_of_lt (usize_lt_size h)

theorem usize_add_toNat {a b : USize} (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt (usize_lt_size h)]

theorem usize_sub1_toNat {a : USize} (h : a ≠ 0) : (a - 1).toNat = a.toNat - 1 := by
  have hpos : 0 < a.toNat :=
    match Nat.eq_zero_or_pos a.toNat with
    | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) h
    | .inr hp => hp
  have hle : (1 : USize) ≤ a := by
    change (1 : USize).toNat ≤ a.toNat
    simp; omega
  rw [USize.toNat_sub_of_le a 1 hle]
  simp

theorem u64_sub1_toNat {a : UInt64} (h : a ≠ 0) : (a - 1).toNat = a.toNat - 1 := by
  have hpos : 0 < a.toNat :=
    match Nat.eq_zero_or_pos a.toNat with
    | .inl h0 => absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
    | .inr hp => hp
  have hle : (1 : UInt64) ≤ a := by
    change (1 : UInt64).toNat ≤ a.toNat
    simp; omega
  rw [UInt64.toNat_sub_of_le a 1 hle]
  simp

theorem u64_toNat_ofNat {n : Nat} (h : n < 18446744073709551616) : n.toUInt64.toNat = n :=
  UInt64.toNat_ofNat_of_lt h

private theorem u8_shr4 (b : UInt8) : b >>> 4 = (b.toNat / 16).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hlt := b.toNat_lt
  rw [UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat]
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem u8_and15 (b : UInt8) : (b &&& 15).toNat = b.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4

private theorem u8_shr6 (b : UInt8) : b >>> 6 = (b.toNat / 64).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have hlt := b.toNat_lt
  rw [UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat]
  simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem u8_and63 (b : UInt8) : (b &&& 63).toNat = b.toNat % 64 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 6

private theorem nat_toUInt8_and7 (w : Nat) : (w.toUInt8 &&& 7).toNat = w % 8 := by
  rw [UInt8.toNat_and, Nat.toUInt8, UInt8.toNat_ofNat]
  change (w % 256) &&& (2 ^ 3 - 1) = w % 8
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd w (by decide : 8 ∣ 256)

private theorem usize_lit_2_30 : (1073741824 : USize).toNat = 1073741824 :=
  USize.toNat_ofNat_of_lt (usize_lt_size (by decide))

private theorem usize_lit_2_30_1 : (1073741825 : USize).toNat = 1073741825 :=
  USize.toNat_ofNat_of_lt (usize_lt_size (by decide))

/-- Unboxed `USize` zero-allocation `skipTagN0` hot loop: returns the new byte
index (`< 2^30`), `2^30` for `none`, or `2^30 + 1` to fall back to `skipTagN0`
on a wide tag stepping past `2^30`. -/
def skipTagN0U (bytes : @& ByteArray) (sz : USize) (hsz : sz.toNat = bytes.size)
    (hszB : bytes.size < 1073741824) (n : USize) (i : USize) : USize :=
  if n == 0 then i
  else if hi : i < sz then
    let b := bytes.uget i (hsz ▸ hi)
    if b < 128 then
      skipTagN0U bytes sz hsz hszB (n - 1) (i + 1)
    else if b < 192 then
      if i + 1 < sz then
        skipTagN0U bytes sz hsz hszB (n - 1) (i + 2)
      else (1073741824 : USize)
    else
      match readAt (getTagN 0) bytes i.toNat with
      | some (_, i') =>
        if i' < 1073741824 then skipTagN0U bytes sz hsz hszB (n - 1) i'.toUSize
        else (1073741825 : USize)
      | none => (1073741824 : USize)
  else (1073741824 : USize)
termination_by n.toNat
decreasing_by
  all_goals
    have hne : n ≠ 0 := by simp_all
    have hpos : 0 < n.toNat :=
      match Nat.eq_zero_or_pos n.toNat with
      | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) hne
      | .inr hp => hp
    rw [usize_sub1_toNat hne]; omega

private theorem skipTagN0U_spec (bytes : ByteArray) (sz : USize)
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824) :
    ∀ (k : Nat) (n i : USize), n.toNat = k → i.toNat < 1073741824 →
      let r := skipTagN0U bytes sz hsz hszB n i
      (r.toNat < 1073741824 → skipTagN0 bytes k i.toNat = some r.toNat) ∧
      (r.toNat = 1073741824 → skipTagN0 bytes k i.toNat = none)
  | 0, n, i, hnk, hiB => by
    have hn0 : n = 0 := USize.toNat_inj.mp (by simpa using hnk)
    subst hn0
    unfold skipTagN0U
    simp only [beq_self_eq_true, ↓reduceIte, skipTagN0]
    exact ⟨fun _ => trivial, fun h => by omega⟩
  | k + 1, n, i, hnk, hiB => by
    have hne : n ≠ 0 := fun h => by subst h; simp at hnk
    have hnb : (n == 0) = false := beq_false_of_ne hne
    have hsub : (n - 1).toNat = k := by rw [usize_sub1_toNat hne]; omega
    unfold skipTagN0U
    rw [if_neg (by simp [hnb])]
    by_cases hi : i < sz
    · rw [dif_pos hi]
      have hiLt : i.toNat < bytes.size := hsz ▸ hi
      have hbLt : bytes[i.toNat].toNat < 256 := bytes[i.toNat].toNat_lt
      have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
      by_cases hb1 : bytes.uget i hiLt < 128
      · rw [if_pos hb1]
        have hb1' : bytes[i.toNat].toNat < 128 := by
          have : (bytes.uget i hiLt).toNat < 128 := hb1
          rwa [huget] at this
        have hp1 : bytes[i.toNat].toNat % 2 ^ (8 - 0) < 2 ^ (8 - 0 - 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [usize_add_toNat (by simp; omega)]; simp
        have ih := skipTagN0U_spec bytes sz hsz hszB k (n - 1) (i + 1) hsub (by omega)
        have htag : tagAt 0 bytes i.toNat =
            some (⟨(bytes[i.toNat].toNat / 2 ^ (8 - 0)).toUInt8,
              (bytes[i.toNat].toNat % 2 ^ (8 - 0)).toUInt64⟩, i.toNat + 1) := by
          unfold tagAt
          rw [dif_pos hiLt, if_pos hp1]
        dsimp only
        rw [skipTagN0, htag]
        dsimp only
        rw [← hi1]
        exact ih
      · rw [if_neg hb1]
        have hb1' : ¬ (bytes[i.toNat].toNat < 128) := by
          intro hc; apply hb1
          change (bytes.uget i hiLt).toNat < 128
          rwa [huget]
        have hp1 : ¬ (bytes[i.toNat].toNat % 2 ^ (8 - 0) < 2 ^ (8 - 0 - 1)) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hb2 : bytes.uget i hiLt < 192
        · rw [if_pos hb2]
          have hb2' : bytes[i.toNat].toNat < 192 := by
            have : (bytes.uget i hiLt).toNat < 192 := hb2
            rwa [huget] at this
          have hp2 : bytes[i.toNat].toNat % 2 ^ (8 - 0) - 2 ^ (8 - 0 - 1) < 2 ^ (8 - 0 - 2) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hi1eq : (i + 1).toNat = i.toNat + 1 := by
            rw [usize_add_toNat (by simp; omega)]; simp
          by_cases hi1 : i + 1 < sz
          · rw [if_pos hi1]
            have hi1Lt : i.toNat + 1 < bytes.size := by
              have : (i + 1).toNat < sz.toNat := hi1
              omega
            have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
            have hi2eq : (i + 2).toNat = i.toNat + 1 + 1 := by
              rw [usize_add_toNat (by rw [h2]; omega), h2]
            have ih := skipTagN0U_spec bytes sz hsz hszB k (n - 1) (i + 2) hsub (by omega)
            have ⟨t, htag⟩ : ∃ t, tagAt 0 bytes i.toNat = some (t, i.toNat + 1 + 1) :=
              ⟨_, by unfold tagAt; rw [dif_pos hiLt, if_neg hp1, if_pos hp2, dif_pos hi1Lt]⟩
            dsimp only
            rw [skipTagN0, htag]
            dsimp only
            rw [← hi2eq]
            exact ih
          · rw [if_neg hi1]
            have hi1Ge : ¬ (i.toNat + 1 < bytes.size) := by
              intro hc
              apply hi1
              change (i + 1).toNat < sz.toNat
              omega
            have htag : tagAt 0 bytes i.toNat = none := by
              unfold tagAt
              rw [dif_pos hiLt, if_neg hp1, if_pos hp2, dif_neg hi1Ge]
            have hs10 := usize_lit_2_30
            exact ⟨fun h => by omega, fun _ => by simp [skipTagN0, htag]⟩
        · rw [if_neg hb2]
          have hb2' : ¬ (bytes[i.toNat].toNat < 192) := by
            intro hc; apply hb2
            change (bytes.uget i hiLt).toNat < 192
            rwa [huget]
          have hp2 : ¬ (bytes[i.toNat].toNat % 2 ^ (8 - 0) - 2 ^ (8 - 0 - 1) < 2 ^ (8 - 0 - 2)) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have htag : tagAt 0 bytes i.toNat = readAt (getTagN 0) bytes i.toNat := by
            unfold tagAt
            rw [dif_pos hiLt, if_neg hp1, if_neg hp2]
          dsimp only
          cases hr : readAt (getTagN 0) bytes i.toNat with
          | none =>
            dsimp only
            have hs10 := usize_lit_2_30
            exact ⟨fun h => by omega, fun _ => by simp [skipTagN0, htag, hr]⟩
          | some p =>
            rcases p with ⟨tag, i'⟩
            dsimp only
            by_cases hi' : i' < 1073741824
            · rw [if_pos hi']
              have hi'eq : i'.toUSize.toNat = i' := toUSize_toNat (by omega)
              have ih := skipTagN0U_spec bytes sz hsz hszB k (n - 1) i'.toUSize hsub (by omega)
              rw [hi'eq] at ih
              rw [skipTagN0, htag, hr]
              exact ih
            · rw [if_neg hi']
              have hs11 := usize_lit_2_30_1
              exact ⟨fun h => by omega, fun h => by omega⟩
    · rw [dif_neg hi]
      have hiGe : ¬ (i.toNat < bytes.size) := by
        intro hc; apply hi; change i.toNat < sz.toNat; omega
      have htag : tagAt 0 bytes i.toNat = none := by
        unfold tagAt
        rw [dif_neg hiGe]
      have hs10 := usize_lit_2_30
      exact ⟨fun h => by omega, fun _ => by simp [skipTagN0, htag]⟩

/-- Fast zero-allocation `skipTagN0`, proved equal via `skipTagN0_eq_fast`. -/
def skipTagN0Fast (bytes : @& ByteArray) (n i : Nat) : Option Nat :=
  if h : bytes.size < 1073741824 ∧ n < 1073741824 ∧ i < 1073741824 then
    let sz := bytes.size.toUSize
    have hsz : sz.toNat = bytes.size := toUSize_toNat (by omega)
    let r := skipTagN0U bytes sz hsz h.1 n.toUSize i.toUSize
    if r < (1073741824 : USize) then some r.toNat
    else if r == (1073741824 : USize) then none
    else skipTagN0 bytes n i
  else skipTagN0 bytes n i

@[csimp] theorem skipTagN0_eq_fast : @skipTagN0 = @skipTagN0Fast := by
  funext bytes n i
  unfold skipTagN0Fast
  by_cases h : bytes.size < 1073741824 ∧ n < 1073741824 ∧ i < 1073741824
  · rw [dif_pos h]
    dsimp only
    have hsz : bytes.size.toUSize.toNat = bytes.size := toUSize_toNat (by omega)
    have hn : n.toUSize.toNat = n := toUSize_toNat (by omega)
    have hi : i.toUSize.toNat = i := toUSize_toNat (by omega)
    have hs10 := usize_lit_2_30
    have hspec := skipTagN0U_spec bytes bytes.size.toUSize hsz h.1 n n.toUSize i.toUSize hn (by omega)
    rw [hi] at hspec
    split
    · rename_i hlt
      have hlt' : (skipTagN0U bytes bytes.size.toUSize hsz h.1 n.toUSize i.toUSize).toNat < 1073741824 := by
        have := USize.lt_iff_toNat_lt.mp hlt; omega
      exact hspec.1 hlt'
    · split
      · rename_i heq
        have heq' : (skipTagN0U bytes bytes.size.toUSize hsz h.1 n.toUSize i.toUSize).toNat = 1073741824 := by
          have := eq_of_beq heq
          rw [this, hs10]
        exact hspec.2 heq'
      · rfl
  · rw [dif_neg h]

/-! ### The scan's pending reads

The scan's stack holds words; the top word of each pending read carries its kind
in its low three bits:

* `8 * L`: one expression at level `L`;
* `8 * L + 1`: one universe at level `L`;
* `L, n, 8 * k + 2` (top last): the `k`-th (from 0) of the `n` arguments of an
  application at level `L`; `8 * k + 3` a λ or ∀ telescope's `k`-th binder
  (in Ixon v5, neither λ nor ∀ carries per-binder contract bytes);
* `8 * r + 5`: `r` more expressions at level 1, one after another (a sharing
  table); `8 * r + 6`: `r` more universes at level 1 (a universe table).

The words are naturals in an array the loop owns, so a read pushes, pops and
rewrites them in place and allocates nothing. -/

/-- The scan's loop over its stack of pending reads, at most `fuel` steps from
byte `i`: the index after the last read and the deepest level met. Each step
reads a tag, or turns a pending argument or binder into one expression, or
takes the next expression or universe of a table, so `2 * bytes + count + 2`
steps suffice for any bytes holding a table of `count` (the caller's fuel).
Every call of itself is a tail call: the loop runs in constant native stack. -/
def loop (bytes : ByteArray) (limit : Nat) :
    Nat → Nat → Array Nat → Nat → Except Stop (Nat × Nat)
  | 0, _, _, _ => .error .unreadable
  | fuel + 1, i, stack, deepest =>
    if h : 0 < stack.size then
      let w := stack[stack.size - 1]
      let kind := w % 8
      if kind == 0 then
        let level := w / 8
        let stack := stack.pop
        if limit < level then .error .deep else
        match tagAt 4 bytes i with
        | none => .error .unreadable
        | some (tag, i) =>
          let deepest := max deepest level
          let n := tag.value.toNat
          match tag.flag with
          | 0x0 | 0x1 | 0x5 | 0x6 | 0xB => loop bytes limit fuel i stack deepest
          | 0x2 | 0x3 =>
            match skipTagN0 bytes (n + 1) i with
            | some i => loop bytes limit fuel i stack deepest
            | none => .error .unreadable
          | 0x4 =>
            match tagAt 0 bytes i with
            | some (_, i) => loop bytes limit fuel i (stack.push (8 * (level + 1))) deepest
            | none => .error .unreadable
          | 0x7 =>
            if n == 0 || bytes.size < n then .error .unreadable else
            loop bytes limit fuel i ((((stack.push level).push n).push 2).push (8 * (level + n)))
              deepest
          | 0x8 | 0x9 =>
            if n == 0 || bytes.size < n then .error .unreadable else
            loop bytes limit fuel i (((stack.push level).push n).push 3) deepest
          | 0xA =>
            -- v5 letE: tag.value carries nonDep + 2 · mode code; no extra byte
            let child := 8 * (level + 1)
            loop bytes limit fuel i (((stack.push child).push child).push child) deepest
          | _ => .error .unreadable
      else if kind == 1 then
        let level := w / 8
        let stack := stack.pop
        if limit < level then .error .deep else
        match tagAt 2 bytes i with
        | none => .error .unreadable
        | some (tag, i) =>
          let deepest := max deepest level
          match tag.flag with
          | 0 =>
            if tag.value == 0 then loop bytes limit fuel i stack deepest
            else loop bytes limit fuel i (stack.push (8 * (level + tag.value.toNat) + 1)) deepest
          | 1 | 2 =>
            let child := 8 * (level + 1) + 1
            loop bytes limit fuel i ((stack.push child).push child) deepest
          | 3 => loop bytes limit fuel i stack deepest
          | _ => .error .unreadable
      else if kind == 5 || kind == 6 then
        let r := w / 8
        if r == 0 then loop bytes limit fuel i stack.pop deepest
        else
          loop bytes limit fuel i
            ((stack.set! (stack.size - 1) (8 * (r - 1) + kind)).push (if kind == 5 then 8 else 9))
            deepest
      else
        let k := w / 8
        let n := stack[stack.size - 2]!
        let level := stack[stack.size - 3]!
        if kind == 2 then
          let stack := if k + 1 < n then stack.set! (stack.size - 1) (8 * (k + 1) + 2)
            else stack.pop.pop.pop
          loop bytes limit fuel i (stack.push (8 * (level + n - k))) deepest
        else
          let stack := if k + 1 < n then stack.set! (stack.size - 1) (8 * (k + 1) + kind)
            else stack.pop.pop.pop.push (8 * (level + n))
          loop bytes limit fuel i (stack.push (8 * (level + k + 1))) deepest
    else .ok (i, deepest)

/-- The scan's monad: the codec's cursor, and a stop. -/
abbrev ScanM := EStateM Stop GetState

/-- A codec reader in the scan; its failure is an unreadable stop. -/
@[inline] def lift {α : Type} (r : GetM α) : ScanM α := fun s =>
  match EStateM.run r s with
  | .ok a s => .ok a s
  | .error _ s => .error .unreadable s

private theorem u64_lit_2_30_m1 : (1073741823 : UInt64).toNat = 1073741823 := by decide
private theorem u64_lit_2_30 : (1073741824 : UInt64).toNat = 1073741824 := by decide

private theorem tagAt4_1byte {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hi : i < sz)
    (hp : (bytes.uget i (hsz ▸ hi) &&& 15) < 8) :
    tagAt 4 bytes i.toNat =
      some (⟨bytes.uget i (hsz ▸ hi) >>> 4, (bytes.uget i (hsz ▸ hi) &&& 15).toUInt64⟩,
        i.toNat + 1) := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hp' : bytes[i.toNat].toNat % 16 < 8 := by
    have : (bytes.uget i hiLt &&& 15).toNat < 8 := hp
    rw [huget, u8_and15] at this
    exact this
  unfold tagAt
  rw [dif_pos hiLt, if_pos hp']
  congr 1
  congr 1
  congr 1
  · exact (u8_shr4 bytes[i.toNat]).symm
  · apply UInt64.toNat_inj.mp
    rw [huget, UInt8.toNat_toUInt64, u8_and15, u64_toNat_ofNat (by omega)]

private theorem tagAt4_2byte {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824) (hi : i < sz)
    (hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 15) < 8))
    (hp2 : (bytes.uget i (hsz ▸ hi) &&& 15) < 12)
    (hi1 : i + 1 < sz) :
    let b := bytes.uget i (hsz ▸ hi)
    let p := b &&& 15
    let b1 := bytes.uget (i + 1) (hsz ▸ hi1)
    tagAt 4 bytes i.toNat =
      some (⟨b >>> 4, (8 : UInt64) + ((p - 8).toUInt64 <<< 8) + b1.toUInt64⟩,
        i.toNat + 1 + 1) := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have hi1eq : (i + 1).toNat = i.toNat + 1 := by
    rw [usize_add_toNat (by simp; omega)]; simp
  have hi1Lt : i.toNat + 1 < bytes.size := by
    have : (i + 1).toNat < sz.toNat := hi1
    omega
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have huget1 : bytes.uget (i + 1) (hsz ▸ hi1) = bytes[i.toNat + 1] := by
    change bytes[(i + 1).toNat]'(hsz ▸ hi1) = bytes[i.toNat + 1]'hi1Lt
    simp only [hi1eq]
  have hpGe : 8 ≤ bytes[i.toNat].toNat % 16 := by
    have h1 : ¬ ((bytes.uget i hiLt &&& 15).toNat < 8) := hp1
    rw [huget, u8_and15] at h1; omega
  have hpLt : bytes[i.toNat].toNat % 16 < 12 := by
    have h2 : (bytes.uget i hiLt &&& 15).toNat < 12 := hp2
    rw [huget, u8_and15] at h2; exact h2
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 16 < 8); omega),
      if_pos (by show bytes[i.toNat].toNat % 16 - 8 < 4; omega), dif_pos hi1Lt]
  congr 1
  congr 1
  congr 1
  · exact (u8_shr4 bytes[i.toNat]).symm
  · apply UInt64.toNat_inj.mp
    rw [huget, huget1]
    have hpNat : (bytes[i.toNat] &&& 15).toNat = bytes[i.toNat].toNat % 16 := u8_and15 _
    have hpSub : ((bytes[i.toNat] &&& 15) - 8).toNat = bytes[i.toNat].toNat % 16 - 8 := by
      rw [UInt8.toNat_sub_of_le _ 8 (by change (8 : UInt8).toNat ≤ (bytes[i.toNat] &&& 15).toNat; rw [hpNat]; exact hpGe), hpNat]
      rfl
    have hb1Lt : bytes[i.toNat + 1].toNat < 256 := bytes[i.toNat + 1].toNat_lt
    have hshl : (((bytes[i.toNat] &&& 15) - 8).toUInt64 <<< 8).toNat =
        (bytes[i.toNat].toNat % 16 - 8) * 256 := by
      rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hpSub]
      simp [Nat.shiftLeft_eq]
      omega
    rw [UInt64.toNat_add, UInt64.toNat_add, hshl, UInt8.toNat_toUInt64,
        u64_toNat_ofNat (by omega)]
    simp only [UInt64.toNat_ofNat]
    omega

private theorem tagAt4_2byte_eof {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824) (hi : i < sz)
    (hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 15) < 8))
    (hp2 : (bytes.uget i (hsz ▸ hi) &&& 15) < 12)
    (hi1 : ¬ (i + 1 < sz)) :
    tagAt 4 bytes i.toNat = none := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have hi1eq : (i + 1).toNat = i.toNat + 1 := by
    rw [usize_add_toNat (by simp; omega)]; simp
  have hi1Ge : ¬ (i.toNat + 1 < bytes.size) := by
    intro hc; apply hi1; change (i + 1).toNat < sz.toNat; omega
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hpGe : 8 ≤ bytes[i.toNat].toNat % 16 := by
    have h1 : ¬ ((bytes.uget i hiLt &&& 15).toNat < 8) := hp1
    rw [huget, u8_and15] at h1; omega
  have hpLt : bytes[i.toNat].toNat % 16 < 12 := by
    have h2 : (bytes.uget i hiLt &&& 15).toNat < 12 := hp2
    rw [huget, u8_and15] at h2; exact h2
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 16 < 8); omega),
      if_pos (by show bytes[i.toNat].toNat % 16 - 8 < 4; omega), dif_neg hi1Ge]

private theorem tagAt4_wide {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hi : i < sz)
    (_hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 15) < 8))
    (hp2 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 15) < 12)) :
    tagAt 4 bytes i.toNat = readAt (getTagN 4) bytes i.toNat := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hpGe : 12 ≤ bytes[i.toNat].toNat % 16 := by
    have h2 : ¬ ((bytes.uget i hiLt &&& 15).toNat < 12) := hp2
    rw [huget, u8_and15] at h2; omega
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 16 < 8); omega),
      if_neg (by show ¬ (bytes[i.toNat].toNat % 16 - 8 < 4); omega)]

private theorem tagAt2_1byte {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hi : i < sz)
    (hp : (bytes.uget i (hsz ▸ hi) &&& 63) < 32) :
    tagAt 2 bytes i.toNat =
      some (⟨bytes.uget i (hsz ▸ hi) >>> 6, (bytes.uget i (hsz ▸ hi) &&& 63).toUInt64⟩,
        i.toNat + 1) := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hp' : bytes[i.toNat].toNat % 64 < 32 := by
    have : (bytes.uget i hiLt &&& 63).toNat < 32 := hp
    rw [huget, u8_and63] at this
    exact this
  unfold tagAt
  rw [dif_pos hiLt, if_pos hp']
  congr 1
  congr 1
  congr 1
  · exact (u8_shr6 bytes[i.toNat]).symm
  · apply UInt64.toNat_inj.mp
    rw [huget, UInt8.toNat_toUInt64, u8_and63, u64_toNat_ofNat (by omega)]

private theorem tagAt2_2byte {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824) (hi : i < sz)
    (hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 63) < 32))
    (hp2 : (bytes.uget i (hsz ▸ hi) &&& 63) < 48)
    (hi1 : i + 1 < sz) :
    let b := bytes.uget i (hsz ▸ hi)
    let p := b &&& 63
    let b1 := bytes.uget (i + 1) (hsz ▸ hi1)
    tagAt 2 bytes i.toNat =
      some (⟨b >>> 6, (32 : UInt64) + ((p - 32).toUInt64 <<< 8) + b1.toUInt64⟩,
        i.toNat + 1 + 1) := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have hi1eq : (i + 1).toNat = i.toNat + 1 := by
    rw [usize_add_toNat (by simp; omega)]; simp
  have hi1Lt : i.toNat + 1 < bytes.size := by
    have : (i + 1).toNat < sz.toNat := hi1
    omega
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have huget1 : bytes.uget (i + 1) (hsz ▸ hi1) = bytes[i.toNat + 1] := by
    change bytes[(i + 1).toNat]'(hsz ▸ hi1) = bytes[i.toNat + 1]'hi1Lt
    simp only [hi1eq]
  have hpGe : 32 ≤ bytes[i.toNat].toNat % 64 := by
    have h1 : ¬ ((bytes.uget i hiLt &&& 63).toNat < 32) := hp1
    rw [huget, u8_and63] at h1; omega
  have hpLt : bytes[i.toNat].toNat % 64 < 48 := by
    have h2 : (bytes.uget i hiLt &&& 63).toNat < 48 := hp2
    rw [huget, u8_and63] at h2; exact h2
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 64 < 32); omega),
      if_pos (by show bytes[i.toNat].toNat % 64 - 32 < 16; omega), dif_pos hi1Lt]
  congr 1
  congr 1
  congr 1
  · exact (u8_shr6 bytes[i.toNat]).symm
  · apply UInt64.toNat_inj.mp
    rw [huget, huget1]
    have hpNat : (bytes[i.toNat] &&& 63).toNat = bytes[i.toNat].toNat % 64 := u8_and63 _
    have hpSub : ((bytes[i.toNat] &&& 63) - 32).toNat = bytes[i.toNat].toNat % 64 - 32 := by
      rw [UInt8.toNat_sub_of_le _ 32 (by change (32 : UInt8).toNat ≤ (bytes[i.toNat] &&& 63).toNat; rw [hpNat]; exact hpGe), hpNat]
      rfl
    have hb1Lt : bytes[i.toNat + 1].toNat < 256 := bytes[i.toNat + 1].toNat_lt
    have hshl : (((bytes[i.toNat] &&& 63) - 32).toUInt64 <<< 8).toNat =
        (bytes[i.toNat].toNat % 64 - 32) * 256 := by
      rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, hpSub]
      simp [Nat.shiftLeft_eq]
      omega
    rw [UInt64.toNat_add, UInt64.toNat_add, hshl, UInt8.toNat_toUInt64,
        u64_toNat_ofNat (by omega)]
    simp only [UInt64.toNat_ofNat]
    omega

private theorem tagAt2_2byte_eof {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824) (hi : i < sz)
    (hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 63) < 32))
    (hp2 : (bytes.uget i (hsz ▸ hi) &&& 63) < 48)
    (hi1 : ¬ (i + 1 < sz)) :
    tagAt 2 bytes i.toNat = none := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have hi1eq : (i + 1).toNat = i.toNat + 1 := by
    rw [usize_add_toNat (by simp; omega)]; simp
  have hi1Ge : ¬ (i.toNat + 1 < bytes.size) := by
    intro hc; apply hi1; change (i + 1).toNat < sz.toNat; omega
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hpGe : 32 ≤ bytes[i.toNat].toNat % 64 := by
    have h1 : ¬ ((bytes.uget i hiLt &&& 63).toNat < 32) := hp1
    rw [huget, u8_and63] at h1; omega
  have hpLt : bytes[i.toNat].toNat % 64 < 48 := by
    have h2 : (bytes.uget i hiLt &&& 63).toNat < 48 := hp2
    rw [huget, u8_and63] at h2; exact h2
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 64 < 32); omega),
      if_pos (by show bytes[i.toNat].toNat % 64 - 32 < 16; omega), dif_neg hi1Ge]

private theorem tagAt2_wide {bytes : ByteArray} {sz i : USize}
    (hsz : sz.toNat = bytes.size) (hi : i < sz)
    (_hp1 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 63) < 32))
    (hp2 : ¬ ((bytes.uget i (hsz ▸ hi) &&& 63) < 48)) :
    tagAt 2 bytes i.toNat = readAt (getTagN 2) bytes i.toNat := by
  have hiLt : i.toNat < bytes.size := hsz ▸ hi
  have huget : bytes.uget i hiLt = bytes[i.toNat] := rfl
  have hpGe : 48 ≤ bytes[i.toNat].toNat % 64 := by
    have h2 : ¬ ((bytes.uget i hiLt &&& 63).toNat < 48) := hp2
    rw [huget, u8_and63] at h2; omega
  unfold tagAt
  rw [dif_pos hiLt, if_neg (by show ¬ (bytes[i.toNat].toNat % 64 < 32); omega),
      if_neg (by show ¬ (bytes[i.toNat].toNat % 64 - 32 < 16); omega)]

/-- Unboxed `USize`/`UInt64` zero-`TagN`-allocation depth-scan inner loop.
Eliminates per-tag `Ixon.TagN` + `Option (TagN × Nat)` heap allocations on all
1-byte and 2-byte Expr/Univ/TagN0 headers, borrows `bytes`, caches `sz`,
uses `bytes.uget` and `Array.set`, and dispatches `kind` via `UInt8`. -/
def loopFastU (bytes : @& ByteArray) (sz : USize) (hsz : sz.toNat = bytes.size)
    (hszB : bytes.size < 1073741824) (limit : UInt64) (hlimB : limit.toNat < 1073741824)
    (fuel : UInt64) (i : USize) (hiB : i.toNat < 1073741824)
    (stack : Array Nat) (deepest : UInt64) (hdB : deepest.toNat < 1073741824) :
    Except Stop (Nat × Nat) :=
  if fuel == 0 then .error .unreadable
  else if hs : 0 < stack.size then
    let fuel' := fuel - 1
    let topIdx := stack.size - 1
    have htop : topIdx < stack.size := Nat.sub_lt hs Nat.one_pos
    let w := stack[topIdx]
    let kind := w.toUInt8 &&& 7
    if kind == 0 then
      let level := w / 8
      let stack := stack.pop
      if hlim : limit.toNat < level then .error .deep
      else
        have hlevB : level < 1073741824 := by omega
        let levelU := level.toUInt64
        have hlevU : levelU.toNat = level := u64_toNat_ofNat (by omega)
        let deepest' := if deepest < levelU then levelU else deepest
        have hdeep' : deepest'.toNat < 1073741824 := by
          by_cases hlt : deepest < levelU
          · simp only [deepest', if_pos hlt, hlevU]; exact hlevB
          · simp only [deepest', if_neg hlt]; exact hdB
        let stepExpr (flag : UInt8) (nU : UInt64) (i' : USize)
            (hi' : i'.toNat < 1073741824) : Except Stop (Nat × Nat) :=
          match flag with
          | 0x0 | 0x1 | 0x5 | 0x6 | 0xB =>
            loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi' stack deepest' hdeep'
          | 0x2 | 0x3 =>
            if hn : nU < (1073741823 : UInt64) then
              let r := skipTagN0U bytes sz hsz hszB (nU.toUSize + 1) i'
              if hr : r < (1073741824 : USize) then
                have hrB : r.toNat < 1073741824 := by
                  have := USize.lt_iff_toNat_lt.mp hr; have := usize_lit_2_30; omega
                loopFastU bytes sz hsz hszB limit hlimB fuel' r hrB stack deepest' hdeep'
              else if r == (1073741824 : USize) then .error .unreadable
              else
                match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                | some i'' => loop bytes limit.toNat fuel'.toNat i'' stack deepest'.toNat
                | none => .error .unreadable
            else
              match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
              | some i'' => loop bytes limit.toNat fuel'.toNat i'' stack deepest'.toNat
              | none => .error .unreadable
          | 0x4 =>
            if hi0 : i' < sz then
              let b0 := bytes.uget i' (hsz ▸ hi0)
              if b0 < 128 then
                have hi01B : (i' + 1).toNat < 1073741824 := by
                  have hlt : i'.toNat < sz.toNat := hi0
                  rw [usize_add_toNat (by simp; omega)]; simp; omega
                loopFastU bytes sz hsz hszB limit hlimB fuel' (i' + 1) hi01B
                  (stack.push (8 * (level + 1))) deepest' hdeep'
              else if b0 < 192 then
                if hi01 : i' + 1 < sz then
                  have hi02B : (i' + 2).toNat < 1073741824 := by
                    have hlt : i'.toNat < sz.toNat := hi0
                    have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                    have hlt1 : (i' + 1).toNat < sz.toNat := hi01
                    rw [usize_add_toNat (by simp; omega)] at hlt1
                    rw [usize_add_toNat (by rw [h2]; omega), h2]
                    simp at hlt1; omega
                  loopFastU bytes sz hsz hszB limit hlimB fuel' (i' + 2) hi02B
                    (stack.push (8 * (level + 1))) deepest' hdeep'
                else .error .unreadable
              else
                match readAt (getTagN 0) bytes i'.toNat with
                | some (_, i'') =>
                  if hi'' : i'' < 1073741824 then
                    loopFastU bytes sz hsz hszB limit hlimB fuel' i''.toUSize
                      (by rw [toUSize_toNat (by omega)]; exact hi'')
                      (stack.push (8 * (level + 1))) deepest' hdeep'
                  else loop bytes limit.toNat fuel'.toNat i'' (stack.push (8 * (level + 1))) deepest'.toNat
                | none => .error .unreadable
            else .error .unreadable
          | 0x7 =>
            if nU == 0 || sz.toUInt64 < nU then .error .unreadable
            else
              let n := nU.toNat
              loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi'
                ((((stack.push level).push n).push 2).push (8 * (level + n))) deepest' hdeep'
          | 0x8 | 0x9 =>
            if nU == 0 || sz.toUInt64 < nU then .error .unreadable
            else
              loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi'
                (((stack.push level).push nU.toNat).push 3) deepest' hdeep'
          | 0xA =>
            let child := 8 * (level + 1)
            loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi'
              (((stack.push child).push child).push child) deepest' hdeep'
          | _ => .error .unreadable
        if hi : i < sz then
          let b := bytes.uget i (hsz ▸ hi)
          let flag := b >>> 4
          let p := b &&& 15
          if p < 8 then
            have hi1B : (i + 1).toNat < 1073741824 := by
              have hlt : i.toNat < sz.toNat := hi
              rw [usize_add_toNat (by simp; omega)]; simp; omega
            stepExpr flag p.toUInt64 (i + 1) hi1B
          else if p < 12 then
            if hi1 : i + 1 < sz then
              let b1 := bytes.uget (i + 1) (hsz ▸ hi1)
              have hi2B : (i + 2).toNat < 1073741824 := by
                have hlt : i.toNat < sz.toNat := hi
                have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                have hlt1 : (i + 1).toNat < sz.toNat := hi1
                rw [usize_add_toNat (by simp; omega)] at hlt1
                rw [usize_add_toNat (by rw [h2]; omega), h2]
                simp at hlt1; omega
              stepExpr flag ((8 : UInt64) + ((p - 8).toUInt64 <<< 8) + b1.toUInt64) (i + 2) hi2B
            else .error .unreadable
          else
            match readAt (getTagN 4) bytes i.toNat with
            | some (tag, i') =>
              if hi' : i' < 1073741824 then
                stepExpr tag.flag tag.value i'.toUSize (by rw [toUSize_toNat (by omega)]; exact hi')
              else
                loop bytes limit.toNat fuel.toNat i.toNat (stack.push w) deepest.toNat
            | none => .error .unreadable
        else .error .unreadable
    else if kind == 1 then
      let level := w / 8
      let stack := stack.pop
      if hlim : limit.toNat < level then .error .deep
      else
        have hlevB : level < 1073741824 := by omega
        let levelU := level.toUInt64
        have hlevU : levelU.toNat = level := u64_toNat_ofNat (by omega)
        let deepest' := if deepest < levelU then levelU else deepest
        have hdeep' : deepest'.toNat < 1073741824 := by
          by_cases hlt : deepest < levelU
          · simp only [deepest', if_pos hlt, hlevU]; exact hlevB
          · simp only [deepest', if_neg hlt]; exact hdB
        let stepUniv (flag : UInt8) (vU : UInt64) (i' : USize)
            (hi' : i'.toNat < 1073741824) : Except Stop (Nat × Nat) :=
          match flag with
          | 0 =>
            if vU == 0 then
              loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi' stack deepest' hdeep'
            else
              loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi'
                (stack.push (8 * (level + vU.toNat) + 1)) deepest' hdeep'
          | 1 | 2 =>
            let child := 8 * (level + 1) + 1
            loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi'
              ((stack.push child).push child) deepest' hdeep'
          | 3 =>
            loopFastU bytes sz hsz hszB limit hlimB fuel' i' hi' stack deepest' hdeep'
          | _ => .error .unreadable
        if hi : i < sz then
          let b := bytes.uget i (hsz ▸ hi)
          let flag := b >>> 6
          let p := b &&& 63
          if p < 32 then
            have hi1B : (i + 1).toNat < 1073741824 := by
              have hlt : i.toNat < sz.toNat := hi
              rw [usize_add_toNat (by simp; omega)]; simp; omega
            stepUniv flag p.toUInt64 (i + 1) hi1B
          else if p < 48 then
            if hi1 : i + 1 < sz then
              let b1 := bytes.uget (i + 1) (hsz ▸ hi1)
              have hi2B : (i + 2).toNat < 1073741824 := by
                have hlt : i.toNat < sz.toNat := hi
                have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                have hlt1 : (i + 1).toNat < sz.toNat := hi1
                rw [usize_add_toNat (by simp; omega)] at hlt1
                rw [usize_add_toNat (by rw [h2]; omega), h2]
                simp at hlt1; omega
              stepUniv flag ((32 : UInt64) + ((p - 32).toUInt64 <<< 8) + b1.toUInt64) (i + 2) hi2B
            else .error .unreadable
          else
            match readAt (getTagN 2) bytes i.toNat with
            | some (tag, i') =>
              if hi' : i' < 1073741824 then
                stepUniv tag.flag tag.value i'.toUSize (by rw [toUSize_toNat (by omega)]; exact hi')
              else
                loop bytes limit.toNat fuel.toNat i.toNat (stack.push w) deepest.toNat
            | none => .error .unreadable
        else .error .unreadable
    else if kind == 5 || kind == 6 then
      let r := w / 8
      if r == 0 then
        loopFastU bytes sz hsz hszB limit hlimB fuel' i hiB stack.pop deepest hdB
      else
        loopFastU bytes sz hsz hszB limit hlimB fuel' i hiB
          ((stack.set topIdx (8 * (r - 1) + kind.toNat) htop).push (if kind == 5 then 8 else 9))
          deepest hdB
    else
      let k := w / 8
      let n := if h2 : 2 ≤ stack.size then stack[stack.size - 2] else stack[stack.size - 2]!
      let level := if h3 : 3 ≤ stack.size then stack[stack.size - 3] else stack[stack.size - 3]!
      if kind == 2 then
        let stack := if k + 1 < n then stack.set topIdx (8 * (k + 1) + 2) htop
          else stack.pop.pop.pop
        loopFastU bytes sz hsz hszB limit hlimB fuel' i hiB
          (stack.push (8 * (level + n - k))) deepest hdB
      else
        let stack := if k + 1 < n then stack.set topIdx (8 * (k + 1) + kind.toNat) htop
          else stack.pop.pop.pop.push (8 * (level + n))
        loopFastU bytes sz hsz hszB limit hlimB fuel' i hiB
          (stack.push (8 * (level + k + 1))) deepest hdB
  else .ok (i.toNat, deepest.toNat)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hne : fuel ≠ 0 := by simp_all
    have hpos : 0 < fuel.toNat :=
      match Nat.eq_zero_or_pos fuel.toNat with
      | .inl h0 => absurd (UInt64.toNat_inj.mp (by simpa using h0)) hne
      | .inr hp => hp
    rw [u64_sub1_toNat hne]; omega

private theorem set_eq_set! (a : Array Nat) (idx : Nat) (v : Nat) (h : idx < a.size) :
    a.set idx v h = a.set! idx v := by
  simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, h]

private theorem list_dropLast_append_last : ∀ (x : Nat) (xs : List Nat),
    (x :: xs).dropLast ++ [(x :: xs)[(x :: xs).length - 1]'(by simp)] = x :: xs
  | _, [] => rfl
  | x, y :: xs => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y xs), List.cons_append]
    congr 1
    simpa using list_dropLast_append_last y xs

private theorem stack_pop_push (stack : Array Nat) (hs : 0 < stack.size) :
    stack.pop.push (stack[stack.size - 1]'(Nat.sub_lt hs Nat.one_pos)) = stack := by
  cases stack with
  | mk l =>
    cases l with
    | nil => cases hs
    | cons x xs =>
      simp only [Array.pop, Array.push]
      congr 1
      rw [List.concat_eq_append]
      exact list_dropLast_append_last x xs

private theorem loopFastU_eq (bytes : ByteArray) (sz : USize)
    (hsz : sz.toNat = bytes.size) (hszB : bytes.size < 1073741824)
    (limit : UInt64) (hlimB : limit.toNat < 1073741824) :
    ∀ (f : Nat) (fuel : UInt64), fuel.toNat = f →
      ∀ (i : USize) (hiB : i.toNat < 1073741824)
        (stack : Array Nat) (deepest : UInt64) (hdB : deepest.toNat < 1073741824),
        loopFastU bytes sz hsz hszB limit hlimB fuel i hiB stack deepest hdB =
          loop bytes limit.toNat f i.toNat stack deepest.toNat
  | 0, fuel, hff, i, hiB, stack, deepest, hdB => by
    have hf0 : fuel = 0 := UInt64.toNat_inj.mp (by simpa using hff)
    subst hf0
    unfold loopFastU loop
    simp
  | f + 1, fuel, hff, i, hiB, stack, deepest, hdB => by
    have hne : fuel ≠ 0 := fun h => by subst h; simp at hff
    have hfb : (fuel == 0) = false := beq_false_of_ne hne
    have hsub : (fuel - 1).toNat = f := by rw [u64_sub1_toNat hne]; omega
    unfold loopFastU
    rw [if_neg (by simp [hfb])]
    unfold loop
    by_cases hs : 0 < stack.size
    · rw [dif_pos hs, dif_pos hs]
      dsimp only
      let w := stack[stack.size - 1]'(Nat.sub_lt hs Nat.one_pos)
      have hkind : (w.toUInt8 &&& 7).toNat = w % 8 := nat_toUInt8_and7 w
      have hkind0 : (w.toUInt8 &&& 7 == 0) = (w % 8 == 0) := by
        by_cases h0 : w % 8 = 0
        · have hu : w.toUInt8 &&& 7 = 0 := UInt8.toNat_inj.mp (by simpa [hkind] using h0)
          simp [h0, hu]
        · have hu : w.toUInt8 &&& 7 ≠ 0 := fun h => h0 (by rw [← hkind, h]; rfl)
          simp [h0, beq_false_of_ne hu]
      rw [hkind0]
      by_cases hk0 : (w % 8 == 0) = true
      · rw [if_pos hk0, if_pos hk0]
        by_cases hlim : limit.toNat < w / 8
        · rw [dif_pos hlim, if_pos hlim]
        · rw [dif_neg hlim, if_neg hlim]
          have hlevB : w / 8 < 1073741824 := by omega
          have hlevU : (w / 8).toUInt64.toNat = w / 8 := u64_toNat_ofNat (by omega)
          have hdeepEq0 : (if deepest < (w / 8).toUInt64 then (w / 8).toUInt64 else deepest).toNat =
              max deepest.toNat (w / 8) := by
            by_cases hlt : deepest < (w / 8).toUInt64
            · rw [if_pos hlt, hlevU]
              have : deepest.toNat < (w / 8).toUInt64.toNat := hlt
              rw [hlevU] at this; omega
            · rw [if_neg hlt]
              have : ¬ (deepest.toNat < (w / 8).toUInt64.toNat) := hlt
              rw [hlevU] at this; omega
          let deepest' := if deepest < (w / 8).toUInt64 then (w / 8).toUInt64 else deepest
          have hdeepEq : deepest'.toNat = max deepest.toNat (w / 8) := hdeepEq0
          have hdeep' : deepest'.toNat < 1073741824 := by omega
          -- Shared equivalence for stepExpr given any decoded (tag, i')
          have hStepExpr : ∀ (flag : UInt8) (nU : UInt64) (i' : USize) (hi' : i'.toNat < 1073741824),
              (match flag with
              | 0x0 | 0x1 | 0x5 | 0x6 | 0xB =>
                loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi' stack.pop deepest' hdeep'
              | 0x2 | 0x3 =>
                if hn : nU < (1073741823 : UInt64) then
                  let r := skipTagN0U bytes sz hsz hszB (nU.toUSize + 1) i'
                  if hr : r < (1073741824 : USize) then
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) r
                      (by have := USize.lt_iff_toNat_lt.mp hr; have := usize_lit_2_30; omega)
                      stack.pop deepest' hdeep'
                  else if r == (1073741824 : USize) then .error .unreadable
                  else
                    match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                    | some i'' => loop bytes limit.toNat (fuel - 1).toNat i'' stack.pop deepest'.toNat
                    | none => .error .unreadable
                else
                  match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                  | some i'' => loop bytes limit.toNat (fuel - 1).toNat i'' stack.pop deepest'.toNat
                  | none => .error .unreadable
              | 0x4 =>
                if hi0 : i' < sz then
                  let b0 := bytes.uget i' (hsz ▸ hi0)
                  if b0 < 128 then
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) (i' + 1)
                      (by have hlt : i'.toNat < sz.toNat := hi0; rw [usize_add_toNat (by simp; omega)]; simp; omega)
                      (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                  else if b0 < 192 then
                    if hi01 : i' + 1 < sz then
                      loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) (i' + 2)
                        (by
                          have hlt : i'.toNat < sz.toNat := hi0
                          have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                          have hlt1 : (i' + 1).toNat < sz.toNat := hi01
                          rw [usize_add_toNat (by simp; omega)] at hlt1
                          rw [usize_add_toNat (by rw [h2]; omega), h2]
                          simp at hlt1; omega)
                        (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                    else .error .unreadable
                  else
                    match readAt (getTagN 0) bytes i'.toNat with
                    | some (_, i'') =>
                      if hi'' : i'' < 1073741824 then
                        loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i''.toUSize
                          (by rw [toUSize_toNat (by omega)]; exact hi'')
                          (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                      else loop bytes limit.toNat (fuel - 1).toNat i'' (stack.pop.push (8 * (w / 8 + 1))) deepest'.toNat
                    | none => .error .unreadable
                else .error .unreadable
              | 0x7 =>
                if nU == 0 || sz.toUInt64 < nU then .error .unreadable
                else
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                    ((((stack.pop.push (w / 8)).push nU.toNat).push 2).push (8 * (w / 8 + nU.toNat)))
                    deepest' hdeep'
              | 0x8 | 0x9 =>
                if nU == 0 || sz.toUInt64 < nU then .error .unreadable
                else
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                    (((stack.pop.push (w / 8)).push nU.toNat).push 3) deepest' hdeep'
              | 0xA =>
                let child := 8 * (w / 8 + 1)
                loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                  (((stack.pop.push child).push child).push child) deepest' hdeep'
              | _ => .error .unreadable) =
              (match flag with
              | 0x0 | 0x1 | 0x5 | 0x6 | 0xB =>
                loop bytes limit.toNat f i'.toNat stack.pop (max deepest.toNat (w / 8))
              | 0x2 | 0x3 =>
                match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                | some i'' => loop bytes limit.toNat f i'' stack.pop (max deepest.toNat (w / 8))
                | none => .error .unreadable
              | 0x4 =>
                match tagAt 0 bytes i'.toNat with
                | some (_, i'') =>
                  loop bytes limit.toNat f i'' (stack.pop.push (8 * (w / 8 + 1))) (max deepest.toNat (w / 8))
                | none => .error .unreadable
              | 0x7 =>
                if nU.toNat == 0 || bytes.size < nU.toNat then .error .unreadable
                else
                  loop bytes limit.toNat f i'.toNat
                    ((((stack.pop.push (w / 8)).push nU.toNat).push 2).push (8 * (w / 8 + nU.toNat)))
                    (max deepest.toNat (w / 8))
              | 0x8 | 0x9 =>
                if nU.toNat == 0 || bytes.size < nU.toNat then .error .unreadable
                else
                  loop bytes limit.toNat f i'.toNat
                    (((stack.pop.push (w / 8)).push nU.toNat).push 3) (max deepest.toNat (w / 8))
              | 0xA =>
                let child := 8 * (w / 8 + 1)
                loop bytes limit.toNat f i'.toNat
                  (((stack.pop.push child).push child).push child) (max deepest.toNat (w / 8))
              | _ => .error .unreadable) := by
            intro flag nU i' hi'
            have hcond : (nU == 0 || sz.toUInt64 < nU) = (nU.toNat == 0 || bytes.size < nU.toNat) := by
              have hszU : sz.toUInt64.toNat = bytes.size := by
                rw [USize.toNat_toUInt64, hsz]
              have h0 : (nU == 0) = (nU.toNat == 0) := by
                by_cases hz : nU.toNat = 0
                · have : nU = 0 := UInt64.toNat_inj.mp (by simpa using hz)
                  simp [this]
                · have : nU ≠ 0 := fun h => hz (by subst h; rfl)
                  simp [hz, beq_false_of_ne this]
              have hlt : decide (sz.toUInt64 < nU) = decide (bytes.size < nU.toNat) := by
                congr 1; exact propext (by rw [UInt64.lt_iff_toNat_lt, hszU])
              rw [h0, hlt]
            have hLeaf : loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi' stack.pop deepest' hdeep' =
                loop bytes limit.toNat f i'.toNat stack.pop (max deepest.toNat (w / 8)) := by
              rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' stack.pop deepest' hdeep',
                  hdeepEq]
            have hSkip :
                (if hn : nU < (1073741823 : UInt64) then
                  let r := skipTagN0U bytes sz hsz hszB (nU.toUSize + 1) i'
                  if hr : r < (1073741824 : USize) then
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) r
                      (by have := USize.lt_iff_toNat_lt.mp hr; have := usize_lit_2_30; omega)
                      stack.pop deepest' hdeep'
                  else if r == (1073741824 : USize) then .error .unreadable
                  else
                    match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                    | some i'' => loop bytes limit.toNat (fuel - 1).toNat i'' stack.pop deepest'.toNat
                    | none => .error .unreadable
                else
                  match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                  | some i'' => loop bytes limit.toNat (fuel - 1).toNat i'' stack.pop deepest'.toNat
                  | none => .error .unreadable) =
                (match skipTagN0 bytes (nU.toNat + 1) i'.toNat with
                | some i'' => loop bytes limit.toNat f i'' stack.pop (max deepest.toNat (w / 8))
                | none => .error .unreadable) := by
              by_cases hn : nU < (1073741823 : UInt64)
              · rw [dif_pos hn]
                have hnLt : nU.toNat < 1073741823 := by
                  have := UInt64.lt_iff_toNat_lt.mp hn; have := u64_lit_2_30_m1; omega
                have hnus : (nU.toUSize + 1).toNat = nU.toNat + 1 := by
                  have h1 : nU.toUSize.toNat = nU.toNat := by
                    rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (usize_lt_size (by omega))]
                  rw [usize_add_toNat (by simp [h1]; omega)]; simp [h1]
                have hspec := skipTagN0U_spec bytes sz hsz hszB (nU.toNat + 1) (nU.toUSize + 1) i' hnus hi'
                let r := skipTagN0U bytes sz hsz hszB (nU.toUSize + 1) i'
                by_cases hr : r < (1073741824 : USize)
                · rw [dif_pos hr]
                  have hrB : r.toNat < 1073741824 := by
                    have := USize.lt_iff_toNat_lt.mp hr; have := usize_lit_2_30; omega
                  rw [hspec.1 hrB]
                  rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub r hrB stack.pop deepest' hdeep',
                      hdeepEq]
                · rw [dif_neg hr]
                  by_cases hrEq : (r == (1073741824 : USize)) = true
                  · rw [if_pos hrEq]
                    have hr10 : r.toNat = 1073741824 := by
                      rw [eq_of_beq hrEq, usize_lit_2_30]
                    rw [hspec.2 hr10]
                  · rw [if_neg hrEq, hsub, hdeepEq]
              · rw [dif_neg hn, hsub, hdeepEq]
            have hProj :
                (if hi0 : i' < sz then
                  let b0 := bytes.uget i' (hsz ▸ hi0)
                  if b0 < 128 then
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) (i' + 1)
                      (by have hlt : i'.toNat < sz.toNat := hi0; rw [usize_add_toNat (by simp; omega)]; simp; omega)
                      (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                  else if b0 < 192 then
                    if hi01 : i' + 1 < sz then
                      loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) (i' + 2)
                        (by
                          have hlt : i'.toNat < sz.toNat := hi0
                          have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                          have hlt1 : (i' + 1).toNat < sz.toNat := hi01
                          rw [usize_add_toNat (by simp; omega)] at hlt1
                          rw [usize_add_toNat (by rw [h2]; omega), h2]
                          simp at hlt1; omega)
                        (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                    else .error .unreadable
                  else
                    match readAt (getTagN 0) bytes i'.toNat with
                    | some (_, i'') =>
                      if hi'' : i'' < 1073741824 then
                        loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i''.toUSize
                          (by rw [toUSize_toNat (by omega)]; exact hi'')
                          (stack.pop.push (8 * (w / 8 + 1))) deepest' hdeep'
                      else loop bytes limit.toNat (fuel - 1).toNat i'' (stack.pop.push (8 * (w / 8 + 1))) deepest'.toNat
                    | none => .error .unreadable
                else .error .unreadable) =
                (match tagAt 0 bytes i'.toNat with
                | some (_, i'') =>
                  loop bytes limit.toNat f i'' (stack.pop.push (8 * (w / 8 + 1))) (max deepest.toNat (w / 8))
                | none => .error .unreadable) := by
              by_cases hi0 : i' < sz
              · rw [dif_pos hi0]
                have hi0Lt : i'.toNat < bytes.size := hsz ▸ hi0
                have hb0Lt : bytes[i'.toNat].toNat < 256 := bytes[i'.toNat].toNat_lt
                have huget0 : bytes.uget i' hi0Lt = bytes[i'.toNat] := rfl
                by_cases hb0 : bytes.uget i' hi0Lt < 128
                · rw [if_pos hb0]
                  have hb0' : bytes[i'.toNat].toNat < 128 := by
                    have : (bytes.uget i' hi0Lt).toNat < 128 := hb0; rwa [huget0] at this
                  have hp1 : bytes[i'.toNat].toNat % 2 ^ (8 - 0) < 2 ^ (8 - 0 - 1) := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  have ⟨t, htag⟩ : ∃ t, tagAt 0 bytes i'.toNat = some (t, i'.toNat + 1) :=
                    ⟨_, by unfold tagAt; rw [dif_pos hi0Lt, if_pos hp1]⟩
                  have hi01eq : (i' + 1).toNat = i'.toNat + 1 := by
                    rw [usize_add_toNat (by simp; omega)]; simp
                  rw [htag, loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub (i' + 1) _ _ deepest' hdeep',
                      hi01eq, hdeepEq]
                · rw [if_neg hb0]
                  have hb0' : ¬ (bytes[i'.toNat].toNat < 128) := by
                    intro hc; apply hb0; change (bytes.uget i' hi0Lt).toNat < 128; rwa [huget0]
                  have hp1 : ¬ (bytes[i'.toNat].toNat % 2 ^ (8 - 0) < 2 ^ (8 - 0 - 1)) := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  by_cases hb1 : bytes.uget i' hi0Lt < 192
                  · rw [if_pos hb1]
                    have hb1' : bytes[i'.toNat].toNat < 192 := by
                      have : (bytes.uget i' hi0Lt).toNat < 192 := hb1; rwa [huget0] at this
                    have hp2 : bytes[i'.toNat].toNat % 2 ^ (8 - 0) - 2 ^ (8 - 0 - 1) < 2 ^ (8 - 0 - 2) := by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have hi01eq : (i' + 1).toNat = i'.toNat + 1 := by
                      rw [usize_add_toNat (by simp; omega)]; simp
                    by_cases hi01 : i' + 1 < sz
                    · rw [dif_pos hi01]
                      have hi01Lt : i'.toNat + 1 < bytes.size := by
                        have : (i' + 1).toNat < sz.toNat := hi01; omega
                      have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                      have hi02eq : (i' + 2).toNat = i'.toNat + 1 + 1 := by
                        rw [usize_add_toNat (by rw [h2]; omega), h2]
                      have ⟨t, htag⟩ : ∃ t, tagAt 0 bytes i'.toNat = some (t, i'.toNat + 1 + 1) :=
                        ⟨_, by unfold tagAt; rw [dif_pos hi0Lt, if_neg hp1, if_pos hp2, dif_pos hi01Lt]⟩
                      rw [htag, loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub (i' + 2) _ _ deepest' hdeep',
                          hi02eq, hdeepEq]
                    · rw [dif_neg hi01]
                      have hi01Ge : ¬ (i'.toNat + 1 < bytes.size) := by
                        intro hc; apply hi01; change (i' + 1).toNat < sz.toNat; omega
                      have htag : tagAt 0 bytes i'.toNat = none := by
                        unfold tagAt; rw [dif_pos hi0Lt, if_neg hp1, if_pos hp2, dif_neg hi01Ge]
                      rw [htag]
                  · rw [if_neg hb1]
                    have hb1' : ¬ (bytes[i'.toNat].toNat < 192) := by
                      intro hc; apply hb1; change (bytes.uget i' hi0Lt).toNat < 192; rwa [huget0]
                    have hp2 : ¬ (bytes[i'.toNat].toNat % 2 ^ (8 - 0) - 2 ^ (8 - 0 - 1) < 2 ^ (8 - 0 - 2)) := by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    have htag : tagAt 0 bytes i'.toNat = readAt (getTagN 0) bytes i'.toNat := by
                      unfold tagAt; rw [dif_pos hi0Lt, if_neg hp1, if_neg hp2]
                    rw [htag]
                    cases readAt (getTagN 0) bytes i'.toNat with
                    | none => rfl
                    | some p =>
                      rcases p with ⟨tag, i''⟩
                      dsimp only
                      by_cases hi'' : i'' < 1073741824
                      · rw [dif_pos hi'', loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i''.toUSize _ _ deepest' hdeep',
                            toUSize_toNat (by omega), hdeepEq]
                      · rw [dif_neg hi'', hsub, hdeepEq]
              · rw [dif_neg hi0]
                have hi0Ge : ¬ (i'.toNat < bytes.size) := by
                  intro hc; apply hi0; change i'.toNat < sz.toNat; omega
                have htag : tagAt 0 bytes i'.toNat = none := by unfold tagAt; rw [dif_neg hi0Ge]
                rw [htag]
            have hApp :
                (if nU == 0 || sz.toUInt64 < nU then .error .unreadable
                else
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                    ((((stack.pop.push (w / 8)).push nU.toNat).push 2).push (8 * (w / 8 + nU.toNat)))
                    deepest' hdeep') =
                (if nU.toNat == 0 || bytes.size < nU.toNat then .error .unreadable
                else
                  loop bytes limit.toNat f i'.toNat
                    ((((stack.pop.push (w / 8)).push nU.toNat).push 2).push (8 * (w / 8 + nU.toNat)))
                    (max deepest.toNat (w / 8))) := by
              rw [hcond]
              split
              · rfl
              · rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                    hdeepEq]
            have hTele :
                (if nU == 0 || sz.toUInt64 < nU then .error .unreadable
                else
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                    (((stack.pop.push (w / 8)).push nU.toNat).push 3) deepest' hdeep') =
                (if nU.toNat == 0 || bytes.size < nU.toNat then .error .unreadable
                else
                  loop bytes limit.toNat f i'.toNat
                    (((stack.pop.push (w / 8)).push nU.toNat).push 3) (max deepest.toNat (w / 8))) := by
              rw [hcond]
              split
              · rfl
              · rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                    hdeepEq]
            have hLet :
                loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                  (((stack.pop.push (8 * (w / 8 + 1))).push (8 * (w / 8 + 1))).push (8 * (w / 8 + 1)))
                  deepest' hdeep' =
                loop bytes limit.toNat f i'.toNat
                  (((stack.pop.push (8 * (w / 8 + 1))).push (8 * (w / 8 + 1))).push (8 * (w / 8 + 1)))
                  (max deepest.toNat (w / 8)) := by
              rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                  hdeepEq]
            split
            · exact hLeaf
            · exact hLeaf
            · exact hLeaf
            · exact hLeaf
            · exact hLeaf
            · exact hSkip
            · exact hSkip
            · exact hProj
            · exact hApp
            · exact hTele
            · exact hTele
            · exact hLet
            · rfl
          by_cases hi : i < sz
          · rw [dif_pos hi]
            have hiLt : i.toNat < bytes.size := hsz ▸ hi
            by_cases hp1 : (bytes.uget i hiLt &&& 15) < 8
            · rw [if_pos hp1, tagAt4_1byte hsz hi hp1]
              dsimp only
              have hi1eq : (i + 1).toNat = i.toNat + 1 := by
                rw [usize_add_toNat (by simp; omega)]; simp
              simpa only [hi1eq] using hStepExpr (bytes.uget i hiLt >>> 4)
                (bytes.uget i hiLt &&& 15).toUInt64 (i + 1) (by omega)
            · rw [if_neg hp1]
              by_cases hp2 : (bytes.uget i hiLt &&& 15) < 12
              · rw [if_pos hp2]
                by_cases hi1 : i + 1 < sz
                · rw [dif_pos hi1, tagAt4_2byte hsz hszB hi hp1 hp2 hi1]
                  dsimp only
                  have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                  have hi2eq : (i + 2).toNat = i.toNat + 1 + 1 := by
                    have hlt1 : (i + 1).toNat < sz.toNat := hi1
                    rw [usize_add_toNat (by simp; omega)] at hlt1
                    rw [usize_add_toNat (by rw [h2]; omega), h2]
                  simpa only [hi2eq] using hStepExpr (bytes.uget i hiLt >>> 4)
                    ((8 : UInt64) + (((bytes.uget i hiLt &&& 15) - 8).toUInt64 <<< 8) +
                      (bytes.uget (i + 1) (hsz ▸ hi1)).toUInt64) (i + 2) (by
                      have hlt1 : (i + 1).toNat < sz.toNat := hi1
                      rw [usize_add_toNat (by simp; omega)] at hlt1
                      simp at hlt1; omega)
                · rw [dif_neg hi1, tagAt4_2byte_eof hsz hszB hi hp1 hp2 hi1]
              · rw [if_neg hp2, tagAt4_wide hsz hi hp1 hp2]
                cases hr : readAt (getTagN 4) bytes i.toNat with
                | none => rfl
                | some p =>
                  rcases p with ⟨tag, i'⟩
                  dsimp only
                  by_cases hi' : i' < 1073741824
                  · rw [dif_pos hi']
                    have hi'eq : i'.toUSize.toNat = i' := toUSize_toNat (by omega)
                    simpa only [hi'eq] using hStepExpr tag.flag tag.value i'.toUSize (by omega)
                  · rw [dif_neg hi', hff, stack_pop_push stack hs]
                    rw [loop.eq_2]
                    rw [dif_pos hs]
                    dsimp only
                    rw [if_pos hk0, if_neg hlim, tagAt4_wide hsz hi hp1 hp2, hr]
          · rw [dif_neg hi]
            have hiGe : ¬ (i.toNat < bytes.size) := by
              intro hc; apply hi; change i.toNat < sz.toNat; omega
            have htag : tagAt 4 bytes i.toNat = none := by unfold tagAt; rw [dif_neg hiGe]
            rw [htag]
      · rw [if_neg hk0, if_neg hk0]
        have hkind1 : (w.toUInt8 &&& 7 == 1) = (w % 8 == 1) := by
          by_cases h1 : w % 8 = 1
          · have hu : w.toUInt8 &&& 7 = 1 := UInt8.toNat_inj.mp (by simpa [hkind] using h1)
            simp [h1, hu]
          · have hu : w.toUInt8 &&& 7 ≠ 1 := fun h => h1 (by rw [← hkind, h]; rfl)
            simp [h1, beq_false_of_ne hu]
        rw [hkind1]
        by_cases hk1 : (w % 8 == 1) = true
        · rw [if_pos hk1, if_pos hk1]
          by_cases hlim : limit.toNat < w / 8
          · rw [dif_pos hlim, if_pos hlim]
          · rw [dif_neg hlim, if_neg hlim]
            have hlevB : w / 8 < 1073741824 := by omega
            have hlevU : (w / 8).toUInt64.toNat = w / 8 := u64_toNat_ofNat (by omega)
            have hdeepEq0 : (if deepest < (w / 8).toUInt64 then (w / 8).toUInt64 else deepest).toNat =
                max deepest.toNat (w / 8) := by
              by_cases hlt : deepest < (w / 8).toUInt64
              · rw [if_pos hlt, hlevU]
                have : deepest.toNat < (w / 8).toUInt64.toNat := hlt
                rw [hlevU] at this; omega
              · rw [if_neg hlt]
                have : ¬ (deepest.toNat < (w / 8).toUInt64.toNat) := hlt
                rw [hlevU] at this; omega
            let deepest' := if deepest < (w / 8).toUInt64 then (w / 8).toUInt64 else deepest
            have hdeepEq : deepest'.toNat = max deepest.toNat (w / 8) := hdeepEq0
            have hdeep' : deepest'.toNat < 1073741824 := by omega
            have hStepUniv : ∀ (flag : UInt8) (vU : UInt64) (i' : USize) (hi' : i'.toNat < 1073741824),
                (match flag with
                | 0 =>
                  if vU == 0 then
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi' stack.pop deepest' hdeep'
                  else
                    loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                      (stack.pop.push (8 * (w / 8 + vU.toNat) + 1)) deepest' hdeep'
                | 1 | 2 =>
                  let child := 8 * (w / 8 + 1) + 1
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi'
                    ((stack.pop.push child).push child) deepest' hdeep'
                | 3 =>
                  loopFastU bytes sz hsz hszB limit hlimB (fuel - 1) i' hi' stack.pop deepest' hdeep'
                | _ => .error .unreadable) =
                (match flag with
                | 0 =>
                  if vU == 0 then
                    loop bytes limit.toNat f i'.toNat stack.pop (max deepest.toNat (w / 8))
                  else
                    loop bytes limit.toNat f i'.toNat
                      (stack.pop.push (8 * (w / 8 + vU.toNat) + 1)) (max deepest.toNat (w / 8))
                | 1 | 2 =>
                  let child := 8 * (w / 8 + 1) + 1
                  loop bytes limit.toNat f i'.toNat
                    ((stack.pop.push child).push child) (max deepest.toNat (w / 8))
                | 3 =>
                  loop bytes limit.toNat f i'.toNat stack.pop (max deepest.toNat (w / 8))
                | _ => .error .unreadable) := by
              intro flag vU i' hi'
              split
              · split <;>
                  rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                      hdeepEq]
              · rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                    hdeepEq]
              · rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                    hdeepEq]
              · rw [loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i' hi' _ deepest' hdeep',
                    hdeepEq]
              · rfl
            by_cases hi : i < sz
            · rw [dif_pos hi]
              have hiLt : i.toNat < bytes.size := hsz ▸ hi
              by_cases hp1 : (bytes.uget i hiLt &&& 63) < 32
              · rw [if_pos hp1, tagAt2_1byte hsz hi hp1]
                dsimp only
                have hi1eq : (i + 1).toNat = i.toNat + 1 := by
                  rw [usize_add_toNat (by simp; omega)]; simp
                simpa only [hi1eq] using hStepUniv (bytes.uget i hiLt >>> 6)
                  (bytes.uget i hiLt &&& 63).toUInt64 (i + 1) (by omega)
              · rw [if_neg hp1]
                by_cases hp2 : (bytes.uget i hiLt &&& 63) < 48
                · rw [if_pos hp2]
                  by_cases hi1 : i + 1 < sz
                  · rw [dif_pos hi1, tagAt2_2byte hsz hszB hi hp1 hp2 hi1]
                    dsimp only
                    have h2 : (2 : USize).toNat = 2 := USize.toNat_ofNat_of_lt (usize_lt_size (by decide))
                    have hi2eq : (i + 2).toNat = i.toNat + 1 + 1 := by
                      have hlt1 : (i + 1).toNat < sz.toNat := hi1
                      rw [usize_add_toNat (by simp; omega)] at hlt1
                      rw [usize_add_toNat (by rw [h2]; omega), h2]
                    simpa only [hi2eq] using hStepUniv (bytes.uget i hiLt >>> 6)
                      ((32 : UInt64) + (((bytes.uget i hiLt &&& 63) - 32).toUInt64 <<< 8) +
                        (bytes.uget (i + 1) (hsz ▸ hi1)).toUInt64) (i + 2) (by
                        have hlt1 : (i + 1).toNat < sz.toNat := hi1
                        rw [usize_add_toNat (by simp; omega)] at hlt1
                        simp at hlt1; omega)
                  · rw [dif_neg hi1, tagAt2_2byte_eof hsz hszB hi hp1 hp2 hi1]
                · rw [if_neg hp2, tagAt2_wide hsz hi hp1 hp2]
                  cases hr : readAt (getTagN 2) bytes i.toNat with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨tag, i'⟩
                    dsimp only
                    by_cases hi' : i' < 1073741824
                    · rw [dif_pos hi']
                      have hi'eq : i'.toUSize.toNat = i' := toUSize_toNat (by omega)
                      simpa only [hi'eq] using hStepUniv tag.flag tag.value i'.toUSize (by omega)
                    · rw [dif_neg hi', hff, stack_pop_push stack hs]
                      rw [loop.eq_2]
                      rw [dif_pos hs]
                      dsimp only
                      rw [if_neg hk0, if_pos hk1, if_neg hlim, tagAt2_wide hsz hi hp1 hp2, hr]
            · rw [dif_neg hi]
              have hiGe : ¬ (i.toNat < bytes.size) := by
                intro hc; apply hi; change i.toNat < sz.toNat; omega
              have htag : tagAt 2 bytes i.toNat = none := by unfold tagAt; rw [dif_neg hiGe]
              rw [htag]
        · rw [if_neg hk1, if_neg hk1]
          have hkind5 : (w.toUInt8 &&& 7 == 5) = (w % 8 == 5) := by
            by_cases h5 : w % 8 = 5
            · have hu : w.toUInt8 &&& 7 = 5 := UInt8.toNat_inj.mp (by simpa [hkind] using h5)
              simp [h5, hu]
            · have hu : w.toUInt8 &&& 7 ≠ 5 := fun h => h5 (by rw [← hkind, h]; rfl)
              simp [h5, beq_false_of_ne hu]
          have hkind6 : (w.toUInt8 &&& 7 == 6) = (w % 8 == 6) := by
            by_cases h6 : w % 8 = 6
            · have hu : w.toUInt8 &&& 7 = 6 := UInt8.toNat_inj.mp (by simpa [hkind] using h6)
              simp [h6, hu]
            · have hu : w.toUInt8 &&& 7 ≠ 6 := fun h => h6 (by rw [← hkind, h]; rfl)
              simp [h6, beq_false_of_ne hu]
          rw [hkind5, hkind6]
          by_cases hk56 : (w % 8 == 5 || w % 8 == 6) = true
          · rw [if_pos hk56, if_pos hk56]
            by_cases hr0 : (w / 8 == 0) = true
            · rw [if_pos hr0, if_pos hr0]
              exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB stack.pop deepest hdB
            · rw [if_neg hr0, if_neg hr0, hkind, set_eq_set!]
              exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB _ deepest hdB
          · rw [if_neg hk56, if_neg hk56]
            have hnEq : (if h2 : 2 ≤ stack.size then stack[stack.size - 2] else stack[stack.size - 2]!) =
                stack[stack.size - 2]! := by
              by_cases h2 : 2 ≤ stack.size
              · rw [dif_pos h2, getElem!_pos _ _ (by omega)]
              · rw [dif_neg h2]
            have hlvEq : (if h3 : 3 ≤ stack.size then stack[stack.size - 3] else stack[stack.size - 3]!) =
                stack[stack.size - 3]! := by
              by_cases h3 : 3 ≤ stack.size
              · rw [dif_pos h3, getElem!_pos _ _ (by omega)]
              · rw [dif_neg h3]
            have hkind2 : (w.toUInt8 &&& 7 == 2) = (w % 8 == 2) := by
              by_cases h2 : w % 8 = 2
              · have hu : w.toUInt8 &&& 7 = 2 := UInt8.toNat_inj.mp (by simpa [hkind] using h2)
                simp [h2, hu]
              · have hu : w.toUInt8 &&& 7 ≠ 2 := fun h => h2 (by rw [← hkind, h]; rfl)
                simp [h2, beq_false_of_ne hu]
            rw [hnEq, hlvEq, hkind2]
            by_cases hk2 : (w % 8 == 2) = true
            · rw [if_pos hk2, if_pos hk2]
              split
              · rw [set_eq_set!]
                exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB _ deepest hdB
              · exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB _ deepest hdB
            · rw [if_neg hk2, if_neg hk2]
              split
              · rw [hkind, set_eq_set!]
                exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB _ deepest hdB
              · exact loopFastU_eq bytes sz hsz hszB limit hlimB f (fuel - 1) hsub i hiB _ deepest hdB
    · rw [dif_neg hs, dif_neg hs]

/-- Fast zero-allocation `loop`, proved equal via `loop_eq_fast`. -/
def loopFast (bytes : @& ByteArray) (limit fuel i : Nat) (stack : Array Nat)
    (deepest : Nat) : Except Stop (Nat × Nat) :=
  if h : bytes.size < 1073741824 ∧ limit < 1073741824 ∧ fuel < 1152921504606846976 ∧
      i < 1073741824 ∧ deepest < 1073741824 then
    let sz := bytes.size.toUSize
    have hsz : sz.toNat = bytes.size := toUSize_toNat (by omega)
    let limU := limit.toUInt64
    have hlimB : limU.toNat < 1073741824 := by rw [u64_toNat_ofNat (by omega)]; exact h.2.1
    let iU := i.toUSize
    have hiB : iU.toNat < 1073741824 := by rw [toUSize_toNat (by omega)]; exact h.2.2.2.1
    let deepU := deepest.toUInt64
    have hdB : deepU.toNat < 1073741824 := by rw [u64_toNat_ofNat (by omega)]; exact h.2.2.2.2
    loopFastU bytes sz hsz h.1 limU hlimB fuel.toUInt64 iU hiB stack deepU hdB
  else
    loop bytes limit fuel i stack deepest

private theorem loopFast_eq (bytes : ByteArray) (limit fuel i : Nat) (stack : Array Nat)
    (deepest : Nat) :
    loopFast bytes limit fuel i stack deepest = loop bytes limit fuel i stack deepest := by
  unfold loopFast
  by_cases h : bytes.size < 1073741824 ∧ limit < 1073741824 ∧ fuel < 1152921504606846976 ∧
      i < 1073741824 ∧ deepest < 1073741824
  · rw [dif_pos h]
    dsimp only
    have hsz : bytes.size.toUSize.toNat = bytes.size := toUSize_toNat (by omega)
    have hlim : limit.toUInt64.toNat = limit := u64_toNat_ofNat (by omega)
    have hfuel : fuel.toUInt64.toNat = fuel := u64_toNat_ofNat (by omega)
    have hi : i.toUSize.toNat = i := toUSize_toNat (by omega)
    have hd : deepest.toUInt64.toNat = deepest := u64_toNat_ofNat (by omega)
    rw [loopFastU_eq bytes bytes.size.toUSize hsz h.1 limit.toUInt64 (by omega)
        fuel fuel.toUInt64 hfuel i.toUSize (by omega) stack deepest.toUInt64 (by omega),
        hlim, hi, hd]
  · rw [dif_neg h]

@[csimp] theorem loop_eq_fast : @loop = @loopFast := by
  funext bytes limit fuel i stack deepest
  exact (loopFast_eq bytes limit fuel i stack deepest).symm

/-- The loop from the pending read `start` at the cursor, holding a table of `count`: the
deepest level of what it read. -/
@[inline] def run (limit start count : Nat) : ScanM Nat := fun s =>
  match loop s.bytes limit (2 * (s.bytes.size - s.idx) + count + 2) s.idx #[start] 0 with
  | .ok (i, d) => .ok d { s with idx := i }
  | .error e => .error e s

/-- Fast `run` pre-allocating a 32-slot stack (avoiding 1→2→4→8→16→32 array
growth per expression) and dispatching directly to `loopFast`. -/
@[noinline] def runFast (limit start count : Nat) : ScanM Nat := fun s =>
  match loopFast s.bytes limit (2 * (s.bytes.size - s.idx) + count + 2) s.idx
    ((Array.emptyWithCapacity 32).push start) 0 with
  | .ok (i, d) => .ok d { s with idx := i }
  | .error e => .error e s

@[csimp] theorem run_eq_fast : @run = @runFast := by
  funext limit start count s
  unfold run runFast
  have hst : (Array.emptyWithCapacity 32).push start = #[start] := rfl
  rw [hst, loopFast_eq]

/-- One expression (`Ixon.getExpr`). -/
def expr (limit : Nat) : ScanM Nat := run limit 8 0

/-- `count` expressions one after another (`Ixon.getArray Ixon.getExpr`). -/
def exprs (limit count : Nat) : ScanM Nat := run limit (8 * count + 5) count

/-- `count` universes one after another (`Ixon.getArray Ixon.getUniv`). -/
def univs (limit count : Nat) : ScanM Nat := run limit (8 * count + 6) count

/-- `n` bytes skipped, if the record holds them (`Ixon.getBytes`'s test). -/
def skip (n : Nat) : ScanM Unit := fun s =>
  if s.idx + n ≤ s.bytes.size then .ok () { s with idx := s.idx + n } else .error .unreadable s

/-- `Ixon.getDefinition` (v5: flags byte carries kind, safety, and `DefAsserts`; an
assertion extension byte follows when the code's bit 3 is set). -/
def definition (limit : Nat) : ScanM Nat := do
  let flags ← lift getU8
  let _ ← lift (getDefAssertsExt (flags >>> 4))
  let _ ← lift (getTagN 0)
  let typ ← expr limit
  let value ← expr limit
  return max typ value

/-- `Ixon.getRecursor`. -/
def recursor (limit : Nat) : ScanM Nat := do
  let _ ← lift getU8
  for _ in [0:5] do
    discard <| lift (getTagN 0)
  let mut deepest ← expr limit
  let rules := (← lift (getTagN 0)).value.toNat
  for _ in [0:rules] do
    discard <| lift (getTagN 0)
    deepest := max deepest (← expr limit)
  return deepest

/-- `Ixon.getConstructor` (v5: bit 1 of flags means `fields` field-mode bytes precede `typ`). -/
def ctor (limit : Nat) : ScanM Nat := do
  let flags ← lift getU8
  if flags > 3 then throw .unreadable
  for _ in [0:3] do
    discard <| lift (getTagN 0)
  let fields := (← lift (getTagN 0)).value.toNat
  if flags &&& 2 == 2 then skip fields
  expr limit

/-- `Ixon.getInductive`. -/
def inductive_ (limit : Nat) : ScanM Nat := do
  let _ ← lift (Serialize.get (α := Bool))
  for _ in [0:3] do
    discard <| lift (getTagN 0)
  let mut deepest ← expr limit
  let ctors := (← lift (getTagN 0)).value.toNat
  for _ in [0:ctors] do
    deepest := max deepest (← ctor limit)
  return deepest

/-- `Ixon.getMutConst`. -/
def mutConst (limit : Nat) : ScanM Nat := do
  match ← lift getU8 with
  | 0 => definition limit
  | 1 => inductive_ limit
  | 2 => recursor limit
  | _ => throw .unreadable

/-- `Ixon.getConstantInfo`. -/
def info (limit : Nat) : ScanM Nat := do
  let tag ← lift (getTagN 4)
  if tag.flag == Constant.FLAG_MUTS then
    let mut deepest := 0
    for _ in [0:tag.value.toNat] do
      deepest := max deepest (← mutConst limit)
    return deepest
  else if tag.flag == Constant.FLAG then
    match tag.value with
    | 0 => definition limit
    | 1 => recursor limit
    | 2 => do
      let _ ← lift (Serialize.get (α := Bool))
      let _ ← lift (getTagN 0)
      expr limit
    | 3 => do
      let _ ← lift getU8
      let _ ← lift (getTagN 0)
      expr limit
    | 4 => do let _ ← lift getConstructorProj; return 0
    | 5 => do let _ ← lift getRecursorProj; return 0
    | 6 => do let _ ← lift getInductiveProj; return 0
    | 7 => do let _ ← lift getDefinitionProj; return 0
    | _ => throw .unreadable
  else throw .unreadable

/-- `Ixon.getConstantWithUnivs`: the payload, the sharing table, the
references (64 bytes each, skipped), the universe table. The trailing v5
binder-data section holds no expressions or universes and is validated by the
decoder. -/
def constant (limit : Nat) : ScanM Nat := do
  let deepest ← info limit
  let sharing := (← lift (getTagN 0)).value.toNat
  let deepest := max deepest (← exprs limit sharing)
  let refs := (← lift (getTagN 0)).value.toNat
  skip (64 * refs)
  let count := (← lift (getTagN 0)).value.toNat
  return max deepest (← univs limit count)

/-- **The scan of one record's bytes**: the deepest level of its expressions
(shares as leaves) and universes; `.deep` at the first past `limit`;
`.unreadable` if the bytes do not read in the grammar. -/
def record (limit : Nat) (bytes : ByteArray) : Except Stop Nat :=
  match (constant limit).run { idx := 0, bytes } with
  | .ok d _ => .ok d
  | .error e _ => .error e

/-- A record's stored nesting is within `limit`: the scan meets no level past
it (bytes it cannot read are within: the decoder rejects them). -/
def within (limit : Nat) (bytes : ByteArray) : Bool :=
  match record limit bytes with
  | .error .deep => false
  | _ => true

/-! ## Shares expanded -/

/-- The children of a decoded expression (the kernel's: one level below). -/
def children : Ixon.Expr → List Ixon.Expr
  | .prj _ _ b => [b]
  | .app f a | .lam f a | .all f a => [f, a]
  | .letE _ _ t v b => [t, v, b]
  | _ => []

/-- The expressions of a decoded record's payload. -/
def payload (c : Ixon.Constant) : Array Ixon.Expr :=
  let defn := fun (d : Ixon.Definition) => #[d.typ, d.value]
  let recr := fun (r : Ixon.Recursor) => #[r.typ] ++ r.rules.map (·.rhs)
  let indc := fun (i : Ixon.Inductive) => #[i.typ] ++ i.ctors.map (·.typ)
  match c.info with
  | .defn d => defn d
  | .recr r => recr r
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .muts ms => ms.flatMap fun
      | .defn d => defn d
      | .indc i => indc i
      | .recr r => recr r
  | _ => #[]

/-- The deepest level among `e`'s nodes with its shares expanded, `e`'s root at
`level`: a share of an entry below `memo.size` stands for that entry, of depth
`memo[i]`; a share past the table is a leaf (as the post-order counts it; the
reader refuses it); `0` for a share of an entry at or past `memo.size` and within
the table (the caller then measures the record by the post-order). A level past
`limit` is returned as soon as it is met, without descending further, so the
recursion nests at most as deep as `e` is stored, and at most `limit + 1` calls. -/
def walk (memo : Array Nat) (size limit level : Nat) : Ixon.Expr → Nat
  | .share i =>
    let j := i.toNat
    if h : j < memo.size then level - 1 + memo[j]
    else if j < size then 0 else level
  | .prj _ _ b => if limit < level then level else walk memo size limit (level + 1) b
  | .app f a =>
    if limit < level then level else
    let x := walk memo size limit (level + 1) f
    if x == 0 || limit < x then x else
    let y := walk memo size limit (level + 1) a
    if y == 0 then 0 else max x y
  | .lam t b =>
    if limit < level then level else
    let x := walk memo size limit (level + 1) t
    if x == 0 || limit < x then x else
    let y := walk memo size limit (level + 1) b
    if y == 0 then 0 else max x y
  | .all t b =>
    if limit < level then level else
    let x := walk memo size limit (level + 1) t
    if x == 0 || limit < x then x else
    let y := walk memo size limit (level + 1) b
    if y == 0 then 0 else max x y
  | .letE _ _ t v b =>
    if limit < level then level else
    let x := walk memo size limit (level + 1) t
    if x == 0 || limit < x then x else
    let y := walk memo size limit (level + 1) v
    if y == 0 || limit < y then y else
    let z := walk memo size limit (level + 1) b
    if z == 0 then 0 else max x (max y z)
  | _ => level

/-- The sharing entries in order, each measured against the entries before it,
then the payload: `some true` when every one is within `limit`, `some false` at
the first past it, `none` when an entry refers to itself or a later entry. -/
def expandedInOrder (limit : Nat) (c : Ixon.Constant) : Option Bool := Id.run do
  let size := c.sharing.size
  let mut memo : Array Nat := Array.mkEmpty size
  for e in c.sharing do
    let d := walk memo size limit 1 e
    if d == 0 then return none
    if limit < d then return some false
    memo := memo.push d
  for e in payload c do
    if limit < walk memo size limit 1 e then return some false
  return some true

/-- A step of the post-order. -/
inductive Visit where
  /-- measure an expression -/
  | enter (e : Ixon.Expr)
  /-- the last `k` measured are a node's children: replace them by one more than their deepest -/
  | leave (k : Nat)
  /-- the last measured is sharing entry `i`'s depth -/
  | share (i : Nat)

/-- The largest of the last `k` values of `vals` (and `m`), and `vals` without them. Each value is
read before it is popped, so the pop is in place when `vals` is not shared. -/
def popMax (vals : Array Nat) : Nat → Nat → Nat × Array Nat
  | 0, m => (m, vals)
  | k + 1, m =>
    let top := vals.back?.getD 0
    popMax vals.pop k (max m top)

/-- The post-order over `stack`, at most `fuel` steps: the depths measured
(`vals`) and the sharing entries' memo, or `none` when a depth passes `limit`,
a share reaches itself, or the fuel runs out. Every call of itself is a tail
call. -/
def expandLoop (sharing : Array Ixon.Expr) (limit : Nat) :
    Nat → Array Visit → Array Nat → Array (Option Nat) → Array Bool →
      Option (Array Nat × Array (Option Nat) × Array Bool)
  | 0, _, _, _, _ => none
  | fuel + 1, stack, vals, memo, active =>
    match stack.back? with
    | none => some (vals, memo, active)
    | some visit =>
      let stack := stack.pop
      match visit with
      | .enter (.share i) =>
        let i := i.toNat
        match sharing[i]? with
        | none => expandLoop sharing limit fuel stack (vals.push 1) memo active
        | some s =>
          match memo[i]? with
          | some (some h) => expandLoop sharing limit fuel stack (vals.push h) memo active
          | _ =>
            if active[i]?.getD false then none
            else
              expandLoop sharing limit fuel ((stack.push (.share i)).push (.enter s)) vals memo
                (active.set! i true)
      | .enter e =>
        let cs := children e
        if cs.isEmpty then expandLoop sharing limit fuel stack (vals.push 1) memo active
        else
          expandLoop sharing limit fuel
            (cs.foldl (fun st c => st.push (.enter c)) (stack.push (.leave cs.length))) vals memo
            active
      | .leave k =>
        let (deepest, vals) := popMax vals k 0
        let h := deepest + 1
        if limit < h then none
        else expandLoop sharing limit fuel stack (vals.push h) memo active
      | .share i =>
        expandLoop sharing limit fuel stack vals (memo.set! i (some (vals.back?.getD 0)))
          (active.set! i false)

/-- **The general post-order**: a decoded record's payload and sharing table
with shares expanded, each sharing entry measured once, false past `limit` or on
a share that reaches itself. `fuel` bounds the post-order's steps (each stored
node is entered and left once, each share entered and recorded once: eight per
byte of the record suffice, a spine or telescope of n decoded nodes having n + 1
tags; the caller passes a bound from the record byte limit). -/
def expandedPost (limit fuel : Nat) (c : Ixon.Constant) : Bool :=
  let stack := (payload c).foldl (fun st e => st.push (Visit.enter e)) #[]
  let stack := (List.range c.sharing.size).foldl
    (fun st i => st.push (Visit.enter (.share i.toUInt64))) stack
  match expandLoop c.sharing limit fuel stack #[] (Array.replicate c.sharing.size none)
      (Array.replicate c.sharing.size false) with
  | some (vals, _, _) => vals.all (· ≤ limit)
  | none => false

/-- **A decoded record's expressions with shares expanded are within
`limit`**: its payload and its sharing table, each sharing entry measured once
(`expandedInOrder`; `expandedPost` when an entry refers to itself or a later
entry); false past the limit or on a share that reaches itself. -/
def expandedWithin (limit fuel : Nat) (c : Ixon.Constant) : Bool :=
  match expandedInOrder limit c with
  | some b => b
  | none => expandedPost limit fuel c

end Ix.Kernel.Admission.Depth

end
