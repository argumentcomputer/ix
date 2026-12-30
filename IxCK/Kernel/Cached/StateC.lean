module

public import IxCK.Kernel.FEnv
public import IxCK.Kernel.Cached.ExprOpsC
import all Init.Util
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.AssocList.Basic

@[expose] public section

/-!
# The cached checker state and its operation wrappers

The per-declaration state: the memo caches for the five entry points,
the lazy caches for level-instantiated stored constants, the
level-operation memos and the bulk-instantiation memo, with the
linear-update discipline (detach a component from the state record
before mutating it) each of them is written in.  Every step of the
declaration fold starts from the empty state (`resetC`),
so nothing in it crosses a declaration.

The last of the arena's shape is gone from this module: the
unit `CStore` and its twenty forwarding "methods", and the `withStore`
wrapper that ran a query against it.  The environment-index guards
below (`isUnitLikeTyC`, `isCtorAppC`, `headHintC`, `unfoldableHeadC`,
`sameConstHeadsC`, `rawNatLitC?`, `etaCtorShapeC`) are what the core
calls directly.

## Memo key discipline

Pointer identity is not available as a *key*, so the memo maps are
keyed on `Expr` values with:

* `Hashable Expr` = the cached hash field (`O(1)`, no traversal);
* `BEq Expr` = pointer identity, then the cached hashes, then
  structural descent.  Bucket comparisons therefore cost `O(1)` on
  the overwhelmingly common shared-subterm case (instantiation and
  abstraction return unchanged subterms *by reference*), and a hash
  mismatch rejects the rest without descending.

A hash-cons table is deliberately **not** used: it would reintroduce
the deleted arena's central data structure.  The `Level`-keyed and
`Name`-keyed caches (`lsimpC`, `eqvC`, `constTyAt`, …) are the one
place where structural hashing survives.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Lockstep length equality & fast Nat-reduction key tag test -/

/-- Tail-recursive lockstep list-length equality (no two-pass `List.lengthTR`). -/
def sameLenGo {α β : Type} : (@& List α) → (@& List β) → Bool
  | [], [] => true
  | _ :: xs, _ :: ys => sameLenGo xs ys
  | _, _ => false

/-- Inline 0/1-element fast-path lockstep list-length equality (`sameLen_eq`).
Handles the overwhelmingly common 0-param and 1-param level lists inline with
zero function calls and zero `List.lengthTR` traversals. -/
@[inline] def sameLen {α β : Type} (xs : @& List α) (ys : @& List β) : Bool :=
  match xs, ys with
  | [], [] => true
  | _ :: xs', _ :: ys' =>
    match xs', ys' with
    | [], [] => true
    | _, _ => sameLenGo xs' ys'
  | _, _ => false

theorem sameLenGo_eq {α β : Type} : ∀ (xs : List α) (ys : List β),
    sameLenGo xs ys = (xs.length == ys.length)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by
    simp only [sameLenGo, List.length_cons, sameLenGo_eq xs ys]
    by_cases h : xs.length = ys.length <;> simp [h]

theorem sameLen_eq {α β : Type} (xs : List α) (ys : List β) :
    sameLen xs ys = (xs.length == ys.length) := by
  cases xs with
  | nil => cases ys <;> rfl
  | cons _ xs' =>
    cases ys with
    | nil => rfl
    | cons _ ys' =>
      cases xs' with
      | nil => cases ys' <;> rfl
      | cons _ xs'' =>
        cases ys' with
        | nil => rfl
        | cons _ ys'' =>
          unfold sameLen; dsimp only
          rw [sameLenGo_eq]
          simp only [List.length_cons]
          by_cases h : xs''.length = ys''.length <;> simp [h]

/-- O(1) tag test for keys that `reduceNatI` can reduce (`Nat.succ` or a `NatBinOp`).
Rejects every `.id` and `.aux` key in a single tag check. -/
@[inline] def isNatReduceKey : (@& Key md) → Bool
  | .role .natSucc
  | .role .natAdd | .role .natSub | .role .natMul | .role .natPow
  | .role .natBeq | .role .natBle | .role .natDiv | .role .natMod
  | .role .natGcd | .role .natLand | .role .natLor | .role .natXor
  | .role .natShiftLeft | .role .natShiftRight => true
  | _ => false

/-! ## The environment-index guards -/

/-- `isUnitLikeTy` through the index, on a (whnf'd) `Expr`. -/
@[specialize md] def isUnitLikeTyC (fe : FEnv md) (e : Expr md) : Bool :=
  match e with
  | .const cn _ .. =>
    -- the pinned-name test (see `isUnitLikeTy`)
    cn == punitName &&
    (match fe.find? punitName with
      | some (.indInfo _ _) => true
      | _ => false) &&
    (match fe.find? punitRecName with
      | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0
      | _ => false)
  | _ => false

/-- `isCtorApp` through the index. -/
@[specialize md] def isCtorAppC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const cn _ .. =>
    match fe.find? cn with
    | some (.ctorInfo _ _ _) => true
    | _ => false
  | _ => false

/-- `headHint` through the index. -/
@[specialize md] def headHintC (fe : FEnv md) (e : Expr md) : ReducibilityHint :=
  match Expr.getAppFn e with
  | .const nm _ .. =>
    match fe.find? nm with
    | some (.defnInfo _ _ hint) => hint
    | _ => .opaque
  | _ => .opaque

/-- `unfoldableHead` through the index (the lazy-delta decision). -/
@[specialize md] def unfoldableHeadC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const nm us .. =>
    match fe.find? nm with
    | some (.defnInfo cv _ _) => sameLen us cv.levelParams
    | _ => false
  | _ => false

/-- The cached `sameConstHeads`. -/
@[specialize md] def sameConstHeadsC (a b : Expr md) : Bool :=
  match a, b with
  | .app f₁ _ .., .app f₂ _ .. =>
    match Expr.getAppFn f₁, Expr.getAppFn f₂ with
    | .const n₁ _ .., .const n₂ _ .. => n₁ == n₂
    | _, _ => false
  | _, _ => false

/-- `rawNatLit?` on an `Expr`. -/
@[specialize md] def rawNatLitC? (e : Expr md) : Option Nat :=
  match e with
  | .lit (.natVal n) .. => some n
  | .const c [] .. => if c == natZeroName then some 0 else none
  | _ => none

/-- Twin of `etaCtorShape` (constructor-shape pre-check; `Expr = Expr`). -/
@[specialize md] def etaCtorShapeC (fe : FEnv md) (e : Expr md) : Bool :=
  match Expr.getAppFn e with
  | .const c _ =>
    match fe.find? c with
    | some (.ctorInfo _ cnP cnF) => Expr.appSpineLen e 0 == cnP + cnF
    | _ => false
  | _ => false

/-- The fourteen certified binary `Nat` operations, dispatched in one `Role`
tag match (`NatBinOp.ofKey?`, task #556 P-N) instead of 14+ equality checks
and a list scan of `natOpWfNames`. -/
inductive NatBinOp where
  | add | sub | mul | pow | beq | ble
  | div | mod | gcd | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq

/-- The `Key` of a `NatBinOp`. -/
@[inline] def NatBinOp.key : NatBinOp → Key md
  | .add => natAddName
  | .sub => natSubName
  | .mul => natMulName
  | .pow => natPowName
  | .beq => natBeqName
  | .ble => natBleName
  | .div => natDivName
  | .mod => natModName
  | .gcd => natGcdName
  | .land => natLandName
  | .lor => natLorName
  | .xor => natXorName
  | .shiftLeft => natShiftLeftName
  | .shiftRight => natShiftRightName

/-- O(1) dispatch from `Key` to `NatBinOp`: a single tag check on `Key.role`
rejects every `.id`, `.aux`, and non-Nat `.role` key immediately. -/
@[inline] def NatBinOp.ofKey? : Key md → Option NatBinOp
  | .role .natAdd => some .add
  | .role .natSub => some .sub
  | .role .natMul => some .mul
  | .role .natPow => some .pow
  | .role .natBeq => some .beq
  | .role .natBle => some .ble
  | .role .natDiv => some .div
  | .role .natMod => some .mod
  | .role .natGcd => some .gcd
  | .role .natLand => some .land
  | .role .natLor => some .lor
  | .role .natXor => some .xor
  | .role .natShiftLeft => some .shiftLeft
  | .role .natShiftRight => some .shiftRight
  | _ => none

/-- Whether a `NatBinOp` is one of the pin-certified WF-recursive operations
(`natOpWfNames`). -/
@[inline] def NatBinOp.isWf : NatBinOp → Bool
  | .div | .mod | .gcd | .land | .lor | .xor | .shiftLeft | .shiftRight => true
  | _ => false

/-- Direct execution of a `NatBinOp`, matching `natOpResultExec op.key a b`
without re-dispatching on the key name. -/
@[inline] def NatBinOp.resultExec (op : NatBinOp) (a b : Nat) : Option (Expr md) :=
  match op with
  | .add => some (.lit (.natVal (a + b)))
  | .sub => some (.lit (.natVal (a - b)))
  | .mul => some (.lit (.natVal (a * b)))
  | .pow =>
    if b > 16777216 || (a > 2 && b > 1 && Nat.shiftRight a (16777216 / b) > 0) then none
    else some (.lit (.natVal (a ^ b)))
  | .beq => some (.const (if a == b then boolTrueName else boolFalseName) [])
  | .ble => some (.const (if a ≤ b then boolTrueName else boolFalseName) [])
  | .div => some (.lit (.natVal (a / b)))
  | .mod => some (.lit (.natVal (a % b)))
  | .gcd => some (.lit (.natVal (Nat.gcd a b)))
  | .land => some (.lit (.natVal (Nat.land a b)))
  | .lor => some (.lit (.natVal (Nat.lor a b)))
  | .xor => some (.lit (.natVal (Nat.xor a b)))
  | .shiftLeft =>
    if b > 16777216 then none
    else some (.lit (.natVal (Nat.shiftLeft a b)))
  | .shiftRight => some (.lit (.natVal (Nat.shiftRight a b)))

/-! ## Dense indexed open-addressed hot memo maps (`FlatExprMap` & `FlatDefeqMap`)

Small-size inline + Python-`dict` / Rust-`IndexMap` dense indexed layout:
- 0, 1, and 2 entries are stored inline in `.empty` (unboxed scalar `lean_box(0)`),
  `.one`, and `.two` constructors — eliminating the 4-object heap allocation +
  cap `1→2→4→8` realloc storm across the 99K+ small per-declaration caches.
- Promoting `.two → .table` pre-allocates `keys`/`vals` (`keysA`/`keysB`) with
  `Array.emptyWithCapacity 8` and places all 3 entries directly into a 16-slot
  scalar `slots : Array Nat`.
- `slots : Array Nat` is a power-of-2 open-addressed hash table storing ONLY
  unboxed scalar fixnums (`0` = empty; occupied `< 2^57 << 2^62`), so allocating,
  copying, and freeing `slots` never touches heap RC counters.
- `keys`/`vals` (and `keysA`/`keysB`) are dense `Array.push`-only arrays of
  length `count` with ZERO `dummyExpr` padding and ZERO `get!` panics.
- Rehash allocates only `newSlots := Array.replicate newCap 0` and re-scatters
  non-zero scalar entries; `keys`/`vals` (`keysA`/`keysB`) are never copied or
  RC-bumped during rehash.
- `probeExprTable`/`probeExprIdx` preload `k.data` once (eliminating the second
  8-way `Expr` tag switch per probe) and return an unboxed `USize` index
  (`0` = miss, `idx + 1` = hit), eliminating `Option.some` heap allocations on
  every cache hit when `FlatExprMap.get?` inlines into `CoreC`.
- `FlatDefeqMap` packs the `Bool` result into bit 24 of `slots`, eliminating
  both `Prod (Expr, Expr)` allocations and a separate values array. -/

theorem flat_usize_land_mask_lt {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) (x : USize) :
    (x &&& (cap - 1).toUSize).toNat < cap := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : 2 ^ k - 1 < USize.size := by omega
  rw [USize.toNat_and, USize.toNat_ofNat', Nat.mod_eq_of_lt hsub,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat hpos

theorem flat_usize_toNat_sub_one {x : USize} (h : x ≠ 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hpos : 0 < x.toNat := Nat.pos_of_ne_zero (fun hz => h (USize.toNat_inj.mp hz))
  have hle : (1 : USize) ≤ x := by
    rw [USize.le_iff_toNat_le, USize.toNat_one]; omega
  rw [USize.toNat_sub_of_le _ _ hle, USize.toNat_one]

theorem flat_cap16_lt_usize : 16 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem flat_cap32_lt_usize : 32 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem flat_usize_add_one_toNat {i n : USize} (h : i < n) :
    (i + 1).toNat = i.toNat + 1 := by
  have hlt := USize.lt_iff_toNat_lt.mp h
  have hsz := USize.toNat_lt_size n
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_eq_of_lt (by rw [← USize.size]; omega)

/-- Allocate a fresh RC=1 zeroed scalar slot array of length `cap` and write 3 entries
in place. Being `@[noinline]` with runtime indices/values prevents Lean's `ExtractClosed`
from lifting `Array.replicate` to a persistent `lean_obj_once` closed term (eliminating
`lean_copy_array` on every `.two → .table` promotion). -/
@[noinline] def mkZeroSlotsWith3 (cap : Nat)
    (s0 : USize) (hs0 : s0.toNat < cap) (v0 : Nat)
    (s1 : USize) (hs1 : s1.toNat < cap) (v1 : Nat)
    (s2 : USize) (hs2 : s2.toNat < cap) (v2 : Nat) :
    { a : Array Nat // a.size = cap ∧
      ∀ (j : Nat) (hj : j < a.size), a[j]'hj ≠ 0 →
        a[j]'hj = v2 ∨ a[j]'hj = v1 ∨ a[j]'hj = v0 } :=
  let slots0 := Array.replicate cap (0 : Nat)
  let slots1 := slots0.uset s0 v0 (by simp [slots0, hs0])
  let slots2 := slots1.uset s1 v1 (by simp [slots1, slots0, hs1])
  let slots3 := slots2.uset s2 v2 (by simp [slots2, slots1, slots0, hs2])
  ⟨slots3, by simp [slots3, slots2, slots1, slots0], fun j hj hnz => by
    by_cases h2 : s2.toNat = j
    · subst h2; exact Or.inl (by simp [slots3])
    · have hj2 : j < slots2.size := by simpa [slots3] using hj
      have hv2 : slots3[j]'hj = slots2[j]'hj2 := by
        simp [slots3, Array.getElem_set, h2]
      rw [hv2] at hnz ⊢
      by_cases h1 : s1.toNat = j
      · subst h1; exact Or.inr (Or.inl (by simp [slots2]))
      · have hj1 : j < slots1.size := by simpa [slots2] using hj2
        have hv1 : slots2[j]'hj2 = slots1[j]'hj1 := by
          simp [slots2, Array.getElem_set, h1]
        rw [hv1] at hnz ⊢
        by_cases h0 : s0.toNat = j
        · subst h0; exact Or.inr (Or.inr (by simp [slots1]))
        · have hj0 : j < slots0.size := by simpa [slots1] using hj1
          have hv0 : slots1[j]'hj1 = slots0[j]'hj0 := by
            simp [slots1, Array.getElem_set, h0]
          rw [hv0] at hnz
          simp only [slots0, Array.getElem_replicate] at hnz
          exact absurd rfl hnz⟩

theorem flat_maxIdx_lt_usize : 16777216 < USize.size := by
  cases System.Platform.numBits_eq <;> simp [USize.size, *]

theorem flat_mask_add_one_toNat {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) {mask : USize} (hmask : mask = (cap - 1).toUSize) :
    (mask + 1).toNat = cap := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub : 2 ^ k - 1 < USize.size := by omega
  rw [USize.toNat_add, hmask, USize.toNat_ofNat', USize.toNat_one,
    Nat.mod_eq_of_lt hsub, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hlt]

private theorem flat_mask_add_one_ne_zero {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) {mask : USize} (hmask : mask = (cap - 1).toUSize) :
    mask + 1 ≠ 0 := by
  intro hz
  have h0 : (mask + 1).toNat = 0 := congrArg USize.toNat hz
  rw [flat_mask_add_one_toNat hpow hlt hmask] at h0
  obtain ⟨k, rfl⟩ := hpow
  have := Nat.two_pow_pos k
  omega

private theorem flat_mask_add_one_sub_one {cap : Nat} (hpow : ∃ k, cap = 2 ^ k)
    (hlt : cap < USize.size) {mask : USize} (hmask : mask = (cap - 1).toUSize) :
    (mask + 1) - 1 = mask := by
  apply USize.toNat_inj.mp
  rw [flat_usize_toNat_sub_one (flat_mask_add_one_ne_zero hpow hlt hmask),
    flat_mask_add_one_toNat hpow hlt hmask, hmask, USize.toNat_ofNat']
  obtain ⟨k, rfl⟩ := hpow
  have hpos := Nat.two_pow_pos k
  have : 2 ^ k - 1 < USize.size := by omega
  exact (Nat.mod_eq_of_lt this).symm

private theorem flat_usize_add_one_ne_zero {idx : USize} (h : idx.toNat < 16777216) :
    idx + 1 ≠ 0 := by
  have hlt : idx.toNat + 1 < USize.size :=
    Nat.lt_of_le_of_lt (by omega : idx.toNat + 1 ≤ 16777216) flat_maxIdx_lt_usize
  intro hz
  have h0 : (idx + 1).toNat = 0 := congrArg USize.toNat hz
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt] at h0
  omega

private theorem flat_usize_add_one_sub_one {idx : USize} (h : idx.toNat < 16777216) :
    ((idx + 1) - 1).toNat = idx.toNat := by
  have hlt : idx.toNat + 1 < USize.size :=
    Nat.lt_of_le_of_lt (by omega : idx.toNat + 1 ≤ 16777216) flat_maxIdx_lt_usize
  have hne : idx + 1 ≠ 0 := flat_usize_add_one_ne_zero h
  rw [flat_usize_toNat_sub_one hne, USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt]
  omega

/-- Build a 3-element dense array backed by an exclusive capacity-16 buffer
(`@[noinline]` prevents CSE from sharing a single `Array.emptyWithCapacity 16`
between `keys` and `vals` during `.two → .table` promotion). -/
@[noinline] def mkFlatArr3 {α : Type} (a b c : α) : Array α :=
  (((Array.emptyWithCapacity 16).push a).push b).push c

private theorem mkFlatArr3_size {α : Type} (a b c : α) :
    (mkFlatArr3 a b c).size = 3 := by
  unfold mkFlatArr3; simp

private theorem mkFlatArr3_getElem_0 {α : Type} (a b c : α) :
    (mkFlatArr3 a b c)[0]'(by rw [mkFlatArr3_size]; decide) = a := by
  unfold mkFlatArr3; simp

private theorem mkFlatArr3_getElem_1 {α : Type} (a b c : α) :
    (mkFlatArr3 a b c)[1]'(by rw [mkFlatArr3_size]; decide) = b := by
  unfold mkFlatArr3; simp

private theorem mkFlatArr3_getElem_2 {α : Type} (a b c : α) :
    (mkFlatArr3 a b c)[2]'(by rw [mkFlatArr3_size]; decide) = c := by
  unfold mkFlatArr3; simp

/-- Non-inline data+structural fallback after `withPtrEq` misses, keeping inline
`.one` lookup sites tiny (zero 8-way `Expr.data` switch inlined at call sites). -/
@[specialize md] def exprEqDataSlow (a b : @& Expr md) : Bool :=
  if a.data == b.data then @decide (a = b) (Expr.beqDec a b) else false

private theorem exprEqDataSlow_iff (a b : Expr md) :
    exprEqDataSlow a b = true ↔ a = b := by
  unfold exprEqDataSlow
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- Pointer-first `Expr` equality with non-inline data+structural fallback:
inlines only a single pointer compare at `.one` lookup sites. -/
@[inline, specialize md] def exprEqPtrFast (a b : @& Expr md) : Bool :=
  match md with
  | .anon => withPtrEq a b (fun _ => exprEqDataSlow a b)
      (fun h => by subst h; exact (exprEqDataSlow_iff a a).mpr rfl)
  | .meta => withPtrEq a b (fun _ => exprEqDataSlow a b)
      (fun h => by subst h; exact (exprEqDataSlow_iff a a).mpr rfl)
  | .source => withPtrEq a b (fun _ => exprEqDataSlow a b)
      (fun h => by subst h; exact (exprEqDataSlow_iff a a).mpr rfl)

private theorem exprEqPtrFast_iff (a b : Expr md) :
    exprEqPtrFast a b = true ↔ a = b := by
  cases md <;> exact exprEqDataSlow_iff a b

/-- Outlined data+structural fallback for `exprEqWithData`: keeps hot hash-table
probing loops (`probeExprTable`, `probeExprIdx`, `FlatExprMap.insert`, `probeDefeqTable`,
`FlatDefeqMap.insert`) compact in L1i cache while keeping pointer hits 1-instruction inline. -/
@[noinline, specialize md] def exprEqWithDataSlow (a b : @& Expr md) (bData : UInt64)
    (_hb : bData = b.data) : Bool :=
  if a.data == bData then @decide (a = b) (Expr.beqDec a b) else false

private theorem exprEqWithDataSlow_iff (a b : Expr md) (bData : UInt64) (hb : bData = b.data) :
    exprEqWithDataSlow a b bData hb = true ↔ a = b := by
  unfold exprEqWithDataSlow
  by_cases h : a = b
  · subst h; simp [hb]
  · simp [h]

/-- Pointer-first `Expr` equality reusing caller's preloaded `bData = b.data`:
1-instruction pointer hit inline, outlined `exprEqWithDataSlow` on pointer mismatch. -/
@[inline, specialize md] def exprEqWithData (a b : @& Expr md) (bData : UInt64)
    (hb : bData = b.data) : Bool :=
  match md with
  | .anon => withPtrEq a b (fun _ => exprEqWithDataSlow a b bData hb)
      (fun h => by subst h; exact (exprEqWithDataSlow_iff a a bData hb).mpr rfl)
  | .meta => withPtrEq a b (fun _ => exprEqWithDataSlow a b bData hb)
      (fun h => by subst h; exact (exprEqWithDataSlow_iff a a bData hb).mpr rfl)
  | .source => withPtrEq a b (fun _ => exprEqWithDataSlow a b bData hb)
      (fun h => by subst h; exact (exprEqWithDataSlow_iff a a bData hb).mpr rfl)

private theorem exprEqWithData_iff (a b : Expr md) (bData : UInt64) (hb : bData = b.data) :
    exprEqWithData a b bData hb = true ↔ a = b := by
  cases md <;> exact exprEqWithDataSlow_iff a b bData hb

/-- Match `k` against a 2-entry inline `FlatExprMap` without `Option` allocation:
returns `1` if `k1 = k`, `2` if `k2 = k`, `0` otherwise. Loads `k.data` once. -/
@[specialize md] def matchTwoExpr (k1 k2 k : @& Expr md) : UInt8 :=
  let kData := k.data
  if exprEqWithData k1 k kData rfl then 1
  else if exprEqWithData k2 k kData rfl then 2
  else 0

private theorem matchTwoExpr_eq_1 {k1 k2 k : Expr md} (h : matchTwoExpr k1 k2 k = 1) :
    k1 = k := by
  unfold matchTwoExpr at h; dsimp only at h
  by_cases h1 : exprEqWithData k1 k k.data rfl = true
  · exact (exprEqWithData_iff k1 k k.data rfl).mp h1
  · rw [ite_eq_right h1] at h
    by_cases h2 : exprEqWithData k2 k k.data rfl = true
    · rw [ite_eq_left h2] at h; exact absurd h (by decide)
    · rw [ite_eq_right h2] at h; exact absurd h (by decide)

private theorem matchTwoExpr_eq_2 {k1 k2 k : Expr md} (h : matchTwoExpr k1 k2 k = 2) :
    k2 = k := by
  unfold matchTwoExpr at h; dsimp only at h
  by_cases h1 : exprEqWithData k1 k k.data rfl = true
  · rw [ite_eq_left h1] at h; exact absurd h (by decide)
  · rw [ite_eq_right h1] at h
    by_cases h2 : exprEqWithData k2 k k.data rfl = true
    · exact (exprEqWithData_iff k2 k k.data rfl).mp h2
    · rw [ite_eq_right h2] at h; exact absurd h (by decide)

/-- 32-bit mixed hash tag from a preloaded `Expr.data` word (`< 2^32`).
`d >>> 32` is already the 32-bit `Expr.hash` (top 32 bits are `0`), so
`h ^^^ (h >>> 16)` mixes upper hash bits into the slot-index bits in 2 ops
with no dead `h >>> 32` shift and no mask needed. -/
@[inline] def flatExprTagOfData (d : UInt64) : UInt64 :=
  let h := d >>> 32
  h ^^^ (h >>> 16)

/-- 32-bit mixed hash tag for `FlatExprMap` (`< 2^32`). -/
@[inline] def flatExprTag (e : @& Expr md) : UInt64 :=
  flatExprTagOfData e.data

/-- Pack `(tag, idx)` into an unboxed scalar `Nat < 2^56` (`0` reserved for empty). -/
@[inline] def packExprSlot (tag : UInt64) (idx : Nat) : Nat :=
  ((tag <<< 24) ||| (idx.toUInt64 + 1)).toNat

/-- Unpack dense array index (`USize`) from a non-zero `slots` entry. -/
@[inline] def unpackSlotIdx (raw : Nat) : USize :=
  ((raw.toUInt64 &&& 0xFFFFFF) - 1).toUSize

private theorem uint64_shiftLeft_low_false (tag : UInt64) (s : UInt64)
    (hs : s.toNat < 64) (i : Nat) (hi : i < s.toNat) :
    (tag <<< s).toNat.testBit i = false := by
  have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
  have hsh : (tag <<< s).toNat = (tag.toNat <<< s.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, hmod]
  rw [hsh, Nat.testBit_mod_two_pow]
  have hi64 : i < 64 := Nat.lt_trans hi hs
  rw [decide_eq_true hi64, Bool.true_and, Nat.testBit_shiftLeft]
  have hnge : ¬ s.toNat ≤ i := Nat.not_le_of_lt hi
  simp [hnge]

private theorem uint64_pack_low24_eq (hi : UInt64) (idx : Nat)
    (hhi : ∀ i, i < 24 → hi.toNat.testBit i = false)
    (hidx : idx < 16777215) :
    ((hi ||| (idx.toUInt64 + 1)) &&& 0xFFFFFF) = (idx + 1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hsz64 : UInt64.size = 2 ^ 64 := rfl
  have hidxLt : idx < UInt64.size := by rw [hsz64]; omega
  have hidx1Lt : idx + 1 < UInt64.size := by rw [hsz64]; omega
  have hadd : (idx.toUInt64 + 1).toNat = idx + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one,
      Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidx1Lt]
  have hrhs : ((idx + 1).toUInt64).toNat = idx + 1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hidx1Lt]
  rw [UInt64.toNat_and, UInt64.toNat_or, hadd, hrhs, Nat.testBit_and, Nat.testBit_or]
  have hpow : (0xFFFFFF : UInt64).toNat = 2 ^ 24 - 1 := by decide
  by_cases hi24 : i < 24
  · have hmask : (0xFFFFFF : UInt64).toNat.testBit i = true := by
      rw [hpow, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi24
    rw [hhi i hi24, hmask]; simp
  · have hmask : (0xFFFFFF : UInt64).toNat.testBit i = false := by
      rw [hpow, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi24
    have hlt : idx + 1 < 2 ^ i := by
      have h24 : 2 ^ 24 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h24v : 2 ^ 24 = 16777216 := by decide
      omega
    rw [hmask, Nat.testBit_lt_two_pow hlt]; simp

private theorem unpackSlotIdx_of_low24 (u : UInt64) (idx : Nat)
    (hidx : idx < 16777215)
    (hlow : (u &&& 0xFFFFFF) = (idx + 1).toUInt64) :
    unpackSlotIdx u.toNat = idx.toUSize ∧ (unpackSlotIdx u.toNat).toNat = idx := by
  unfold unpackSlotIdx
  have hof : u.toNat.toUInt64 = u := UInt64.ofNat_toNat
  rw [hof, hlow]
  have hsz64 : UInt64.size = 2 ^ 64 := rfl
  have hidx1Lt : idx + 1 < UInt64.size := by rw [hsz64]; omega
  have hle1 : (1 : UInt64) ≤ (idx + 1).toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hidx1Lt]
    omega
  have hsub : ((idx + 1).toUInt64 - 1).toNat = idx := by
    rw [UInt64.toNat_sub_of_le _ _ hle1, UInt64.toNat_ofNat', UInt64.toNat_one,
      Nat.mod_eq_of_lt hidx1Lt]
    omega
  have hltU : idx < USize.size := Nat.lt_trans (by omega : idx < 16777216) flat_maxIdx_lt_usize
  have htoNat : (((idx + 1).toUInt64 - 1).toUSize).toNat = idx := by
    rw [UInt64.toUSize, USize.toNat_ofNat', hsub, Nat.mod_eq_of_lt hltU]
  refine ⟨USize.toNat_inj.mp (by rw [htoNat, USize.toNat_ofNat', Nat.mod_eq_of_lt hltU]), htoNat⟩

theorem unpackSlotIdx_packExpr (tag : UInt64) {idx : Nat} (hidx : idx < 16777215) :
    (unpackSlotIdx (packExprSlot tag idx)).toNat = idx := by
  unfold packExprSlot
  have hhi : ∀ i, i < 24 → (tag <<< 24).toNat.testBit i = false := fun i hi =>
    uint64_shiftLeft_low_false tag 24 (by decide) i (by simpa using hi)
  exact (unpackSlotIdx_of_low24 _ idx hidx (uint64_pack_low24_eq _ idx hhi hidx)).2

private theorem uset_nat_cases (a : Array Nat) (pos : USize) (hpos : pos.toNat < a.size)
    (v : Nat) (j : Nat) (hj : j < (a.uset pos v hpos).size) :
    (j = pos.toNat ∧ (a.uset pos v hpos)[j]'hj = v) ∨
    (∃ hj0 : j < a.size, (a.uset pos v hpos)[j]'hj = a[j]'hj0) := by
  by_cases hjs : j = pos.toNat
  · exact Or.inl ⟨hjs, by subst hjs; simp [Array.uset]⟩
  · have hj0 : j < a.size := by simp [Array.uset] at hj; exact hj
    exact Or.inr ⟨hj0, by simp [Array.uset, Array.getElem_set, ite_eq_right (Ne.symm hjs)]⟩

/-- Shared empty-slot probe for rehashing scalar `slots : Array Nat`. -/
def findEmptySlotNat (slots : @& Array Nat)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then mask + 1
  else if slots.uget slot hslot = 0 then slot
  else
    let next := (slot + 1) &&& mask
    have hnext : next.toNat < slots.size := by
      dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
    findEmptySlotNat slots hpow hlt mask hmask next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  rw [flat_usize_toNat_sub_one hf]
  have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
  omega

/-- Shared unboxed-`USize` slot-only rehash loop for both `FlatExprMap` (`shift := 24`)
and `FlatDefeqMap` (`shift := 25`): never touches `keys`/`vals`/`keysA`/`keysB`, checks
probe-0 inline before `findEmptySlotNat`, and bounds-checks `pos ≤ newMask` in registers. -/
def rehashSlotsLoop (shift : UInt64) (oldSlots : @& Array Nat) (oldCap : USize)
    (holdCap : oldCap.toNat = oldSlots.size)
    (newCap : Nat) (hpow : ∃ k, newCap = 2 ^ k) (hlt : newCap < USize.size)
    (newMask : USize) (hmask : newMask = (newCap - 1).toUSize)
    (idx : USize) (dst : Array Nat) (hdst : dst.size = newCap) :
    { a : Array Nat // a.size = newCap } :=
  if hi : idx < oldCap then
    have hltO : idx.toNat < oldSlots.size := by
      have := USize.lt_iff_toNat_lt.mp hi; omega
    have hinc : (idx + 1).toNat = idx.toNat + 1 := flat_usize_add_one_toNat hi
    let raw := oldSlots.uget idx hltO
    if raw = 0 then
      rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst hdst
    else
      let tag := raw.toUInt64 >>> shift
      let slot := tag.toUSize &&& newMask
      have hpowD : ∃ k, dst.size = 2 ^ k := hdst.symm ▸ hpow
      have hltD : dst.size < USize.size := hdst.symm ▸ hlt
      have hmaskD : newMask = (dst.size - 1).toUSize := by rw [hdst]; exact hmask
      have hslot : slot.toNat < dst.size := by
        dsimp only [slot]; rw [hmaskD]; exact flat_usize_land_mask_lt hpowD hltD _
      if dst.uget slot hslot = 0 then
        let dst' := dst.uset slot raw hslot
        rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst'
          (by simp [dst', hdst])
      else
        let next := (slot + 1) &&& newMask
        have hnext : next.toNat < dst.size := by
          dsimp only [next]; rw [hmaskD]; exact flat_usize_land_mask_lt hpowD hltD _
        let pos := findEmptySlotNat dst hpowD hltD newMask hmaskD next hnext newMask
        if hpos : pos ≤ newMask then
          have hposLt : pos.toNat < dst.size := by
            have hle := USize.le_iff_toNat_le.mp hpos
            obtain ⟨k, hk⟩ := hpow
            have h2pos := Nat.two_pow_pos k
            have hm : newMask.toNat = newCap - 1 := by
              rw [hmask, USize.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt)]
            omega
          let dst' := dst.uset pos raw hposLt
          rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst'
            (by simp [dst', hdst])
        else
          rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst hdst
  else
    ⟨dst, hdst⟩
termination_by oldCap.toNat - idx.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp hi; omega)

def rehashSlotsMemP (oldSlots : Array Nat) {newCap : Nat}
    (res : { a : Array Nat // a.size = newCap }) : Prop :=
  ∀ (j : Nat) (hj : j < res.1.size), res.1[j]'hj ≠ 0 →
    ∃ (j₀ : Nat) (hj₀ : j₀ < oldSlots.size), oldSlots[j₀]'hj₀ = res.1[j]'hj

theorem rehashSlotsLoop_mem (shift : UInt64) (oldSlots : Array Nat) (oldCap : USize)
    (holdCap : oldCap.toNat = oldSlots.size)
    (newCap : Nat) (hpow : ∃ k, newCap = 2 ^ k) (hlt : newCap < USize.size)
    (newMask : USize) (hmask : newMask = (newCap - 1).toUSize)
    (idx : USize) (dst : Array Nat) (hdst : dst.size = newCap)
    (hprev : rehashSlotsMemP oldSlots ⟨dst, hdst⟩) :
    rehashSlotsMemP oldSlots
      (rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask idx dst hdst) := by
  unfold rehashSlotsLoop
  by_cases hi : idx < oldCap
  · have hltO : idx.toNat < oldSlots.size := by
      have := USize.lt_iff_toNat_lt.mp hi; omega
    have hinc : (idx + 1).toNat = idx.toNat + 1 := flat_usize_add_one_toNat hi
    rw [dite_eq_left hi]; dsimp only
    by_cases hz : oldSlots.uget idx hltO = 0
    · rw [ite_eq_left hz]
      exact rehashSlotsLoop_mem shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst hdst hprev
    · rw [ite_eq_right hz]
      split
      · refine rehashSlotsLoop_mem shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) _ _ ?_
        intro j hj hnz
        rcases uset_nat_cases dst _ _ (oldSlots.uget idx hltO) j hj with ⟨_, hval⟩ | ⟨hj0, hval⟩
        · exact ⟨idx.toNat, hltO, by simpa [Array.uget] using hval.symm⟩
        · rw [hval] at hnz ⊢
          exact hprev j hj0 hnz
      · split
        · refine rehashSlotsLoop_mem shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) _ _ ?_
          intro j hj hnz
          rcases uset_nat_cases dst _ _ (oldSlots.uget idx hltO) j hj with ⟨_, hval⟩ | ⟨hj0, hval⟩
          · exact ⟨idx.toNat, hltO, by simpa [Array.uget] using hval.symm⟩
          · rw [hval] at hnz ⊢
            exact hprev j hj0 hnz
        · exact rehashSlotsLoop_mem shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask (idx + 1) dst hdst hprev
  · rw [dite_eq_right hi]; exact hprev
termination_by oldCap.toNat - idx.toNat
decreasing_by
  all_goals (have := USize.lt_iff_toNat_lt.mp hi; omega)

theorem rehashSlotsLoop_preserves_idx (shift : UInt64) (oldSlots : Array Nat) (oldCap : USize)
    (holdCap : oldCap.toNat = oldSlots.size)
    (newCap : Nat) (hpow : ∃ k, newCap = 2 ^ k) (hlt : newCap < USize.size)
    (newMask : USize) (hmask : newMask = (newCap - 1).toUSize)
    {n : Nat}
    (hIdx : ∀ (j : Nat) (hj : j < oldSlots.size), oldSlots[j]'hj ≠ 0 →
      (unpackSlotIdx (oldSlots[j]'hj)).toNat < n) :
    let res := rehashSlotsLoop shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask 0
      (Array.replicate newCap 0) Array.size_replicate
    ∀ (j : Nat) (hj : j < res.1.size), res.1[j]'hj ≠ 0 →
      (unpackSlotIdx (res.1[j]'hj)).toNat < n := by
  intro res j hj hnz
  have hinit : rehashSlotsMemP oldSlots ⟨Array.replicate newCap 0, Array.size_replicate⟩ := by
    intro i hi hiz; simp only [Array.getElem_replicate] at hiz; exact absurd rfl hiz
  obtain ⟨j₀, hj₀, heq⟩ :=
    rehashSlotsLoop_mem shift oldSlots oldCap holdCap newCap hpow hlt newMask hmask 0
      (Array.replicate newCap 0) Array.size_replicate hinit j hj hnz
  rw [← heq]
  exact hIdx j₀ hj₀ (heq ▸ hnz)

/-- Linear-probing `USize` index lookup in `FlatExprMap.table` (`0` = miss,
`idx + 1` = hit at `keys[idx] = k`). Reuses preloaded `kData = k.data` so the
probe loop never executes a second 8-way `Expr` tag switch on `k`, and returns
an unboxed `USize` (zero `Option.some` allocation). -/
@[specialize md] def probeExprIdx (slots : @& Array Nat) (keys : @& Array (Expr md))
    (hCap : keys.size < 16777216)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keys.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (k : @& Expr md) (kData : UInt64) (hkData : kData = k.data) (tag : UInt64)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) :
    { r : USize // r ≠ 0 → ∃ h : (r - 1).toNat < keys.size, keys[(r - 1).toNat]'h = k } :=
  if hf : fuel = 0 then ⟨0, fun h => absurd rfl h⟩
  else
    let raw := slots.uget slot hslot
    if hraw : raw = 0 then ⟨0, fun h => absurd rfl h⟩
    else
      if (raw.toUInt64 >>> 24) == tag then
        let idx := unpackSlotIdx raw
        have hidx : idx.toNat < keys.size := hIdx slot.toNat hslot hraw
        if hEq : exprEqWithData (keys.uget idx hidx) k kData hkData then
          ⟨idx + 1, fun _ => by
            have hlt16 : idx.toNat < 16777216 := Nat.lt_trans hidx hCap
            have hsub : ((idx + 1) - 1).toNat = idx.toNat := flat_usize_add_one_sub_one hlt16
            refine ⟨hsub.symm ▸ hidx, ?_⟩
            have hkeq : keys[idx.toNat]'hidx = k := (exprEqWithData_iff _ _ _ _).mp hEq
            simpa [hsub] using hkeq⟩
        else
          let next := (slot + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
          probeExprIdx slots keys hCap hIdx hpow hlt mask hmask k kData hkData tag next hnext (fuel - 1)
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        probeExprIdx slots keys hCap hIdx hpow hlt mask hmask k kData hkData tag next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    rw [flat_usize_toNat_sub_one hf]
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    omega

/-- Register-friendly 4-argument `.table` probe entry with probe 0 unrolled
(zero `fuel == 0` check on the common probe-0 path, loads `k.data` once,
zero `Option.some` allocation). -/
@[specialize md] def probeExprTable (slots : @& Array Nat) (keys : @& Array (Expr md))
    (hCap : keys.size < 16777216)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keys.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (k : @& Expr md) :
    { r : USize // r ≠ 0 → ∃ h : (r - 1).toNat < keys.size, keys[(r - 1).toNat]'h = k } :=
  let kData := k.data
  let tag := flatExprTagOfData kData
  let slot := tag.toUSize &&& mask
  have hslot : slot.toNat < slots.size := by
    dsimp only [slot]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
  let raw := slots.uget slot hslot
  if hraw : raw = 0 then ⟨0, fun h => absurd rfl h⟩
  else
    if (raw.toUInt64 >>> 24) == tag then
      let idx := unpackSlotIdx raw
      have hidx : idx.toNat < keys.size := hIdx slot.toNat hslot hraw
      if hEq : exprEqWithData (keys.uget idx hidx) k kData rfl then
        ⟨idx + 1, fun _ => by
          have hlt16 : idx.toNat < 16777216 := Nat.lt_trans hidx hCap
          have hsub : ((idx + 1) - 1).toNat = idx.toNat := flat_usize_add_one_sub_one hlt16
          refine ⟨hsub.symm ▸ hidx, ?_⟩
          have hkeq : keys[idx.toNat]'hidx = k := (exprEqWithData_iff _ _ _ _).mp hEq
          simpa [hsub] using hkeq⟩
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        probeExprIdx slots keys hCap hIdx hpow hlt mask hmask k kData rfl tag next hnext mask
    else
      let next := (slot + 1) &&& mask
      have hnext : next.toNat < slots.size := by
        dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
      probeExprIdx slots keys hCap hIdx hpow hlt mask hmask k kData rfl tag next hnext mask

/-- Find empty or matching slot for insertion into `FlatExprMap.table`. -/
@[specialize md] def findExprSlot (slots : @& Array Nat) (keys : @& Array (Expr md))
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keys.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (k : @& Expr md) (kData : UInt64) (hkData : kData = k.data) (tag : UInt64)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then mask + 1
  else
    let raw := slots.uget slot hslot
    if hraw : raw = 0 then slot
    else
      if (raw.toUInt64 >>> 24) == tag then
        let idx := unpackSlotIdx raw
        have hidx : idx.toNat < keys.size := hIdx slot.toNat hslot hraw
        if exprEqWithData (keys.uget idx hidx) k kData hkData then slot
        else
          let next := (slot + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
          findExprSlot slots keys hIdx hpow hlt mask hmask k kData hkData tag next hnext (fuel - 1)
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        findExprSlot slots keys hIdx hpow hlt mask hmask k kData hkData tag next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    rw [flat_usize_toNat_sub_one hf]
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    omega

private theorem findExprSlot_match (slots : Array Nat) (keys : Array (Expr md))
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keys.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (k : Expr md) (kData : UInt64) (hkData : kData = k.data) (tag : UInt64) :
    ∀ (fuelN : Nat) (fuel slot res : USize) (hslot : slot.toNat < slots.size),
      fuel.toNat = fuelN →
      findExprSlot slots keys hIdx hpow hlt mask hmask k kData hkData tag slot hslot fuel = res →
      ∀ (hsLt : res.toNat < slots.size) (hnz : slots[res.toNat]'hsLt ≠ 0),
        keys[(unpackSlotIdx (slots[res.toNat]'hsLt)).toNat]'(hIdx res.toNat hsLt hnz) = k
  | 0, fuel, slot, res, hslot, hfn, hres => by
    have hf0 : fuel = 0 := USize.toNat_inj.mp hfn
    unfold findExprSlot at hres; rw [dite_eq_left hf0] at hres
    subst hres; intro hsLt _
    rw [flat_mask_add_one_toNat hpow hlt hmask] at hsLt
    exact absurd hsLt (Nat.lt_irrefl _)
  | fuelN + 1, fuel, slot, res, hslot, hfn, hres => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    have hpred : (fuel - 1).toNat = fuelN := by rw [flat_usize_toNat_sub_one hfne, hfn]; omega
    unfold findExprSlot at hres; rw [dite_eq_right hfne] at hres; dsimp only at hres
    by_cases hraw : slots[slot.toNat]'hslot = 0
    · simp only [Array.uget, dite_eq_left hraw] at hres
      subst hres; intro _ hnz; exact absurd hraw hnz
    · simp only [Array.uget, dite_eq_right hraw] at hres
      by_cases htag : ((slots[slot.toNat]'hslot).toUInt64 >>> 24 == tag) = true
      · simp only [htag, ↓reduceIte] at hres
        by_cases hkeq : exprEqWithData (keys[(unpackSlotIdx (slots[slot.toNat]'hslot)).toNat]'(hIdx slot.toNat hslot hraw)) k kData hkData = true
        · simp only [hkeq, ↓reduceIte] at hres
          subst hres; intro _ _; exact (exprEqWithData_iff _ _ _ _).mp hkeq
        · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hres
          exact findExprSlot_match slots keys hIdx hpow hlt mask hmask k kData hkData tag fuelN (fuel - 1) _ res _ hpred hres
      · simp only [htag, Bool.false_eq_true, ↓reduceIte] at hres
        exact findExprSlot_match slots keys hIdx hpow hlt mask hmask k kData hkData tag fuelN (fuel - 1) _ res _ hpred hres

/-- Structural invariant for `FlatExprMap.table`. -/
def FlatExprTableInv (slots : Array Nat) (keys vals : Array (Expr md)) (mask : USize) : Prop :=
  vals.size = keys.size ∧
  (∃ k, slots.size = 2 ^ k) ∧
  slots.size < USize.size ∧
  mask = (slots.size - 1).toUSize ∧
  keys.size < 16777216 ∧
  (∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
    (unpackSlotIdx (slots[j]'hj)).toNat < keys.size)

/-- Small-size inline + dense indexed open-addressed hash map `Expr md → Expr md`
with zero allocation on 0/1/2-entry caches, scalar-only `slots`, and dense `keys`/`vals`. -/
inductive FlatExprMap (md : Mode) where
  | empty
  | one (k v : Expr md)
  | two (k1 v1 k2 v2 : Expr md)
  | table
      (slots : Array Nat)
      (keys  : Array (Expr md))
      (vals  : Array (Expr md))
      (mask  : USize)
      (hSz   : FlatExprTableInv slots keys vals mask)

namespace FlatExprMap

instance : EmptyCollection (FlatExprMap md) := ⟨.empty⟩
instance : Inhabited (FlatExprMap md) := ⟨.empty⟩

@[inline] def size : (@& FlatExprMap md) → Nat
  | .empty => 0
  | .one _ _ => 1
  | .two _ _ _ _ => 2
  | .table _ keys _ _ _ => keys.size

@[inline] def isEmpty : (@& FlatExprMap md) → Bool
  | .empty => true
  | _ => false

/-- Borrowed lookup in `FlatExprMap`. When inlined into `CoreC`, `.empty`/`.one`/`.two`
avoid all hashing and array loads, and `.table` fuses `probeExprTable`'s unboxed `USize`
index with `vals.uget` (zero `Option.some` allocation on hits). -/
@[inline, specialize md] def get? (m : @& FlatExprMap md) (k : @& Expr md) : Option (Expr md) :=
  match m with
  | .empty => none
  | .one k1 v1 =>
    if exprEqPtrFast k1 k then some v1 else none
  | .two k1 v1 k2 v2 =>
    match matchTwoExpr k1 k2 k with
    | 1 => some v1
    | 2 => some v2
    | _ => none
  | .table slots keys vals mask hSz =>
    let r := probeExprTable slots keys hSz.2.2.2.2.1 hSz.2.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 k
    if hr : r.1 = 0 then none
    else some (vals.uget (r.1 - 1) (hSz.1.symm ▸ (r.2 hr).1))

instance : GetElem? (FlatExprMap md) (Expr md) (Expr md) (fun _ _ => True) where
  getElem m k _ := (m.get? k).getD k
  getElem? m k := m.get? k

/-- Zero-allocation `Bool` membership test in `FlatExprMap`. -/
@[inline, specialize md] def contains (m : @& FlatExprMap md) (k : @& Expr md) : Bool :=
  match m with
  | .empty => false
  | .one k1 _ => exprEqPtrFast k1 k
  | .two k1 _ k2 _ => matchTwoExpr k1 k2 k != 0
  | .table slots keys _ mask hSz =>
    (probeExprTable slots keys hSz.2.2.2.2.1 hSz.2.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 k).1 != 0

/-- Promote a 2-entry `FlatExprMap` + new distinct `(k, v)` to a 32-slot `.table`
with fresh RC=1 `slots` (`mkZeroSlotsWith3`, zero closed-term copy) and `mkFlatArr3`
(capacity 16) for `keys`/`vals`, eliminating the 16→32 rehash on medium caches. -/
@[noinline, specialize md] def promoteTwo (k1 v1 k2 v2 k v : Expr md) (kData : UInt64) : FlatExprMap md :=
  let t1 := flatExprTag k1
  let t2 := flatExprTag k2
  let t3 := flatExprTagOfData kData
  have hpow32 : ∃ n, 32 = 2 ^ n := ⟨5, by decide⟩
  let s0 : USize := t1.toUSize &&& (31 : USize)
  have hs0 : s0.toNat < 32 := flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  let s1Raw : USize := t2.toUSize &&& (31 : USize)
  let s1 : USize := if s1Raw == s0 then (s1Raw + 1) &&& (31 : USize) else s1Raw
  have hs1 : s1.toNat < 32 := by
    dsimp only [s1]
    split <;> exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  let s2Raw : USize := t3.toUSize &&& (31 : USize)
  let s2a : USize := if s2Raw == s0 || s2Raw == s1 then (s2Raw + 1) &&& (31 : USize) else s2Raw
  let s2 : USize := if s2a == s0 || s2a == s1 then (s2a + 1) &&& (31 : USize) else s2a
  have hs2a : s2a.toNat < 32 := by
    dsimp only [s2a]
    split <;> exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  have hs2 : s2.toNat < 32 := by
    dsimp only [s2]
    split
    · exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
    · exact hs2a
  let ⟨slots3, hsz3, hmem3⟩ := mkZeroSlotsWith3 32
    s0 hs0 (packExprSlot t1 0) s1 hs1 (packExprSlot t2 1) s2 hs2 (packExprSlot t3 2)
  let ks := mkFlatArr3 k1 k2 k
  let vs := mkFlatArr3 v1 v2 v
  .table slots3 ks vs 31
    ⟨by simp [ks, vs, mkFlatArr3_size],
     ⟨5, by simp [hsz3]⟩,
     by simp [hsz3, flat_cap32_lt_usize],
     by simp [hsz3]; rfl,
     by simp [ks, mkFlatArr3_size],
     fun j hj hnz => by
       rcases hmem3 j hj hnz with hv2 | hv1 | hv0
       · rw [hv2, unpackSlotIdx_packExpr t3 (by decide)]; simp [ks, mkFlatArr3_size]
       · rw [hv1, unpackSlotIdx_packExpr t2 (by decide)]; simp [ks, mkFlatArr3_size]
       · rw [hv0, unpackSlotIdx_packExpr t1 (by decide)]; simp [ks, mkFlatArr3_size]⟩

/-- Shared non-empty slot-insert helper for `FlatExprMap.insert`. -/
@[inline, specialize md] def insertIntoSlots
    (slots : Array Nat) (ks vs : Array (Expr md)) (mask : USize)
    (hkv : vs.size = ks.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hmask : mask = (slots.size - 1).toUSize)
    (hCap : ks.size < 16777216)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < ks.size)
    (k v : Expr md) (kData : UInt64) (hkData : kData = k.data) (tag : UInt64) : FlatExprMap md :=
  let slot := tag.toUSize &&& mask
  have hslot : slot.toNat < slots.size := by
    dsimp only [slot]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
  let s := findExprSlot slots ks hIdx hpow hlt mask hmask k kData hkData tag slot hslot (mask + 1)
  if hsLt : s.toNat < slots.size then
    let raw := slots.uget s hsLt
    if hraw : raw = 0 then
      if hcap : ks.size < 16777215 then
        let idx := ks.size
        let slots' := slots.uset s (packExprSlot tag idx) hsLt
        let ks' := ks.push k
        let vs' := vs.push v
        .table slots' ks' vs' mask
          ⟨by simp [ks', vs', hkv],
           by simp [slots', hpow],
           by simp [slots', hlt],
           by simp [slots', hmask],
           by simp [ks']; omega,
           fun j hj hnz => by
             by_cases hjs : j = s.toNat
             · subst hjs
               have hval : slots'[s.toNat]'hj = packExprSlot tag idx := by
                 simp [slots']
               rw [hval, unpackSlotIdx_packExpr tag hcap]
               simp [ks']
             · have hj0 : j < slots.size := by simp [slots'] at hj; exact hj
               have hval : slots'[j]'hj = slots[j]'hj0 := by
                 simp [slots', Array.getElem_set, ite_eq_right (Ne.symm hjs)]
               rw [hval] at hnz ⊢
               have hlt0 := hIdx j hj0 hnz
               simp [ks']; omega⟩
      else
        .table slots ks vs mask ⟨hkv, hpow, hlt, hmask, hCap, hIdx⟩
    else
      let idx := unpackSlotIdx raw
      have hidx : idx.toNat < ks.size := hIdx s.toNat hsLt hraw
      let vs' := vs.uset idx v (hkv.symm ▸ hidx)
      .table slots ks vs' mask ⟨by simp [vs', hkv], hpow, hlt, hmask, hCap, hIdx⟩
  else
    .table slots ks vs mask ⟨hkv, hpow, hlt, hmask, hCap, hIdx⟩

/-- Outlined cold growth path of `FlatExprMap.insert`: doubles scalar `slots` in place
without touching `keys`/`vals`, keeping the hot `insert` path compact in L1i cache. -/
@[noinline, specialize md] def growAndInsert
    (slots : Array Nat) (ks vs : Array (Expr md)) (mask : USize)
    (hSz : FlatExprTableInv slots ks vs mask)
    (hgrow : slots.size * 2 < USize.size)
    (k v : Expr md) (kData : UInt64) (hkData : kData = k.data) (tag : UInt64) : FlatExprMap md :=
  let newCap := slots.size * 2
  have hpow2 : ∃ n, newCap = 2 ^ n := by
    obtain ⟨n, hn⟩ := hSz.2.1
    exact ⟨n + 1, by dsimp only [newCap]; rw [hn, Nat.pow_succ]⟩
  let oldCap := mask + 1
  have holdCap : oldCap.toNat = slots.size :=
    flat_mask_add_one_toNat hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
  let newMask := (newCap - 1).toUSize
  let rehashed := rehashSlotsLoop 24 slots oldCap holdCap newCap hpow2 hgrow newMask rfl 0
    (Array.replicate newCap 0) Array.size_replicate
  have hIdxN : ∀ (j : Nat) (hj : j < rehashed.1.size), rehashed.1[j]'hj ≠ 0 →
      (unpackSlotIdx (rehashed.1[j]'hj)).toNat < ks.size :=
    rehashSlotsLoop_preserves_idx 24 slots oldCap holdCap newCap hpow2 hgrow newMask rfl hSz.2.2.2.2.2
  insertIntoSlots rehashed.1 ks vs newMask hSz.1
    (rehashed.2.symm ▸ hpow2) (rehashed.2.symm ▸ hgrow)
    (by rw [rehashed.2]) hSz.2.2.2.2.1 hIdxN k v kData hkData tag

/-- In-place insert into `FlatExprMap`: keeps 1- and 2-entry maps inline with zero
array allocation, promotes `.two → .table` with 32 slots and `Array.emptyWithCapacity 16`,
grows `slots` 2× via `@[noinline] growAndInsert` at 50% load without touching `keys`/`vals`,
and updates `vals` in place on key overwrite. -/
@[specialize md] def insert (m : FlatExprMap md) (k v : Expr md) : FlatExprMap md :=
  match m with
  | .empty => .one k v
  | .one k1 v1 =>
    if exprEqPtrFast k1 k then .one k1 v
    else .two k1 v1 k v
  | .two k1 v1 k2 v2 =>
    let kData := k.data
    if exprEqWithData k1 k kData rfl then .two k1 v k2 v2
    else if exprEqWithData k2 k kData rfl then .two k1 v1 k2 v
    else promoteTwo k1 v1 k2 v2 k v kData
  | .table slots ks vs mask hSz =>
    let kData := k.data
    let tag := flatExprTagOfData kData
    if hgrow : 2 * (ks.size + 1) ≥ slots.size ∧ slots.size * 2 < USize.size then
      growAndInsert slots ks vs mask hSz hgrow.2 k v kData rfl tag
    else
      insertIntoSlots slots ks vs mask hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2.1 hSz.2.2.2.2.2 k v kData rfl tag

/-- Dense membership in `FlatExprMap` (soundness interface for `CSOK`/`StateClosed`). -/
def Mem : FlatExprMap md → Expr md → Expr md → Prop
  | .empty, _, _ => False
  | .one k1 v1, k, v => k1 = k ∧ v1 = v
  | .two k1 v1 k2 v2, k, v => (k1 = k ∧ v1 = v) ∨ (k2 = k ∧ v2 = v)
  | .table _ keys vals _ hSz, k, v =>
    ∃ (i : Nat) (hi : i < keys.size),
      keys[i]'hi = k ∧ vals[i]'(hSz.1 ▸ hi) = v

theorem not_mem_empty {k v : Expr md} : ¬ ({} : FlatExprMap md).Mem k v := id

@[simp] theorem mem_empty_iff (k v : Expr md) : (∅ : FlatExprMap md).Mem k v ↔ False := Iff.rfl

@[simp] theorem mem_empty_iff' (k v : Expr md) : (FlatExprMap.empty : FlatExprMap md).Mem k v ↔ False := Iff.rfl

@[simp] theorem getElem?_empty (k : Expr md) : (∅ : FlatExprMap md)[k]? = none := rfl

@[simp] theorem getElem?_empty' (k : Expr md) : (FlatExprMap.empty : FlatExprMap md)[k]? = none := rfl

theorem mem_of_get? {m : FlatExprMap md} {k v : Expr md} (h : m[k]? = some v) : m.Mem k v := by
  change m.get? k = some v at h
  cases m with
  | empty => exact nomatch h
  | one k1 v1 =>
    unfold get? at h; dsimp only at h
    by_cases heq : exprEqPtrFast k1 k = true
    · rw [ite_eq_left heq] at h; injection h with hv
      exact ⟨(exprEqPtrFast_iff k1 k).mp heq, hv⟩
    · rw [ite_eq_right heq] at h; exact nomatch h
  | two k1 v1 k2 v2 =>
    unfold get? at h; dsimp only at h
    split at h
    · rename_i hm; injection h with hv; exact Or.inl ⟨matchTwoExpr_eq_1 hm, hv⟩
    · rename_i hm; injection h with hv; exact Or.inr ⟨matchTwoExpr_eq_2 hm, hv⟩
    · exact nomatch h
  | table slots keys vals mask hSz =>
    unfold get? at h; dsimp only at h
    split at h
    · exact nomatch h
    · rename_i hr
      injection h with hv
      exact ⟨_, (probeExprTable slots keys hSz.2.2.2.2.1 hSz.2.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 k |>.2 hr).1,
        (probeExprTable slots keys hSz.2.2.2.2.1 hSz.2.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 k |>.2 hr).2, hv⟩

private theorem insertIntoSlots_mem
    (slots : Array Nat) (ks vs : Array (Expr md)) (mask : USize)
    (hkv : vs.size = ks.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hmask : mask = (slots.size - 1).toUSize)
    (hCap : ks.size < 16777216)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < ks.size)
    {k v x y : Expr md} (kData : UInt64) (hkData : kData = k.data) (tag : UInt64)
    (h : (insertIntoSlots slots ks vs mask hkv hpow hlt hmask hCap hIdx k v kData hkData tag).Mem x y) :
    (x = k ∧ y = v) ∨ ∃ (i : Nat) (hi : i < ks.size), ks[i]'hi = x ∧ vs[i]'(hkv ▸ hi) = y := by
  unfold insertIntoSlots at h
  dsimp only at h
  split at h
  · rename_i hsLt
    split at h
    · rename_i hraw
      split at h
      · rename_i hcap
        obtain ⟨i, hi, hkx, hvy⟩ := h
        rw [Array.size_push] at hi
        by_cases his : i < ks.size
        · rw [Array.getElem_push_lt his] at hkx
          rw [Array.getElem_push_lt (hkv ▸ his)] at hvy
          exact Or.inr ⟨i, his, hkx, hvy⟩
        · have hieq : i = ks.size := by omega
          subst hieq
          simp only [Array.getElem_push_eq] at hkx
          have hvy' : (vs.push v)[vs.size] = y := by simpa [hkv] using hvy
          rw [Array.getElem_push_eq] at hvy'
          exact Or.inl ⟨hkx.symm, hvy'.symm⟩
      · exact Or.inr h
    · rename_i hraw
      have hkeq := findExprSlot_match slots ks hIdx hpow hlt mask hmask k kData hkData tag
        (mask + 1).toNat (mask + 1) _ _ _ rfl rfl hsLt hraw
      obtain ⟨i, hi, hkx, hvy⟩ := h
      by_cases hidx : i = (unpackSlotIdx (slots[(findExprSlot slots ks hIdx hpow hlt mask hmask k kData hkData tag
          (tag.toUSize &&& mask) (by rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _)
          (mask + 1)).toNat]'hsLt)).toNat
      · subst hidx
        simp only [Array.uset, Array.uget, Array.getElem_set, ↓reduceIte] at hvy
        rw [hkeq] at hkx
        exact Or.inl ⟨hkx.symm, hvy.symm⟩
      · simp only [Array.uset, Array.uget, Array.getElem_set, ite_eq_right (Ne.symm hidx)] at hvy
        exact Or.inr ⟨i, hi, hkx, hvy⟩
  · exact Or.inr h

theorem mem_insert {m : FlatExprMap md} {k v x y : Expr md}
    (h : (m.insert k v).Mem x y) : (x = k ∧ y = v) ∨ m.Mem x y := by
  cases m with
  | empty =>
    exact Or.inl ⟨h.1.symm, h.2.symm⟩
  | one k1 v1 =>
    unfold insert at h; dsimp only at h
    by_cases heq : exprEqPtrFast k1 k = true
    · rw [ite_eq_left heq] at h
      have hk1 : k1 = k := (exprEqPtrFast_iff k1 k).mp heq
      exact Or.inl ⟨(hk1.symm.trans h.1).symm, h.2.symm⟩
    · rw [ite_eq_right heq] at h
      rcases h with h1 | h2
      · exact Or.inr h1
      · exact Or.inl ⟨h2.1.symm, h2.2.symm⟩
  | two k1 v1 k2 v2 =>
    unfold insert at h; dsimp only at h
    by_cases h1 : exprEqWithData k1 k k.data rfl = true
    · rw [ite_eq_left h1] at h
      have hk1 : k1 = k := (exprEqWithData_iff k1 k k.data rfl).mp h1
      rcases h with ha | hb
      · exact Or.inl ⟨(hk1.symm.trans ha.1).symm, ha.2.symm⟩
      · exact Or.inr (Or.inr hb)
    · rw [ite_eq_right h1] at h
      by_cases h2 : exprEqWithData k2 k k.data rfl = true
      · rw [ite_eq_left h2] at h
        have hk2 : k2 = k := (exprEqWithData_iff k2 k k.data rfl).mp h2
        rcases h with ha | hb
        · exact Or.inr (Or.inl ha)
        · exact Or.inl ⟨(hk2.symm.trans hb.1).symm, hb.2.symm⟩
      · rw [ite_eq_right h2] at h
        unfold promoteTwo at h
        obtain ⟨i, hi, hkx, hvy⟩ := h
        rw [mkFlatArr3_size] at hi
        match i with
        | 0 =>
          rw [mkFlatArr3_getElem_0] at hkx hvy
          exact Or.inr (Or.inl ⟨hkx, hvy⟩)
        | 1 =>
          rw [mkFlatArr3_getElem_1] at hkx hvy
          exact Or.inr (Or.inr ⟨hkx, hvy⟩)
        | 2 =>
          rw [mkFlatArr3_getElem_2] at hkx hvy
          exact Or.inl ⟨hkx.symm, hvy.symm⟩
        | _ + 3 => omega
  | table slots ks vs mask hSz =>
    unfold insert at h; dsimp only at h
    by_cases hgrow : 2 * (ks.size + 1) ≥ slots.size ∧ slots.size * 2 < USize.size
    · rw [dite_eq_left hgrow] at h
      unfold growAndInsert at h
      exact insertIntoSlots_mem _ ks vs _ hSz.1 _ _ _ hSz.2.2.2.2.1 _ k.data rfl (flatExprTagOfData k.data) h
    · rw [dite_eq_right hgrow] at h
      exact insertIntoSlots_mem slots ks vs mask hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2.1 hSz.2.2.2.2.2 k.data rfl (flatExprTagOfData k.data) h

end FlatExprMap

/-! ### Dense indexed bit-packed `FlatDefeqMap` (Bool stored in bit 24 of `slots`) -/

/-- 32-bit mixed hash tag from preloaded `(aData, bData)` words (`< 2^32`). -/
@[inline] def flatDefeqTagOfData (aData bData : UInt64) : UInt64 :=
  let h := mixHash (aData >>> 32) (bData >>> 32)
  let x := h ^^^ (h >>> 32)
  (x ^^^ (x >>> 16)) &&& 0xFFFFFFFF

/-- 32-bit mixed hash tag for `FlatDefeqMap` (`< 2^32`). -/
@[inline] def flatDefeqTag (a b : @& Expr md) : UInt64 :=
  flatDefeqTagOfData a.data b.data

/-- Pack `(tag, v, idx)` into an unboxed scalar `Nat < 2^57`:
bits `25..56` = 32-bit hash tag, bit `24` = `v`, bits `0..23` = `idx + 1`. -/
@[inline] def packDefeqSlot (tag : UInt64) (v : Bool) (idx : Nat) : Nat :=
  let vBit : UInt64 := if v then 0x1000000 else 0
  ((tag <<< 25) ||| vBit ||| (idx.toUInt64 + 1)).toNat

/-- Extract the `Bool` payload from bit 24 of a non-zero `FlatDefeqMap` slot. -/
@[inline] def unpackDefeqVal (raw : Nat) : Bool :=
  (raw.toUInt64 &&& 0x1000000) != 0

theorem unpackSlotIdx_packDefeq (tag : UInt64) (v : Bool) {idx : Nat} (hidx : idx < 16777215) :
    (unpackSlotIdx (packDefeqSlot tag v idx)).toNat = idx := by
  unfold packDefeqSlot
  have hhi : ∀ i, i < 24 →
      ((tag <<< 25) ||| (if v then (0x1000000 : UInt64) else 0)).toNat.testBit i = false := by
    intro i hi
    have hi25 : i < (25 : UInt64).toNat := by simp; omega
    rw [UInt64.toNat_or, Nat.testBit_or, uint64_shiftLeft_low_false tag 25 (by decide) i hi25]
    cases v with
    | false => simp
    | true =>
      have h24 : (0x1000000 : UInt64).toNat = 2 ^ 24 := by decide
      rw [ite_eq_left rfl, h24, Nat.testBit_two_pow]
      have hne : 24 ≠ i := by omega
      simp [hne]
  exact (unpackSlotIdx_of_low24 _ idx hidx (uint64_pack_low24_eq _ idx hhi hidx)).2

theorem unpackDefeqVal_packDefeq (tag : UInt64) (v : Bool) {idx : Nat} (hidx : idx < 16777215) :
    unpackDefeqVal (packDefeqSlot tag v idx) = v := by
  unfold unpackDefeqVal packDefeqSlot
  dsimp only
  simp only [Nat.toUInt64, UInt64.ofNat_toNat]
  have hsz64 : UInt64.size = 2 ^ 64 := rfl
  have hidxLt : idx < UInt64.size := by rw [hsz64]; omega
  have hidx1Lt : idx + 1 < UInt64.size := by rw [hsz64]; omega
  have hadd : (idx.toUInt64 + 1).toNat = idx + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one,
      Nat.mod_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidx1Lt]
  have h24 : (0x1000000 : UInt64).toNat = 2 ^ 24 := by decide
  have hsh24 : (tag <<< 25).toNat.testBit 24 = false :=
    uint64_shiftLeft_low_false tag 25 (by decide) 24 (by decide)
  have hidx24 : (idx + 1).testBit 24 = false :=
    Nat.testBit_lt_two_pow (by omega : idx + 1 < 2 ^ 24)
  cases v with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, UInt64.or_zero]
    have h0 : (((tag <<< 25) ||| (idx.toUInt64 + 1)) &&& 0x1000000) = 0 := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt64.toNat_and, UInt64.toNat_or, hadd, h24,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hi : 24 = i
      · subst hi; rw [hsh24, hidx24]; simp
      · simp [hi]
    simp only [h0, bne_self_eq_false]
  | true =>
    simp only [↓reduceIte]
    have h1 : (((tag <<< 25) ||| (0x1000000 : UInt64) ||| (idx.toUInt64 + 1)) &&& 0x1000000) = 0x1000000 := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_or, hadd, h24,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hi : 24 = i
      · subst hi; simp
      · simp [hi]
    simp [h1]

/-- Probe a 2-entry inline `FlatDefeqMap` (`0` = miss, `1` = `false`, `2` = `true`),
loading `a.data` and `b.data` once each. -/
@[specialize md] def getTwoDefeq (a1 b1 : @& Expr md) (v1 : Bool)
    (a2 b2 : @& Expr md) (v2 : Bool) (a b : @& Expr md) : UInt8 :=
  let aData := a.data
  let bData := b.data
  if exprEqWithData a1 a aData rfl && exprEqWithData b1 b bData rfl then
    if v1 then 2 else 1
  else if exprEqWithData a2 a aData rfl && exprEqWithData b2 b bData rfl then
    if v2 then 2 else 1
  else 0

private theorem getTwoDefeq_hit {a1 b1 a2 b2 a b : Expr md} {v1 v2 r : Bool}
    (h : (match getTwoDefeq a1 b1 v1 a2 b2 v2 a b with
          | 2 => some true | 1 => some false | _ => none) = some r) :
    (a1 = a ∧ b1 = b ∧ v1 = r) ∨ (a2 = a ∧ b2 = b ∧ v2 = r) := by
  unfold getTwoDefeq at h; dsimp only at h
  by_cases h1 : (exprEqWithData a1 a a.data rfl && exprEqWithData b1 b b.data rfl) = true
  · rw [ite_eq_left h1] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
    cases v1 <;> simp at h <;> exact Or.inl ⟨(exprEqWithData_iff _ _ _ _).mp ha,
      (exprEqWithData_iff _ _ _ _).mp hb, h.symm⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : (exprEqWithData a2 a a.data rfl && exprEqWithData b2 b b.data rfl) = true
    · rw [ite_eq_left h2] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h2
      cases v2 <;> simp at h <;> exact Or.inr ⟨(exprEqWithData_iff _ _ _ _).mp ha,
        (exprEqWithData_iff _ _ _ _).mp hb, h.symm⟩
    · rw [ite_eq_right h2] at h; exact nomatch h

/-- Zero-allocation `UInt8` lookup loop in `FlatDefeqMap.table`
(`0`=miss, `1`=false, `2`=true), reusing preloaded `aData = a.data` and `bData = b.data`. -/
@[specialize md] def probeDefeqGet (slots : @& Array Nat) (keysA keysB : @& Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : @& Expr md) (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) : UInt8 :=
  if hf : fuel = 0 then 0
  else
    let raw := slots.uget slot hslot
    if hraw : raw = 0 then 0
    else
      if (raw.toUInt64 >>> 25) == tag then
        let idx := unpackSlotIdx raw
        have hidx : idx.toNat < keysA.size := hIdx slot.toNat hslot hraw
        if exprEqWithData (keysA.uget idx hidx) a aData haData &&
           exprEqWithData (keysB.uget idx (hkb.symm ▸ hidx)) b bData hbData then
          if unpackDefeqVal raw then 2 else 1
        else
          let next := (slot + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
          probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
            a b aData bData haData hbData tag next hnext (fuel - 1)
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData haData hbData tag next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    rw [flat_usize_toNat_sub_one hf]
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    omega

/-- Register-friendly 6-argument `.table` probe entry for `FlatDefeqMap` with
probe 0 unrolled (loads `a.data` and `b.data` once each, zero stack spills). -/
@[specialize md] def probeDefeqTable (slots : @& Array Nat) (keysA keysB : @& Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : @& Expr md) : UInt8 :=
  let aData := a.data
  let bData := b.data
  let tag := flatDefeqTagOfData aData bData
  let slot := tag.toUSize &&& mask
  have hslot : slot.toNat < slots.size := by
    dsimp only [slot]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
  let raw := slots.uget slot hslot
  if hraw : raw = 0 then 0
  else
    if (raw.toUInt64 >>> 25) == tag then
      let idx := unpackSlotIdx raw
      have hidx : idx.toNat < keysA.size := hIdx slot.toNat hslot hraw
      if exprEqWithData (keysA.uget idx hidx) a aData rfl &&
         exprEqWithData (keysB.uget idx (hkb.symm ▸ hidx)) b bData rfl then
        if unpackDefeqVal raw then 2 else 1
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData rfl rfl tag next hnext mask
    else
      let next := (slot + 1) &&& mask
      have hnext : next.toNat < slots.size := by
        dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
      probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
        a b aData bData rfl rfl tag next hnext mask

/-- Find empty or matching slot for insertion into `FlatDefeqMap.table`. -/
@[specialize md] def findDefeqSlot (slots : @& Array Nat) (keysA keysB : @& Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : @& Expr md) (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64)
    (slot : USize) (hslot : slot.toNat < slots.size) (fuel : USize) : USize :=
  if hf : fuel = 0 then mask + 1
  else
    let raw := slots.uget slot hslot
    if hraw : raw = 0 then slot
    else
      if (raw.toUInt64 >>> 25) == tag then
        let idx := unpackSlotIdx raw
        have hidx : idx.toNat < keysA.size := hIdx slot.toNat hslot hraw
        if exprEqWithData (keysA.uget idx hidx) a aData haData &&
           exprEqWithData (keysB.uget idx (hkb.symm ▸ hidx)) b bData hbData then slot
        else
          let next := (slot + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
          findDefeqSlot slots keysA keysB hkb hIdx hpow hlt mask hmask
            a b aData bData haData hbData tag next hnext (fuel - 1)
      else
        let next := (slot + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
        findDefeqSlot slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData haData hbData tag next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    rw [flat_usize_toNat_sub_one hf]
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    omega

private theorem findDefeqSlot_match (slots : Array Nat) (keysA keysB : Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : Expr md) (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64) :
    ∀ (fuelN : Nat) (fuel slot res : USize) (hslot : slot.toNat < slots.size),
      fuel.toNat = fuelN →
      findDefeqSlot slots keysA keysB hkb hIdx hpow hlt mask hmask
        a b aData bData haData hbData tag slot hslot fuel = res →
      ∀ (hsLt : res.toNat < slots.size) (hnz : slots[res.toNat]'hsLt ≠ 0),
        keysA[(unpackSlotIdx (slots[res.toNat]'hsLt)).toNat]'(hIdx res.toNat hsLt hnz) = a ∧
        keysB[(unpackSlotIdx (slots[res.toNat]'hsLt)).toNat]'(hkb ▸ hIdx res.toNat hsLt hnz) = b
  | 0, fuel, slot, res, hslot, hfn, hres => by
    have hf0 : fuel = 0 := USize.toNat_inj.mp hfn
    unfold findDefeqSlot at hres; rw [dite_eq_left hf0] at hres
    subst hres; intro hsLt _
    rw [flat_mask_add_one_toNat hpow hlt hmask] at hsLt
    exact absurd hsLt (Nat.lt_irrefl _)
  | fuelN + 1, fuel, slot, res, hslot, hfn, hres => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    have hpred : (fuel - 1).toNat = fuelN := by rw [flat_usize_toNat_sub_one hfne, hfn]; omega
    unfold findDefeqSlot at hres; rw [dite_eq_right hfne] at hres; dsimp only at hres
    by_cases hraw : slots[slot.toNat]'hslot = 0
    · simp only [Array.uget, dite_eq_left hraw] at hres
      subst hres; intro _ hnz; exact absurd hraw hnz
    · simp only [Array.uget, dite_eq_right hraw] at hres
      by_cases htag : ((slots[slot.toNat]'hslot).toUInt64 >>> 25 == tag) = true
      · simp only [htag, ↓reduceIte] at hres
        by_cases hkeq : (exprEqWithData (keysA[(unpackSlotIdx (slots[slot.toNat]'hslot)).toNat]'(hIdx slot.toNat hslot hraw)) a aData haData &&
            exprEqWithData (keysB[(unpackSlotIdx (slots[slot.toNat]'hslot)).toNat]'(hkb ▸ hIdx slot.toNat hslot hraw)) b bData hbData) = true
        · simp only [hkeq, ↓reduceIte] at hres
          subst hres; intro _ _
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hkeq
          exact ⟨(exprEqWithData_iff _ _ _ _).mp ha, (exprEqWithData_iff _ _ _ _).mp hb⟩
        · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hres
          exact findDefeqSlot_match slots keysA keysB hkb hIdx hpow hlt mask hmask
            a b aData bData haData hbData tag fuelN (fuel - 1) _ res _ hpred hres
      · simp only [htag, Bool.false_eq_true, ↓reduceIte] at hres
        exact findDefeqSlot_match slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData haData hbData tag fuelN (fuel - 1) _ res _ hpred hres

/-- Structural invariant for `FlatDefeqMap.table`. -/
def FlatDefeqTableInv (slots : Array Nat) (keysA keysB : Array (Expr md)) (mask : USize) : Prop :=
  keysB.size = keysA.size ∧
  (∃ k, slots.size = 2 ^ k) ∧
  slots.size < USize.size ∧
  mask = (slots.size - 1).toUSize ∧
  (∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
    (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)

/-- Small-size inline + dense indexed bit-packed open-addressed hash map
`(Expr md × Expr md) → Bool` with zero `Prod` allocation, zero array allocation
on 0/1/2-entry caches, and scalar-only `slots`. -/
inductive FlatDefeqMap (md : Mode) where
  | empty
  | one (a b : Expr md) (v : Bool)
  | two (a1 b1 : Expr md) (v1 : Bool) (a2 b2 : Expr md) (v2 : Bool)
  | table
      (slots : Array Nat)
      (keysA : Array (Expr md))
      (keysB : Array (Expr md))
      (mask  : USize)
      (hSz   : FlatDefeqTableInv slots keysA keysB mask)

namespace FlatDefeqMap

instance : EmptyCollection (FlatDefeqMap md) := ⟨.empty⟩
instance : Inhabited (FlatDefeqMap md) := ⟨.empty⟩

@[inline] def size : (@& FlatDefeqMap md) → Nat
  | .empty => 0
  | .one _ _ _ => 1
  | .two _ _ _ _ _ _ => 2
  | .table _ keysA _ _ _ => keysA.size

@[inline] def isEmpty : (@& FlatDefeqMap md) → Bool
  | .empty => true
  | _ => false

/-- Zero-allocation `UInt8` probe (`0`=miss, `1`=false, `2`=true). -/
@[inline, specialize md] def getDefeq (m : @& FlatDefeqMap md) (a b : @& Expr md) : UInt8 :=
  match m with
  | .empty => 0
  | .one a1 b1 v1 =>
    if exprEqPtrFast a1 a && exprEqPtrFast b1 b then
      if v1 then 2 else 1
    else 0
  | .two a1 b1 v1 a2 b2 v2 =>
    getTwoDefeq a1 b1 v1 a2 b2 v2 a b
  | .table slots keysA keysB mask hSz =>
    probeDefeqTable slots keysA keysB hSz.1 hSz.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 a b

@[inline, specialize md] def get? (m : @& FlatDefeqMap md) (p : Expr md × Expr md) : Option Bool :=
  match m.getDefeq p.1 p.2 with
  | 2 => some true
  | 1 => some false
  | _ => none

instance : GetElem? (FlatDefeqMap md) (Expr md × Expr md) Bool (fun _ _ => True) where
  getElem m p _ := (m.get? p).getD false
  getElem? m p := m.get? p

/-- Promote a 2-entry `FlatDefeqMap` + new distinct `(a, b, v)` to a 32-slot `.table`
with fresh RC=1 `slots` (`mkZeroSlotsWith3`, zero closed-term copy) and `mkFlatArr3`
(capacity 16) for `keysA`/`keysB`, eliminating the 16→32 rehash on medium caches. -/
@[noinline, specialize md] def promoteTwo (a1 b1 : Expr md) (v1 : Bool)
    (a2 b2 : Expr md) (v2 : Bool) (a b : Expr md) (v : Bool)
    (aData bData : UInt64) : FlatDefeqMap md :=
  let t1 := flatDefeqTag a1 b1
  let t2 := flatDefeqTag a2 b2
  let t3 := flatDefeqTagOfData aData bData
  have hpow32 : ∃ n, 32 = 2 ^ n := ⟨5, by decide⟩
  let s0 : USize := t1.toUSize &&& (31 : USize)
  have hs0 : s0.toNat < 32 := flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  let s1Raw : USize := t2.toUSize &&& (31 : USize)
  let s1 : USize := if s1Raw == s0 then (s1Raw + 1) &&& (31 : USize) else s1Raw
  have hs1 : s1.toNat < 32 := by
    dsimp only [s1]
    split <;> exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  let s2Raw : USize := t3.toUSize &&& (31 : USize)
  let s2a : USize := if s2Raw == s0 || s2Raw == s1 then (s2Raw + 1) &&& (31 : USize) else s2Raw
  let s2 : USize := if s2a == s0 || s2a == s1 then (s2a + 1) &&& (31 : USize) else s2a
  have hs2a : s2a.toNat < 32 := by
    dsimp only [s2a]
    split <;> exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
  have hs2 : s2.toNat < 32 := by
    dsimp only [s2]
    split
    · exact flat_usize_land_mask_lt hpow32 flat_cap32_lt_usize _
    · exact hs2a
  let ⟨slots3, hsz3, hmem3⟩ := mkZeroSlotsWith3 32
    s0 hs0 (packDefeqSlot t1 v1 0) s1 hs1 (packDefeqSlot t2 v2 1) s2 hs2 (packDefeqSlot t3 v 2)
  let ka := mkFlatArr3 a1 a2 a
  let kb := mkFlatArr3 b1 b2 b
  .table slots3 ka kb 31
    ⟨by simp [ka, kb, mkFlatArr3_size],
     ⟨5, by simp [hsz3]⟩,
     by simp [hsz3, flat_cap32_lt_usize],
     by simp [hsz3]; rfl,
     fun j hj hnz => by
       rcases hmem3 j hj hnz with hv2 | hv1 | hv0
       · rw [hv2, unpackSlotIdx_packDefeq t3 v (by decide)]; simp [ka, mkFlatArr3_size]
       · rw [hv1, unpackSlotIdx_packDefeq t2 v2 (by decide)]; simp [ka, mkFlatArr3_size]
       · rw [hv0, unpackSlotIdx_packDefeq t1 v1 (by decide)]; simp [ka, mkFlatArr3_size]⟩

/-- Shared non-empty slot-insert helper for `FlatDefeqMap.insert`. -/
@[inline, specialize md] def insertIntoSlots
    (slots : Array Nat) (ka kb : Array (Expr md)) (mask : USize)
    (hkb : kb.size = ka.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hmask : mask = (slots.size - 1).toUSize)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < ka.size)
    (a b : Expr md) (v : Bool)
    (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64) : FlatDefeqMap md :=
  let slot := tag.toUSize &&& mask
  have hslot : slot.toNat < slots.size := by
    dsimp only [slot]; rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _
  let s := findDefeqSlot slots ka kb hkb hIdx hpow hlt mask hmask
    a b aData bData haData hbData tag slot hslot (mask + 1)
  if hsLt : s.toNat < slots.size then
    let raw := slots.uget s hsLt
    if hraw : raw = 0 then
      if hcap : ka.size < 16777215 then
        let idx := ka.size
        let slots' := slots.uset s (packDefeqSlot tag v idx) hsLt
        let ka' := ka.push a
        let kb' := kb.push b
        .table slots' ka' kb' mask
          ⟨by simp [ka', kb', hkb],
           by simp [slots', hpow],
           by simp [slots', hlt],
           by simp [slots', hmask],
           fun j hj hnz => by
             by_cases hjs : j = s.toNat
             · subst hjs
               have hval : slots'[s.toNat]'hj = packDefeqSlot tag v idx := by
                 simp [slots']
               rw [hval, unpackSlotIdx_packDefeq tag v hcap]
               simp [ka']
             · have hj0 : j < slots.size := by simp [slots'] at hj; exact hj
               have hval : slots'[j]'hj = slots[j]'hj0 := by
                 simp [slots', Array.getElem_set, ite_eq_right (Ne.symm hjs)]
               rw [hval] at hnz ⊢
               have hlt0 := hIdx j hj0 hnz
               simp [ka']; omega⟩
      else
        .table slots ka kb mask ⟨hkb, hpow, hlt, hmask, hIdx⟩
    else
      let idx := unpackSlotIdx raw
      have hidx : idx.toNat < ka.size := hIdx s.toNat hsLt hraw
      if hcap : idx.toNat < 16777215 then
        let slots' := slots.uset s (packDefeqSlot tag v idx.toNat) hsLt
        .table slots' ka kb mask
          ⟨hkb,
           by simp [slots', hpow],
           by simp [slots', hlt],
           by simp [slots', hmask],
           fun j hj hnz => by
             by_cases hjs : j = s.toNat
             · subst hjs
               have hval : slots'[s.toNat]'hj = packDefeqSlot tag v idx.toNat := by
                 simp [slots']
               rw [hval, unpackSlotIdx_packDefeq tag v hcap]
               exact hidx
             · have hj0 : j < slots.size := by simp [slots'] at hj; exact hj
               have hval : slots'[j]'hj = slots[j]'hj0 := by
                 simp [slots', Array.getElem_set, ite_eq_right (Ne.symm hjs)]
               rw [hval] at hnz ⊢
               exact hIdx j hj0 hnz⟩
      else
        .table slots ka kb mask ⟨hkb, hpow, hlt, hmask, hIdx⟩
  else
    .table slots ka kb mask ⟨hkb, hpow, hlt, hmask, hIdx⟩

/-- Outlined cold growth path of `FlatDefeqMap.insert`: doubles scalar `slots` in place
without touching `keysA`/`keysB`, keeping the hot `insert` path compact in L1i cache. -/
@[noinline, specialize md] def growAndInsert
    (slots : Array Nat) (ka kb : Array (Expr md)) (mask : USize)
    (hSz : FlatDefeqTableInv slots ka kb mask)
    (hgrow : slots.size * 2 < USize.size)
    (a b : Expr md) (v : Bool)
    (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64) : FlatDefeqMap md :=
  let newCap := slots.size * 2
  have hpow2 : ∃ n, newCap = 2 ^ n := by
    obtain ⟨n, hn⟩ := hSz.2.1
    exact ⟨n + 1, by dsimp only [newCap]; rw [hn, Nat.pow_succ]⟩
  let oldCap := mask + 1
  have holdCap : oldCap.toNat = slots.size :=
    flat_mask_add_one_toNat hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
  let newMask := (newCap - 1).toUSize
  let rehashed := rehashSlotsLoop 25 slots oldCap holdCap newCap hpow2 hgrow newMask rfl 0
    (Array.replicate newCap 0) Array.size_replicate
  have hIdxN : ∀ (j : Nat) (hj : j < rehashed.1.size), rehashed.1[j]'hj ≠ 0 →
      (unpackSlotIdx (rehashed.1[j]'hj)).toNat < ka.size :=
    rehashSlotsLoop_preserves_idx 25 slots oldCap holdCap newCap hpow2 hgrow newMask rfl hSz.2.2.2.2
  insertIntoSlots rehashed.1 ka kb newMask hSz.1
    (rehashed.2.symm ▸ hpow2) (rehashed.2.symm ▸ hgrow)
    (by rw [rehashed.2]) hIdxN a b v aData bData haData hbData tag

/-- In-place insert into `FlatDefeqMap` taking `a b` directly (zero `Prod` alloc,
zero array alloc on 1/2-entry maps, 32 slots + `Array.emptyWithCapacity 16` on promotion,
slot-only rehash via `@[noinline] growAndInsert`, in-place bit-24 update on overwrite). -/
@[specialize md] def insert (m : FlatDefeqMap md) (a b : Expr md) (v : Bool) : FlatDefeqMap md :=
  match m with
  | .empty => .one a b v
  | .one a1 b1 v1 =>
    if exprEqPtrFast a1 a && exprEqPtrFast b1 b then .one a1 b1 v
    else .two a1 b1 v1 a b v
  | .two a1 b1 v1 a2 b2 v2 =>
    let aData := a.data
    let bData := b.data
    if exprEqWithData a1 a aData rfl && exprEqWithData b1 b bData rfl then
      .two a1 b1 v a2 b2 v2
    else if exprEqWithData a2 a aData rfl && exprEqWithData b2 b bData rfl then
      .two a1 b1 v1 a2 b2 v
    else promoteTwo a1 b1 v1 a2 b2 v2 a b v aData bData
  | .table slots ka kb mask hSz =>
    let aData := a.data
    let bData := b.data
    let tag := flatDefeqTagOfData aData bData
    if hgrow : 2 * (ka.size + 1) ≥ slots.size ∧ slots.size * 2 < USize.size then
      growAndInsert slots ka kb mask hSz hgrow.2 a b v aData bData rfl rfl tag
    else
      insertIntoSlots slots ka kb mask hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2 a b v aData bData rfl rfl tag

/-- Slot-level membership in `FlatDefeqMap`. -/
def Mem : FlatDefeqMap md → Expr md → Expr md → Bool → Prop
  | .empty, _, _, _ => False
  | .one a1 b1 v1, a, b, r => a1 = a ∧ b1 = b ∧ v1 = r
  | .two a1 b1 v1 a2 b2 v2, a, b, r =>
    (a1 = a ∧ b1 = b ∧ v1 = r) ∨ (a2 = a ∧ b2 = b ∧ v2 = r)
  | .table slots keysA keysB _ hSz, a, b, r =>
    ∃ (j : Nat) (hj : j < slots.size) (hnz : slots[j]'hj ≠ 0),
      let idx := (unpackSlotIdx (slots[j]'hj)).toNat
      have hidx : idx < keysA.size := hSz.2.2.2.2 j hj hnz
      keysA[idx]'hidx = a ∧
      keysB[idx]'(hSz.1 ▸ hidx) = b ∧
      unpackDefeqVal (slots[j]'hj) = r

theorem not_mem_empty {a b : Expr md} {r : Bool} : ¬ ({} : FlatDefeqMap md).Mem a b r := id

@[simp] theorem mem_empty_iff (a b : Expr md) (r : Bool) : (∅ : FlatDefeqMap md).Mem a b r ↔ False := Iff.rfl

@[simp] theorem mem_empty_iff' (a b : Expr md) (r : Bool) :
    (FlatDefeqMap.empty : FlatDefeqMap md).Mem a b r ↔ False := Iff.rfl

@[simp] theorem getElem?_empty (p : Expr md × Expr md) : (∅ : FlatDefeqMap md)[p]? = none := rfl

@[simp] theorem getElem?_empty' (p : Expr md × Expr md) :
    (FlatDefeqMap.empty : FlatDefeqMap md)[p]? = none := rfl

private theorem probeDefeqGet_hit_mem (slots : Array Nat) (keysA keysB : Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : Expr md) (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data)
    (tag : UInt64) :
    ∀ (fuelN : Nat) (fuel slot : USize) (hslot : slot.toNat < slots.size) (r : Bool),
      fuel.toNat = fuelN →
      (match probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData haData hbData tag slot hslot fuel with
       | 2 => some true | 1 => some false | _ => none) = some r →
      ∃ (j : Nat) (hj : j < slots.size) (hnz : slots[j]'hj ≠ 0),
        keysA[(unpackSlotIdx (slots[j]'hj)).toNat]'(hIdx j hj hnz) = a ∧
        keysB[(unpackSlotIdx (slots[j]'hj)).toNat]'(hkb ▸ hIdx j hj hnz) = b ∧
        unpackDefeqVal (slots[j]'hj) = r
  | 0, fuel, slot, hslot, r, hfn, hres => by
    have hf0 : fuel = 0 := USize.toNat_inj.mp hfn
    unfold probeDefeqGet at hres; rw [dite_eq_left hf0] at hres; exact nomatch hres
  | fuelN + 1, fuel, slot, hslot, r, hfn, hres => by
    have hfne : fuel ≠ 0 := fun hz => by rw [hz] at hfn; simp at hfn
    have hpred : (fuel - 1).toNat = fuelN := by rw [flat_usize_toNat_sub_one hfne, hfn]; omega
    unfold probeDefeqGet at hres; rw [dite_eq_right hfne] at hres; dsimp only at hres
    by_cases hraw : slots[slot.toNat]'hslot = 0
    · simp only [Array.uget, dite_eq_left hraw] at hres; exact nomatch hres
    · simp only [Array.uget, dite_eq_right hraw] at hres
      by_cases htag : ((slots[slot.toNat]'hslot).toUInt64 >>> 25 == tag) = true
      · simp only [htag, ↓reduceIte] at hres
        by_cases hkeq : (exprEqWithData (keysA[(unpackSlotIdx (slots[slot.toNat]'hslot)).toNat]'(hIdx slot.toNat hslot hraw)) a aData haData &&
            exprEqWithData (keysB[(unpackSlotIdx (slots[slot.toNat]'hslot)).toNat]'(hkb ▸ hIdx slot.toNat hslot hraw)) b bData hbData) = true
        · simp only [hkeq, ↓reduceIte] at hres
          obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hkeq
          have hv : unpackDefeqVal (slots[slot.toNat]'hslot) = r := by
            cases hbit : unpackDefeqVal (slots[slot.toNat]'hslot) <;>
              simp [hbit] at hres <;> exact hres.symm
          exact ⟨slot.toNat, hslot, hraw, (exprEqWithData_iff _ _ _ _).mp ha,
            (exprEqWithData_iff _ _ _ _).mp hb, hv⟩
        · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hres
          exact probeDefeqGet_hit_mem slots keysA keysB hkb hIdx hpow hlt mask hmask
            a b aData bData haData hbData tag fuelN (fuel - 1) _ _ r hpred hres
      · simp only [htag, Bool.false_eq_true, ↓reduceIte] at hres
        exact probeDefeqGet_hit_mem slots keysA keysB hkb hIdx hpow hlt mask hmask
          a b aData bData haData hbData tag fuelN (fuel - 1) _ _ r hpred hres

private theorem probeDefeqGet_eq_table (slots : Array Nat) (keysA keysB : Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : Expr md) :
    probeDefeqGet slots keysA keysB hkb hIdx hpow hlt mask hmask
        a b a.data b.data rfl rfl (flatDefeqTagOfData a.data b.data)
        ((flatDefeqTagOfData a.data b.data).toUSize &&& mask)
        (by rw [hmask]; exact flat_usize_land_mask_lt hpow hlt _) (mask + 1) =
      probeDefeqTable slots keysA keysB hkb hIdx hpow hlt mask hmask a b := by
  unfold probeDefeqGet
  rw [dite_eq_right (flat_mask_add_one_ne_zero hpow hlt hmask)]
  simp only [flat_mask_add_one_sub_one hpow hlt hmask]
  rfl

private theorem probeDefeqTable_hit_mem (slots : Array Nat) (keysA keysB : Array (Expr md))
    (hkb : keysB.size = keysA.size)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < keysA.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (a b : Expr md) (r : Bool)
    (hres : (match probeDefeqTable slots keysA keysB hkb hIdx hpow hlt mask hmask a b with
             | 2 => some true | 1 => some false | _ => none) = some r) :
    ∃ (j : Nat) (hj : j < slots.size) (hnz : slots[j]'hj ≠ 0),
      keysA[(unpackSlotIdx (slots[j]'hj)).toNat]'(hIdx j hj hnz) = a ∧
      keysB[(unpackSlotIdx (slots[j]'hj)).toNat]'(hkb ▸ hIdx j hj hnz) = b ∧
      unpackDefeqVal (slots[j]'hj) = r := by
  rw [← probeDefeqGet_eq_table slots keysA keysB hkb hIdx hpow hlt mask hmask a b] at hres
  exact probeDefeqGet_hit_mem slots keysA keysB hkb hIdx hpow hlt mask hmask
    a b a.data b.data rfl rfl (flatDefeqTagOfData a.data b.data)
    (mask + 1).toNat (mask + 1) _ _ r rfl hres

theorem mem_of_get? {m : FlatDefeqMap md} {a b : Expr md} {r : Bool}
    (h : m[(a, b)]? = some r) : m.Mem a b r := by
  change m.get? (a, b) = some r at h
  cases m with
  | empty => exact nomatch h
  | one a1 b1 v1 =>
    unfold get? getDefeq at h; dsimp only at h
    by_cases h1 : (exprEqPtrFast a1 a && exprEqPtrFast b1 b) = true
    · rw [ite_eq_left h1] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
      cases v1 <;> simp at h <;> exact ⟨(exprEqPtrFast_iff _ _).mp ha,
        (exprEqPtrFast_iff _ _).mp hb, h.symm⟩
    · rw [ite_eq_right h1] at h; exact nomatch h
  | two a1 b1 v1 a2 b2 v2 =>
    unfold get? getDefeq at h; dsimp only at h
    exact getTwoDefeq_hit h
  | table slots keysA keysB mask hSz =>
    unfold get? getDefeq at h; dsimp only at h
    exact probeDefeqTable_hit_mem slots keysA keysB hSz.1 hSz.2.2.2.2 hSz.2.1 hSz.2.2.1 mask hSz.2.2.2.1 a b r h

private theorem insertIntoSlots_mem
    (slots : Array Nat) (ka kb : Array (Expr md)) (mask : USize)
    (hkb : kb.size = ka.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hmask : mask = (slots.size - 1).toUSize)
    (hIdx : ∀ (j : Nat) (hj : j < slots.size), slots[j]'hj ≠ 0 →
      (unpackSlotIdx (slots[j]'hj)).toNat < ka.size)
    {a b x y : Expr md} {v r : Bool}
    (aData bData : UInt64) (haData : aData = a.data) (hbData : bData = b.data) (tag : UInt64)
    (h : (insertIntoSlots slots ka kb mask hkb hpow hlt hmask hIdx a b v aData bData haData hbData tag).Mem x y r) :
    (x = a ∧ y = b ∧ r = v) ∨
    ∃ (j : Nat) (hj : j < slots.size) (hnz : slots[j]'hj ≠ 0),
      ka[(unpackSlotIdx (slots[j]'hj)).toNat]'(hIdx j hj hnz) = x ∧
      kb[(unpackSlotIdx (slots[j]'hj)).toNat]'(hkb ▸ hIdx j hj hnz) = y ∧
      unpackDefeqVal (slots[j]'hj) = r := by
  unfold insertIntoSlots at h
  dsimp only at h
  split at h
  · rename_i hsLt
    split at h
    · rename_i hraw
      split at h
      · rename_i hcap
        obtain ⟨j, hj, hnz, hka, hkb', hvr⟩ := h
        rcases uset_nat_cases slots _ hsLt (packDefeqSlot tag v ka.size) j hj with
          ⟨_, hval⟩ | ⟨hj0, hval⟩
        · simp only [hval, unpackSlotIdx_packDefeq tag v hcap, Array.getElem_push_eq] at hka
          have hkb'' : (kb.push b)[kb.size] = y := by
            simp only [hval, unpackSlotIdx_packDefeq tag v hcap] at hkb'
            simpa [hkb] using hkb'
          rw [Array.getElem_push_eq] at hkb''
          rw [hval, unpackDefeqVal_packDefeq tag v hcap] at hvr
          exact Or.inl ⟨hka.symm, hkb''.symm, hvr.symm⟩
        · have hnz0 : slots[j]'hj0 ≠ 0 := hval ▸ hnz
          have hlt0 : (unpackSlotIdx (slots[j]'hj0)).toNat < ka.size := hIdx j hj0 hnz0
          simp only [hval, Array.getElem_push_lt hlt0] at hka
          simp only [hval, Array.getElem_push_lt (hkb ▸ hlt0)] at hkb'
          rw [hval] at hvr
          exact Or.inr ⟨j, hj0, hnz0, hka, hkb', hvr⟩
      · exact Or.inr h
    · rename_i hraw
      have hmatch := findDefeqSlot_match slots ka kb hkb hIdx hpow hlt mask hmask
        a b aData bData haData hbData tag (mask + 1).toNat (mask + 1) _ _ _ rfl rfl hsLt hraw
      split at h
      · rename_i hcap
        obtain ⟨j, hj, hnz, hka, hkb', hvr⟩ := h
        rcases uset_nat_cases slots _ hsLt
            (packDefeqSlot tag v (unpackSlotIdx (slots.uget _ hsLt)).toNat) j hj with
          ⟨_, hval⟩ | ⟨hj0, hval⟩
        · simp only [hval, unpackSlotIdx_packDefeq tag v hcap] at hka hkb'
          simp only [Array.uget] at hka hkb'
          rw [hmatch.1] at hka; rw [hmatch.2] at hkb'
          rw [hval, unpackDefeqVal_packDefeq tag v hcap] at hvr
          exact Or.inl ⟨hka.symm, hkb'.symm, hvr.symm⟩
        · have hnz0 : slots[j]'hj0 ≠ 0 := hval ▸ hnz
          simp only [hval] at hka hkb' hvr
          exact Or.inr ⟨j, hj0, hnz0, hka, hkb', hvr⟩
      · exact Or.inr h
  · exact Or.inr h

theorem mem_insert {m : FlatDefeqMap md} {a b x y : Expr md} {v r : Bool}
    (h : (m.insert a b v).Mem x y r) : (x = a ∧ y = b ∧ r = v) ∨ m.Mem x y r := by
  cases m with
  | empty =>
    exact Or.inl ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | one a1 b1 v1 =>
    unfold insert at h; dsimp only at h
    by_cases h1 : (exprEqPtrFast a1 a && exprEqPtrFast b1 b) = true
    · rw [ite_eq_left h1] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
      have ha' : a1 = a := (exprEqPtrFast_iff _ _).mp ha
      have hb' : b1 = b := (exprEqPtrFast_iff _ _).mp hb
      exact Or.inl ⟨(ha'.symm.trans h.1).symm, (hb'.symm.trans h.2.1).symm, h.2.2.symm⟩
    · rw [ite_eq_right h1] at h
      rcases h with h1' | h2'
      · exact Or.inr h1'
      · exact Or.inl ⟨h2'.1.symm, h2'.2.1.symm, h2'.2.2.symm⟩
  | two a1 b1 v1 a2 b2 v2 =>
    unfold insert at h; dsimp only at h
    by_cases h1 : (exprEqWithData a1 a a.data rfl && exprEqWithData b1 b b.data rfl) = true
    · rw [ite_eq_left h1] at h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
      have ha' : a1 = a := (exprEqWithData_iff _ _ _ _).mp ha
      have hb' : b1 = b := (exprEqWithData_iff _ _ _ _).mp hb
      rcases h with h1' | h2'
      · exact Or.inl ⟨(ha'.symm.trans h1'.1).symm, (hb'.symm.trans h1'.2.1).symm, h1'.2.2.symm⟩
      · exact Or.inr (Or.inr h2')
    · rw [ite_eq_right h1] at h
      by_cases h2 : (exprEqWithData a2 a a.data rfl && exprEqWithData b2 b b.data rfl) = true
      · rw [ite_eq_left h2] at h
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h2
        have ha' : a2 = a := (exprEqWithData_iff _ _ _ _).mp ha
        have hb' : b2 = b := (exprEqWithData_iff _ _ _ _).mp hb
        rcases h with h1' | h2'
        · exact Or.inr (Or.inl h1')
        · exact Or.inl ⟨(ha'.symm.trans h2'.1).symm, (hb'.symm.trans h2'.2.1).symm, h2'.2.2.symm⟩
      · rw [ite_eq_right h2] at h
        unfold promoteTwo at h
        obtain ⟨j, hj, hnz, hka, hkb', hvr⟩ := h
        rcases uset_nat_cases _ _ _ (packDefeqSlot (flatDefeqTagOfData a.data b.data) v 2) j hj with
          ⟨_, hv2⟩ | ⟨hj2, hv2⟩
        · simp only [hv2, unpackSlotIdx_packDefeq _ v (idx := 2) (by decide), mkFlatArr3_getElem_2] at hka hkb'
          rw [hv2, unpackDefeqVal_packDefeq _ v (idx := 2) (by decide)] at hvr
          exact Or.inl ⟨hka.symm, hkb'.symm, hvr.symm⟩
        · rcases uset_nat_cases _ _ _ (packDefeqSlot (flatDefeqTag a2 b2) v2 1) j hj2 with
            ⟨_, hv1⟩ | ⟨hj1, hv1⟩
          · simp only [hv2, hv1, unpackSlotIdx_packDefeq _ v2 (idx := 1) (by decide), mkFlatArr3_getElem_1] at hka hkb'
            rw [hv2, hv1, unpackDefeqVal_packDefeq _ v2 (idx := 1) (by decide)] at hvr
            exact Or.inr (Or.inr ⟨hka, hkb', hvr⟩)
          · rcases uset_nat_cases _ _ _ (packDefeqSlot (flatDefeqTag a1 b1) v1 0) j hj1 with
              ⟨_, hv0⟩ | ⟨hj0, hv0⟩
            · simp only [hv2, hv1, hv0, unpackSlotIdx_packDefeq _ v1 (idx := 0) (by decide), mkFlatArr3_getElem_0] at hka hkb'
              rw [hv2, hv1, hv0, unpackDefeqVal_packDefeq _ v1 (idx := 0) (by decide)] at hvr
              exact Or.inr (Or.inl ⟨hka, hkb', hvr⟩)
            · rw [hv2, hv1, hv0, Array.getElem_replicate] at hnz
              exact absurd rfl hnz
  | table slots ka kb mask hSz =>
    unfold insert at h; dsimp only at h
    by_cases hgrow : 2 * (ka.size + 1) ≥ slots.size ∧ slots.size * 2 < USize.size
    · rw [dite_eq_left hgrow] at h
      unfold growAndInsert at h
      have hpow2 : ∃ n, slots.size * 2 = 2 ^ n := by
        obtain ⟨n, hn⟩ := hSz.2.1; exact ⟨n + 1, by rw [hn, Nat.pow_succ]⟩
      have holdCap : (mask + 1).toNat = slots.size :=
        flat_mask_add_one_toNat hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
      have hinit : rehashSlotsMemP slots
          ⟨Array.replicate (slots.size * 2) 0, Array.size_replicate⟩ := by
        intro i hi hiz; simp only [Array.getElem_replicate] at hiz; exact absurd rfl hiz
      have hreh := rehashSlotsLoop_mem 25 slots (mask + 1) holdCap (slots.size * 2) hpow2 hgrow.2
        (slots.size * 2 - 1).toUSize rfl 0 (Array.replicate (slots.size * 2) 0)
        Array.size_replicate hinit
      rcases insertIntoSlots_mem _ ka kb _ hSz.1 _ _ _ _ a.data b.data rfl rfl (flatDefeqTagOfData a.data b.data) h with
        heq | ⟨j, hj, hnz, hka, hkb', hvr⟩
      · exact Or.inl heq
      · obtain ⟨j₀, hj₀, hslotEq⟩ := hreh j hj hnz
        have hnz₀ : slots[j₀]'hj₀ ≠ 0 := hslotEq ▸ hnz
        have hka₀ : ka[(unpackSlotIdx (slots[j₀]'hj₀)).toNat]'(hSz.2.2.2.2 j₀ hj₀ hnz₀) = x := by
          simpa [hslotEq] using hka
        have hkb₀ : kb[(unpackSlotIdx (slots[j₀]'hj₀)).toNat]'(hSz.1 ▸ hSz.2.2.2.2 j₀ hj₀ hnz₀) = y := by
          simpa [hslotEq] using hkb'
        exact Or.inr ⟨j₀, hj₀, hnz₀, hka₀, hkb₀, hslotEq ▸ hvr⟩
    · rw [dite_eq_right hgrow] at h
      exact insertIntoSlots_mem slots ka kb mask hSz.1 hSz.2.1 hSz.2.2.1 hSz.2.2.2.1
        hSz.2.2.2.2 a.data b.data rfl rfl (flatDefeqTagOfData a.data b.data) h

end FlatDefeqMap
/-! ## The state -/

/-- Per-declaration configuration of the cached core: settings a caller
may raise or lower (`Admission.Limits`), carried on `CState` and preserved
across `resetC` and `flushC`. Future configurable core bounds (such as
`checkFuel`) join this record. -/
structure CoreConfig where
  levelBudget : Nat := Level.defaultLevelBudget
  deriving Repr, DecidableEq, Inhabited

/-- Per-declaration state: the memo caches for the five entry points,
the lazy caches for level-instantiated stored constants, the
level-operation memos, the bulk-instantiation memo, the
hash-consing table of the ∀ rule's levels, and the core configuration.
Each step of the declaration fold starts from a reset state (`resetC`,
which preserves `core`), and phase B starts every record from `{ core }`,
so the memo caches live for one declaration.

(The converted-constant cache `ienv` and the
never-filled `Level.isNonZero` memo `lnzC` were deleted with the reset.
Every `ienv` entry mapped a constant to the very object it was given, so
a hit returned what a miss returned.) -/
structure CState (md : Mode) where
  constTyAt : Std.HashMap (Key md × List Level) (Expr md) := {}
  constValAt : Std.HashMap (Key md × List Level) (Expr md) := {}
  ruleRhsAt : Std.HashMap (Key md × Key md × List Level) (Expr md) := {}
  /-- Folded rule body memo (B12 / con-leche #670): stores `foldPrefixC c us rP
  ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams cv.levelParams us) rl.nfields`. -/
  ruleBodyAt : Std.HashMap (Key md × Key md × List Level) (Expr md) := {}
  whnfCoreC : FlatExprMap md := {}
  /-- The cheap-projection head normalization's memo (`whnfCore` at
  `cheap_proj`, `whnfCoreBody`): a separate map, since the two modes'
  results differ on a stuck projection. -/
  whnfCoreCheapC : FlatExprMap md := {}
  whnfC : FlatExprMap md := {}
  inferC : FlatExprMap md := {}
  /-- **The io-grade inference memo**: results of
  the knot's `inferIO` slot at `mode.ioGate` (both modes), kept apart
  from `inferC` per the task-#170 memo
  ruling — *"since caching has no access to semantic reasoning (yet)
  we need two memos, one with and one without the flag"* — because an
  io entry witnesses fewer checks than the full-infer claims consume.
  Its invariant is the io claims' weaker (premise-form) one
  (`CSOK.inferIOC`, `Verify/Cached/DiscC1.lean`).  Official's own
  layout: the C++ kernel keys its infer cache by `infer_only`.  At
  `ioGate = false` (no mode any more) the slot shares `inferC` and
  this map stays empty. -/
  inferIOC : FlatExprMap md := {}
  defeqC : FlatDefeqMap md := {}
  annotC : FlatExprMap md := {}
  lsimpC : Std.HashMap Level Level := {}
  eqvC : Std.HashMap (Level × Level) Bool := {}
  instC : Std.HashMap (Expr md × List (Expr md) × Nat) (Expr md) := {}
  /-- **The ∀ rule's levels, hash-consed** (`internLM`): each level the
  rule has built, mapped to itself. No invariant is kept or needed: a hit
  is used only after `==` has confirmed it equal to the query. -/
  lvlIntern : Std.HashMap Level Level := {}
  /-- Configurable core bounds (`levelBudget`, future `checkFuel`),
  preserved across `resetC` and `flushC`. -/
  core : CoreConfig := {}

instance : Inhabited (CState md) := ⟨{}⟩

/-- Entry bound for the persistent bulk-instantiation memo (the
`instCCap` of the retired interned checker, reused unchanged). -/
def instCCapC : Nat := 32000000

/-- The cached checker's monad: the per-declaration memo state over
`CheckM`. -/
abbrev CheckCM (md : Mode) := StateT (CState md) (CheckM md)

/-- **`x`, run under the binder chain at the head of `e`, opened from depth
`d`** (display only): `x` itself; at run time (`withChainImpl`), outside
`.anon`, a failure of `x` gets the chain's binders on its display
(`CheckError.underChain`), so that a renderer can name the free variables of
the terms it shows. -/
@[reducible] def withChain {α : Type} (_d : Nat) (_e : Expr md) (x : (CheckCM md) α) :
    (CheckCM md) α := x

/-- The run-time `withChain`. -/
@[inline] def withChainImpl {α : Type} (d : Nat) (e : Expr md) (x : (CheckCM md) α) :
    (CheckCM md) α :=
  match md with
  | .anon => x
  | .meta | .source => fun s =>
    match x s with
    | .error err => .error (err.underChain d e)
    | .ok r => .ok r

@[csimp] theorem withChain_eq_impl : @withChain = @withChainImpl := by
  funext md α d e x
  cases md <;> try rfl
  all_goals
    funext s
    show x s = (match x s with
      | .error err => .error (err.underChain d e)
      | .ok r => .ok r)
    cases x s <;> simp only [CheckError.underChain, CheckError.mapDisplay_eq]

/-- Peel fuel of the binder-telescope loops.  A constant beyond any
real binder chain; the fuel is *semantically transparent*: on
exhaustion the leaf phase hands the residual chain back to the knot,
which is exactly the chained specification's next step. -/
def peelFuel : Nat := 16777216

@[inline] def peelFuelM : (CheckCM md) Nat := pure peelFuel

/-- How far a binder-telescope loop peels: the binders of `t`'s spine
(`∀` binders when `pi`, else `λ` binders) before the first residual that
is closed (`bvarB = 0`: it mentions no binder peeled so far) and is a key
of `memo`, at most `n`. Matches the binder constructor first so non-binder
leaves never perform a wasted `HashMap.contains` probe. -/
@[specialize md] def peelFuelTo (pi : Bool) (memo : @& FlatExprMap md)
    (n : Nat) (t : @& Expr md) (acc : Nat) : Nat :=
  match n with
  | 0 => acc
  | n + 1 =>
    match pi, t with
    | true, .forallE _ b _ =>
      if t.bvarB == 0 && !memo.isEmpty && memo.contains t then acc
      else peelFuelTo pi memo n b (acc + 1)
    | false, .lam _ b _ =>
      if t.bvarB == 0 && !memo.isEmpty && memo.contains t then acc
      else peelFuelTo pi memo n b (acc + 1)
    | _, _ => acc

/-- The peel fuel of a telescope loop over the body `t` of its first
binder: `peelFuelTo` against the memo its leaf consults (`sel`). It reads
the state and changes nothing (`peelFuelToM_eff`). -/
@[inline] def peelFuelToM (pi : Bool) (sel : CState md → FlatExprMap md)
    (t : Expr md) : (CheckCM md) Nat := do
  let s ← get
  pure (peelFuelTo pi (sel s) peelFuel t 0)

/-- The per-node loose-bvar bound — an `O(1)` field read. -/
@[inline] def bvarBoundM (e : Expr md) : (CheckCM md) Nat := pure e.bvarB

/-! ## Syntactic operations (the `*M` wrappers) -/

/-- `Expr.instantiate1`; the identity — the same node, by reference —
when the target has no loose bvar at or above the cursor. -/
@[inline] def inst1M (e v : Expr md) (d : Nat := 0) : (CheckCM md) (Expr md) :=
  pure (Expr.instantiate1C e v d)

/-- Bulk instantiation with the persistent result memo,
keyed by the whole argument tuple. -/
@[specialize md] def instListM (e : Expr md) (vs : List (Expr md)) (d : Nat := 0) : (CheckCM md) (Expr md) :=
  modifyGet fun s =>
    if e.bvarB ≤ d then (e, s)
    else
      match s.instC[(e, vs, d)]? with
      | some r => (r, s)
      | none =>
        let mp := s.instC
        let s := { s with instC := {} }
        let mp := if mp.size < instCCapC then mp else {}
        let r := Expr.instantiateListC e vs d
        (r, { s with instC := mp.insert (e, vs, d) r })

/-- Bulk instantiation on a reversed accumulator array (deliberately
not memoized). -/
@[inline] def instListRevM (e : Expr md) (vs : Array (Expr md)) (d : Nat := 0) :
    (CheckCM md) (Expr md) :=
  pure (Expr.instantiateRev e vs d)

@[inline] def abstract1M (e : Expr md) (d : Nat) : (CheckCM md) (Expr md) :=
  pure (Expr.abstract1C e d)

@[inline] def abstractRangeM (e : Expr md) (d k : Nat) : (CheckCM md) (Expr md) :=
  pure (Expr.abstractRangeC e d k)

@[inline] def mkAppNM (f : Expr md) (args : List (Expr md)) : (CheckCM md) (Expr md) :=
  pure (Expr.mkAppN f args)

@[inline] def instSpineM (args : List (Expr md)) (t : Nat) (e : Expr md) :
    (CheckCM md) (Expr md) :=
  pure (Expr.instSpineC args t e)

@[inline] def piResidualM (e : Expr md) (args : List (Expr md)) :
    (CheckCM md) (Option (Expr md)) :=
  pure (Expr.piResidual e args)

@[inline] def instLevelParamsM (ks : List LevelParam) (us : List Level)
    (e : Expr md) : (CheckCM md) (Expr md) :=
  pure (Expr.instLevelParams ks us e)

/-! ## Level operations

Levels are plain trees here (there is no level arena), so the level
memos are keyed structurally — the one place a non-`O(1)` hash is
paid.  The *results* are cached (`lsimpC`, `eqvC`), so a decided
comparison is never recomputed within a declaration. -/

@[inline] def substLevelTreesM (ks : List LevelParam) (us : List Level)
    (ls : List Level) : (CheckCM md) (List Level) :=
  pure (ls.map (Level.subst ks us))

/-- `simplify` through the state's memo `mp` (`lsimpC`): a hit; else a
small level by the plain walk, recorded at its root; else the memoised
walk `Level.simplifyGo` seeded with `mp`, which keeps every node it
simplifies. -/
def simplifyMemoC (mp : Std.HashMap Level Level) (u : Level) :
    Level × Std.HashMap Level Level :=
  match mp[u]? with
  | some x => (x, mp)
  | none =>
    if Level.sizeLeft Level.smallWalk u != 0 then
      let x := Level.simplify u; (x, mp.insert u x)
    else Level.simplifyGo mp u

/-- Structured prose prefix of a level-budget decline message, matched by
`Ix.Kernel.Host.limitOfCheckError` / `limitOfText` without string formatting
inside the fold's runtime closure. -/
def levelBudgetPrefix : String := "level comparison exceeded budget ("

/-- Structured message thrown on level-budget exhaustion (`.internal`). -/
def levelBudgetMsg (budget : Nat) : Msg md :=
  [.text levelBudgetPrefix, .nat budget, .text ")"]

/-! ## Zero-allocation borrowed `Std.HashMap` probes

Probe pair-keyed and triple-keyed memo maps without allocating intermediate
`Prod` keys or `Option Bool` wrappers on cache hits. Every probe is proved
propositionally equal to `mp[k]?`. -/

/-- Zero-allocation borrowed probe of `CState.defeqC` (`0` = miss, `1` = `some false`, `2` = `some true`). -/
@[inline, specialize md] def getDefeqC (mp : @& FlatDefeqMap md)
    (a b : @& Expr md) : UInt8 :=
  mp.getDefeq a b

theorem getDefeqC_eq (mp : FlatDefeqMap md) (a b : Expr md) :
    (match getDefeqC mp a b with | 2 => some true | 1 => some false | _ => none) =
      mp[(a, b)]? := rfl

/-- Direct borrowed bucket probe for `eqvC` (`0` = miss, `1` = `some false`, `2` = `some true`). -/
def findBucketEqv (l r : @& Level) :
    @& Std.DHashMap.Internal.AssocList (Level × Level) (fun _ => Bool) → UInt8
  | .nil => 0
  | .cons k v t =>
    if k.1 == l && k.2 == r then (if v then 2 else 1)
    else findBucketEqv l r t

/-- Zero-allocation borrowed probe of `CState.eqvC`. -/
@[inline] def getEqvC (mp : @& Std.HashMap (Level × Level) Bool) (l r : @& Level) : UInt8 :=
  if mp.isEmpty then 0
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash l) (hash r)
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketEqv l r buckets[idx.1]

private theorem findBucketEqv_eq (l r : Level)
    (bkt : Std.DHashMap.Internal.AssocList (Level × Level) (fun _ => Bool)) :
    (match findBucketEqv l r bkt with | 2 => some true | 1 => some false | _ => none) =
      bkt.get? (l, r) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketEqv Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (l, r)) = (k.1 == l && k.2 == r) := rfl
    rw [hbeq]
    cases k.1 == l && k.2 == r
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · cases v <;> rfl

theorem getEqvC_eq (mp : Std.HashMap (Level × Level) Bool) (l r : Level) :
    (match getEqvC mp l r with | 2 => some true | 1 => some false | _ => none) =
      mp[(l, r)]? := by
  unfold getEqvC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (l, r))]
    rfl
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketEqv_eq l r _

/-- Direct borrowed bucket probe for `constTyAt` / `constValAt`. -/
@[specialize md] def findBucketPairExpr (n : @& Key md) (us : @& List Level) :
    @& Std.DHashMap.Internal.AssocList (Key md × List Level) (fun _ => Expr md) → Option (Expr md)
  | .nil => none
  | .cons k v t =>
    if k.1 == n && k.2 == us then some v
    else findBucketPairExpr n us t

/-- Zero-allocation borrowed probe of `(Key md × List Level)` memo maps. -/
@[inline, specialize md] def getPairExprC (mp : @& Std.HashMap (Key md × List Level) (Expr md))
    (n : @& Key md) (us : @& List Level) : Option (Expr md) :=
  if mp.isEmpty then none
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash n) (hash us)
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketPairExpr n us buckets[idx.1]

private theorem findBucketPairExpr_eq (n : Key md) (us : List Level)
    (bkt : Std.DHashMap.Internal.AssocList (Key md × List Level) (fun _ => Expr md)) :
    findBucketPairExpr n us bkt = bkt.get? (n, us) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketPairExpr Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (n, us)) = (k.1 == n && k.2 == us) := rfl
    rw [hbeq]
    cases k.1 == n && k.2 == us
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

theorem getPairExprC_eq (mp : Std.HashMap (Key md × List Level) (Expr md))
    (n : Key md) (us : List Level) :
    getPairExprC mp n us = mp[(n, us)]? := by
  unfold getPairExprC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (n, us))]
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketPairExpr_eq n us _

/-- Direct borrowed bucket probe for `ruleRhsAt` / `ruleBodyAt`. -/
@[specialize md] def findBucketTripleExpr (c j : @& Key md) (us : @& List Level) :
    @& Std.DHashMap.Internal.AssocList (Key md × Key md × List Level) (fun _ => Expr md) →
    Option (Expr md)
  | .nil => none
  | .cons k v t =>
    if k.1 == c && (k.2.1 == j && k.2.2 == us) then some v
    else findBucketTripleExpr c j us t

/-- Zero-allocation borrowed probe of `(Key md × Key md × List Level)` memo maps. -/
@[inline, specialize md] def getTripleExprC
    (mp : @& Std.HashMap (Key md × Key md × List Level) (Expr md))
    (c j : @& Key md) (us : @& List Level) : Option (Expr md) :=
  if mp.isEmpty then none
  else
    let buckets := mp.inner.inner.buckets
    let h := mixHash (hash c) (mixHash (hash j) (hash us))
    let idx := Std.DHashMap.Internal.mkIdx buckets.size mp.inner.wf.size_buckets_pos h
    findBucketTripleExpr c j us buckets[idx.1]

private theorem findBucketTripleExpr_eq (c j : Key md) (us : List Level)
    (bkt : Std.DHashMap.Internal.AssocList (Key md × Key md × List Level) (fun _ => Expr md)) :
    findBucketTripleExpr c j us bkt = bkt.get? (c, j, us) := by
  induction bkt with
  | nil => rfl
  | cons k v t ih =>
    unfold findBucketTripleExpr Std.DHashMap.Internal.AssocList.get?
    have hbeq : (k == (c, j, us)) = (k.1 == c && (k.2.1 == j && k.2.2 == us)) := rfl
    rw [hbeq]
    cases k.1 == c && (k.2.1 == j && k.2.2 == us)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
    · rfl

theorem getTripleExprC_eq (mp : Std.HashMap (Key md × Key md × List Level) (Expr md))
    (c j : Key md) (us : List Level) :
    getTripleExprC mp c j us = mp[(c, j, us)]? := by
  unfold getTripleExprC
  by_cases hemp : mp.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    rw [Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hemp (c, j, us))]
  · simp only [hemp]
    rcases mp with ⟨⟨raw, wf⟩⟩
    exact findBucketTripleExpr_eq c j us _

/-- Level equivalence with a persistent result cache and per-direction
work budget (`s.core.levelBudget`): simplify both sides, compare, then
run `Level.leqCoreB` independently in each direction (short-circuiting on
`false`, throwing `.internal (levelBudgetMsg b)` on budget exhaustion).

The `l == r` head test is official's `is_equivalent` disjunct
(`level.cpp:518`) and costs one pointer compare on shared levels.
`isEquivLM` deliberately stays faithful to `Level.isEquiv` on every `.ok`
return (no `.zero` short-circuit via `isZero` here, so `isEquivLM_eff`
and all `DiscC` proofs remain verbatim). -/
@[specialize md] def isEquivLM (l r : Level) : (CheckCM md) (Option Bool) := do
  if l == r then pure (some true) else
  let s ← get
  match (match getEqvC s.eqvC l r with | 2 => some true | 1 => some false | _ => none) with
  | some b => pure (some b)
  | none =>
    let mp := s.lsimpC
    let ec := s.eqvC
    let budget := s.core.levelBudget
    let s := { s with lsimpC := {}, eqvC := {} }
    let (ls, mp) := simplifyMemoC mp l
    let (rs, mp) := simplifyMemoC mp r
    if ls == rs then
      set { s with lsimpC := mp, eqvC := ec.insert (l, r) true }
      pure (some true)
    else
      match Level.leqCoreB budget Level.defaultFuel ls rs 0 with
      | none => throw (.internal (levelBudgetMsg budget))
      | some (some false) =>
        set { s with lsimpC := mp, eqvC := ec.insert (l, r) false }
        pure (some false)
      | some (some true) =>
        match Level.leqCoreB budget Level.defaultFuel rs ls 0 with
        | none => throw (.internal (levelBudgetMsg budget))
        | some (some b) =>
          set { s with lsimpC := mp, eqvC := ec.insert (l, r) b }
          pure (some b)
        | some none =>
          set { s with lsimpC := mp, eqvC := ec }
          pure none
      | some none =>
        set { s with lsimpC := mp, eqvC := ec }
        pure none

/-- Budgeted one-directional level comparison (`l ≤ r`), for inductive
field-universe checks outside `isEquivLM` (`SumInstallF`, `Tier/Ind`).
Throws `.internal (levelBudgetMsg b)` on budget exhaustion and
`.internal "fuel exhausted: level comparison"` on `defaultFuel` exhaustion. -/
@[specialize md] def isLeqLM (l r : Level) : (CheckCM md) Bool := do
  let s ← get
  let mp := s.lsimpC
  let budget := s.core.levelBudget
  let s := { s with lsimpC := {} }
  let (ls, mp) := simplifyMemoC mp l
  let (rs, mp) := simplifyMemoC mp r
  match Level.leqCoreB budget Level.defaultFuel ls rs 0 with
  | none => throw (.internal (levelBudgetMsg budget))
  | some none =>
    set { s with lsimpC := mp }
    throw (.internal "fuel exhausted: level comparison")
  | some (some b) =>
    set { s with lsimpC := mp }
    pure b

/-- Pointwise `isEquivLM`. -/
@[specialize md] def isEquivListLM : List Level → List Level → (CheckCM md) (Option Bool)
  | [], [] => pure (some true)
  | l :: ls, r :: rs => do
    match ← isEquivLM l r with
    | none => pure none
    | some false => pure (some false)
    | some true => isEquivListLM ls rs
  | _, _ => pure (some false)

/-- **The level `l`, hash-consed**: the object of the table equal to `l`
when there is one, else `l`, now recorded. In the logic it is `l` on
every branch (a hit is returned only after `==`, which is lawful, has
confirmed it), so no statement sees it (`internLM_eff`). -/
@[inline] def internLM (l : Level) : (CheckCM md) Level :=
  modifyGet fun s =>
    match s.lvlIntern[l]? with
    | some l' => if l' == l then (l', s) else (l, s)
    | none => (l, { s with lvlIntern := s.lvlIntern.insert l l })

/-! ## Lazy stored-constant instantiations -/

/-- Decide whether substituting `ks ↦ us` is the identity on every level
parameter (including `us = []`, `ks = []`, and polymorphic identity calls
`[0, 1, ...] ↦ [.param 0, .param 1, ...]`). -/
@[inline] def isIdLevelSubstS : List LevelParam → List Level → Bool
  | _, [] => true
  | [], _ => true
  | k :: ks, .param k' :: us => k == k' && isIdLevelSubstS ks us
  | _ :: _, _ :: _ => false

theorem level_subst_go_of_isIdLevelSubstS :
    ∀ (ks : List LevelParam) (us : List Level) (n : LevelParam),
      isIdLevelSubstS ks us = true → Level.subst.go ks us n = .param n
  | [], [], _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | k :: ks, .param k' :: us, n, h => by
    simp only [isIdLevelSubstS, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Level.subst.go]
    split
    · next heq => rw [← h.1, heq]
    · exact level_subst_go_of_isIdLevelSubstS ks us n h.2
  | _ :: _, .zero :: _, _, h | _ :: _, .succ _ :: _, _, h
  | _ :: _, .max _ _ :: _, _, h | _ :: _, .imax _ _ :: _, _, h => by
    simp [isIdLevelSubstS] at h

theorem level_subst_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) : ∀ l : Level, Level.subst ks us l = l
  | .zero => rfl
  | .param n => level_subst_go_of_isIdLevelSubstS ks us n h
  | .succ l => by simp only [Level.subst, level_subst_of_isIdLevelSubstS h l]
  | .max a b => by
    simp only [Level.subst, level_subst_of_isIdLevelSubstS h a, level_subst_of_isIdLevelSubstS h b]
  | .imax a b => by
    simp only [Level.subst, level_subst_of_isIdLevelSubstS h a, level_subst_of_isIdLevelSubstS h b]

theorem level_substPW_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) (pw : PropWhen) :
    Level.substPW ks us pw = pw := by
  unfold Level.substPW
  have hfn : (fun n => Level.zeronessOf (Level.subst.go ks us n)) = (fun n => .ifAllZero [n]) :=
    funext fun n => by rw [level_subst_go_of_isIdLevelSubstS ks us n h]; rfl
  rw [hfn]
  exact PropWhen.bindZ_unit pw

theorem instantiateLevelParams_of_isIdLevelSubstS {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubstS ks us = true) : ∀ (e : Expr md), e.instantiateLevelParams ks us = e
  | .bvar _ => rfl
  | .fvar _ ty => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty]
  | .sort u => by simp only [Expr.instantiateLevelParams, level_subst_of_isIdLevelSubstS h u]
  | .const _ vs => by
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, level_subst_of_isIdLevelSubstS h v, ih]
  | .app f a => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h f,
      instantiateLevelParams_of_isIdLevelSubstS h a]
  | .lam ty body m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h body, level_substPW_of_isIdLevelSubstS h m.pw]
  | .forallE ty body m => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h body, level_substPW_of_isIdLevelSubstS h m.pw]
  | .letE ty val body _ => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h ty,
      instantiateLevelParams_of_isIdLevelSubstS h val,
      instantiateLevelParams_of_isIdLevelSubstS h body]
  | .lit _ => rfl
  | .proj _ _ sub => by
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_isIdLevelSubstS h sub]

theorem level_subst_of_not_hasParam {ks : List LevelParam} {us : List Level} :
    ∀ {u : Level}, levelHasParam u = false → Level.subst ks us u = u
  | .zero, _ => rfl
  | .param _, h => by simp [levelHasParam] at h
  | .succ l, h => by
    simp only [levelHasParam] at h
    simp only [Level.subst, level_subst_of_not_hasParam h]
  | .max a b, h => by
    simp only [levelHasParam, Bool.or_eq_false_iff] at h
    simp only [Level.subst, level_subst_of_not_hasParam h.1, level_subst_of_not_hasParam h.2]
  | .imax a b, h => by
    simp only [levelHasParam, Bool.or_eq_false_iff] at h
    simp only [Level.subst, level_subst_of_not_hasParam h.1, level_subst_of_not_hasParam h.2]

theorem instantiateLevelParams_of_not_hasLP {ks : List LevelParam} {us : List Level} :
    ∀ {e : Expr md}, e.hasLP = false → e.instantiateLevelParams ks us = e
  | .bvar _, _ => rfl
  | .lit _, _ => rfl
  | .fvar _ ty, h => by
    simp only [Expr.hasLP_fvar] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h]
  | .sort u, h => by
    simp only [Expr.hasLP_sort] at h
    simp only [Expr.instantiateLevelParams, level_subst_of_not_hasParam h]
  | .const _ vs, h => by
    simp only [Expr.hasLP_const] at h
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [levelsHaveParam, Bool.or_eq_false_iff] at h
      simp only [List.map_cons, level_subst_of_not_hasParam h.1, ih h.2]
  | .app f a, h => by
    simp only [Expr.hasLP_app, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1,
      instantiateLevelParams_of_not_hasLP h.2]
  | .lam ty body m, h => by
    simp only [Expr.hasLP_lam, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, Level.substPW_eq_self h.2]
  | .forallE ty body m, h => by
    simp only [Expr.hasLP_forallE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, Level.substPW_eq_self h.2]
  | .letE ty val body _, h => by
    simp only [Expr.hasLP_letE, Bool.or_eq_false_iff] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h.1.1,
      instantiateLevelParams_of_not_hasLP h.1.2, instantiateLevelParams_of_not_hasLP h.2]
  | .proj _ _ sub, h => by
    simp only [Expr.hasLP_proj] at h
    simp only [Expr.instantiateLevelParams, instantiateLevelParams_of_not_hasLP h]

theorem instantiateLevelParams_of_skip {ks : List LevelParam} {us : List Level} {e : Expr md}
    (h : (isIdLevelSubstS ks us || !e.hasLP) = true) :
    e.instantiateLevelParams ks us = e := by
  rcases Bool.or_eq_true_iff.mp h with hid | hlp
  · exact instantiateLevelParams_of_isIdLevelSubstS hid e
  · exact instantiateLevelParams_of_not_hasLP (Bool.not_eq_true' _ ▸ hlp)

/-- The level-instantiated *type* of an already-looked-up stored constant `n`,
short-circuiting identity level substitutions and LP-free types directly by
pointer (zero `(n, us)` tuple allocation, zero `constTyAt` probe/insert, zero
`instLevelParamsXP`). -/
@[specialize md] def constTyAtWithM (n : Key md) (cv : ConstantVal md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !cv.type.hasLP then pure cv.type
  else do
    let hit? ← modifyGet fun s => (getPairExprC s.constTyAt n us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us cv.type
      modify fun s =>
        let mp := s.constTyAt
        let s := { s with constTyAt := ∅ }
        { s with constTyAt := mp.insert (n, us) i }
      pure i

/-- The level-instantiated *type* of the stored constant `n`.
Short-circuits `us = []` directly through `fe.find?` + O(1) `!hasLP` cutoff
(zero `(n, [])` tuple allocation, zero `constTyAt` HashMap probe/insert). -/
@[specialize md] def constTyAtM (fe : FEnv md) (_nI : Key md) (n : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? n with
    | some ci =>
      let cv := ci.toConstantVal
      instLevelParamsM cv.levelParams [] cv.type
    | none => throw (.internal "constTyAtM: unknown constant")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.constTyAt[(n, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? n with
      | some ci =>
        let cv := ci.toConstantVal
        let i ← instLevelParamsM cv.levelParams us cv.type
        modify fun s =>
          let mp := s.constTyAt
          let s := { s with constTyAt := ∅ }
          { s with constTyAt := mp.insert (n, us) i }
        pure i
      | none => throw (.internal "constTyAtM: unknown constant")

/-- The level-instantiated *value* of an already-looked-up stored definition `n`,
short-circuiting identity level substitutions and LP-free values directly by
pointer (zero `(n, us)` tuple allocation, zero `constValAt` probe/insert, zero
`instLevelParamsXP`). -/
@[specialize md] def constValAtWithM (n : Key md) (cv : ConstantVal md) (v : Expr md)
    (us : List Level) : (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !v.hasLP then pure v
  else do
    let hit? ← modifyGet fun s => (getPairExprC s.constValAt n us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us v
      modify fun s =>
        let mp := s.constValAt
        let s := { s with constValAt := ∅ }
        { s with constValAt := mp.insert (n, us) i }
      pure i

/-- The level-instantiated *value* of the stored definition `n`.
Short-circuits `us = []` directly through `fe.find?` + O(1) `!hasLP` cutoff. -/
@[specialize md] def constValAtM (fe : FEnv md) (_nI : Key md) (n : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? n with
    | some (.defnInfo cv v _) => instLevelParamsM cv.levelParams [] v
    | _ => throw (.internal "constValAtM: not a stored definition")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.constValAt[(n, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? n with
      | some (.defnInfo cv v _) =>
        let i ← instLevelParamsM cv.levelParams us v
        modify fun s =>
          let mp := s.constValAt
          let s := { s with constValAt := ∅ }
          { s with constValAt := mp.insert (n, us) i }
        pure i
      | _ => throw (.internal "constValAtM: not a stored definition")

/-- The level-instantiated right-hand side of an already-looked-up recursor rule
`rl` for constructor `j` of stored recursor `c`, short-circuiting identity level
substitutions and LP-free right-hand sides directly by pointer. -/
@[specialize md] def ruleRhsAtWithM (c j : Key md) (cv : ConstantVal md) (rl : RecRule md)
    (us : List Level) : (CheckCM md) (Expr md) :=
  if isIdLevelSubstS cv.levelParams us || !rl.rhs.hasLP then pure rl.rhs
  else do
    let hit? ← modifyGet fun s => (getTripleExprC s.ruleRhsAt c j us, s)
    match hit? with
    | some i => pure i
    | none =>
      let i ← instLevelParamsM cv.levelParams us rl.rhs
      modify fun s =>
        let mp := s.ruleRhsAt
        let s := { s with ruleRhsAt := ∅ }
        { s with ruleRhsAt := mp.insert (c, j, us) i }
      pure i

/-- The level-instantiated right-hand side of the rule for constructor
`j` of the stored recursor `c`. -/
@[specialize md] def ruleRhsAtM (fe : FEnv md) (_cI _jI : Key md) (c j : Key md) (us : List Level) :
    (CheckCM md) (Expr md) :=
  match us with
  | [] =>
    match fe.find? c with
    | some (.recInfo cv _ _ rules) =>
      match rules.find? (fun r' => r'.ctor == j) with
      | some rl => instLevelParamsM cv.levelParams [] rl.rhs
      | none => throw (.internal "ruleRhsAtM: no rule for constructor")
    | _ => throw (.internal "ruleRhsAtM: not a stored recursor")
  | _ :: _ => do
    let hit? ← modifyGet fun s => (s.ruleRhsAt[(c, j, us)]?, s)
    match hit? with
    | some i => pure i
    | none =>
      match fe.find? c with
      | some (.recInfo cv _ _ rules) =>
        match rules.find? (fun r' => r'.ctor == j) with
        | some rl =>
          let i ← instLevelParamsM cv.levelParams us rl.rhs
          modify fun s =>
            let mp := s.ruleRhsAt
            let s := { s with ruleRhsAt := ∅ }
            { s with ruleRhsAt := mp.insert (c, j, us) i }
          pure i
        | none => throw (.internal "ruleRhsAtM: no rule for constructor")
      | _ => throw (.internal "ruleRhsAtM: not a stored recursor")

/-! ## B12: Recursor rule-body prefix folding and direct ι-β helpers -/

/-- Drop the last `k` arguments of an application spine by pointer (zero allocation). -/
def dropArgsC : Nat → Expr md → Expr md
  | k + 1, .app f _ .. => dropArgsC k f
  | _, e => e

/-- Peel `k` leading `λ`-binders by pointer (zero allocation). -/
def lamBodyN : Nat → Expr md → Expr md
  | k + 1, .lam _ body _ .. => lamBodyN k body
  | _, e => e

/-- Check whether `e` has `k` leading `λ`-binders whose substituted `PropWhen`
all satisfy `mode.betaSkip`. Short-circuits `.trusted` without touching levels
and `.never` without allocating `Level.substPW`. -/
@[specialize mode md] def allLamBetaSkip (mode : CheckMode)
    (lps : @& List LevelParam) (us : @& List Level) : Nat → @& Expr md → Bool
  | 0, _ => true
  | k + 1, .lam _ body mb .. =>
    (match mode with
     | .trusted => true
     | .verified => mb.pw.isNever || (Level.substPW lps us mb.pw).isNever) &&
    allLamBetaSkip mode lps us k body
  | _ + 1, _ => false

theorem substPW_never (lps : List LevelParam) (us : List Level) :
    Level.substPW lps us .never = .never := by
  unfold Level.substPW
  exact PropWhen.bindZ_never _

theorem verified_betaSkip_short (lps : List LevelParam) (us : List Level) (pw : PropWhen) :
    (pw.isNever || (Level.substPW lps us pw).isNever) = (Level.substPW lps us pw).isNever := by
  cases h : pw.isNever with
  | false => rfl
  | true =>
    have hp : pw = .never := PropWhen.isNever_iff.mp h
    rw [hp, substPW_never, PropWhen.isNever_never]
    rfl

/-- Fast level-parameter substitution for plain recursor rules' constructor
level parameters (`(params.map Level.param).map (Level.subst ks us)`),
eliminating intermediate `List Level` allocations for 0/1-parameter constructors. -/
@[inline] def substLevelParamsC (ks : @& List LevelParam) (us : @& List Level) :
    List LevelParam → List Level
  | [] => []
  | [p] =>
    match ks, us with
    | k₀ :: _, [_] => if p == k₀ then us else [Level.subst.go ks us p]
    | k₀ :: k₁ :: _, _ :: uTail =>
      match uTail with
      | [_] =>
        if p == k₀ then [Level.subst.go ks us p]
        else if p == k₁ then uTail
        else [Level.subst.go ks us p]
      | _ => [Level.subst.go ks us p]
    | _, _ => [Level.subst.go ks us p]
  | params => params.map (Level.subst.go ks us)

theorem substLevelParamsC_eq (ks : List LevelParam) (us : List Level)
    (params : List LevelParam) :
    substLevelParamsC ks us params = (params.map Level.param).map (Level.subst ks us) := by
  rw [List.map_map]
  have hcomp : Level.subst ks us ∘ Level.param = Level.subst.go ks us := rfl
  rw [hcomp]
  cases params with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil =>
      unfold substLevelParamsC
      cases ks with
      | nil => rfl
      | cons k₀ ks' =>
        cases us with
        | nil => rfl
        | cons u₀ us' =>
          cases us' with
          | nil =>
            dsimp only
            by_cases h : p = k₀
            · subst h; simp [Level.subst.go]
            · simp [h]
          | cons u₁ us'' =>
            cases ks' with
            | nil => rfl
            | cons k₁ ks'' =>
              cases us'' with
              | nil =>
                dsimp only
                by_cases h0 : p = k₀
                · subst h0; simp
                · by_cases h1 : p = k₁
                  · subst h1
                    simp [h0, Ne.symm h0, Level.subst.go]
                  · simp [h0, h1]
              | cons _ _ => rfl
    | cons _ _ => rfl

/-- The prefix node `r.{us} #(k + m - 1) … #k` (`m` arguments, the last `bvar k`). -/
def prefixNode (r : Key md) (us : List Level) : Nat → Nat → Expr md
  | 0, _ => .const r us
  | m + 1, k => .app (prefixNode r us m (k + 1)) (.bvar k)

/-- Decide whether `e` is the prefix node `prefixNode r us m k`. -/
@[specialize md] def prefixNodeB (r : @& Key md) (us : @& List Level) :
    Nat → Nat → @& Expr md → Bool
  | 0, _, .const n vs .. => n == r && vs == us
  | m + 1, k, .app f (.bvar i ..) .. => i == k && prefixNodeB r us m (k + 1) f
  | _, _, _ => false

/-- The plain descent of `foldPrefixC` (B12 / con-leche #670): replaces every
hypothesis prefix `r.{us} #(k + rP - 1) … #k` by `bvar (k + rP)`. -/
def foldPrefixP (r : Key md) (us : List Level) (rP : Nat) (e : Expr md) (k : Nat) : Expr md :=
  if e.bvarB ≤ k then e else
  match e with
  | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. =>
    if prefixNodeB r us rP k (.app f a) then Expr.mkBvar (k + rP)
    else Expr.mkApp (foldPrefixP r us rP f k) (foldPrefixP r us rP a k)
  | .lam ty body m .. =>
    Expr.mkLam (foldPrefixP r us rP ty k) (foldPrefixP r us rP body (k + 1)) m
  | .forallE ty body m .. =>
    Expr.mkForallE (foldPrefixP r us rP ty k) (foldPrefixP r us rP body (k + 1)) m
  | .letE ty val body l .. =>
    Expr.mkLetE (foldPrefixP r us rP ty k) (foldPrefixP r us rP val k)
      (foldPrefixP r us rP body (k + 1)) l
  | .proj sn i sub .. => Expr.mkProj sn i (foldPrefixP r us rP sub k)

theorem foldPrefixP_cut {r : Key md} {us : List Level} {rP : Nat} {e : Expr md} {k : Nat}
    (h : e.bvarB ≤ k) : foldPrefixP r us rP e k = e := by
  rw [foldPrefixP.eq_def]; simp [h]

/-- Child step of `foldPrefixXP`: cutoff, compound test, exclusivity read. -/
@[inline] def enterFP (r : @& Key md) (us : @& List Level) (rP : Nat) (e : @& Expr md) (k : Nat)
    (memo : Expr.MemoXP (foldPrefixP r us rP))
    (rec : (hcut : ¬ e.bvarB ≤ k) → Squash (Expr.ResXP (foldPrefixP r us rP) e k)) :
    Squash (Expr.ResXP (foldPrefixP r us rP) e k) :=
  if hcut : e.bvarB ≤ k then Squash.mk (⟨e, (foldPrefixP_cut hcut).symm⟩, memo)
  else if !Expr.isCompound e then rec hcut
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e k fun _ => rec hcut

/-- Memoized DAG walk for `foldPrefixC`. -/
@[specialize md] def foldPrefixXP (r : @& Key md) (us : @& List Level) (rP : Nat)
    (memo : Expr.MemoXP (foldPrefixP r us rP))
    (e : @& Expr md) (k : Nat) (hcut : ¬ e.bvarB ≤ k) :
    Squash (Expr.ResXP (foldPrefixP r us rP) e k) :=
  match hm : e with
  | .bvar i .. => Squash.mk (⟨.bvar i, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. => Squash.mk (⟨.fvar idx ty, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .sort u .. => Squash.mk (⟨.sort u, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .const n us' .. => Squash.mk (⟨.const n us', by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [foldPrefixP]; simp [hcut]⟩, memo)
  | .app f a .. =>
    if hp : prefixNodeB r us rP k e then
      Squash.mk (⟨Expr.mkBvar (k + rP), by rw [hm] at hp; rw [foldPrefixP]; simp [hcut, hp]⟩, memo)
    else
    enterFP r us rP f k memo (fun h => foldPrefixXP r us rP memo f k h) |>.lift fun (⟨f', hf⟩, memo) =>
    enterFP r us rP a k memo (fun h => foldPrefixXP r us rP memo a k h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨Expr.mkApp f' a', by rw [hm] at hp; rw [foldPrefixP]; simp [hcut, hp, hf, ha, Expr.mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkLam ty' b' m, by rw [foldPrefixP]; simp [hcut, ht, hb, Expr.mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkForallE ty' b' m, by rw [foldPrefixP]; simp [hcut, ht, hb, Expr.mkForallE]⟩, memo)
  | .letE ty val body l .. =>
    enterFP r us rP ty k memo (fun h => foldPrefixXP r us rP memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterFP r us rP val k memo (fun h => foldPrefixXP r us rP memo val k h) |>.lift fun (⟨v', hv⟩, memo) =>
    enterFP r us rP body (k + 1) memo (fun h => foldPrefixXP r us rP memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨Expr.mkLetE ty' v' b' l, by rw [foldPrefixP]; simp [hcut, ht, hv, hb, Expr.mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterFP r us rP sub k memo (fun h => foldPrefixXP r us rP memo sub k h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨Expr.mkProj sn i s', by rw [foldPrefixP]; simp [hcut, hs, Expr.mkProj]⟩, memo)

/-- Fold every induction-hypothesis prefix `r.{us} #(k + rP - 1) … #k` inside `e`
into `bvar (k + rP)` in one memoized DAG walk. -/
@[specialize md] def foldPrefixC (r : Key md) (us : List Level) (rP : Nat)
    (e : @& Expr md) (k : Nat) : Expr md :=
  if hcut : e.bvarB ≤ k then e else
  Expr.resTerm (foldPrefixXP r us rP none e k hcut)

theorem foldPrefixC_eqP (r : Key md) (us : List Level) (rP : Nat) (e : Expr md) (k : Nat) :
    foldPrefixC r us rP e k = foldPrefixP r us rP e k := by
  rw [foldPrefixC]
  split
  · rename_i hcut; exact (foldPrefixP_cut hcut).symm
  · exact Expr.resTerm_eq _

/-- Canonical folded rule body (specification value cached by `ruleBodyAtWithM`). -/
def foldedRuleBody (c : Key md) (lps : List LevelParam) (us : List Level)
    (rP : Nat) (rl : RecRule md) : Expr md :=
  foldPrefixP c us rP
    ((lamBodyN (rP + rl.nfields) rl.rhs).instantiateLevelParams lps us) rl.nfields

/-- The level-instantiated, prefix-folded body of recursor rule `rl` under its
`rP + rl.nfields` outer `λ`-binders (B12 / con-leche #670). Short-circuits
non-recursive rules with identity/LP-free bodies directly by pointer without
touching `ruleBodyAt`. -/
@[specialize md] def ruleBodyAtWithM (c j : Key md) (cv : ConstantVal md) (rl : RecRule md)
    (rP : Nat) (us : List Level) : (CheckCM md) (Expr md) :=
  let rawBody := lamBodyN (rP + rl.nfields) rl.rhs
  let skipInst := isIdLevelSubstS cv.levelParams us || !rawBody.hasLP
  if rawBody.bvarB ≤ rl.nfields && skipInst then pure rawBody
  else do
    let hit? ← modifyGet fun s => (getTripleExprC s.ruleBodyAt c j us, s)
    match hit? with
    | some i => pure i
    | none =>
      let b := if skipInst then rawBody else Expr.instLevelParams cv.levelParams us rawBody
      let i := foldPrefixC c us rP b rl.nfields
      modify fun s =>
        let mp := s.ruleBodyAt
        let s := { s with ruleBodyAt := ∅ }
        { s with ruleBodyAt := mp.insert (c, j, us) i }
      pure i

/-- Drop the environment-dependent caches (an environment transition
inside a declaration).  The environment-independent components — the
level-operation memos, whose entries are exact — survive. -/
@[inline] def CState.flushed (s : CState md) : CState md :=
  { s with
      constTyAt := {}, constValAt := {}, ruleRhsAt := {}, ruleBodyAt := {},
      whnfCoreC := {}, whnfCoreCheapC := {}, whnfC := {}, inferC := {}, inferIOC := {},
      defeqC := {}, annotC := {}, instC := {} }

@[inline] def flushC : (CheckCM md) Unit := modify (·.flushed)

/-- Drop every memo cache while keeping `core`. -/
@[inline] def CState.reset (s : CState md) : CState md := { core := s.core }

/-- Start a declaration from a fresh memo state (preserving `core`): the step
of the declaration fold then reads no memo from the state it is given
(`annotDeclStep_state_irrel`), and phase A's results depend only on the
declaration, the index, and `core`.  The flushes inside a block (an environment
transition) keep the level memos. -/
@[inline] def resetC : (CheckCM md) Unit := modify (·.reset)


/-! ## The parsed-index driver's syntactic guards

`Expr.constsResolveF` as a memoized `Expr` DAG walk (the counterpart
of `constsResolveFIGo`): the tree-walking `Expr` version is what makes
the `Expr`-typed driver quadratic — or worse — on shared declarations.

The walk is the substitution walks' design over a `Bool`
(`IxCK/Kernel/Cached/ExprOpsC.lean`, "The `Bool`-valued walks"): a plain
descent `constsResolveFP`, a child step that reads `withExclusive`
(`IxCK/Kernel/Exclusive.lean`) on the BORROWED node, and a walk
carrying its own proof against the plain descent, memoising only what
the read reports shared, under the node's address as key.  There is no
cutoff — no cached field decides whether a constant resolves — so the
structural per-call `Std.HashMap` this replaced recorded
EVERY node it met, leaves included; this walk decides `bvar`, `sort`,
`lit` and `const` directly, never records them, and probes only a
compound node (`fvar` included: its annotation is descended) that
`withExclusive` reports shared.  `fe` is read-only and borrowed. -/

/-- The plain descent of `constsResolveFC`: the reference the walk is
verified against (`constsResolveFP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to
`Expr.constsResolveF`). -/
def constsResolveFP (fe : FEnv md) (e : Expr md) : Bool :=
  match e with
  | .bvar .. | .sort .. => true
  | .lit (.natVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome
  | .lit (.strVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome
  | .const nm _ .. => (fe.find? nm).isSome
  | .fvar _ ty .. => constsResolveFP fe ty
  | .app f a .. => constsResolveFP fe f && constsResolveFP fe a
  | .lam ty body _ .. | .forallE ty body _ .. =>
    constsResolveFP fe ty && constsResolveFP fe body
  | .letE ty val body .. =>
    constsResolveFP fe ty && constsResolveFP fe val && constsResolveFP fe body
  | .proj sn _ sub .. => (fe.find? sn).isSome && constsResolveFP fe sub

/-- Non-compound child of `constsResolveFXP` handled inline without pair allocation. -/
@[inline] def leafCRF (fe : @& (FEnv md)) (e : @& (Expr md))
    (hc : (!Expr.isCompoundF e) = true) :
    { r : Bool // r = constsResolveFP fe e } :=
  match e with
  | .bvar .. | .sort .. => ⟨true, by rw [constsResolveFP]⟩
  | .lit (.natVal _) .. =>
    ⟨(fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome, by rw [constsResolveFP]⟩
  | .lit (.strVal _) .. =>
    ⟨(fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome, by rw [constsResolveFP]⟩
  | .const nm _ .. => ⟨(fe.find? nm).isSome, by rw [constsResolveFP]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [Expr.isCompoundF])

/-- The child step of `constsResolveFXP`: the compound test, then the
exclusivity read (there is no cutoff). -/
@[inline] def enterCRF (fe : @& (FEnv md)) (e : @& (Expr md))
    (memo : Expr.MemoB0 (constsResolveFP fe))
    (rec : Unit → Squash (Expr.ResB0 (constsResolveFP fe) e)) :
    Squash (Expr.ResB0 (constsResolveFP fe) e) :=
  if hc : !Expr.isCompoundF e then Squash.mk (leafCRF fe e hc, memo) else
  withExcl e fun excl =>
    if excl then rec () else memo.shared e fun _ => rec ()

/-- The walk of `constsResolveFC`. -/
@[specialize md] def constsResolveFXP (fe : @& (FEnv md)) (memo : Expr.MemoB0 (constsResolveFP fe))
    (e : @& (Expr md)) : Squash (Expr.ResB0 (constsResolveFP fe) e) :=
  match e with
  | .fvar _ ty .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    Squash.mk (⟨rt, by rw [constsResolveFP, ← ht]⟩, memo)
  | .app f a .. =>
    enterCRF fe f memo (fun _ => constsResolveFXP fe memo f) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterCRF fe a memo (fun _ => constsResolveFXP fe memo a) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [constsResolveFP, ← hf, ← ha, Bool.true_and]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← hf, Bool.false_and]⟩, memo)
  | .lam ty body _ .. | .forallE ty body _ .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterCRF fe body memo (fun _ => constsResolveFXP fe memo body) |>.lift
        fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [constsResolveFP, ← ht, ← hb, Bool.true_and]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← ht, Bool.false_and]⟩, memo)
  | .letE ty val body .. =>
    enterCRF fe ty memo (fun _ => constsResolveFXP fe memo ty) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterCRF fe val memo (fun _ => constsResolveFXP fe memo val) |>.lift
        fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterCRF fe body memo (fun _ => constsResolveFXP fe memo body) |>.lift
          fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [constsResolveFP, ← ht, ← hv, ← hb]; simp⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [constsResolveFP, ← ht, ← hv]; simp⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [constsResolveFP, ← ht]; simp⟩, memo)
  | .proj sn _ sub .. =>
    if hfind : (fe.find? sn).isSome = true then
      enterCRF fe sub memo (fun _ => constsResolveFXP fe memo sub) |>.lift
        fun (⟨rs, hs⟩, memo) =>
      Squash.mk (⟨rs, by rw [constsResolveFP, ← hs, hfind, Bool.true_and]⟩, memo)
    else
      Squash.mk (⟨false, by rw [constsResolveFP]; simp [hfind]⟩, memo)
  | .bvar i => Squash.mk (leafCRF fe (.bvar i) rfl, memo)
  | .sort u => Squash.mk (leafCRF fe (.sort u) rfl, memo)
  | .lit l => Squash.mk (leafCRF fe (.lit l) rfl, memo)
  | .const nm us => Squash.mk (leafCRF fe (.const nm us) rfl, memo)

/-- The cached `Expr.constsResolveF fe` (one memoized DAG walk). -/
@[specialize md] def constsResolveFC (fe : FEnv md) (e : Expr md) : Bool :=
  Expr.resBool (constsResolveFXP fe none e)

/-- Count remaining compound-node budget for `constsResolveFCFast`: returns `> 0`
when `e` has strictly fewer than `rem` compound nodes. -/
@[specialize md] def crfSizeLeft (e : @& Expr md) (rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | n + 1 =>
    match e with
    | .bvar .. | .sort .. | .lit .. | .const .. => n + 1
    | .fvar _ ty => crfSizeLeft ty n
    | .app f a =>
      let n' := crfSizeLeft f n
      if n' == 0 then 0 else crfSizeLeft a n'
    | .lam ty body _ | .forallE ty body _ =>
      let n' := crfSizeLeft ty n
      if n' == 0 then 0 else crfSizeLeft body n'
    | .letE ty val body _ =>
      let n' := crfSizeLeft ty n
      if n' == 0 then 0 else
        let n'' := crfSizeLeft val n'
        if n'' == 0 then 0 else crfSizeLeft body n''
    | .proj _ _ sub => crfSizeLeft sub n

/-- Direct bare-`Bool` constant-resolution walk for small expressions: zero
`HashMap`, zero `Prod`, zero `Squash`, zero `withExclusive` overhead. -/
@[specialize md] def constsResolveFDirect (fe : @& FEnv md) (e : @& Expr md) : Bool :=
  match e with
  | .bvar .. | .sort .. => true
  | .lit (.natVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome
  | .lit (.strVal _) .. =>
    (fe.find? natName).isSome && (fe.find? natZeroName).isSome &&
      (fe.find? natSuccName).isSome && (fe.find? stringName).isSome &&
      (fe.find? stringOfListName).isSome &&
      (fe.find? listName).isSome && (fe.find? listNilName).isSome &&
      (fe.find? listConsName).isSome && (fe.find? charName).isSome &&
      (fe.find? charOfNatName).isSome
  | .const nm _ .. => (fe.find? nm).isSome
  | .fvar _ ty .. => constsResolveFDirect fe ty
  | .app f a .. => constsResolveFDirect fe f && constsResolveFDirect fe a
  | .lam ty body _ .. | .forallE ty body _ .. =>
    constsResolveFDirect fe ty && constsResolveFDirect fe body
  | .letE ty val body .. =>
    constsResolveFDirect fe ty && constsResolveFDirect fe val && constsResolveFDirect fe body
  | .proj sn _ sub .. => (fe.find? sn).isSome && constsResolveFDirect fe sub

private theorem constsResolveFDirect_eq (fe : FEnv md) :
    ∀ e : Expr md, constsResolveFDirect fe e = constsResolveFP fe e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .lit (.natVal _) => rfl
  | .lit (.strVal _) => rfl
  | .const _ _ => rfl
  | .fvar _ ty => constsResolveFDirect_eq fe ty
  | .app f a => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe f,
      constsResolveFDirect_eq fe a]
  | .lam ty body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe body]
  | .forallE ty body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe body]
  | .letE ty val body _ => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe ty,
      constsResolveFDirect_eq fe val, constsResolveFDirect_eq fe body]
  | .proj _ _ sub => by
    rw [constsResolveFDirect, constsResolveFP, constsResolveFDirect_eq fe sub]

/-- Executed `constsResolveFC`: skips memoization on expressions with fewer than
24 compound nodes (`constsResolveFDirect`), falling back to the pointer-keyed
memoized DAG walk otherwise. -/
@[specialize md] def constsResolveFCFast (fe : FEnv md) (e : Expr md) : Bool :=
  if crfSizeLeft e 24 != 0 then constsResolveFDirect fe e
  else Expr.resBool (constsResolveFXP fe none e)

@[csimp] theorem constsResolveFC_eq_fast : @constsResolveFC = @constsResolveFCFast := by
  funext md fe e
  unfold constsResolveFC constsResolveFCFast
  split
  · rw [Expr.resBool_eq, constsResolveFDirect_eq]
  · rfl

end Ix.Kernel.Cached
