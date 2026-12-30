module

public import IxCK.Kernel.Checker.Circuit
import all Init.Util

@[expose] public section

/-!
# Hash-and-Metadata-Carrying Expressions, Pure-`Array` Caches, and Immortal `FinalHEnv`

Foundation for `IxCK/Kernel/Checker/Native.lean`, designed for BOTH
native Lean (`leanc -O3`) and certified `IxCC` x86-64 (`--nat-cells`) execution:

* **`HExpr md`**: pure 10-constructor inductive mirroring `Expr md` with two
  explicit, kernel-visible, `< 2^63` unboxed `UInt64` fields on every node:
  - `h : UInt64` in `[1, 2^63 - 1]`: O(1) bottom-up structural hash (zero
    `@[computed_field]`, zero tree walk in `IxCC`);
  - `m : UInt64` in `[0, 2^50 - 1]`: packed O(1) structural metadata
    (`bvarBound` [16b] | `fvarBound` [16b] | `maxLP` [16b] | `hasLet` [1b] |
    `hasLetProj` [1b]), eliminating `exprMetaFO` / `exprMaxLevelParamFO` tree
    walks while saturating cleanly at `0xFFFF` with exact fallback.
* **`hexprEqFO`**: nested single-scrutinee structural equality checking
  `Nat.beq h1.toNat h2.toNat` before descending, structured so `IxCC`'s
  certified `PtrEqReflect` emits a 2-instruction `cmp rdi, rsi; je .Ltrue`
  prologue automatically.
* **Pure-`Array` `.packed`-compatible flat caches** (`ExprCache`, `DefEqCache`,
  `LvlEquivCache`, `ConstInstCache`, `CheckCache`):
  - Zero `Std.HashMap`, zero `String` literals, zero `USize`, zero `Nat` struct
    fields alongside packed arrays (uniform `FieldTag` under `--nat-cells`);
  - `.packed .w64` `hashes` filter arrays reject cache misses in 1 packed load
    with zero boxed reads and zero RC churn;
  - `x ||| (0 : UInt64)` boundary firewalls keep arrays `.packed` even when keys
    originate from exported `.any`-shaped `FinalHEnv` values;
  - Zero `UInt32.<` / `UInt64.<` (`Nat.blt a.toNat b.toNat` instead) to prevent
    `natRep.librarySharing` with `IxCC.BigNat`.
* **Immortal `FinalHEnv md`**: O(1) dense 128-slot role array + flat
  open-addressed `KeyTable md` (`.packed .w64` hash filter + zero-alloc
  `ByteArray` comparison), read-only in Phase B (`mprotect(PROT_READ)` safe).
-/

set_option autoImplicit false

namespace Ix.Kernel

/-! ## Proved Lean-C `@[csimp]` Fast `Nat.blt`/`Nat.ble` (Zero Kernel-Term Change for `IxCC`) -/

@[inline] def natBltFastNT (a b : Nat) : Bool := decide (a < b)
@[inline] def natBleFastNT (a b : Nat) : Bool := decide (a ≤ b)

@[csimp] theorem natBlt_eq_fast : @Nat.blt = @natBltFastNT := by
  funext a b; unfold natBltFastNT
  exact Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

@[csimp] theorem natBle_eq_fast : @Nat.ble = @natBleFastNT := by
  funext a b; unfold natBleFastNT
  exact Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

/-! ## Unboxed 63-bit hashing and packed 50-bit metadata helpers -/

/-- Mask keeping every hash strictly `< 2^63` (immediate tagged word in `IxCC --nat-cells`). -/
def hHashMask63 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- Odd 63-bit mixing multipliers (`< 2^63` so `bigLitRefusal` never triggers). -/
def hHashMul1 : UInt64 := 0x2545f4914f6cdd1d
def hHashMul2 : UInt64 := 0x5851f42d4c957f2d

/-- Ensure a 63-bit hash is non-zero (`0` is reserved as the empty cache-slot sentinel). -/
@[inline] def hNonZeroHash (x : UInt64) : UInt64 :=
  let h := x &&& hHashMask63
  if h == (0 : UInt64) then (1 : UInt64) else h

/-- Fold a 63-bit hash into a strictly non-zero 32-bit cache tag (`.packed .w32`, zero heap boxing in `leanc`). -/
@[inline] def hNonZeroHash32 (x : UInt64) : UInt32 :=
  let h := (x ^^^ (x >>> (32 : UInt64))).toUInt32
  if h == (0 : UInt32) then (1 : UInt32) else h

/-- Fast 63-bit non-zero hash mixer (`< 2^63`, strictly non-zero). -/
@[inline] def hMixHash (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b + (0x1e3779b97f4a7c15 : UInt64))) * hHashMul1
  let y := (x ^^^ (x >>> (29 : UInt64))) * hHashMul2
  hNonZeroHash (y ^^^ (y >>> (31 : UInt64)))

/-- Uncapped full-limb hash of all remaining 63-bit limbs of a `Nat`
(handles arbitrarily large integers beyond 4,032 bits). -/
def hHashNatLimbsAll (n : Nat) (acc : UInt64) : UInt64 :=
  if _h : Nat.beq n 0 then hNonZeroHash acc
  else
    let lo := UInt64.ofNat n &&& hHashMask63
    hHashNatLimbsAll (n >>> 63) (hMixHash acc (lo + (1 : UInt64)))
termination_by n
decreasing_by
  have hne : n ≠ 0 := by intro hz; subst hz; simp at _h
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by decide)

/-- Legacy 3-arg limb hash entry point forwarding directly to uncapped
`hHashNatLimbsAll` so zero fuel-capped `Nat` truncation exists in `NativeTypes`. -/
@[inline] def hHashNatLimbs (_fuel : Nat) (n : Nat) (acc : UInt64) : UInt64 :=
  hHashNatLimbsAll n acc

/-- Hash a `Nat` into a non-zero 63-bit `UInt64` (O(1) for `< 2^63`, uncapped
full-limb for arbitrarily large `Nat`). -/
@[inline] def hHashNat (n : Nat) : UInt64 :=
  let lo := UInt64.ofNat n &&& hHashMask63
  let h0 := hMixHash (0x13579bdf2468ace1 : UInt64) lo
  let hi := n >>> 63
  if Nat.beq hi 0 then h0 else hHashNatLimbsAll hi h0

/-- Zero-allocation byte-array hash reading up to 8 bytes from `bs` (for 32-byte BLAKE3
addresses, the first 8 bytes are already uniformly random!). -/
def hHashBytesLoop (bs : Array UInt8) (len : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => hNonZeroHash acc
  | fuel + 1, i, acc =>
    if Nat.ble len i then hNonZeroHash acc
    else
      let b := (bs.getD i (0 : UInt8)).toUInt64
      hHashBytesLoop bs len fuel (i + 1) (hMixHash acc (b + (1 : UInt64)))

/-- O(1) hash of a `ByteArray` (samples first 8 bytes + length; zero `toList` allocation). -/
@[inline] def hHashByteArray (ba : ByteArray) : UInt64 :=
  let bs := ba.data
  let len := bs.size
  let b0 := (bs.getD 0 (0 : UInt8)).toUInt64
  let b1 := (bs.getD 1 (0 : UInt8)).toUInt64
  let b2 := (bs.getD 2 (0 : UInt8)).toUInt64
  let b3 := (bs.getD 3 (0 : UInt8)).toUInt64
  let b4 := (bs.getD 4 (0 : UInt8)).toUInt64
  let b5 := (bs.getD 5 (0 : UInt8)).toUInt64
  let b6 := (bs.getD 6 (0 : UInt8)).toUInt64
  let b7 := (bs.getD 7 (0 : UInt8)).toUInt64
  let w := b0 ||| (b1 <<< (8 : UInt64)) ||| (b2 <<< (16 : UInt64)) ||| (b3 <<< (24 : UInt64)) |||
           (b4 <<< (32 : UInt64)) ||| (b5 <<< (40 : UInt64)) ||| (b6 <<< (48 : UInt64)) |||
           ((b7 &&& (0x7F : UInt64)) <<< (56 : UInt64))
  hMixHash w (UInt64.ofNat len &&& hHashMask63)

@[inline] def byteAt0Fast (ba : ByteArray) (i : Nat) : UInt8 :=
  if h : i < ba.size then ba.get i h else (0 : UInt8)

private theorem byteAt0Fast_eq_getD (ba : ByteArray) (i : Nat) :
    byteAt0Fast ba i = ba.data.getD i (0 : UInt8) := by
  unfold byteAt0Fast Array.getD
  rfl

/-- Zero-allocation `ByteArray` header hash using `ByteArray.get` (avoids `lean_byte_array_data`
boxing/copying the entire `ByteArray` into a fresh `Array UInt8` on every hash!). -/
@[inline] def hHashByteArrayFast (ba : ByteArray) : UInt64 :=
  let len := ba.size
  let b0 := (byteAt0Fast ba 0).toUInt64
  let b1 := (byteAt0Fast ba 1).toUInt64
  let b2 := (byteAt0Fast ba 2).toUInt64
  let b3 := (byteAt0Fast ba 3).toUInt64
  let b4 := (byteAt0Fast ba 4).toUInt64
  let b5 := (byteAt0Fast ba 5).toUInt64
  let b6 := (byteAt0Fast ba 6).toUInt64
  let b7 := (byteAt0Fast ba 7).toUInt64
  let w := b0 ||| (b1 <<< (8 : UInt64)) ||| (b2 <<< (16 : UInt64)) ||| (b3 <<< (24 : UInt64)) |||
           (b4 <<< (32 : UInt64)) ||| (b5 <<< (40 : UInt64)) ||| (b6 <<< (48 : UInt64)) |||
           ((b7 &&& (0x7F : UInt64)) <<< (56 : UInt64))
  hMixHash w (UInt64.ofNat len &&& hHashMask63)

@[csimp] theorem hHashByteArray_eq_fast : @hHashByteArray = @hHashByteArrayFast := by
  funext ba
  simp only [hHashByteArray, hHashByteArrayFast, ByteArray.size, byteAt0Fast_eq_getD]

/-- O(1) hash of a `String` via its UTF-8 bytes (first 8 bytes + length). -/
@[inline] def hHashString (s : String) : UInt64 :=
  hHashByteArray s.toByteArray

/-- Hash a `Name` structurally (used only in `.source` mode). -/
def hHashName : Name → UInt64
  | .anonymous => 11
  | .str p s => hMixHash (hHashName p) (hHashString s)
  | .num p n => hMixHash (hHashName p) (hHashNat n)

/-- Mode-specialized O(1) hash of `md.Id`. -/
def hHashKeyId : {md : Mode} → md.Id → UInt64
  | .anon, a => hHashByteArray a.hash
  | .meta, a => hHashByteArray a.hash
  | .source, n => hHashName n

/-- O(1) hash of `Key md` (zero `@[computed_field]`, zero `toList`). -/
def hHashKey {md : Mode} : Key md → UInt64
  | .id a => hMixHash (3 : UInt64) (hHashKeyId a)
  | .role r => hMixHash (5 : UInt64) (UInt64.ofNat (r.toIdx + 1))
  | .aux base d =>
    let dh := hMixHash (UInt64.ofNat (derivedTag d + 1)) (UInt64.ofNat (derivedArg d + 1))
    hMixHash (hHashKey base) dh

/-- Depth-bounded (O(1) worst-case even on DAGs) hash of `Level`. -/
def hHashLevelGo : Nat → Level → UInt64
  | 0, _ => 13
  | _ + 1, .zero => 17
  | d + 1, .succ u => hMixHash (19 : UInt64) (hHashLevelGo d u)
  | d + 1, .max u v => hMixHash (23 : UInt64) (hMixHash (hHashLevelGo d u) (hHashLevelGo d v))
  | d + 1, .imax u v => hMixHash (29 : UInt64) (hMixHash (hHashLevelGo d u) (hHashLevelGo d v))
  | _ + 1, .param n => hMixHash (31 : UInt64) (hHashNat n)

@[inline] def hHashLevel (u : Level) : UInt64 := hHashLevelGo 8 u

/-- Hash a `List Level` (bounded to first 16 entries for O(1) guarantee). -/
def hHashLevelListGo : Nat → List Level → UInt64 → UInt64
  | 0, _, acc => acc
  | _, [], acc => acc
  | n + 1, u :: us, acc => hHashLevelListGo n us (hMixHash acc (hHashLevel u))

@[inline] def hHashLevelList (us : List Level) : UInt64 :=
  hHashLevelListGo 16 us 37

/-- Hash a `PropWhen` (`O(|ps|)`, typically 0–2 params). -/
def hHashNatListGo : Nat → List Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | _, [], acc => acc
  | n + 1, x :: xs, acc => hHashNatListGo n xs (hMixHash acc (hHashNat x))

@[inline] def hHashPropWhen (pw : PropWhen) : UInt64 :=
  match pw.toList? with
  | none => 41
  | some ps => hHashNatListGo 16 ps 43

@[inline] def hHashLiteral : Literal → UInt64
  | .natVal n => hMixHash (47 : UInt64) (hHashNat n)
  | .strVal s => hMixHash (53 : UInt64) (hHashString s)

/-! ## Zero-allocation `ByteArray` / `Key` equality for `KeyTable` probes -/

/-- Zero-allocation 3-arg countdown byte equality on `Array UInt8` (`PtrEqReflect` & `WordDefs` certifiable!). -/
def bytesEqRev (n : Nat) (a b : Array UInt8) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
    if h1 : Nat.blt n a.size = true then
      if h2 : Nat.blt n b.size = true then
        Nat.beq (a[n]'(Nat.le_of_ble_eq_true h1)).toNat (b[n]'(Nat.le_of_ble_eq_true h2)).toNat &&
          bytesEqRev n a b
      else false
    else
      if Nat.blt n b.size then false else bytesEqRev n a b

/-- First-order `Decidable (b = true)` via direct `Bool` case split (avoids `Bool.decEq` calls
in `PtrEqReflect`-certified equality functions like `stringEqArr`/`hexprEqFO`). -/
@[inline] def decEqTrue (b : Bool) : Decidable (b = true) :=
  match b with
  | true => isTrue rfl
  | false => isFalse fun h => Bool.noConfusion h

/-- Zero-allocation structural equality on `Address` (avoids `Array.toList`, `PtrEq-v2` certifiable!). -/
@[inline] def addressEqArr (a b : Address) : Bool :=
  let da := a.hash.data
  let db := b.hash.data
  let len := da.size
  @ite Bool (Nat.beq len db.size = true) (decEqTrue (Nat.beq len db.size)) (bytesEqRev len da db) false

/-- Zero-allocation structural equality on `String` via UTF-8 `ByteArray` (`PtrEq-v2` certifiable!). -/
@[inline] def stringEqArr (a b : String) : Bool :=
  let da := a.toByteArray.data
  let db := b.toByteArray.data
  let len := da.size
  @ite Bool (Nat.beq len db.size = true) (decEqTrue (Nat.beq len db.size)) (bytesEqRev len da db) false

/-- Zero-allocation structural equality on `Literal` (`PtrEq-v2` certifiable!). -/
def litEqArr (a b : Literal) : Bool :=
  match a with
  | .natVal n₁ =>
    match b with
    | .natVal n₂ => Nat.beq n₁ n₂
    | .strVal _ => false
  | .strVal s₁ =>
    match b with
    | .natVal _ => false
    | .strVal s₂ => stringEqArr s₁ s₂

/-- Zero-allocation structural equality on `Name`. -/
def nameEqArr (a b : Name) : Bool :=
  match a with
  | .anonymous =>
    match b with
    | .anonymous => true | .str _ _ => false | .num _ _ => false
  | .str p₁ s₁ =>
    match b with
    | .str p₂ s₂ => stringEqArr s₁ s₂ && nameEqArr p₁ p₂
    | .anonymous => false | .num _ _ => false
  | .num p₁ n₁ =>
    match b with
    | .num p₂ n₂ => Nat.beq n₁ n₂ && nameEqArr p₁ p₂
    | .anonymous => false | .str _ _ => false

def keyIdEqArr : {md : Mode} → md.Id → md.Id → Bool
  | .anon, a, b => addressEqArr a b
  | .meta, a, b => addressEqArr a b
  | .source, a, b => nameEqArr a b

/-- Zero-allocation structural equality on `Key md` for `KeyTable` probes. -/
def keyEqArr {md : Mode} (a b : Key md) : Bool :=
  match a with
  | .id a =>
    match b with
    | .id b' => keyIdEqArr a b' | .role _ => false | .aux _ _ => false
  | .role r₁ =>
    match b with
    | .role r₂ => roleEqFO r₁ r₂ | .id _ => false | .aux _ _ => false
  | .aux k₁ d₁ =>
    match b with
    | .aux k₂ d₂ => derivedEqFO d₁ d₂ && keyEqArr k₁ k₂ | .id _ => false | .role _ => false

private theorem ntNatBeq_eq_decide (x y : Nat) : Nat.beq x y = decide (x = y) :=
  Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

private theorem ntBytesEqRev_sound (a b : Array UInt8) :
    ∀ (n : Nat), bytesEqRev n a b = true → ∀ j, j < n → a.getD j 0 = b.getD j 0
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, h, j, hj => by
    unfold bytesEqRev at h
    by_cases h1 : Nat.blt n a.size = true
    · rw [dite_eq_left h1] at h
      by_cases h2 : Nat.blt n b.size = true
      · rw [dite_eq_left h2] at h
        rw [Bool.and_eq_true] at h
        by_cases hjn : j = n
        · subst hjn
          have hlt1 : j < a.size := Nat.le_of_ble_eq_true h1
          have hlt2 : j < b.size := Nat.le_of_ble_eq_true h2
          simp only [Array.getD, dite_eq_left hlt1, dite_eq_left hlt2]
          exact UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h.1)
        · exact ntBytesEqRev_sound a b n h.2 j (by omega)
      · rw [dite_eq_right h2] at h; exact nomatch h
    · rw [dite_eq_right h1] at h
      by_cases h2 : Nat.blt n b.size = true
      · rw [ite_eq_left h2] at h; exact nomatch h
      · rw [ite_eq_right h2] at h
        by_cases hjn : j = n
        · subst hjn
          have hge1 : ¬ j < a.size := fun hlt => h1 (Nat.ble_eq_true_of_le hlt)
          have hge2 : ¬ j < b.size := fun hlt => h2 (Nat.ble_eq_true_of_le hlt)
          simp only [Array.getD, dite_eq_right hge1, dite_eq_right hge2]
        · exact ntBytesEqRev_sound a b n h j (by omega)

private theorem ntBytesEqRev_refl (a : Array UInt8) :
    ∀ (n : Nat), bytesEqRev n a a = true
  | 0 => rfl
  | n + 1 => by
    unfold bytesEqRev
    by_cases h1 : Nat.blt n a.size = true
    · rw [dite_eq_left h1, dite_eq_left h1]
      simp only [Nat.beq_refl, Bool.true_and]
      exact ntBytesEqRev_refl a n
    · rw [dite_eq_right h1, ite_eq_right h1]
      exact ntBytesEqRev_refl a n

private theorem ntAddressEqArr_eq_decide (a b : Address) : addressEqArr a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro h
    unfold addressEqArr at h
    by_cases hsz : Nat.beq a.hash.data.size b.hash.data.size = true
    · rw [ite_eq_left hsz] at h
      have hszEq : a.hash.data.size = b.hash.data.size := Nat.eq_of_beq_eq_true hsz
      have hget := ntBytesEqRev_sound a.hash.data b.hash.data a.hash.data.size h
      have hdata : a.hash.data = b.hash.data := by
        apply Array.ext hszEq
        intro i hi1 hi2
        have h1 := hget i hi1
        simp only [Array.getD, dite_eq_left hi1, dite_eq_left hi2] at h1
        exact h1
      cases a with | mk ha => cases b with | mk hb =>
        cases ha; cases hb; dsimp only at hdata; subst hdata; rfl
    · rw [ite_eq_right hsz] at h; exact nomatch h
  · intro h; subst h
    unfold addressEqArr
    simp only [Nat.beq_refl, ↓reduceIte]
    exact ntBytesEqRev_refl a.hash.data a.hash.data.size

/-- Replace `addressEqArr` in Lean C with inline pointer + 8×`UInt64` `addrBeqFast`. -/
@[csimp] theorem addressEqArr_eq_fast : @addressEqArr = @addrBeqFast := by
  funext a b
  rw [ntAddressEqArr_eq_decide, addrBeqFast_eq]

@[inline] def stringEqFastNT (a b : String) : Bool := decide (a = b)

private theorem ntStringEqArr_eq_decide (a b : String) : stringEqArr a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro h
    unfold stringEqArr at h
    by_cases hsz : Nat.beq a.toByteArray.data.size b.toByteArray.data.size = true
    · rw [ite_eq_left hsz] at h
      have hszEq : a.toByteArray.data.size = b.toByteArray.data.size := Nat.eq_of_beq_eq_true hsz
      have hget := ntBytesEqRev_sound a.toByteArray.data b.toByteArray.data a.toByteArray.data.size h
      have hdata : a.toByteArray.data = b.toByteArray.data := by
        apply Array.ext hszEq
        intro i hi1 hi2
        have h1 := hget i hi1
        simp only [Array.getD, dite_eq_left hi1, dite_eq_left hi2] at h1
        exact h1
      have hba : a.toByteArray = b.toByteArray := ByteArray.ext hdata
      exact String.toByteArray_inj.mp hba
    · rw [ite_eq_right hsz] at h; exact nomatch h
  · intro h; subst h
    unfold stringEqArr
    simp only [Nat.beq_refl, ↓reduceIte]
    exact ntBytesEqRev_refl a.toByteArray.data a.toByteArray.data.size

@[csimp] theorem stringEqArr_eq_fast : @stringEqArr = @stringEqFastNT := by
  funext a b; exact ntStringEqArr_eq_decide a b

private theorem ntNameEqArr_eq_decide : ∀ (a b : Name), nameEqArr a b = decide (a = b)
  | .anonymous, .anonymous => rfl
  | .anonymous, .str _ _ => rfl
  | .anonymous, .num _ _ => rfl
  | .str _ _, .anonymous => rfl
  | .str _ _, .num _ _ => rfl
  | .num _ _, .anonymous => rfl
  | .num _ _, .str _ _ => rfl
  | .str p₁ s₁, .str p₂ s₂ => by
    simp only [nameEqArr, ntStringEqArr_eq_decide, ntNameEqArr_eq_decide p₁ p₂]
    by_cases hs : s₁ = s₂ <;> by_cases hp : p₁ = p₂ <;> simp [hs, hp]
  | .num p₁ n₁, .num p₂ n₂ => by
    simp only [nameEqArr, ntNatBeq_eq_decide, ntNameEqArr_eq_decide p₁ p₂]
    by_cases hn : n₁ = n₂ <;> by_cases hp : p₁ = p₂ <;> simp [hn, hp]

private theorem ntRoleEqFO_eq_decide (a b : Role) : roleEqFO a b = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem ntDerivedEqFO_eq_decide (a b : Derived) : derivedEqFO a b = decide (a = b) := by
  cases a <;> cases b <;> simp [derivedEqFO, derivedTag, derivedArg, ntNatBeq_eq_decide]

private theorem ntKeyEqArr_eq_decide {md : Mode} : ∀ (a b : Key md), keyEqArr a b = decide (a = b)
  | .id a, .id b => by
    cases md
    · simp only [keyEqArr, keyIdEqArr, ntAddressEqArr_eq_decide]; by_cases h : a = b <;> simp [h]
    · simp only [keyEqArr, keyIdEqArr, ntAddressEqArr_eq_decide]; by_cases h : a = b <;> simp [h]
    · simp only [keyEqArr, keyIdEqArr, ntNameEqArr_eq_decide]; by_cases h : a = b <;> simp [h]
  | .id _, .role _ => rfl
  | .id _, .aux _ _ => rfl
  | .role _, .id _ => rfl
  | .role r₁, .role r₂ => by
    simp only [keyEqArr, ntRoleEqFO_eq_decide]; by_cases h : r₁ = r₂ <;> simp [h]
  | .role _, .aux _ _ => rfl
  | .aux _ _, .id _ => rfl
  | .aux _ _, .role _ => rfl
  | .aux k₁ d₁, .aux k₂ d₂ => by
    simp only [keyEqArr, ntDerivedEqFO_eq_decide, ntKeyEqArr_eq_decide k₁ k₂]
    by_cases hd : d₁ = d₂ <;> by_cases hk : k₁ = k₂ <;> simp [hd, hk]

/-- Replace `keyEqArr` in Lean C with `Key.beqPtr` BEFORE `KeyTable` and all caches! -/
@[csimp] theorem keyEqArr_eq_fast : @keyEqArr = @Key.beqPtr := by
  funext md a b
  rw [ntKeyEqArr_eq_decide, Key.beqPtr_eq]

private theorem ntLevelEqFO_eq_decide : ∀ (a b : Level), levelEqFO a b = decide (a = b)
  | .zero, .zero => rfl
  | .zero, .succ _ | .zero, .max _ _ | .zero, .imax _ _ | .zero, .param _ => rfl
  | .succ _, .zero | .succ _, .max _ _ | .succ _, .imax _ _ | .succ _, .param _ => rfl
  | .succ u₁, .succ u₂ => by
    simp only [levelEqFO, ntLevelEqFO_eq_decide u₁ u₂]
    by_cases h : u₁ = u₂ <;> simp [h]
  | .max _ _, .zero | .max _ _, .succ _ | .max _ _, .imax _ _ | .max _ _, .param _ => rfl
  | .max a₁ b₁, .max a₂ b₂ => by
    simp only [levelEqFO, ntLevelEqFO_eq_decide a₁ a₂, ntLevelEqFO_eq_decide b₁ b₂]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  | .imax _ _, .zero | .imax _ _, .succ _ | .imax _ _, .max _ _ | .imax _ _, .param _ => rfl
  | .imax a₁ b₁, .imax a₂ b₂ => by
    simp only [levelEqFO, ntLevelEqFO_eq_decide a₁ a₂, ntLevelEqFO_eq_decide b₁ b₂]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  | .param _, .zero | .param _, .succ _ | .param _, .max _ _ | .param _, .imax _ _ => rfl
  | .param p₁, .param p₂ => by
    simp only [levelEqFO, ntNatBeq_eq_decide]
    by_cases h : p₁ = p₂ <;> simp [h]

@[csimp] theorem levelEqFO_eq_fast : @levelEqFO = @Level.beqPtr := by
  funext a b
  rw [ntLevelEqFO_eq_decide, Level.beqPtr_eq]

private theorem ntLevelListEqFO_refl : ∀ (us : List Level), levelListEqFO us us = true
  | [] => rfl
  | u :: rest => by
    simp only [levelListEqFO, ntLevelEqFO_eq_decide, decide_true, Bool.true_and]
    exact ntLevelListEqFO_refl rest

/-- Recursive pointer-short-circuiting `List Level` equality (`Subtype` proof erased at runtime). -/
def levelListEqPtrAux (xs ys : List Level) : { r : Bool // r = levelListEqFO xs ys } :=
  match hxs : xs, hys : ys with
  | [], [] => ⟨true, rfl⟩
  | [], _ :: _ => ⟨false, rfl⟩
  | _ :: _, [] => ⟨false, rfl⟩
  | x :: xt, y :: yt =>
    ⟨withPtrEq xs ys (fun _ => Level.beqPtr x y && (levelListEqPtrAux xt yt).1)
      (fun h => by
        have heq : x :: xt = y :: yt := hxs.symm.trans (h.trans hys)
        cases heq
        rw [(levelListEqPtrAux xt xt).2, Level.beqPtr_eq, ntLevelListEqFO_refl]
        simp),
     by
       show (Level.beqPtr x y && (levelListEqPtrAux xt yt).1) = (levelEqFO x y && levelListEqFO xt yt)
       rw [(levelListEqPtrAux xt yt).2, Level.beqPtr_eq, ntLevelEqFO_eq_decide]⟩

@[inline] def levelListEqPtr (xs ys : List Level) : Bool :=
  (levelListEqPtrAux xs ys).1

@[csimp] theorem levelListEqFO_eq_fast : @levelListEqFO = @levelListEqPtr := by
  funext xs ys; exact (levelListEqPtrAux xs ys).2.symm

/-! ## Packed 62-bit `HExpr` metadata word (strictly `< 2^63`) -/

/-- 16-bit saturation ceiling for `bvarBound`, `fvarBound`, and `maxLP`. -/
def hMetaSat : Nat := 65535
def hMetaSat64 : UInt64 := 65535

/-- Saturate a `Nat` to `0..65535` as a `UInt64`. -/
@[inline] def hSat16 (n : Nat) : UInt64 :=
  if Nat.ble hMetaSat n then hMetaSat64 else UInt64.ofNat n

/-- Saturating `n + 1` in `0..65535`. -/
@[inline] def hSatSucc16 (n : Nat) : UInt64 :=
  if Nat.ble hMetaSat (n + 1) then hMetaSat64 else UInt64.ofNat (n + 1)

/-- Saturating predecessor in `0..65535` (keeps `65535` saturated!). -/
@[inline] def hSatPred16 (x : UInt64) : UInt64 :=
  if x == hMetaSat64 then hMetaSat64
  else if x == (0 : UInt64) then (0 : UInt64)
  else x - (1 : UInt64)

/-- Maximum of two `UInt64`s using `Nat.ble` (zero `LT.lt` on `BitVec`). -/
@[inline] def hMaxU64 (a b : UInt64) : UInt64 :=
  if Nat.ble a.toUInt32.toNat b.toUInt32.toNat then b else a

/-- Unboxed `UInt32` comparison behind `@[csimp] hMaxU64_eq_fast` (eliminates `UInt32.toNat` + `Nat.ble`
in Lean C while keeping kernel terms `IxCC`-compatible). -/
@[inline] def hMaxU64Fast (a b : UInt64) : UInt64 :=
  if a.toUInt32 <= b.toUInt32 then b else a

@[csimp] theorem hMaxU64_eq_fast : @hMaxU64 = @hMaxU64Fast := by
  funext a b
  unfold hMaxU64 hMaxU64Fast
  have h : Nat.ble a.toUInt32.toNat b.toUInt32.toNat = decide (a.toUInt32 ≤ b.toUInt32) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, UInt32.le_iff_toNat_le]
  rw [h]
  by_cases hc : a.toUInt32 ≤ b.toUInt32 <;> simp [hc]

/-- Saturating 10-bit tree size clamp (`0..1023`) in 1 bitwise instruction (zero `.toNat`). -/
@[inline] def hSat10 (s : UInt64) : UInt64 :=
  if (s &&& (0xFC00 : UInt64)) != (0 : UInt64) then (1023 : UInt64) else s

/-- Pack `(bv, fv, lp, hasLet, hasLetProj, sz[10b], hasBLP, hasLit)` into one `< 2^62 < 2^63` word. -/
@[inline] def hPackMeta (bv fv lp : UInt64) (hasLet hasLetProj : Bool)
    (sz : UInt64 := (1 : UInt64)) (hasBLP : Bool := false) (hasLit : Bool := false) : UInt64 :=
  (bv &&& (0xFFFF : UInt64)) |||
  ((fv &&& (0xFFFF : UInt64)) <<< (16 : UInt64)) |||
  ((lp &&& (0xFFFF : UInt64)) <<< (32 : UInt64)) |||
  (if hasLet then ((1 : UInt64) <<< (48 : UInt64)) else (0 : UInt64)) |||
  (if hasLetProj then ((1 : UInt64) <<< (49 : UInt64)) else (0 : UInt64)) |||
  ((sz &&& (1023 : UInt64)) <<< (50 : UInt64)) |||
  (if hasBLP then ((1 : UInt64) <<< (60 : UInt64)) else (0 : UInt64)) |||
  (if hasLit then ((1 : UInt64) <<< (61 : UInt64)) else (0 : UInt64))

@[inline] def hMetaBVarRaw (m : UInt64) : UInt64 := m &&& (0xFFFF : UInt64)
@[inline] def hMetaFVarRaw (m : UInt64) : UInt64 := (m >>> (16 : UInt64)) &&& (0xFFFF : UInt64)
@[inline] def hMetaMaxLPRaw (m : UInt64) : UInt64 := (m >>> (32 : UInt64)) &&& (0xFFFF : UInt64)
@[inline] def hMetaHasLet (m : UInt64) : Bool := ((m >>> (48 : UInt64)) &&& (1 : UInt64)) != (0 : UInt64)
@[inline] def hMetaHasLetProj (m : UInt64) : Bool := ((m >>> (49 : UInt64)) &&& (1 : UInt64)) != (0 : UInt64)
@[inline] def hMetaSizeRaw (m : UInt64) : UInt64 := (m >>> (50 : UInt64)) &&& (1023 : UInt64)
@[inline] def hMetaHasBLP (m : UInt64) : Bool := (m &&& (0x1000000000000000 : UInt64)) != (0 : UInt64)
@[inline] def hMetaHasLit (m : UInt64) : Bool := (m &&& (0x2000000000000000 : UInt64)) != (0 : UInt64)

/-- O(1) 1-instruction test: saturating tree size `< 64` (skip `SubstMemo`!). -/
@[inline] def hIsSmallMeta (m : UInt64) : Bool :=
  (m &&& (0x0F00000000000000 : UInt64)) == (0 : UInt64)

/-- O(1) 1-instruction test: saturating tree size `>= 128` (engage `InternCache` hash-consing!). -/
@[inline] def hShouldInternMeta (m : UInt64) : Bool :=
  (m &&& (0x0E00000000000000 : UInt64)) != (0 : UInt64)

/-- Merge metadata words of two children (`.app f a`).
Fast path handles closed / one-side-closed / equal-bounds pairs in 3 bitwise ops
with zero `hMaxU64` calls, and merges all 4 boolean flags (`hasLet`, `hasLetProj`,
`hasBLP`, `hasLit`) in a single bitwise OR+AND. -/
@[inline] def hMergeMetaBin (m1 m2 : UInt64) : UInt64 :=
  let loMask : UInt64 := 0x0000FFFFFFFFFFFF
  let lo1 := m1 &&& loMask
  let lo2 := m2 &&& loMask
  let lo :=
    if lo1 == (0 : UInt64) then lo2
    else if lo2 == (0 : UInt64) || lo1 == lo2 then lo1
    else
      (hMaxU64 (hMetaBVarRaw m1) (hMetaBVarRaw m2)) |||
      ((hMaxU64 (hMetaFVarRaw m1) (hMetaFVarRaw m2)) <<< (16 : UInt64)) |||
      ((hMaxU64 (hMetaMaxLPRaw m1) (hMetaMaxLPRaw m2)) <<< (32 : UInt64))
  let flags := (m1 ||| m2) &&& (0x3003000000000000 : UInt64)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw m1 + hMetaSizeRaw m2)
  lo ||| flags ||| ((sz &&& (1023 : UInt64)) <<< (50 : UInt64))

/-- Merge metadata words for a binder (`ty`, `body`, `bm.pw`).
Fast path handles closed-type / closed-or-`bvar 0`-only body / param-free `pw` in 3 bitwise ops
with zero `hMaxU64` / `hSatPred16` calls, and merges all 4 boolean flags (`hasLet`, `hasLetProj`,
`hasBLP = true`, `hasLit`) in 2 bitwise ops. -/
@[inline] def hMergeMetaBinder (mt mb : UInt64) (pwLP : UInt64) : UInt64 :=
  let lo :=
    if ((mt &&& (0x0000FFFFFFFFFFFF : UInt64)) |||
        (mb &&& (0x0000FFFFFFFFFFFE : UInt64)) ||| pwLP) == (0 : UInt64) then (0 : UInt64)
    else
      (hMaxU64 (hMetaBVarRaw mt) (hSatPred16 (hMetaBVarRaw mb))) |||
      ((hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mb)) <<< (16 : UInt64)) |||
      (((hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mb)) pwLP) &&& (0xFFFF : UInt64)) <<< (32 : UInt64))
  let flags := ((mt ||| mb) &&& (0x2003000000000000 : UInt64)) ||| (0x1000000000000000 : UInt64)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mb)
  lo ||| flags ||| ((sz &&& (1023 : UInt64)) <<< (50 : UInt64))

/-- Bounded `levelMaxParam` (returns `hMetaSat64` if depth exceeds 16; O(1) even on DAGs). -/
def hLevelMaxParamGo : Nat → Level → UInt64
  | 0, _ => hMetaSat64
  | _ + 1, .zero => 0
  | d + 1, .succ u => hLevelMaxParamGo d u
  | d + 1, .max u v => hMaxU64 (hLevelMaxParamGo d u) (hLevelMaxParamGo d v)
  | d + 1, .imax u v => hMaxU64 (hLevelMaxParamGo d u) (hLevelMaxParamGo d v)
  | _ + 1, .param p => hSatSucc16 p

@[inline] def hLevelMaxParam (u : Level) : UInt64 := hLevelMaxParamGo 16 u

def hLevelListMaxParam : List Level → UInt64
  | [] => 0
  | u :: us => hMaxU64 (hLevelMaxParam u) (hLevelListMaxParam us)

@[inline] def hPwMaxParam (pw : PropWhen) : UInt64 :=
  if pw.hasParams then hSat16 (pwMaxParamFO pw) else 0

/-! ## `HExpr md`: hash-and-metadata-carrying kernel expressions -/

/-- Pure 10-constructor expression AST storing O(1) non-zero 63-bit hash `h` and
O(1) 62-bit packed metadata `m` as real constructor fields (no `@[computed_field]`). -/
inductive HExpr (md : Mode) where
  | bvar    (h : UInt64) (m : UInt64) (i : Nat)
  | fvar    (h : UInt64) (m : UInt64) (idx : Nat) (type : HExpr md)
  | sort    (h : UInt64) (m : UInt64) (u : Level)
  | const   (h : UInt64) (m : UInt64) (n : Key md) (us : List Level)
  | app     (h : UInt64) (m : UInt64) (f a : HExpr md)
  | lam     (h : UInt64) (m : UInt64) (type body : HExpr md) (bm : BinderMeta)
  | forallE (h : UInt64) (m : UInt64) (type body : HExpr md) (bm : BinderMeta)
  | letE    (h : UInt64) (m : UInt64) (type value body : HExpr md) (lm : LetMeta)
  | lit     (h : UInt64) (m : UInt64) (l : Literal)
  | proj    (h : UInt64) (m : UInt64) (structName : Key md) (idx : Nat) (e : HExpr md)

namespace HExpr

/-- O(1) stored 63-bit non-zero structural hash. -/
@[inline] def hash {md : Mode} : HExpr md → UInt64
  | .bvar h _ _ => h
  | .fvar h _ _ _ => h
  | .sort h _ _ => h
  | .const h _ _ _ => h
  | .app h _ _ _ => h
  | .lam h _ _ _ _ => h
  | .forallE h _ _ _ _ => h
  | .letE h _ _ _ _ _ => h
  | .lit h _ _ => h
  | .proj h _ _ _ _ => h

/-- O(1) stored 50-bit packed metadata word. -/
@[inline] def metaW {md : Mode} : HExpr md → UInt64
  | .bvar _ m _ => m
  | .fvar _ m _ _ => m
  | .sort _ m _ => m
  | .const _ m _ _ => m
  | .app _ m _ _ => m
  | .lam _ m _ _ _ => m
  | .forallE _ m _ _ _ => m
  | .letE _ m _ _ _ _ => m
  | .lit _ m _ => m
  | .proj _ m _ _ _ => m

/-- Smart constructors computing `h` and `m` bottom-up in O(1). -/
@[inline] def mkBVar {md : Mode} (i : Nat) : HExpr md :=
  .bvar (hMixHash (3 : UInt64) (hHashNat i)) (hPackMeta (hSatSucc16 i) 0 0 false false) i

@[inline] def mkFVar {md : Mode} (idx : Nat) (ty : HExpr md) : HExpr md :=
  let mt := ty.metaW
  let fv := hMaxU64 (hSatSucc16 idx) (hMetaFVarRaw mt)
  .fvar (hMixHash (5 : UInt64) (hMixHash (hHashNat idx) ty.hash))
    (hPackMeta 0 fv (hMetaMaxLPRaw mt) false false (hSat10 ((1 : UInt64) + hMetaSizeRaw mt)) false false) idx ty

@[inline] def mkSort {md : Mode} (u : Level) : HExpr md :=
  .sort (hMixHash (7 : UInt64) (hHashLevel u)) (hPackMeta 0 0 (hLevelMaxParam u) false false) u

@[inline] def mkConst {md : Mode} (n : Key md) (us : List Level) : HExpr md :=
  let lp := match us with | [] => (0 : UInt64) | _ :: _ => hLevelListMaxParam us
  let h := match us with
    | [] => hMixHash (11 : UInt64) (hHashKey n)
    | _ :: _ => hMixHash (11 : UInt64) (hMixHash (hHashKey n) (hHashLevelList us))
  .const h (hPackMeta 0 0 lp false false) n us

@[inline] def mkApp {md : Mode} (f a : HExpr md) : HExpr md :=
  .app (hMixHash (17 : UInt64) (hMixHash f.hash a.hash)) (hMergeMetaBin f.metaW a.metaW) f a

@[inline] def mkLam {md : Mode} (ty b : HExpr md) (bm : BinderMeta) : HExpr md :=
  .lam (hMixHash (19 : UInt64) (hMixHash ty.hash (hMixHash b.hash (hHashPropWhen bm.pw))))
    (hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw)) ty b bm

@[inline] def mkForallE {md : Mode} (ty b : HExpr md) (bm : BinderMeta) : HExpr md :=
  .forallE (hMixHash (23 : UInt64) (hMixHash ty.hash (hMixHash b.hash (hHashPropWhen bm.pw))))
    (hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw)) ty b bm

@[inline] def mkLetE {md : Mode} (ty v b : HExpr md) (lm : LetMeta) : HExpr md :=
  let mt := ty.metaW; let mv := v.metaW; let mb := b.metaW
  let bv := hMaxU64 (hMaxU64 (hMetaBVarRaw mt) (hMetaBVarRaw mv)) (hSatPred16 (hMetaBVarRaw mb))
  let fv := hMaxU64 (hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mv)) (hMetaFVarRaw mb)
  let lp := hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mv)) (hMetaMaxLPRaw mb)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mv + hMetaSizeRaw mb)
  let lmH : UInt64 := if lm.nonDep then 61 else 59
  .letE (hMixHash (29 : UInt64) (hMixHash ty.hash (hMixHash v.hash (hMixHash b.hash lmH))))
    (hPackMeta bv fv lp true true sz true (hMetaHasLit mt || hMetaHasLit mv || hMetaHasLit mb)) ty v b lm

@[inline] def mkLit {md : Mode} (l : Literal) : HExpr md :=
  .lit (hMixHash (31 : UInt64) (hHashLiteral l)) (((1 : UInt64) <<< (50 : UInt64)) ||| ((1 : UInt64) <<< (61 : UInt64))) l

@[inline] def mkProj {md : Mode} (s : Key md) (i : Nat) (e : HExpr md) : HExpr md :=
  let me := e.metaW
  .proj (hMixHash (37 : UInt64) (hMixHash (hHashKey s) (hMixHash (hHashNat i) e.hash)))
    (hPackMeta (hMetaBVarRaw me) (hMetaFVarRaw me) (hMetaMaxLPRaw me) (hMetaHasLet me) true
      (hSat10 ((1 : UInt64) + hMetaSizeRaw me)) true (hMetaHasLit me))
    s i e

/-- Dummy `HExpr` sentinel for pre-filling `.boxed` cache arrays (never returned on hit). -/
def dummy {md : Mode} : HExpr md := mkBVar 0

instance {md : Mode} : Inhabited (HExpr md) := ⟨dummy⟩

/-- Erasure to `Ix.Kernel.Expr md`. -/
def toExpr {md : Mode} : HExpr md → Expr md
  | .bvar _ _ i => .bvar i
  | .fvar _ _ idx ty => .fvar idx ty.toExpr
  | .sort _ _ u => .sort u
  | .const _ _ n us => .const n us
  | .app _ _ f a => .app f.toExpr a.toExpr
  | .lam _ _ ty b bm => .lam ty.toExpr b.toExpr bm
  | .forallE _ _ ty b bm => .forallE ty.toExpr b.toExpr bm
  | .letE _ _ ty v b lm => .letE ty.toExpr v.toExpr b.toExpr lm
  | .lit _ _ l => .lit l
  | .proj _ _ s i e => .proj s i e.toExpr

/-- Lift an `Expr md` into `HExpr md` (plain structural walk; Phase-A/boundary only). -/
def ofExpr {md : Mode} : Expr md → HExpr md
  | .bvar i => mkBVar i
  | .fvar idx ty => mkFVar idx (ofExpr ty)
  | .sort u => mkSort u
  | .const n us => mkConst n us
  | .app f a => mkApp (ofExpr f) (ofExpr a)
  | .lam ty b bm => mkLam (ofExpr ty) (ofExpr b) bm
  | .forallE ty b bm => mkForallE (ofExpr ty) (ofExpr b) bm
  | .letE ty v b lm => mkLetE (ofExpr ty) (ofExpr v) (ofExpr b) lm
  | .lit l => mkLit l
  | .proj s i e => mkProj s i (ofExpr e)

/-- Exact fallback loose-bvar bound (only reached if `hMetaBVarRaw = 65535`). -/
def bvarBoundSlow {md : Mode} : HExpr md → Nat
  | .bvar _ _ i => i + 1
  | .fvar _ _ _ _ => 0
  | .sort _ _ _ => 0
  | .const _ _ _ _ => 0
  | .lit _ _ _ => 0
  | .app _ _ f a => natMaxFO (bvarBoundSlow f) (bvarBoundSlow a)
  | .lam _ _ ty b _ => natMaxFO (bvarBoundSlow ty) (bvarBoundSlow b - 1)
  | .forallE _ _ ty b _ => natMaxFO (bvarBoundSlow ty) (bvarBoundSlow b - 1)
  | .letE _ _ ty v b _ =>
    natMaxFO (natMaxFO (bvarBoundSlow ty) (bvarBoundSlow v)) (bvarBoundSlow b - 1)
  | .proj _ _ _ _ e => bvarBoundSlow e

/-- Exact fallback hereditary fvar bound (only reached if `hMetaFVarRaw = 65535`). -/
def fvarBoundSlow {md : Mode} : HExpr md → Nat
  | .bvar _ _ _ => 0
  | .fvar _ _ idx ty => natMaxFO (idx + 1) (fvarBoundSlow ty)
  | .sort _ _ _ => 0
  | .const _ _ _ _ => 0
  | .lit _ _ _ => 0
  | .app _ _ f a => natMaxFO (fvarBoundSlow f) (fvarBoundSlow a)
  | .lam _ _ ty b _ => natMaxFO (fvarBoundSlow ty) (fvarBoundSlow b)
  | .forallE _ _ ty b _ => natMaxFO (fvarBoundSlow ty) (fvarBoundSlow b)
  | .letE _ _ ty v b _ =>
    natMaxFO (natMaxFO (fvarBoundSlow ty) (fvarBoundSlow v)) (fvarBoundSlow b)
  | .proj _ _ _ _ e => fvarBoundSlow e

/-- Exact fallback `maxLevelParam` (only reached if `hMetaMaxLPRaw = 65535`). -/
def maxLPSlow {md : Mode} : HExpr md → Nat
  | .bvar _ _ _ => 0
  | .lit _ _ _ => 0
  | .sort _ _ u => levelMaxParamFO u
  | .const _ _ _ us => levelListMaxParamFO us
  | .fvar _ _ _ ty => maxLPSlow ty
  | .app _ _ f a => natMaxFO (maxLPSlow f) (maxLPSlow a)
  | .lam _ _ ty b bm =>
    let m0 := natMaxFO (maxLPSlow ty) (maxLPSlow b)
    if bm.pw.hasParams then natMaxFO (pwMaxParamFO bm.pw) m0 else m0
  | .forallE _ _ ty b bm =>
    let m0 := natMaxFO (maxLPSlow ty) (maxLPSlow b)
    if bm.pw.hasParams then natMaxFO (pwMaxParamFO bm.pw) m0 else m0
  | .letE _ _ ty v b _ => natMaxFO (natMaxFO (maxLPSlow ty) (maxLPSlow v)) (maxLPSlow b)
  | .proj _ _ _ _ e => maxLPSlow e

/-- O(1) exact loose-`bvar` bound (saturating fallback at `65535`). -/
@[inline] def bvarBound {md : Mode} (e : HExpr md) : Nat :=
  let r := hMetaBVarRaw e.metaW
  if r == hMetaSat64 then bvarBoundSlow e else r.toNat

/-- O(1) exact hereditary `fvar` bound (saturating fallback at `65535`). -/
@[inline] def fvarBound {md : Mode} (e : HExpr md) : Nat :=
  let r := hMetaFVarRaw e.metaW
  if r == hMetaSat64 then fvarBoundSlow e else r.toNat

/-- O(1) exact `maxLevelParam` bound (saturating fallback at `65535`). -/
@[inline] def maxLP {md : Mode} (e : HExpr md) : Nat :=
  let r := hMetaMaxLPRaw e.metaW
  if r == hMetaSat64 then maxLPSlow e else r.toNat

@[inline] def hasLet {md : Mode} (e : HExpr md) : Bool := hMetaHasLet e.metaW
@[inline] def hasLetProj {md : Mode} (e : HExpr md) : Bool := hMetaHasLetProj e.metaW
@[inline] def hasBLP {md : Mode} (e : HExpr md) : Bool := hMetaHasBLP e.metaW
@[inline] def hasLit {md : Mode} (e : HExpr md) : Bool := hMetaHasLit e.metaW

end HExpr

/-! ## Fast `@[csimp]` metadata bound comparisons (zero `.toNat` / `Nat.ble` / `Nat.beq` in Lean C) -/

private theorem hU64AndFFFF_lt (x : UInt64) : (x &&& (0xFFFF : UInt64)).toNat < 65536 := by
  rw [UInt64.toNat_and]
  have hle : x.toNat &&& (0xFFFF : UInt64).toNat ≤ (0xFFFF : UInt64).toNat := Nat.and_le_right
  have h65535 : (0xFFFF : UInt64).toNat = 65535 := rfl
  omega

private theorem hBoundLe_eq_fast {r : UInt64} (hrLt : r.toNat < 65536) (slow d : Nat) :
    Nat.ble (if r == hMetaSat64 then slow else r.toNat) d =
      if r == (0 : UInt64) then true
      else if r != hMetaSat64 then
        if Nat.blt d 65535 then r <= UInt64.ofNat d else true
      else Nat.ble slow d := by
  by_cases h0 : (r == (0 : UInt64)) = true
  · have hr0 : r = (0 : UInt64) := beq_iff_eq.mp h0
    subst hr0
    have hsat : ((0 : UInt64) == hMetaSat64) = false := by decide
    simp [hsat]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsat : (r == hMetaSat64) = true
    · have hne : (r != hMetaSat64) = false := by simp [bne, hsat]
      simp [hsat, hne]
    · have hne : (r != hMetaSat64) = true := by simp [bne, hsat]
      have hrNe : r.toNat ≠ 65535 := by
        intro hEq
        exact hsat (beq_iff_eq.mpr (UInt64.toNat_inj.mp hEq))
      simp only [hsat, Bool.false_eq_true, ↓reduceIte, hne]
      by_cases hd : Nat.blt d 65535 = true
      · have hdLt : d < 65535 := by simpa [Nat.blt_eq] using hd
        have hdNat : (UInt64.ofNat d).toNat = d := Nat.mod_eq_of_lt (by omega)
        simp only [hd, ↓reduceIte]
        rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le, hdNat]
      · have hdGe : 65535 ≤ d := by simp [Nat.blt_eq] at hd; omega
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        exact Nat.ble_eq_true_of_le (by omega)

private theorem hBoundZero_eq_fast {r : UInt64} (hrLt : r.toNat < 65536) (slow : Nat) :
    Nat.beq (if r == hMetaSat64 then slow else r.toNat) 0 =
      if r == (0 : UInt64) then true
      else if r != hMetaSat64 then false
      else Nat.beq slow 0 := by
  by_cases h0 : (r == (0 : UInt64)) = true
  · have hr0 : r = (0 : UInt64) := beq_iff_eq.mp h0
    subst hr0
    have hsat : ((0 : UInt64) == hMetaSat64) = false := by decide
    simp [hsat]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsat : (r == hMetaSat64) = true
    · have hne : (r != hMetaSat64) = false := by simp [bne, hsat]
      simp [hsat, hne]
    · have hne : (r != hMetaSat64) = true := by simp [bne, hsat]
      have hrNe0 : r.toNat ≠ 0 := by
        intro hEq
        exact h0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp hEq))
      simp only [hsat, Bool.false_eq_true, ↓reduceIte, hne]
      cases h : Nat.beq r.toNat 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hrNe0

/-- Pure-total `HExpr.bvarBound e ≤ d` (`IxCC`-compatible; replaced by unboxed `UInt64` test in Lean C). -/
@[inline] def hBVarBoundLe {md : Mode} (e : HExpr md) (d : Nat) : Bool :=
  Nat.ble (HExpr.bvarBound e) d

@[inline] def hBVarBoundLeFast {md : Mode} (e : HExpr md) (d : Nat) : Bool :=
  let r := hMetaBVarRaw e.metaW
  if r == (0 : UInt64) then true
  else if r != hMetaSat64 then
    if Nat.blt d 65535 then r <= UInt64.ofNat d else true
  else Nat.ble (HExpr.bvarBoundSlow e) d

@[csimp] theorem hBVarBoundLe_eq_fast : @hBVarBoundLe = @hBVarBoundLeFast := by
  funext md e d
  exact hBoundLe_eq_fast (hU64AndFFFF_lt e.metaW) (HExpr.bvarBoundSlow e) d

/-- Pure-total `HExpr.fvarBound e ≤ d` (`IxCC`-compatible; replaced by unboxed `UInt64` test in Lean C). -/
@[inline] def hFVarBoundLe {md : Mode} (e : HExpr md) (d : Nat) : Bool :=
  Nat.ble (HExpr.fvarBound e) d

@[inline] def hFVarBoundLeFast {md : Mode} (e : HExpr md) (d : Nat) : Bool :=
  let r := hMetaFVarRaw e.metaW
  if r == (0 : UInt64) then true
  else if r != hMetaSat64 then
    if Nat.blt d 65535 then r <= UInt64.ofNat d else true
  else Nat.ble (HExpr.fvarBoundSlow e) d

@[csimp] theorem hFVarBoundLe_eq_fast : @hFVarBoundLe = @hFVarBoundLeFast := by
  funext md e d
  exact hBoundLe_eq_fast (hU64AndFFFF_lt (e.metaW >>> (16 : UInt64))) (HExpr.fvarBoundSlow e) d

/-- Pure-total `HExpr.bvarBound e == 0` (`IxCC`-compatible; replaced by unboxed `UInt64` test in Lean C). -/
@[inline] def hBVarBoundZero {md : Mode} (e : HExpr md) : Bool :=
  Nat.beq (HExpr.bvarBound e) 0

@[inline] def hBVarBoundZeroFast {md : Mode} (e : HExpr md) : Bool :=
  let r := hMetaBVarRaw e.metaW
  if r == (0 : UInt64) then true
  else if r != hMetaSat64 then false
  else Nat.beq (HExpr.bvarBoundSlow e) 0

@[csimp] theorem hBVarBoundZero_eq_fast : @hBVarBoundZero = @hBVarBoundZeroFast := by
  funext md e
  exact hBoundZero_eq_fast (hU64AndFFFF_lt e.metaW) (HExpr.bvarBoundSlow e)

/-- Pure-total `HExpr.fvarBound e == 0` (`IxCC`-compatible; replaced by unboxed `UInt64` test in Lean C). -/
@[inline] def hFVarBoundZero {md : Mode} (e : HExpr md) : Bool :=
  Nat.beq (HExpr.fvarBound e) 0

@[inline] def hFVarBoundZeroFast {md : Mode} (e : HExpr md) : Bool :=
  let r := hMetaFVarRaw e.metaW
  if r == (0 : UInt64) then true
  else if r != hMetaSat64 then false
  else Nat.beq (HExpr.fvarBoundSlow e) 0

@[csimp] theorem hFVarBoundZero_eq_fast : @hFVarBoundZero = @hFVarBoundZeroFast := by
  funext md e
  exact hBoundZero_eq_fast (hU64AndFFFF_lt (e.metaW >>> (16 : UInt64))) (HExpr.fvarBoundSlow e)

/-- Pure-total `HExpr.maxLP e == 0` (`IxCC`-compatible; replaced by unboxed `UInt64` test in Lean C). -/
@[inline] def hMaxLPZero {md : Mode} (e : HExpr md) : Bool :=
  Nat.beq (HExpr.maxLP e) 0

@[inline] def hMaxLPZeroFast {md : Mode} (e : HExpr md) : Bool :=
  let r := hMetaMaxLPRaw e.metaW
  if r == (0 : UInt64) then true
  else if r != hMetaSat64 then false
  else Nat.beq (HExpr.maxLPSlow e) 0

@[csimp] theorem hMaxLPZero_eq_fast : @hMaxLPZero = @hMaxLPZeroFast := by
  funext md e
  exact hBoundZero_eq_fast (hU64AndFFFF_lt (e.metaW >>> (32 : UInt64))) (HExpr.maxLPSlow e)

/-- Pure-total `UInt32` strict less-than (`IxCC`-compatible; replaced by unboxed `<` in Lean C). -/
@[inline] def u32LtFO (a b : UInt32) : Bool := Nat.blt a.toNat b.toNat

@[inline] def u32LtFast (a b : UInt32) : Bool := decide (a < b)

@[csimp] theorem u32LtFO_eq_fast : @u32LtFO = @u32LtFast := by
  funext a b
  unfold u32LtFO u32LtFast
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq, UInt32.lt_iff_toNat_lt]

namespace HExpr

@[inline] def hasFvar {md : Mode} (e : HExpr md) : Bool := !hFVarBoundZero e
@[inline] def looseBVarsBounded {md : Mode} (k : Nat) (e : HExpr md) : Bool :=
  match k with
  | 0 => hBVarBoundZero e
  | _ => hBVarBoundLe e k

/-- O(1) clamped depth for `e`. -/
@[inline] def clampDepth {md : Mode} (depth : Nat) (e : HExpr md) : Nat :=
  if Nat.beq depth 0 then 0
  else
    let k0 := fvarBound e
    if Nat.blt k0 depth then k0 else depth

/-- O(1) clamped depth for a pair `(a, b)`. -/
@[inline] def clampDepthPair {md : Mode} (depth : Nat) (a b : HExpr md) : Nat :=
  if Nat.beq depth 0 then 0
  else
    let k0 := natMaxFO (fvarBound a) (fvarBound b)
    if Nat.blt k0 depth then k0 else depth

@[inline] def fvarBoundLe {md : Mode} (k : Nat) (e : HExpr md) : Bool :=
  hFVarBoundLe e k

end HExpr

/-! ## `PtrEqReflect`-certifiable structural equality on `HExpr` -/

/-- Nested single-scrutinee structural equality on `HExpr md`.
Checks `Nat.beq h1.toNat h2.toNat` first in every arm and delegates to
`keyEqArr`/`litEqArr`/`levelEqFO`/`levelListEqFO` (all zero-`Array.toList` and
`PtrEqReflect`-certifiable) so `IxCC`'s certified `PtrEqReflect` emits
`cmp rdi, rsi; je .Ltrue` automatically at entry. -/
def hexprEqFO {md : Mode} (a b : HExpr md) : Bool :=
  match a with
  | .bvar h₁ _ i₁ =>
    match b with
    | .bvar h₂ _ i₂ => Nat.beq h₁.toNat h₂.toNat && Nat.beq i₁ i₂
    | .fvar _ _ _ _ => false | .sort _ _ _ => false | .const _ _ _ _ => false
    | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .fvar h₁ _ i₁ t₁ =>
    match b with
    | .fvar h₂ _ i₂ t₂ => Nat.beq h₁.toNat h₂.toNat && Nat.beq i₁ i₂ && hexprEqFO t₁ t₂
    | .bvar _ _ _ => false | .sort _ _ _ => false | .const _ _ _ _ => false
    | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .sort h₁ _ u₁ =>
    match b with
    | .sort h₂ _ u₂ => Nat.beq h₁.toNat h₂.toNat && levelEqFO u₁ u₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .const _ _ _ _ => false
    | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .const h₁ _ n₁ us₁ =>
    match b with
    | .const h₂ _ n₂ us₂ =>
      Nat.beq h₁.toNat h₂.toNat && keyEqArr n₁ n₂ && levelListEqFO us₁ us₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .app h₁ _ f₁ a₁ =>
    match b with
    | .app h₂ _ f₂ a₂ => Nat.beq h₁.toNat h₂.toNat && hexprEqFO a₁ a₂ && hexprEqFO f₁ f₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .lam h₁ _ t₁ b₁ m₁ =>
    match b with
    | .lam h₂ _ t₂ b₂ m₂ =>
      Nat.beq h₁.toNat h₂.toNat && (m₁ == m₂) && hexprEqFO t₁ t₂ && hexprEqFO b₁ b₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .forallE h₁ _ t₁ b₁ m₁ =>
    match b with
    | .forallE h₂ _ t₂ b₂ m₂ =>
      Nat.beq h₁.toNat h₂.toNat && (m₁ == m₂) && hexprEqFO t₁ t₂ && hexprEqFO b₁ b₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .letE h₁ _ t₁ v₁ b₁ l₁ =>
    match b with
    | .letE h₂ _ t₂ v₂ b₂ l₂ =>
      Nat.beq h₁.toNat h₂.toNat && letMetaEqFO l₁ l₂ &&
        hexprEqFO t₁ t₂ && hexprEqFO v₁ v₂ && hexprEqFO b₁ b₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
    | .forallE _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .lit h₁ _ l₁ =>
    match b with
    | .lit h₂ _ l₂ => Nat.beq h₁.toNat h₂.toNat && litEqArr l₁ l₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
    | .forallE _ _ _ _ _ => false | .letE _ _ _ _ _ _ => false | .proj _ _ _ _ _ => false
  | .proj h₁ _ s₁ i₁ e₁ =>
    match b with
    | .proj h₂ _ s₂ i₂ e₂ =>
      Nat.beq h₁.toNat h₂.toNat && Nat.beq i₁ i₂ && keyEqArr s₁ s₂ && hexprEqFO e₁ e₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
    | .forallE _ _ _ _ _ => false | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false

private theorem hexprEqFO_refl_nt {md : Mode} (e : HExpr md) : hexprEqFO e e = true := by
  induction e with
  | bvar h _ i => simp [hexprEqFO, Nat.beq_refl]
  | fvar h _ i t ih => simp [hexprEqFO, Nat.beq_refl, ih]
  | sort h _ u => simp [hexprEqFO, Nat.beq_refl, ntLevelEqFO_eq_decide]
  | const h _ n us => simp [hexprEqFO, Nat.beq_refl, ntKeyEqArr_eq_decide, ntLevelListEqFO_refl]
  | app h _ f a ihf iha => simp [hexprEqFO, Nat.beq_refl, ihf, iha]
  | lam h _ t b m iht ihb => simp [hexprEqFO, Nat.beq_refl, iht, ihb]
  | forallE h _ t b m iht ihb => simp [hexprEqFO, Nat.beq_refl, iht, ihb]
  | letE h _ t v b m iht ihv ihb =>
    have hm : letMetaEqFO m m = true := by cases m with | mk nd => cases nd <;> rfl
    simp [hexprEqFO, Nat.beq_refl, hm, iht, ihv, ihb]
  | lit h _ l =>
    cases l <;> simp [hexprEqFO, litEqArr, ntStringEqArr_eq_decide, Nat.beq_refl]
  | proj h _ s i sub ih => simp [hexprEqFO, Nat.beq_refl, ntKeyEqArr_eq_decide, ih]

theorem ntLevelListEqFO_eq_decide : ∀ (xs ys : List Level), levelListEqFO xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [levelListEqFO, ntLevelEqFO_eq_decide, ntLevelListEqFO_eq_decide xs ys]
    by_cases h1 : x = y <;> by_cases h2 : xs = ys <;> simp [h1, h2]

theorem ntLetMetaEqFO_eq_decide (a b : LetMeta) : letMetaEqFO a b = decide (a = b) := by
  cases a with | mk na da => cases b with | mk nb db =>
    have hdisp : da = db := Subsingleton.elim da db
    subst hdisp
    cases na <;> cases nb <;> simp [letMetaEqFO, boolEqFO]

theorem ntLitEqArr_eq_decide (a b : Literal) : litEqArr a b = decide (a = b) := by
  cases a <;> cases b <;> simp [litEqArr, ntNatBeq_eq_decide, ntStringEqArr_eq_decide]

theorem hexprEqFO_hash_eq {md : Mode} {a b : HExpr md}
    (h : hexprEqFO a b = true) : a.hash = b.hash := by
  cases a <;> cases b <;>
    simp only [hexprEqFO, HExpr.hash, Bool.and_eq_true, ntNatBeq_eq_decide,
      decide_eq_true_eq, UInt64.toNat_inj] at h ⊢
  all_goals first | exact False.elim (Bool.noConfusion h) | exact h.1 | exact h.1.1 | exact h.1.1.1 | exact h.1.1.1.1

theorem hexprEqFO_symm_nt {md : Mode} :
    ∀ {a b : HExpr md}, hexprEqFO a b = true → hexprEqFO b a = true
  | .bvar h₁ _ i₁, b, h => by
    cases b with
    | bvar h₂ _ i₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.symm, h.2.symm⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .fvar h₁ _ i₁ t₁, b, h => by
    cases b with
    | fvar h₂ _ i₂ t₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .sort h₁ _ u₁, b, h => by
    cases b with
    | sort h₂ _ u₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLevelEqFO_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.symm, h.2.symm⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .const h₁ _ n₁ us₁, b, h => by
    cases b with
    | const h₂ _ n₂ us₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, ntLevelListEqFO_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1.symm, h.1.2.symm⟩, h.2.symm⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .app h₁ _ f₁ a₁, b, h => by
    cases b with
    | app h₂ _ f₂ a₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1.symm, hexprEqFO_symm_nt h.1.2⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .lam h₁ _ t₁ b₁ m₁, b, h => by
    cases b with
    | lam h₂ _ t₂ b₂ m₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, beq_iff_eq, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1.symm, h.1.1.2.symm⟩, hexprEqFO_symm_nt h.1.2⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .forallE h₁ _ t₁ b₁ m₁, b, h => by
    cases b with
    | forallE h₂ _ t₂ b₂ m₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, beq_iff_eq, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1.symm, h.1.1.2.symm⟩, hexprEqFO_symm_nt h.1.2⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .letE h₁ _ t₁ v₁ b₁ l₁, b, h => by
    cases b with
    | letE h₂ _ t₂ v₂ b₂ l₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLetMetaEqFO_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, hexprEqFO_symm_nt h.1.1.2⟩, hexprEqFO_symm_nt h.1.2⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .lit h₁ _ l₁, b, h => by
    cases b with
    | lit h₂ _ l₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLitEqArr_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.symm, h.2.symm⟩
    | _ => exact False.elim (Bool.noConfusion h)
  | .proj h₁ _ s₁ i₁ e₁, b, h => by
    cases b with
    | proj h₂ _ s₂ i₂ e₂ =>
      simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1.symm, h.1.1.2.symm⟩, h.1.2.symm⟩, hexprEqFO_symm_nt h.2⟩
    | _ => exact False.elim (Bool.noConfusion h)

theorem hexprEqFO_trans_nt {md : Mode} :
    ∀ {a b c : HExpr md}, hexprEqFO a b = true → hexprEqFO b c = true → hexprEqFO a c = true
  | .bvar h₁ _ i₁, b, c, h1, h2 => by
    cases b with
    | bvar h₂ _ i₂ =>
      cases c with
      | bvar h₃ _ i₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .fvar h₁ _ i₁ t₁, b, c, h1, h2 => by
    cases b with
    | fvar h₂ _ i₂ t₂ =>
      cases c with
      | fvar h₃ _ i₃ t₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .sort h₁ _ u₁, b, c, h1, h2 => by
    cases b with
    | sort h₂ _ u₂ =>
      cases c with
      | sort h₃ _ u₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLevelEqFO_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .const h₁ _ n₁ us₁, b, c, h1, h2 => by
    cases b with
    | const h₂ _ n₂ us₂ =>
      cases c with
      | const h₃ _ n₃ us₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, ntLevelListEqFO_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨h1.1.1.trans h2.1.1, h1.1.2.trans h2.1.2⟩, h1.2.trans h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .app h₁ _ f₁ a₁, b, c, h1, h2 => by
    cases b with
    | app h₂ _ f₂ a₂ =>
      cases c with
      | app h₃ _ f₃ a₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨h1.1.1.trans h2.1.1, hexprEqFO_trans_nt h1.1.2 h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .lam h₁ _ t₁ b₁ m₁, b, c, h1, h2 => by
    cases b with
    | lam h₂ _ t₂ b₂ m₂ =>
      cases c with
      | lam h₃ _ t₃ b₃ m₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨⟨h1.1.1.1.trans h2.1.1.1, h1.1.1.2.trans h2.1.1.2⟩, hexprEqFO_trans_nt h1.1.2 h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .forallE h₁ _ t₁ b₁ m₁, b, c, h1, h2 => by
    cases b with
    | forallE h₂ _ t₂ b₂ m₂ =>
      cases c with
      | forallE h₃ _ t₃ b₃ m₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, beq_iff_eq, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨⟨h1.1.1.1.trans h2.1.1.1, h1.1.1.2.trans h2.1.1.2⟩, hexprEqFO_trans_nt h1.1.2 h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .letE h₁ _ t₁ v₁ b₁ l₁, b, c, h1, h2 => by
    cases b with
    | letE h₂ _ t₂ v₂ b₂ l₂ =>
      cases c with
      | letE h₃ _ t₃ v₃ b₃ l₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLetMetaEqFO_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨⟨⟨h1.1.1.1.1.trans h2.1.1.1.1, h1.1.1.1.2.trans h2.1.1.1.2⟩, hexprEqFO_trans_nt h1.1.1.2 h2.1.1.2⟩, hexprEqFO_trans_nt h1.1.2 h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .lit h₁ _ l₁, b, c, h1, h2 => by
    cases b with
    | lit h₂ _ l₂ =>
      cases c with
      | lit h₃ _ l₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntLitEqArr_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)
  | .proj h₁ _ s₁ i₁ e₁, b, c, h1, h2 => by
    cases b with
    | proj h₂ _ s₂ i₂ e₂ =>
      cases c with
      | proj h₃ _ s₃ i₃ e₃ =>
        simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨⟨h1.1.1.1.trans h2.1.1.1, h1.1.1.2.trans h2.1.1.2⟩, h1.1.2.trans h2.1.2⟩, hexprEqFO_trans_nt h1.2 h2.2⟩
      | _ => exact False.elim (Bool.noConfusion h2)
    | _ => exact False.elim (Bool.noConfusion h1)

/-- Non-inlined structural fallback for `hPtrEqEquiv` (defined BEFORE `hexprEqFO_eq_ptr`
so it calls raw structural `hexprEqFO`, never recursing back into `hexprEqPtr`).
Reached ONLY after `pa == pb` has matched, so at runtime `withPtrEq` always returns `true`
in 1 instruction and this fallback is never invoked. -/
@[noinline] def hexprEqFOFallback (a b : @& HExpr .anon) : Bool :=
  hexprEqFO a b

/-- Pointer-identity check yielding `{ r : Bool // r = hexprEqFO a b }`.
Called only after `pa == pb`, so `withPtrEq` returns `true` in 1 instruction at runtime. -/
@[inline] def hPtrEqEquiv (a b : @& HExpr .anon) : { r : Bool // r = hexprEqFO a b } :=
  ⟨withPtrEq a b (fun _ => hexprEqFOFallback a b)
    (fun h => by subst h; exact hexprEqFO_refl_nt a),
   rfl⟩

@[inline] def hbeqRecursive : (@& HExpr .anon) → Bool
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
  | _ => false

theorem hbeq_push_heq {fsts snds : Array (HExpr .anon)}
    (hsz : fsts.size = snds.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size),
      hexprEqFO (fsts[i]'h1) (snds[i]'h2) = true)
    {a b : HExpr .anon} (hab : hexprEqFO a b = true) :
    ∀ (i : Nat) (h1 : i < (fsts.push a).size) (h2 : i < (snds.push b).size),
      hexprEqFO ((fsts.push a)[i]'h1) ((snds.push b)[i]'h2) = true := by
  intro i h1 h2
  simp only [Array.getElem_push]
  by_cases hi : i < fsts.size
  · have hi2 : i < snds.size := by omega
    rw [dite_eq_left hi, dite_eq_left hi2]
    exact heq i hi hi2
  · have hi2 : ¬ i < snds.size := by omega
    rw [dite_eq_right hi, dite_eq_right hi2]
    exact hab

/-- Dense-indexed open-addressed pointer-pair memo state for DAG-memoized `HExpr .anon`
equality (exact mirror of `Expr.BeqSt`, reusing `Expr.rehashBeqSlotsGo`/`Expr.findBeqSlot`). -/
inductive HBeqSt where
  | fail
  | empty
  | one (pa pb : USize) (fst snd : HExpr .anon) (eq : hexprEqFO fst snd = true)
  | table (slots pas pbs : Array Nat) (fsts snds : Array (HExpr .anon))
      (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
      (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
      (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
      (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
      (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size),
        hexprEqFO (fsts[i]'h1) (snds[i]'h2) = true)

@[inline] def HBeqSt.ok : HBeqSt → Bool
  | .fail => false
  | _ => true

def HBeqSt.mkEmptyTable (cap : Nat) (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) : HBeqSt :=
  .table (Array.replicate cap 0)
    (Array.emptyWithCapacity 16) (Array.emptyWithCapacity 16)
    (Array.emptyWithCapacity 16) (Array.emptyWithCapacity 16)
    (by simp) (by simp) (by simp) (by simpa using hpow) (by simpa using hlt)
    (by simp) (by intro i h; simp) (by intro i h1 _; simp at h1)

theorem HBeqSt.mkEmptyTable_ok (cap : Nat) (hpow : ∃ k, cap = 2 ^ k) (hlt : cap < USize.size) :
    (HBeqSt.mkEmptyTable cap hpow hlt).ok = true := rfl

@[inline] def HBeqSt.insertTableNoGrow (st : HBeqSt)
    (pa pb : USize) (a b : @& HExpr .anon) (hab : hexprEqFO a b = true) : HBeqSt :=
  match st with
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    if hroom : pas.size < slots.size then
      let mask := (slots.size - 1).toUSize
      let idx := Expr.beqSlot pa pb mask
      have hidx : idx.toNat < slots.size := Expr.usize_land_mask_lt hpow hlt _
      let slot := Expr.findBeqSlot slots pas pbs hsz1 hpow hlt hle hbound mask rfl pa pb idx hidx slots.size.toUSize
      if hslot : slot.toNat < slots.size then
        let newSlotVal := pas.size + 1
        let slots' := slots.uset slot newSlotVal hslot
        let pas' := pas.push pa.toNat
        let pbs' := pbs.push pb.toNat
        let fsts' := fsts.push a
        let snds' := snds.push b
        .table slots' pas' pbs' fsts' snds'
          (by simp [pas', pbs', hsz1])
          (by simp [pas', fsts', hsz2])
          (by simp [pas', snds', hsz3])
          (by simpa [slots'] using hpow)
          (by simpa [slots'] using hlt)
          (by simp [pas', slots']; omega)
          (by
            dsimp only [pas']
            rw [Array.size_push]
            exact Expr.beq_uset_bound hbound hslot (Nat.le_refl (pas.size + 1)) (Nat.le_succ pas.size))
          (hbeq_push_heq (by rw [hsz2, hsz3]) heq hab)
      else
        .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
    else
      .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
  | other => other

theorem HBeqSt.insertTableNoGrow_ok (st : HBeqSt) (hok : st.ok = true)
    (pa pb : USize) (a b : HExpr .anon) (hab : hexprEqFO a b = true) :
    (st.insertTableNoGrow pa pb a b hab).ok = true := by
  cases st with
  | fail => cases hok
  | empty | one _ _ _ _ _ => rfl
  | table _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [HBeqSt.insertTableNoGrow]
    split
    · split <;> rfl
    · rfl

@[noinline] def HBeqSt.growAndInsert
    (slots pas pbs : Array Nat) (fsts snds : Array (HExpr .anon))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
    (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
    (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size),
      hexprEqFO (fsts[i]'h1) (snds[i]'h2) = true)
    (pa pb : USize) (a b : @& HExpr .anon) (hab : hexprEqFO a b = true) : HBeqSt :=
  if hlt2 : slots.size * 2 < USize.size then
    have hpow2 : ∃ k, slots.size * 2 = 2 ^ k := by
      obtain ⟨k, hk⟩ := hpow; exact ⟨k + 1, by rw [hk, Nat.pow_succ]⟩
    let newCap := slots.size * 2
    let newMask := (newCap - 1).toUSize
    let newSlots := Expr.rehashBeqSlotsGo pas pbs hsz1 (Nat.lt_of_le_of_lt hle hlt)
      newCap hpow2 hlt2 newMask rfl 0 (Array.replicate newCap 0) Array.size_replicate
      (fun _ _ => by simp)
    let t : HBeqSt := .table newSlots.1 pas pbs fsts snds
      hsz1 hsz2 hsz3 (newSlots.2.1.symm ▸ hpow2) (newSlots.2.1.symm ▸ hlt2)
      (by rw [newSlots.2.1]; omega) newSlots.2.2 heq
    t.insertTableNoGrow pa pb a b hab
  else
    .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq

theorem HBeqSt.growAndInsert_ok
    (slots pas pbs : Array Nat) (fsts snds : Array (HExpr .anon))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size)
    (hsz3 : snds.size = pas.size) (hpow : ∃ k, slots.size = 2 ^ k)
    (hlt : slots.size < USize.size) (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size),
      hexprEqFO (fsts[i]'h1) (snds[i]'h2) = true)
    (pa pb : USize) (a b : HExpr .anon) (hab : hexprEqFO a b = true) :
    (HBeqSt.growAndInsert slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq pa pb a b hab).ok = true := by
  unfold HBeqSt.growAndInsert
  split
  · exact HBeqSt.insertTableNoGrow_ok _ rfl ..
  · rfl

def probeHBeqLoop
    (slots pas pbs : @& Array Nat) (fsts snds : @& Array (HExpr .anon))
    (hsz1 : pbs.size = pas.size) (hsz2 : fsts.size = pas.size) (hsz3 : snds.size = pas.size)
    (hpow : ∃ k, slots.size = 2 ^ k) (hlt : slots.size < USize.size)
    (hle : pas.size ≤ slots.size)
    (hbound : ∀ (i : Nat) (h : i < slots.size), slots[i]'h ≤ pas.size)
    (heq : ∀ (i : Nat) (h1 : i < fsts.size) (h2 : i < snds.size),
      hexprEqFO (fsts[i]'h1) (snds[i]'h2) = true)
    (mask : USize) (hmask : mask = (slots.size - 1).toUSize)
    (pa pb : USize) (a b : @& HExpr .anon)
    (idx : USize) (hidx : idx.toNat < slots.size) (fuel : USize) :
    { h : Bool // h = true → hexprEqFO a b = true } :=
  if hf : fuel = 0 then
    ⟨false, fun h => Bool.noConfusion h⟩
  else
    let raw := slots.uget idx hidx
    let su := raw.toUSize
    if hsu : su = 0 then
      ⟨false, fun h => Bool.noConfusion h⟩
    else
      let d := su - 1
      have hd : d.toNat < pas.size := Expr.beq_dense_idx_lt (hbound idx.toNat hidx) hle hlt hsu
      if (pas.uget d hd).toUSize == pa then
        if (pbs.uget d (hsz1 ▸ hd)).toUSize == pb then
          let hf1 : d.toNat < fsts.size := hsz2 ▸ hd
          let hs1 : d.toNat < snds.size := hsz3 ▸ hd
          let r1 := hPtrEqEquiv (fsts.uget d hf1) a
          if h1 : r1.1 = true then
            let r2 := hPtrEqEquiv (snds.uget d hs1) b
            if h2 : r2.1 = true then
              ⟨true, fun _ =>
                hexprEqFO_trans_nt (hexprEqFO_symm_nt (r1.2 ▸ h1))
                  (hexprEqFO_trans_nt (heq d.toNat hf1 hs1) (r2.2 ▸ h2))⟩
            else ⟨false, fun h => Bool.noConfusion h⟩
          else ⟨false, fun h => Bool.noConfusion h⟩
        else
          let next := (idx + 1) &&& mask
          have hnext : next.toNat < slots.size := by
            dsimp only [next]; rw [hmask]; exact Expr.usize_land_mask_lt hpow hlt (idx + 1)
          probeHBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask hmask
            pa pb a b next hnext (fuel - 1)
      else
        let next := (idx + 1) &&& mask
        have hnext : next.toNat < slots.size := by
          dsimp only [next]; rw [hmask]; exact Expr.usize_land_mask_lt hpow hlt (idx + 1)
        probeHBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask hmask
          pa pb a b next hnext (fuel - 1)
termination_by fuel.toNat
decreasing_by
  all_goals
    have hpos : 0 < fuel.toNat := Nat.pos_of_ne_zero (fun hz => hf (USize.toNat_inj.mp hz))
    rw [Expr.usize_toNat_sub_one hf]
    omega

@[noinline] def probeHHitSt (st : @& HBeqSt) (pa pb : USize) (a b : @& HExpr .anon) :
    { h : Bool // h = true → hexprEqFO a b = true } :=
  match st with
  | .one pa1 pb1 a1 b1 h1 =>
    if pa1 == pa && pb1 == pb then
      let r1 := hPtrEqEquiv a1 a
      if ha : r1.1 = true then
        let r2 := hPtrEqEquiv b1 b
        if hb : r2.1 = true then
          ⟨true, fun _ => hexprEqFO_trans_nt (hexprEqFO_symm_nt (r1.2 ▸ ha)) (hexprEqFO_trans_nt h1 (r2.2 ▸ hb))⟩
        else ⟨false, fun h => Bool.noConfusion h⟩
      else ⟨false, fun h => Bool.noConfusion h⟩
    else ⟨false, fun h => Bool.noConfusion h⟩
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    let mask := (slots.size - 1).toUSize
    let idx := Expr.beqSlot pa pb mask
    have hidx : idx.toNat < slots.size := Expr.usize_land_mask_lt hpow hlt _
    probeHBeqLoop slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq mask rfl
      pa pb a b idx hidx slots.size.toUSize
  | _ => ⟨false, fun h => Bool.noConfusion h⟩

@[noinline] def HBeqSt.recordEq (st : HBeqSt) (a b : @& HExpr .anon)
    (pa pb : USize) (h : hexprEqFO a b = true) : HBeqSt :=
  match st with
  | .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq =>
    if hgrow : (pas.size + 1) * 2 > slots.size then
      HBeqSt.growAndInsert slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq pa pb a b h
    else
      have hpos : 0 < slots.size := by
        obtain ⟨k, hk⟩ := hpow; rw [hk]; exact Nat.two_pow_pos k
      let mask := (slots.size - 1).toUSize
      let idx := Expr.beqSlot pa pb mask
      have hidx : idx.toNat < slots.size := Expr.usize_land_mask_lt hpow hlt _
      let slot := Expr.findBeqSlot slots pas pbs hsz1 hpow hlt hle hbound mask rfl pa pb idx hidx slots.size.toUSize
      if hslot : slot.toNat < slots.size then
        let newSlotVal := pas.size + 1
        let slots' := slots.uset slot newSlotVal hslot
        let pas' := pas.push pa.toNat
        let pbs' := pbs.push pb.toNat
        let fsts' := fsts.push a
        let snds' := snds.push b
        .table slots' pas' pbs' fsts' snds'
          (by simp [pas', pbs', hsz1])
          (by simp [pas', fsts', hsz2])
          (by simp [pas', snds', hsz3])
          (by simpa [slots'] using hpow)
          (by simpa [slots'] using hlt)
          (by simp [pas', slots']; omega)
          (by
            dsimp only [pas']
            rw [Array.size_push]
            exact Expr.beq_uset_bound hbound hslot (Nat.le_refl (pas.size + 1)) (Nat.le_succ pas.size))
          (hbeq_push_heq (by rw [hsz2, hsz3]) heq h)
      else
        .table slots pas pbs fsts snds hsz1 hsz2 hsz3 hpow hlt hle hbound heq
  | .one pa1 pb1 a1 b1 h1 =>
    if pa1 == pa && pb1 == pb then .one pa1 pb1 a1 b1 h1
    else
      let t0 := HBeqSt.mkEmptyTable 32 ⟨5, rfl⟩ Expr.cap32_lt_usize
      let t1 := t0.insertTableNoGrow pa1 pb1 a1 b1 h1
      t1.insertTableNoGrow pa pb a b h
  | _ => .one pa pb a b h

theorem HBeqSt.recordEq_ok (st : HBeqSt) (a b : HExpr .anon)
    (pa pb : USize) (h : hexprEqFO a b = true) : (st.recordEq a b pa pb h).ok = true := by
  unfold HBeqSt.recordEq
  cases st with
  | fail | empty => rfl
  | one _ _ _ _ _ =>
    dsimp only
    split
    · rfl
    · exact HBeqSt.insertTableNoGrow_ok _
        (HBeqSt.insertTableNoGrow_ok _ (HBeqSt.mkEmptyTable_ok ..) ..) ..
  | table _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    split
    · exact HBeqSt.growAndInsert_ok ..
    · split <;> rfl

abbrev HBeqOk := { s : HBeqSt // s.ok = true }

abbrev HBeqOutX (a b : HExpr .anon) :=
  Squash { s : HBeqSt // s.ok = true ↔ hexprEqFO a b = true }

@[inline] def HBeqOutX.yes {a b : HExpr .anon} (st : HBeqOk) (h : hexprEqFO a b = true) :
    HBeqOutX a b :=
  Quot.mk _ ⟨st.1, fun _ => h, fun _ => st.2⟩

@[inline] def HBeqOutX.no {a b : HExpr .anon} (h : hexprEqFO a b ≠ true) : HBeqOutX a b :=
  Quot.mk _ ⟨.fail, fun e => Bool.noConfusion e, fun e => absurd e h⟩

@[inline] def HBeqOutX.cast {a b c d : HExpr .anon}
    (r : HBeqOutX a b) (e : hexprEqFO a b = true ↔ hexprEqFO c d = true) : HBeqOutX c d :=
  Squash.lift r fun r => Quot.mk _ ⟨r.1, r.2.trans e⟩

@[inline] def enterHBeq (st : HBeqOk) (a b : @& HExpr .anon)
    (rec : HBeqOk → a.hash = b.hash → HBeqOutX a b) : HBeqOutX a b :=
  Expr.withAddr a fun pa => Expr.withAddr b fun pb =>
  if pa == pb then
    let r := hPtrEqEquiv a b
    if hr : r.1 = true then .yes st (r.2 ▸ hr)
    else .no (fun h => hr (r.2.trans h))
  else if hhash : a.hash != b.hash then
    .no (fun heq => by have := hexprEqFO_hash_eq heq; simp [this] at hhash)
  else
    have hh : a.hash = b.hash := by
      cases h : (a.hash == b.hash) with
      | true => exact beq_iff_eq.mp h
      | false => simp [bne, h] at hhash
    if !hbeqRecursive a then rec st hh
    else withExcl a fun ea =>
      if ea then rec st hh
      else withExcl b fun eb =>
      if eb then rec st hh
      else
        let hit : { h : Bool // h = true → hexprEqFO a b = true } :=
          match st.1 with
          | .empty | .fail => ⟨false, fun h => Bool.noConfusion h⟩
          | _ => probeHHitSt st.1 pa pb a b
        if hhHit : hit.1 then .yes st (hit.2 hhHit)
        else Squash.lift (rec st hh) fun r =>
          if h : r.1.ok then
            .yes ⟨r.1.recordEq a b pa pb (r.2.mp h), HBeqSt.recordEq_ok ..⟩ (r.2.mp h)
          else Quot.mk _ r

/-- DAG-memoized structural descent for `HExpr .anon` (strictly `O(DAG)` on all DAG
topologies including shared `.app` chains; unshared nodes skip the table via `withExcl`). -/
def hbeqGoX (st : HBeqOk) (a b : @& HExpr .anon) (hhash : a.hash = b.hash) : HBeqOutX a b :=
  match a with
  | .bvar h₁ _ i₁ =>
    match b with
    | .bvar h₂ _ i₂ =>
      have hh : h₁ = h₂ := hhash
      if hi : i₁ == i₂ then
        .yes st (by simp [hexprEqFO, hh, beq_iff_eq.mp hi])
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h; exact hi (beq_iff_eq.mpr h.2))
    | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .fvar h₁ _ i₁ t₁ =>
    match b with
    | .fvar h₂ _ i₂ t₂ =>
      have hh : h₁ = h₂ := hhash
      if hi : i₁ == i₂ then
        (enterHBeq st t₁ t₂ fun s h' => hbeqGoX s t₁ t₂ h').cast (by
          simp [hexprEqFO, hh, beq_iff_eq.mp hi])
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, decide_eq_true_eq] at h; exact hi (beq_iff_eq.mpr h.1.2))
    | .bvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .sort h₁ _ u₁ =>
    match b with
    | .sort h₂ _ u₂ =>
      have hh : h₁ = h₂ := hhash
      if hu : Level.beqPtr u₁ u₂ then
        .yes st (by simp [hexprEqFO, ntLevelEqFO_eq_decide, ← Level.beqPtr_eq, hh, hu])
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true, ntLevelEqFO_eq_decide, ← Level.beqPtr_eq] at h; exact hu h.2)
    | .bvar .. | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .const h₁ _ n₁ us₁ =>
    match b with
    | .const h₂ _ n₂ us₂ =>
      have hh : h₁ = h₂ := hhash
      if hnu : Key.beqPtr n₁ n₂ && levelListEqPtr us₁ us₂ then
        .yes st (by
          simp only [Bool.and_eq_true, Key.beqPtr_eq, levelListEqPtr, (levelListEqPtrAux us₁ us₂).2] at hnu
          simp [hexprEqFO, ntKeyEqArr_eq_decide, hh, hnu.1, hnu.2])
      else
        .no (by
          intro h
          simp only [hexprEqFO, Bool.and_eq_true, ntKeyEqArr_eq_decide, ← Key.beqPtr_eq] at h
          exact hnu (Bool.and_eq_true_iff.mpr ⟨h.1.2, by rw [levelListEqPtr, (levelListEqPtrAux us₁ us₂).2]; exact h.2⟩))
    | .bvar .. | .fvar .. | .sort .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .app h₁ _ f₁ x₁ =>
    match b with
    | .app h₂ _ f₂ x₂ =>
      have hh : h₁ = h₂ := hhash
      Squash.lift (enterHBeq st x₁ x₂ fun s h' => hbeqGoX s x₁ x₂ h') fun r₁ =>
        if h₁ok : r₁.1.ok then
          have hx : hexprEqFO x₁ x₂ = true := r₁.2.mp h₁ok
          (enterHBeq ⟨r₁.1, h₁ok⟩ f₁ f₂ fun s h' => hbeqGoX s f₁ f₂ h').cast (by
            simp [hexprEqFO, hh, hx])
        else
          .no (by
            intro h; simp only [hexprEqFO, Bool.and_eq_true] at h
            exact h₁ok (r₁.2.mpr h.1.2))
    | .bvar .. | .fvar .. | .sort .. | .const .. | .lam .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .lam h₁ _ t₁ b₁ m₁ =>
    match b with
    | .lam h₂ _ t₂ b₂ m₂ =>
      have hh : h₁ = h₂ := hhash
      if hm : m₁ == m₂ then
        Squash.lift (enterHBeq st t₁ t₂ fun s h' => hbeqGoX s t₁ t₂ h') fun r₁ =>
          if h₁ok : r₁.1.ok then
            have ht : hexprEqFO t₁ t₂ = true := r₁.2.mp h₁ok
            (enterHBeq ⟨r₁.1, h₁ok⟩ b₁ b₂ fun s h' => hbeqGoX s b₁ b₂ h').cast (by
              simp [hexprEqFO, hh, hm, ht])
          else
            .no (by
              intro h; simp only [hexprEqFO, Bool.and_eq_true] at h
              exact h₁ok (r₁.2.mpr h.1.2))
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true] at h; exact hm h.1.1.2)
    | .bvar .. | .fvar .. | .sort .. | .const .. | .app .. | .forallE .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .forallE h₁ _ t₁ b₁ m₁ =>
    match b with
    | .forallE h₂ _ t₂ b₂ m₂ =>
      have hh : h₁ = h₂ := hhash
      if hm : m₁ == m₂ then
        Squash.lift (enterHBeq st t₁ t₂ fun s h' => hbeqGoX s t₁ t₂ h') fun r₁ =>
          if h₁ok : r₁.1.ok then
            have ht : hexprEqFO t₁ t₂ = true := r₁.2.mp h₁ok
            (enterHBeq ⟨r₁.1, h₁ok⟩ b₁ b₂ fun s h' => hbeqGoX s b₁ b₂ h').cast (by
              simp [hexprEqFO, hh, hm, ht])
          else
            .no (by
              intro h; simp only [hexprEqFO, Bool.and_eq_true] at h
              exact h₁ok (r₁.2.mpr h.1.2))
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true] at h; exact hm h.1.1.2)
    | .bvar .. | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .letE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .letE h₁ _ t₁ v₁ b₁ l₁ =>
    match b with
    | .letE h₂ _ t₂ v₂ b₂ l₂ =>
      have hh : h₁ = h₂ := hhash
      if hl : letMetaEqFO l₁ l₂ then
        Squash.lift (enterHBeq st t₁ t₂ fun s h' => hbeqGoX s t₁ t₂ h') fun r₁ =>
          if h₁ok : r₁.1.ok then
            have ht : hexprEqFO t₁ t₂ = true := r₁.2.mp h₁ok
            Squash.lift (enterHBeq ⟨r₁.1, h₁ok⟩ v₁ v₂ fun s h' => hbeqGoX s v₁ v₂ h') fun r₂ =>
              if h₂ok : r₂.1.ok then
                have hv : hexprEqFO v₁ v₂ = true := r₂.2.mp h₂ok
                (enterHBeq ⟨r₂.1, h₂ok⟩ b₁ b₂ fun s h' => hbeqGoX s b₁ b₂ h').cast (by
                  simp [hexprEqFO, hh, hl, ht, hv])
              else
                .no (by
                  intro h; simp only [hexprEqFO, Bool.and_eq_true] at h
                  exact h₂ok (r₂.2.mpr h.1.2))
          else
            .no (by
              intro h; simp only [hexprEqFO, Bool.and_eq_true] at h
              exact h₁ok (r₁.2.mpr h.1.1.2))
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true] at h; exact hl h.1.1.1.2)
    | .bvar .. | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .lit .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .lit h₁ _ l₁ =>
    match b with
    | .lit h₂ _ l₂ =>
      have hh : h₁ = h₂ := hhash
      if hl : litEqArr l₁ l₂ then
        .yes st (by simp [hexprEqFO, hh, hl])
      else
        .no (by intro h; simp only [hexprEqFO, Bool.and_eq_true] at h; exact hl h.2)
    | .bvar .. | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
      .no (by simp [hexprEqFO])
  | .proj h₁ _ s₁ i₁ e₁ =>
    match b with
    | .proj h₂ _ s₂ i₂ e₂ =>
      have hh : h₁ = h₂ := hhash
      if hsi : i₁ == i₂ && Key.beqPtr s₁ s₂ then
        (enterHBeq st e₁ e₂ fun s h' => hbeqGoX s e₁ e₂ h').cast (by
          simp only [Bool.and_eq_true, beq_iff_eq, Key.beqPtr_eq] at hsi
          simp [hexprEqFO, ntKeyEqArr_eq_decide, hh, hsi.1, hsi.2])
      else
        .no (by
          intro h
          simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, ← Key.beqPtr_eq, decide_eq_true_eq] at h
          exact hsi (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h.1.1.2, h.1.2⟩))
    | .bvar .. | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .lit .. =>
      .no (by simp [hexprEqFO])
termination_by structural a

abbrev HBeqBool (a b : HExpr .anon) := { r : Bool // r = hexprEqFO a b }

instance instSubsingletonHBeqBool (a b : HExpr .anon) : Subsingleton (HBeqBool a b) where
  allEq := fun ⟨_, h1⟩ ⟨_, h2⟩ => Subtype.ext (h1.trans h2.symm)

@[noinline] def hbeqMemoAnon (a b : @& HExpr .anon) (hhash : a.hash = b.hash) : HBeqBool a b :=
  Squash.lift (hbeqGoX ⟨.empty, rfl⟩ a b hhash) fun r =>
    ⟨r.1.ok, Bool.eq_iff_iff.mpr r.2⟩

/-- Erased unboxed `UInt32` result of the 64-visit register fast path (`0` = false,
`1` = out of fuel, `rem + 2` = true with `rem ≤ 64` visits left). Zero heap allocation. -/
abbrev HFastOut (a b : HExpr .anon) :=
  Squash { r : UInt32 //
    r.toNat ≤ 66 ∧
    (r = (0 : UInt32) → hexprEqFO a b = false) ∧
    (2 ≤ r.toNat → hexprEqFO a b = true) }

theorem u32_sub_one_le64 {x : UInt32} (hx : x.toNat ≤ 64)
    (hne : ¬ ((x == (0 : UInt32)) = true)) : (x - (1 : UInt32)).toNat ≤ 64 := by
  have hpos : 0 < x.toNat := by
    cases h : x.toNat with
    | zero => exact absurd (beq_iff_eq.mpr (UInt32.toNat_inj.mp h)) hne
    | succ _ => omega
  have hle : (1 : UInt32) ≤ x := UInt32.le_iff_toNat_le.mpr hpos
  rw [UInt32.toNat_sub_of_le _ _ hle]
  change x.toNat - 1 ≤ 64
  omega

theorem u32_sub_two_le64 {x : UInt32} (hx : x.toNat ≤ 66)
    (hge : (2 : UInt32) ≤ x) : (x - (2 : UInt32)).toNat ≤ 64 := by
  have hgeN : 2 ≤ x.toNat := UInt32.le_iff_toNat_le.mp hge
  rw [UInt32.toNat_sub_of_le _ _ hge]
  change x.toNat - 2 ≤ 64
  omega

@[inline] def HFastOut.mkFalse {a b : HExpr .anon} (h : hexprEqFO a b = false) : HFastOut a b :=
  Quot.mk _ ⟨(0 : UInt32), by decide, fun _ => h, fun h2 => absurd h2 (by decide)⟩

@[inline] def HFastOut.mkFuelOut {a b : HExpr .anon} : HFastOut a b :=
  Quot.mk _ ⟨(1 : UInt32), by decide, fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩

@[inline] def HFastOut.mkTrue {a b : HExpr .anon} (fuel : UInt32) (hfuel : fuel.toNat ≤ 64)
    (h : hexprEqFO a b = true) : HFastOut a b :=
  Quot.mk _ ⟨fuel + (2 : UInt32),
    by
      rw [UInt32.toNat_add]
      change (fuel.toNat + 2) % 2^32 ≤ 66
      rw [Nat.mod_eq_of_lt (by omega)]
      omega,
    fun h0 => by
      have ht : (fuel + (2 : UInt32)).toNat = 0 := congrArg UInt32.toNat h0
      rw [UInt32.toNat_add] at ht
      change (fuel.toNat + 2) % 2^32 = 0 at ht
      rw [Nat.mod_eq_of_lt (by omega)] at ht
      omega,
    fun _ => h⟩

@[inline] def HFastOut.cast {a b c d : HExpr .anon}
    (r : HFastOut a b) (heq : hexprEqFO a b = hexprEqFO c d) : HFastOut c d :=
  Squash.lift r fun x => Quot.mk _ ⟨x.1, x.2.1, fun h0 => heq ▸ x.2.2.1 h0, fun h2 => heq ▸ x.2.2.2 h2⟩

/-- Zero-allocation register-only direct equality fast path bounded to at most `fuel ≤ 64`
total node visits (guaranteed O(1) worst-case before falling back once to `hbeqMemoAnon`).
Tail-call loops down `.app` spines, binder bodies, `.fvar` types, and `.proj` subjects. -/
def hexprEqFastFuel (fuel : UInt32) (hfuel : fuel.toNat ≤ 64) (a b : @& HExpr .anon) :
    HFastOut a b :=
  Expr.withAddr a fun pa => Expr.withAddr b fun pb =>
  if pa == pb then
    let r := hPtrEqEquiv a b
    if hr : r.1 = true then HFastOut.mkTrue fuel hfuel (r.2 ▸ hr)
    else HFastOut.mkFalse (by cases h : r.1 <;> simp_all [r.2])
  else if hhash : a.hash != b.hash then
    HFastOut.mkFalse (by
      cases heq : hexprEqFO a b with
      | false => rfl
      | true => have := hexprEqFO_hash_eq heq; simp [this] at hhash)
  else if hf0 : fuel == (0 : UInt32) then
    HFastOut.mkFuelOut
  else
    have hhashEq : a.hash = b.hash := by
      cases h : (a.hash == b.hash) with
      | true => exact beq_iff_eq.mp h
      | false => simp [bne, h] at hhash
    let fuel1 : UInt32 := fuel - (1 : UInt32)
    have hfuel1 : fuel1.toNat ≤ 64 := u32_sub_one_le64 hfuel hf0
    match a, hhashEq with
    | .bvar h₁ _ i₁, hhashEq =>
      match b, hhashEq with
      | .bvar h₂ _ i₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hi : i₁ == i₂ then
          HFastOut.mkTrue fuel hfuel (by simp [hexprEqFO, hh, beq_iff_eq.mp hi])
        else
          HFastOut.mkFalse (by simp [hexprEqFO, ntNatBeq_eq_decide, hh]; intro heq; exact False.elim (hi (beq_iff_eq.mpr heq)))
      | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _ | .lam .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .fvar h₁ _ i₁ t₁, hhashEq =>
      match b, hhashEq with
      | .fvar h₂ _ i₂ t₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hi : i₁ == i₂ then
          (hexprEqFastFuel fuel1 hfuel1 t₁ t₂).cast (by
            simp [hexprEqFO, hh, beq_iff_eq.mp hi])
        else
          HFastOut.mkFalse (by simp [hexprEqFO, ntNatBeq_eq_decide, hh]; intro heq; exact False.elim (hi (beq_iff_eq.mpr heq)))
      | .bvar .., _ | .sort .., _ | .const .., _ | .app .., _ | .lam .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .sort h₁ _ u₁, hhashEq =>
      match b, hhashEq with
      | .sort h₂ _ u₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hu : Level.beqPtr u₁ u₂ then
          HFastOut.mkTrue fuel hfuel (by simp [hexprEqFO, ntLevelEqFO_eq_decide, ← Level.beqPtr_eq, hh, hu])
        else
          HFastOut.mkFalse (by simp [hexprEqFO, ntLevelEqFO_eq_decide, ← Level.beqPtr_eq, hh, Bool.eq_false_iff.mpr hu])
      | .bvar .., _ | .fvar .., _ | .const .., _ | .app .., _ | .lam .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .const h₁ _ n₁ us₁, hhashEq =>
      match b, hhashEq with
      | .const h₂ _ n₂ us₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hnu : Key.beqPtr n₁ n₂ && levelListEqPtr us₁ us₂ then
          HFastOut.mkTrue fuel hfuel (by
            simp only [Bool.and_eq_true, Key.beqPtr_eq, levelListEqPtr, (levelListEqPtrAux us₁ us₂).2] at hnu
            simp [hexprEqFO, ntKeyEqArr_eq_decide, hh, hnu.1, hnu.2])
        else
          HFastOut.mkFalse (by
            cases heq : hexprEqFO (.const h₁ _ n₁ us₁) (.const h₂ _ n₂ us₂) with
            | false => rfl
            | true =>
              simp only [hexprEqFO, Bool.and_eq_true, ntKeyEqArr_eq_decide, ← Key.beqPtr_eq] at heq
              exact absurd (Bool.and_eq_true_iff.mpr ⟨heq.1.2, by rw [levelListEqPtr, (levelListEqPtrAux us₁ us₂).2]; exact heq.2⟩) hnu)
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .app .., _ | .lam .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .app h₁ _ f₁ x₁, hhashEq =>
      match b, hhashEq with
      | .app h₂ _ f₂ x₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        Squash.lift (hexprEqFastFuel fuel1 hfuel1 x₁ x₂) fun rx =>
          if hge : (2 : UInt32) ≤ rx.1 then
            have hx : hexprEqFO x₁ x₂ = true := rx.2.2.2 (UInt32.le_iff_toNat_le.mp hge)
            let rem : UInt32 := rx.1 - (2 : UInt32)
            have hrem : rem.toNat ≤ 64 := u32_sub_two_le64 rx.2.1 hge
            (hexprEqFastFuel rem hrem f₁ f₂).cast (by
              simp [hexprEqFO, hh, hx])
          else if hx0 : rx.1 == (0 : UInt32) then
            HFastOut.mkFalse (by simp [hexprEqFO, rx.2.2.1 (beq_iff_eq.mp hx0)])
          else
            HFastOut.mkFuelOut
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .lam .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .lam h₁ _ t₁ b₁ m₁, hhashEq =>
      match b, hhashEq with
      | .lam h₂ _ t₂ b₂ m₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hm : m₁ == m₂ then
          Squash.lift (hexprEqFastFuel fuel1 hfuel1 t₁ t₂) fun rt =>
            if hge : (2 : UInt32) ≤ rt.1 then
              have ht : hexprEqFO t₁ t₂ = true := rt.2.2.2 (UInt32.le_iff_toNat_le.mp hge)
              let rem : UInt32 := rt.1 - (2 : UInt32)
              have hrem : rem.toNat ≤ 64 := u32_sub_two_le64 rt.2.1 hge
              (hexprEqFastFuel rem hrem b₁ b₂).cast (by
                simp [hexprEqFO, hh, hm, ht])
            else if ht0 : rt.1 == (0 : UInt32) then
              HFastOut.mkFalse (by simp [hexprEqFO, rt.2.2.1 (beq_iff_eq.mp ht0)])
            else
              HFastOut.mkFuelOut
        else
          HFastOut.mkFalse (by simp [hexprEqFO, Bool.eq_false_iff.mpr hm])
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _
      | .forallE .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .forallE h₁ _ t₁ b₁ m₁, hhashEq =>
      match b, hhashEq with
      | .forallE h₂ _ t₂ b₂ m₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hm : m₁ == m₂ then
          Squash.lift (hexprEqFastFuel fuel1 hfuel1 t₁ t₂) fun rt =>
            if hge : (2 : UInt32) ≤ rt.1 then
              have ht : hexprEqFO t₁ t₂ = true := rt.2.2.2 (UInt32.le_iff_toNat_le.mp hge)
              let rem : UInt32 := rt.1 - (2 : UInt32)
              have hrem : rem.toNat ≤ 64 := u32_sub_two_le64 rt.2.1 hge
              (hexprEqFastFuel rem hrem b₁ b₂).cast (by
                simp [hexprEqFO, hh, hm, ht])
            else if ht0 : rt.1 == (0 : UInt32) then
              HFastOut.mkFalse (by simp [hexprEqFO, rt.2.2.1 (beq_iff_eq.mp ht0)])
            else
              HFastOut.mkFuelOut
        else
          HFastOut.mkFalse (by simp [hexprEqFO, Bool.eq_false_iff.mpr hm])
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _
      | .lam .., _ | .letE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .letE h₁ _ t₁ v₁ b₁ l₁, hhashEq =>
      match b, hhashEq with
      | .letE h₂ _ t₂ v₂ b₂ l₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hl : letMetaEqFO l₁ l₂ then
          Squash.lift (hexprEqFastFuel fuel1 hfuel1 t₁ t₂) fun rt =>
            if hge1 : (2 : UInt32) ≤ rt.1 then
              have ht : hexprEqFO t₁ t₂ = true := rt.2.2.2 (UInt32.le_iff_toNat_le.mp hge1)
              let rem1 : UInt32 := rt.1 - (2 : UInt32)
              have hrem1 : rem1.toNat ≤ 64 := u32_sub_two_le64 rt.2.1 hge1
              Squash.lift (hexprEqFastFuel rem1 hrem1 v₁ v₂) fun rv =>
                if hge2 : (2 : UInt32) ≤ rv.1 then
                  have hv : hexprEqFO v₁ v₂ = true := rv.2.2.2 (UInt32.le_iff_toNat_le.mp hge2)
                  let rem2 : UInt32 := rv.1 - (2 : UInt32)
                  have hrem2 : rem2.toNat ≤ 64 := u32_sub_two_le64 rv.2.1 hge2
                  (hexprEqFastFuel rem2 hrem2 b₁ b₂).cast (by
                    simp [hexprEqFO, hh, hl, ht, hv])
                else if hv0 : rv.1 == (0 : UInt32) then
                  HFastOut.mkFalse (by simp [hexprEqFO, rv.2.2.1 (beq_iff_eq.mp hv0)])
                else
                  HFastOut.mkFuelOut
            else if ht0 : rt.1 == (0 : UInt32) then
              HFastOut.mkFalse (by simp [hexprEqFO, rt.2.2.1 (beq_iff_eq.mp ht0)])
            else
              HFastOut.mkFuelOut
        else
          HFastOut.mkFalse (by simp [hexprEqFO, Bool.eq_false_iff.mpr hl])
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _
      | .lam .., _ | .forallE .., _ | .lit .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .lit h₁ _ l₁, hhashEq =>
      match b, hhashEq with
      | .lit h₂ _ l₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hl : litEqArr l₁ l₂ then
          HFastOut.mkTrue fuel hfuel (by simp [hexprEqFO, hh, hl])
        else
          HFastOut.mkFalse (by simp [hexprEqFO, Bool.eq_false_iff.mpr hl])
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _
      | .lam .., _ | .forallE .., _ | .letE .., _ | .proj .., _ =>
        HFastOut.mkFalse rfl
    | .proj h₁ _ s₁ i₁ e₁, hhashEq =>
      match b, hhashEq with
      | .proj h₂ _ s₂ i₂ e₂, hh0 =>
        have hh : h₁ = h₂ := hh0
        if hsi : i₁ == i₂ && Key.beqPtr s₁ s₂ then
          (hexprEqFastFuel fuel1 hfuel1 e₁ e₂).cast (by
            simp only [Bool.and_eq_true, beq_iff_eq, Key.beqPtr_eq] at hsi
            simp [hexprEqFO, ntKeyEqArr_eq_decide, hh, hsi.1, hsi.2])
        else
          HFastOut.mkFalse (by
            cases heq : hexprEqFO (.proj h₁ _ s₁ i₁ e₁) (.proj h₂ _ s₂ i₂ e₂) with
            | false => rfl
            | true =>
              simp only [hexprEqFO, Bool.and_eq_true, ntNatBeq_eq_decide, ntKeyEqArr_eq_decide, ← Key.beqPtr_eq, decide_eq_true_eq] at heq
              exact absurd (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr heq.1.1.2, heq.1.2⟩) hsi)
      | .bvar .., _ | .fvar .., _ | .sort .., _ | .const .., _ | .app .., _
      | .lam .., _ | .forallE .., _ | .letE .., _ | .lit .., _ =>
        HFastOut.mkFalse rfl
termination_by structural a

@[noinline] def hexprEqPtrAnonSlow (a b : @& HExpr .anon) (hhash : a.hash = b.hash) : HBeqBool a b :=
  Squash.lift (hexprEqFastFuel (64 : UInt32) (by decide) a b) fun r =>
    if hge : (2 : UInt32) ≤ r.1 then
      ⟨true, (r.2.2.2 (UInt32.le_iff_toNat_le.mp hge)).symm⟩
    else if h0 : r.1 == (0 : UInt32) then
      ⟨false, (r.2.2.1 (beq_iff_eq.mp h0)).symm⟩
    else
      hbeqMemoAnon a b hhash

/-- Fuel-64 register-only + DAG-memoized pointer-short-circuiting `HExpr .anon` equality,
installed IMMEDIATELY after `hexprEqFO` so EVERY cache in `NativeTypes.lean` gets it! -/
@[inline] def hexprEqPtrAnonAux (a b : @& HExpr .anon) : { r : Bool // r = hexprEqFO a b } :=
  ⟨withPtrEq a b (fun _ =>
    if hhash : a.hash != b.hash then false
    else
      have hhashEq : a.hash = b.hash := by
        cases h : (a.hash == b.hash) with
        | true => exact beq_iff_eq.mp h
        | false => simp [bne, h] at hhash
      (hexprEqPtrAnonSlow a b hhashEq).1)
    (fun h => by
      subst h
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceDIte,
        (hexprEqPtrAnonSlow a a rfl).2, hexprEqFO_refl_nt]),
   by
     show (if hhash : a.hash != b.hash then false
           else (hexprEqPtrAnonSlow a b _).1) = hexprEqFO a b
     by_cases hh : (a.hash != b.hash) = true
     · rw [dif_pos hh]
       cases heq : hexprEqFO a b with
       | false => rfl
       | true => have := hexprEqFO_hash_eq heq; simp [this] at hh
     · rw [dif_neg hh]
       exact (hexprEqPtrAnonSlow a b _).2⟩

@[inline] def hexprEqPtr {md : Mode} (a b : HExpr md) : Bool :=
  match md, a, b with
  | .anon, a, b => (hexprEqPtrAnonAux a b).1
  | .meta, a, b => withPtrEq a b (fun _ => hexprEqFO a b) (fun h => by subst h; exact hexprEqFO_refl_nt a)
  | .source, a, b => withPtrEq a b (fun _ => hexprEqFO a b) (fun h => by subst h; exact hexprEqFO_refl_nt a)

@[csimp] theorem hexprEqFO_eq_ptr : @hexprEqFO = @hexprEqPtr := by
  funext md a b
  cases md
  · exact (hexprEqPtrAnonAux a b).2.symm
  · rfl
  · rfl

/-! ## O(1)-guarded `HExpr` substitution, abstraction, level instantiation, and spine helpers -/

/-- Zero-allocation direct list lookup for closed-bvar substitution (no `.hit`/`.miss` boxing). -/
def hInstBVarList {md : Mode} (d : Nat) : List (HExpr md) → Nat → HExpr md
  | [], rem => HExpr.mkBVar (d + rem)
  | x0 :: xs0, i =>
    match i with
    | 0 => x0
    | k1 + 1 =>
      match xs0 with
      | [] => HExpr.mkBVar (d + k1)
      | x1 :: xs1 =>
        match k1 with
        | 0 => x1
        | k2 + 1 => hInstBVarList d xs1 k2

/-- Unboxed list lookup result for `hListNthOpt`. -/
inductive HListNthRes (md : Mode) where
  | hit (e : HExpr md)
  | miss (rem : Nat)

def hListNthOpt {md : Mode} : List (HExpr md) → Nat → HListNthRes md
  | [], rem => .miss rem
  | x0 :: xs0, i =>
    match i with
    | 0 => .hit x0
    | k1 + 1 =>
      match xs0 with
      | [] => .miss k1
      | x1 :: xs1 =>
        match k1 with
        | 0 => .hit x1
        | k2 + 1 => hListNthOpt xs1 k2

/-- O(1)-guarded `instantiate1` at `d ≥ 1`.
Note: the `bvarBound ≤ d` guard already handles all unchanged subterms; a term with
`bvarBound > d` contains a live loose `bvar` at or above `d`, so skipping redundant
`hexprEqFO` checks on every rebuilt parent eliminates dead equality/RC overhead. -/
def hInst1Go {md : Mode} (v : HExpr md) (d : Nat) (e : HExpr md) : HExpr md :=
  if hBVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ i => if Nat.beq i d then v else HExpr.mkBVar (i - 1)
    | .fvar _ _ _ _ => e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInst1Go v d f) (hInst1Go v d a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInst1Go v d ty) (hInst1Go v (d + 1) b) bm
    | .forallE _ _ ty b bm => HExpr.mkForallE (hInst1Go v d ty) (hInst1Go v (d + 1) b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInst1Go v d ty) (hInst1Go v d val) (hInst1Go v (d + 1) b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInst1Go v d sub)

/-- O(1)-guarded `instantiate1` at `d = 0`. -/
def hInst1Go0 {md : Mode} (v : HExpr md) (e : HExpr md) : HExpr md :=
  if hBVarBoundZero e then e
  else
    match e with
    | .bvar _ _ i => if Nat.beq i 0 then v else HExpr.mkBVar (i - 1)
    | .fvar _ _ _ _ => e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInst1Go0 v f) (hInst1Go0 v a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInst1Go0 v ty) (hInst1Go v 1 b) bm
    | .forallE _ _ ty b bm => HExpr.mkForallE (hInst1Go0 v ty) (hInst1Go v 1 b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInst1Go0 v ty) (hInst1Go0 v val) (hInst1Go v 1 b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInst1Go0 v sub)

@[inline] def hInst1 {md : Mode} (e v : HExpr md) (d : Nat := 0) : HExpr md :=
  match d with
  | 0 => if hBVarBoundZero e then e else hInst1Go0 v e
  | _ => if hBVarBoundLe e d then e else hInst1Go v d e

/-- O(1)-guarded bulk instantiation for a closed replacement list `vs` at `d ≥ 1`. -/
def hInstListClosedGo {md : Mode} (vs : List (HExpr md)) (d : Nat) (e : HExpr md) : HExpr md :=
  if hBVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ i => hInstBVarList d vs (i - d)
    | .fvar _ _ _ _ => e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInstListClosedGo vs d f) (hInstListClosedGo vs d a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInstListClosedGo vs d ty) (hInstListClosedGo vs (d + 1) b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstListClosedGo vs d ty) (hInstListClosedGo vs (d + 1) b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstListClosedGo vs d ty) (hInstListClosedGo vs d val)
        (hInstListClosedGo vs (d + 1) b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstListClosedGo vs d sub)

/-- O(1)-guarded bulk instantiation for a closed replacement list `vs` at `d = 0`. -/
def hInstListClosedGo0 {md : Mode} (vs : List (HExpr md)) (e : HExpr md) : HExpr md :=
  if hBVarBoundZero e then e
  else
    match e with
    | .bvar _ _ i => hInstBVarList 0 vs i
    | .fvar _ _ _ _ => e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInstListClosedGo0 vs f) (hInstListClosedGo0 vs a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInstListClosedGo0 vs ty) (hInstListClosedGo vs 1 b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstListClosedGo0 vs ty) (hInstListClosedGo vs 1 b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstListClosedGo0 vs ty) (hInstListClosedGo0 vs val)
        (hInstListClosedGo vs 1 b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstListClosedGo0 vs sub)

@[inline] def hInstListClosed {md : Mode} (e : HExpr md) (vs : List (HExpr md))
    (d : Nat := 0) : HExpr md :=
  match vs with
  | [] => e
  | v :: rest =>
    match d with
    | 0 =>
      if hBVarBoundZero e then e
      else match rest with
        | [] => hInst1Go0 v e
        | _ :: _ => hInstListClosedGo0 vs e
    | _ =>
      if hBVarBoundLe e d then e
      else match rest with
        | [] => hInst1Go v d e
        | _ :: _ => hInstListClosedGo vs d e

/-- O(1)-bounded zero-allocation structural equality `ta == hInstListClosed e vs d`
(guarded by `!hShouldInternMeta e.metaW` i.e. `< 64` nodes so zero DAG blowup is possible;
explicit 10-constructor `HExpr` dispatch avoids wildcard join points in `IxCC`). -/
def hEqInstListClosedGo {md : Mode} (vs : List (HExpr md)) (d : Nat) (ta e : HExpr md) : Bool :=
  if hBVarBoundLe e d then hexprEqFO ta e
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then hexprEqFO ta e
      else
        match hListNthOpt vs (i - d) with
        | .hit v => hexprEqFO ta v
        | .miss k =>
          match ta with
          | .bvar _ _ j => Nat.beq j (d + k)
          | .fvar _ _ _ _ => false | .sort _ _ _ => false | .const _ _ _ _ => false
          | .app _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
          | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .app _ _ ef ea =>
      match ta with
      | .app _ _ tf ta' =>
        hEqInstListClosedGo vs d ta' ea && hEqInstListClosedGo vs d tf ef
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .lam _ _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .lam _ _ ety eb ebm =>
      match ta with
      | .lam _ _ tty tb tbm =>
        binderMetaEqFO tbm ebm &&
        hEqInstListClosedGo vs d tty ety &&
        hEqInstListClosedGo vs (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .forallE _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .forallE _ _ ety eb ebm =>
      match ta with
      | .forallE _ _ tty tb tbm =>
        binderMetaEqFO tbm ebm &&
        hEqInstListClosedGo vs d tty ety &&
        hEqInstListClosedGo vs (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .letE _ _ ety ev eb elm =>
      match ta with
      | .letE _ _ tty tv tb tlm =>
        letMetaEqFO tlm elm &&
        hEqInstListClosedGo vs d tty ety &&
        hEqInstListClosedGo vs d tv ev &&
        hEqInstListClosedGo vs (d + 1) tb eb
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .forallE _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
    | .proj _ _ es ei esub =>
      match ta with
      | .proj _ _ ts ti tsub =>
        Nat.beq ti ei && keyEqArr ts es && hEqInstListClosedGo vs d tsub esub
      | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
      | .const _ _ _ _ => false | .app _ _ _ _ => false | .lam _ _ _ _ _ => false
      | .forallE _ _ _ _ _ => false | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => hexprEqFO ta e

@[inline] def hEqInstListClosed {md : Mode} (ta e : HExpr md) (vs : List (HExpr md))
    (d : Nat := 0) : Bool :=
  match vs with
  | [] => hexprEqFO ta e
  | _ :: _ =>
    if hBVarBoundLe e d then hexprEqFO ta e
    else if !hIsSmallMeta e.metaW then false
    else hEqInstListClosedGo vs d ta e

/-- O(1)-guarded `abstract1` over `HExpr` with unchanged-child reuse. -/
def hAbstract1Go {md : Mode} (d k : Nat) (e : HExpr md) : HExpr md :=
  if hFVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ _ => e
    | .fvar _ _ idx _ => if Nat.beq idx d then HExpr.mkBVar k else e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a =>
      let f' := hAbstract1Go d k f
      let a' := hAbstract1Go d k a
      if hexprEqFO f' f && hexprEqFO a' a then e else HExpr.mkApp f' a'
    | .lam _ _ ty b bm =>
      let ty' := hAbstract1Go d k ty
      let b' := hAbstract1Go d (k + 1) b
      if hexprEqFO ty' ty && hexprEqFO b' b then e else HExpr.mkLam ty' b' bm
    | .forallE _ _ ty b bm =>
      let ty' := hAbstract1Go d k ty
      let b' := hAbstract1Go d (k + 1) b
      if hexprEqFO ty' ty && hexprEqFO b' b then e else HExpr.mkForallE ty' b' bm
    | .letE _ _ ty val b lm =>
      let ty' := hAbstract1Go d k ty
      let val' := hAbstract1Go d k val
      let b' := hAbstract1Go d (k + 1) b
      if hexprEqFO ty' ty && hexprEqFO val' val && hexprEqFO b' b then e
      else HExpr.mkLetE ty' val' b' lm
    | .proj _ _ s i sub =>
      let sub' := hAbstract1Go d k sub
      if hexprEqFO sub' sub then e else HExpr.mkProj s i sub'

@[inline] def hAbstract1 {md : Mode} (e : HExpr md) (d : Nat) (k : Nat := 0) : HExpr md :=
  if hFVarBoundLe e d then e else hAbstract1Go d k e

/-- O(1)-guarded `abstractRange` over `HExpr` with unchanged-child reuse. -/
def hAbstractRangeGo {md : Mode} (d hi c : Nat) (e : HExpr md) : HExpr md :=
  if hFVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ _ => e
    | .fvar _ _ idx _ =>
      if Nat.ble d idx && Nat.blt idx hi then HExpr.mkBVar (c + (hi - 1 - idx)) else e
    | .sort _ _ _ => e
    | .const _ _ _ _ => e
    | .lit _ _ _ => e
    | .app _ _ f a =>
      let f' := hAbstractRangeGo d hi c f
      let a' := hAbstractRangeGo d hi c a
      if hexprEqFO f' f && hexprEqFO a' a then e else HExpr.mkApp f' a'
    | .lam _ _ ty b bm =>
      let ty' := hAbstractRangeGo d hi c ty
      let b' := hAbstractRangeGo d hi (c + 1) b
      if hexprEqFO ty' ty && hexprEqFO b' b then e else HExpr.mkLam ty' b' bm
    | .forallE _ _ ty b bm =>
      let ty' := hAbstractRangeGo d hi c ty
      let b' := hAbstractRangeGo d hi (c + 1) b
      if hexprEqFO ty' ty && hexprEqFO b' b then e else HExpr.mkForallE ty' b' bm
    | .letE _ _ ty val b lm =>
      let ty' := hAbstractRangeGo d hi c ty
      let val' := hAbstractRangeGo d hi c val
      let b' := hAbstractRangeGo d hi (c + 1) b
      if hexprEqFO ty' ty && hexprEqFO val' val && hexprEqFO b' b then e
      else HExpr.mkLetE ty' val' b' lm
    | .proj _ _ s i sub =>
      let sub' := hAbstractRangeGo d hi c sub
      if hexprEqFO sub' sub then e else HExpr.mkProj s i sub'

@[inline] def hAbstractRange {md : Mode} (e : HExpr md) (d k : Nat) (c : Nat := 0) : HExpr md :=
  if Nat.beq k 0 then e
  else if hFVarBoundLe e d then e
  else if Nat.beq k 1 then hAbstract1Go d c e
  else hAbstractRangeGo d (d + k) c e

/-- O(1)-guarded level-parameter instantiation over `HExpr` with unchanged-child reuse. -/
def hInstLevelParamsGo {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) : HExpr md :=
  if hMaxLPZero e then e
  else
    match e with
    | .bvar _ _ _ => e
    | .lit _ _ _ => e
    | .fvar _ _ idx ty =>
      let ty' := hInstLevelParamsGo ks us ty
      if hexprEqFO ty' ty then e else HExpr.mkFVar idx ty'
    | .sort _ _ u =>
      let u' := levelSubstFO ks us u
      if levelEqFO u' u then e else HExpr.mkSort u'
    | .const _ _ n vs =>
      let vs' := levelSubstListFO ks us vs
      if levelListEqFO vs' vs then e else HExpr.mkConst n vs'
    | .app _ _ f a =>
      let f' := hInstLevelParamsGo ks us f
      let a' := hInstLevelParamsGo ks us a
      if hexprEqFO f' f && hexprEqFO a' a then e else HExpr.mkApp f' a'
    | .lam _ _ ty b bm =>
      let ty' := hInstLevelParamsGo ks us ty
      let b' := hInstLevelParamsGo ks us b
      let pw' := substPWFO ks us bm.pw
      if hexprEqFO ty' ty && hexprEqFO b' b && pwEqFO pw' bm.pw then e
      else HExpr.mkLam ty' b' { bm with pw := pw' }
    | .forallE _ _ ty b bm =>
      let ty' := hInstLevelParamsGo ks us ty
      let b' := hInstLevelParamsGo ks us b
      let pw' := substPWFO ks us bm.pw
      if hexprEqFO ty' ty && hexprEqFO b' b && pwEqFO pw' bm.pw then e
      else HExpr.mkForallE ty' b' { bm with pw := pw' }
    | .letE _ _ ty val b lm =>
      let ty' := hInstLevelParamsGo ks us ty
      let val' := hInstLevelParamsGo ks us val
      let b' := hInstLevelParamsGo ks us b
      if hexprEqFO ty' ty && hexprEqFO val' val && hexprEqFO b' b then e
      else HExpr.mkLetE ty' val' b' lm
    | .proj _ _ s i sub =>
      let sub' := hInstLevelParamsGo ks us sub
      if hexprEqFO sub' sub then e else HExpr.mkProj s i sub'

@[inline] def hInstLevelParams {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) : HExpr md :=
  match ks with
  | [] => e
  | _ :: _ => if Nat.beq (HExpr.maxLP e) 0 then e else hInstLevelParamsGo ks us e

/-- O(1)-guarded `allLevelParamsDefined` over `HExpr`. -/
def hAllLevelParamsDefinedGo {md : Mode} (params : List LevelParam) (e : HExpr md) : Bool :=
  if hMaxLPZero e then true
  else
    match e with
    | .bvar _ _ _ => true
    | .lit _ _ _ => true
    | .fvar _ _ _ ty => hAllLevelParamsDefinedGo params ty
    | .sort _ _ u => levelAllParamsDefinedFO params u
    | .const _ _ _ us => levelListAllParamsDefinedFO params us
    | .app _ _ f a => hAllLevelParamsDefinedGo params f && hAllLevelParamsDefinedGo params a
    | .lam _ _ ty b bm =>
      hAllLevelParamsDefinedGo params ty && hAllLevelParamsDefinedGo params b &&
        pwParamsDefinedFO params bm.pw
    | .forallE _ _ ty b bm =>
      hAllLevelParamsDefinedGo params ty && hAllLevelParamsDefinedGo params b &&
        pwParamsDefinedFO params bm.pw
    | .letE _ _ ty val b _ =>
      hAllLevelParamsDefinedGo params ty && hAllLevelParamsDefinedGo params val &&
        hAllLevelParamsDefinedGo params b
    | .proj _ _ _ _ sub => hAllLevelParamsDefinedGo params sub

@[inline] def hAllLevelParamsDefined {md : Mode} (params : List LevelParam)
    (e : HExpr md) : Bool :=
  let m := HExpr.maxLP e
  if Nat.beq m 0 then true
  else match levelParamsRangeLen params with
    | some n => Nat.ble m n
    | none => hAllLevelParamsDefinedGo params e

/-- Spine & `mkAppN` helpers on `HExpr`. -/
def hMkAppN {md : Mode} : HExpr md → List (HExpr md) → HExpr md
  | f, [] => f
  | f, a :: as => hMkAppN (HExpr.mkApp f a) as

def hGetAppFn {md : Mode} : HExpr md → HExpr md
  | .app _ _ f _ => hGetAppFn f
  | e => e

def hNumArgsAcc {md : Mode} : HExpr md → Nat → Nat
  | .app _ _ f _, n => hNumArgsAcc f (n + 1)
  | _, n => n

@[inline] def hNumArgs {md : Mode} (e : HExpr md) : Nat := hNumArgsAcc e 0

def hGetAppArgsAcc {md : Mode} : HExpr md → List (HExpr md) → List (HExpr md)
  | .app _ _ f a, acc => hGetAppArgsAcc f (a :: acc)
  | _, acc => acc

@[inline] def hGetAppArgs {md : Mode} (e : HExpr md) : List (HExpr md) := hGetAppArgsAcc e []

structure HAppSpine (md : Mode) where
  fn : HExpr md
  args : List (HExpr md)

structure HAppSpineRev (md : Mode) where
  fn : HExpr md
  argsRev : List (HExpr md)

def hCollectAppSpineAcc {md : Mode} (e : HExpr md) (acc : List (HExpr md)) : HAppSpine md :=
  match e with
  | .app _ _ f a => hCollectAppSpineAcc f (a :: acc)
  | _ => ⟨e, acc⟩

def hCollectAppSpineRev {md : Mode} (e : HExpr md) : HAppSpineRev md :=
  match e with
  | .app _ _ f a =>
    let sp := hCollectAppSpineRev f
    ⟨sp.fn, a :: sp.argsRev⟩
  | _ => ⟨e, []⟩

@[inline] def hListRevFast {md : Mode} (xs : List (HExpr md)) : List (HExpr md) :=
  match xs with
  | [] => []
  | _ :: rest =>
    match rest with
    | [] => xs
    | _ :: _ => xs.reverse

/-- Tail-recursive indexed `Array` spine (arguments stored last-to-first). -/
structure HAppSpineArr (md : Mode) where
  fn : HExpr md
  argsRev : Array (HExpr md)

def hCollectAppSpineArrGo {md : Mode} (e : HExpr md) (acc : Array (HExpr md)) :
    HAppSpineArr md :=
  match e with
  | .app _ _ f a => hCollectAppSpineArrGo f (acc.push a)
  | _ => ⟨e, acc⟩

@[inline] def hCollectAppSpineArr {md : Mode} (e : HExpr md) : HAppSpineArr md :=
  match e with
  | .app _ _ f a =>
    match f with
    | .app _ _ _ _ => hCollectAppSpineArrGo f ((Array.emptyWithCapacity 4).push a)
    | _ => ⟨f, (Array.emptyWithCapacity 1).push a⟩
  | _ => ⟨e, Array.emptyWithCapacity 0⟩

/-- Convert the first `rem` elements of `argsRev` (`argsRev[0..rem)`) into a forward `List`. -/
def hArrRevPrefixToList {md : Mode} (argsRev : Array (HExpr md)) :
    Nat → Nat → List (HExpr md) → List (HExpr md)
  | 0, _, acc => acc
  | rem + 1, i, acc => hArrRevPrefixToList argsRev rem (i + 1) (argsRev.getD i HExpr.dummy :: acc)

@[inline] def hArrRevToList {md : Mode} (argsRev : Array (HExpr md)) : List (HExpr md) :=
  hArrRevPrefixToList argsRev argsRev.size 0 []

/-- Drop the first `need` forward arguments (i.e. take the `argsRev.size - need` last-to-first entries)
and return them in forward order without reversing the full spine. -/
@[inline] def hArrRevDropFwdToList {md : Mode} (argsRev : Array (HExpr md)) (need : Nat) :
    List (HExpr md) :=
  hArrRevPrefixToList argsRev (argsRev.size - need) 0 []

/-- Extract slice `arr[base .. base + count - 1]` preserving order (no reversal). -/
def hArrSliceToListGo {md : Mode} (arr : Array (HExpr md)) (base : Nat) :
    Nat → List (HExpr md) → List (HExpr md)
  | 0, acc => acc
  | rem + 1, acc => hArrSliceToListGo arr base rem (arr.getD (base + rem) HExpr.dummy :: acc)

@[inline] def hArrSliceToList {md : Mode} (arr : Array (HExpr md)) (base count : Nat) :
    List (HExpr md) :=
  hArrSliceToListGo arr base count []

def hAllBVarClosed {md : Mode} : List (HExpr md) → Bool
  | [] => true
  | v :: vs => Nat.beq (HExpr.bvarBound v) 0 && hAllBVarClosed vs

def hPiResult {md : Mode} : HExpr md → HExpr md
  | .forallE _ _ _ b _ => hPiResult b
  | e => e

def hPeelNeverPis {md : Mode} : HExpr md → Nat → Option (HExpr md)
  | e, 0 => some e
  | .forallE _ _ _ b mb, n + 1 => if mb.pw.isNever then hPeelNeverPis b n else none
  | _, _ + 1 => none

def hResidualPW {md : Mode} : Option (HExpr md) → Option PropWhen
  | some (.sort _ _ u) => some (Level.zeronessOf u)
  | _ => none

def hLamPw {md : Mode} : HExpr md → Option PropWhen
  | .lam _ _ _ _ m => some m.pw
  | _ => none

def hSlotsNever {md : Mode} : HExpr md → Nat → Bool
  | _, 0 => true
  | .forallE _ _ _ b mb, n + 1 => mb.pw.isNever && hSlotsNever b n
  | _, _ + 1 => false

def hPiResidual {md : Mode} (e : HExpr md) : List (HExpr md) → Option (HExpr md)
  | [] => some e
  | a :: as =>
    match e with
    | .forallE _ _ _ b _ => hPiResidual (hInst1 b a 0) as
    | _ => none

def hStripPis {md : Mode} : Nat → HExpr md → Bool
  | 0, _ => true
  | k + 1, .forallE _ _ _ b _ => hStripPis k b
  | _ + 1, _ => false

def hInstSpine {md : Mode} : List (HExpr md) → Nat → HExpr md → HExpr md
  | [], _, e => e
  | a :: as, t, e => hInstSpine as (t - 1) (hInst1 e a t)

/-! ## `HExpr` well-scopedness and fvar-leaf containment (O(1) closed skip) -/

def hFvarTypesWscoped {md : Mode} (e : HExpr md) : Bool :=
  if hFVarBoundZero e then true
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => true
    | .fvar _ _ idx ty => hFVarBoundLe ty idx && hFvarTypesWscoped ty
    | .app _ _ f a => hFvarTypesWscoped f && hFvarTypesWscoped a
    | .lam _ _ ty b _ => hFvarTypesWscoped ty && hFvarTypesWscoped b
    | .forallE _ _ ty b _ => hFvarTypesWscoped ty && hFvarTypesWscoped b
    | .letE _ _ ty v b _ => hFvarTypesWscoped ty && hFvarTypesWscoped v && hFvarTypesWscoped b
    | .proj _ _ _ _ sub => hFvarTypesWscoped sub

@[inline] def hWscoped {md : Mode} (d : Nat) (e : HExpr md) : Bool :=
  hFVarBoundLe e d && hFvarTypesWscoped e

def hExprListWscoped {md : Mode} (d : Nat) : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hWscoped d e && hExprListWscoped d rest

def hExprHasFvarLeaf {md : Mode} (idx : Nat) (ty : HExpr md) (e : HExpr md) : Bool :=
  if hFVarBoundLe e idx then false
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => false
    | .fvar _ _ j ty' =>
      (Nat.beq idx j && hexprEqFO ty ty') || hExprHasFvarLeaf idx ty ty'
    | .app _ _ f a => hExprHasFvarLeaf idx ty f || hExprHasFvarLeaf idx ty a
    | .lam _ _ t b _ => hExprHasFvarLeaf idx ty t || hExprHasFvarLeaf idx ty b
    | .forallE _ _ t b _ => hExprHasFvarLeaf idx ty t || hExprHasFvarLeaf idx ty b
    | .letE _ _ t v b _ =>
      hExprHasFvarLeaf idx ty t || hExprHasFvarLeaf idx ty v || hExprHasFvarLeaf idx ty b
    | .proj _ _ _ _ sub => hExprHasFvarLeaf idx ty sub

def hExprFvarLeavesSub {md : Mode} (target : HExpr md) (e : HExpr md) : Bool :=
  if hFVarBoundZero e then true
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => true
    | .fvar _ _ idx ty => hExprHasFvarLeaf idx ty target
    | .app _ _ f a => hExprFvarLeavesSub target f && hExprFvarLeavesSub target a
    | .lam _ _ ty b _ => hExprFvarLeavesSub target ty && hExprFvarLeavesSub target b
    | .forallE _ _ ty b _ => hExprFvarLeavesSub target ty && hExprFvarLeavesSub target b
    | .letE _ _ ty v b _ =>
      hExprFvarLeavesSub target ty && hExprFvarLeavesSub target v && hExprFvarLeavesSub target b
    | .proj _ _ _ _ sub => hExprFvarLeavesSub target sub

def hExprListFvarLeavesSub {md : Mode} (target : HExpr md) : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hExprFvarLeavesSub target e && hExprListFvarLeavesSub target rest

/-! ## `HExpr` literal / `Nat` / `String` / β-peel helpers -/

@[inline] def hExprIsLit {md : Mode} : HExpr md → Bool
  | .lit _ _ _ => true | _ => false

@[inline] def hExprIsLam {md : Mode} : HExpr md → Bool
  | .lam _ _ _ _ _ => true | _ => false

/-- O(1) spine-head check: whether `e` is `.proj ...` or an application of `.proj ...`. -/
@[inline] def hHeadIsProj {md : Mode} (e : HExpr md) : Bool :=
  match hGetAppFn e with
  | .proj _ _ _ _ _ => true
  | _ => false

@[inline] def hExprNeedsWhnfCore {md : Mode} : HExpr md → Bool
  | .app _ _ _ _ | .proj _ _ _ _ _ | .letE _ _ _ _ _ _ | .bvar _ _ _ => true
  | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _
  | .const _ _ _ _ | .lit _ _ _ => false

@[inline] def hClassifyWhnfKind {md : Mode} : HExpr md → WhnfKind
  | .sort _ _ _ | .fvar _ _ _ _ | .forallE _ _ _ _ _ | .lam _ _ _ _ _ | .lit _ _ _ => .val
  | .letE _ _ _ _ _ _ | .bvar _ _ _ => .err
  | .const _ _ _ _ => .constHead
  | .app _ _ _ _ | .proj _ _ _ _ _ => .redex

def hRawNatLit? {md : Mode} : HExpr md → Option Nat
  | .lit _ _ (.natVal n) => some n
  | .const _ _ c [] => if keyEqFO c natZeroName then some 0 else none
  | _ => none

def hExprAsStrLit? {md : Mode} : HExpr md → Option String
  | .lit _ _ (.strVal s) => some s
  | _ => none

def hClassifyLit {md : Mode} : HExpr md → LitAction
  | .lit _ _ (.strVal s) => .strExpand s
  | .lit _ _ (.natVal n) => .natCtor n
  | _ => .keep

def hExprQuickPair {md : Mode} (a b : HExpr md) : Bool :=
  match a with
  | .sort _ _ _ => match b with | .sort _ _ _ => true | _ => false
  | .lit _ _ _ => match b with | .lit _ _ _ => true | _ => false
  | .forallE _ _ _ _ _ => match b with | .forallE _ _ _ _ _ => true | _ => false
  | .lam _ _ _ _ _ => match b with | .lam _ _ _ _ _ => true | _ => false
  | _ => false

def hIsNatRedCandidate {md : Mode} : HExpr md → Bool
  | .app _ _ f _ =>
    match f with
    | .const _ _ (.role _) [] => true
    | .app _ _ (.const _ _ (.role _) []) _ => true
    | _ => false
  | _ => false

def hNatLitToCtor {md : Mode} : Nat → HExpr md
  | 0 => HExpr.mkConst natZeroName []
  | n + 1 => HExpr.mkApp (HExpr.mkConst natSuccName []) (HExpr.mkLit (.natVal n))

/-- Maximum allowed `Nat` bit length (`128 MiB = 134,217,728 bytes = 1,073,741,824 bits`),
matching upstream `con-leche`'s `maxNatSizeDefault` to prevent adversarial bump-region OOM. -/
def hMaxNatBits : Nat := 1073741824

/-- O(1) check that `n < 2^(hMaxNatBits - 1)` (safe for `Nat.succ` / `Nat.add`). -/
@[inline] def hNatFitsHalfMax (n : Nat) : Bool :=
  Nat.beq (Nat.shiftRight n 1073741823) 0

/-- Pure structural binary-search bit-length bound on `Nat` (`≤ 30` steps, zero `Nat.log2` / WF). -/
def hNatBitLenGo : Nat → Nat → Nat → Nat
  | 0, n, acc => if Nat.beq n 0 then acc else acc + 1
  | k + 1, n, acc =>
    let shift := Nat.shiftLeft 1 k
    let hi := Nat.shiftRight n shift
    if Nat.beq hi 0 then hNatBitLenGo k n acc
    else hNatBitLenGo k hi (acc + shift)

/-- Fast O(1) bit-length upper bound (`30` in 1 `shiftRight` for normal `n < 2^30`, exact up to `2^31` bits). -/
@[inline] def hNatBitLenFast (n : Nat) : Nat :=
  if Nat.beq (Nat.shiftRight n 30) 0 then 30
  else hNatBitLenGo 30 n 0

/-- `128 MiB` `Nat` output-size guard preventing adversarial OOM in `pow`/`shiftLeft`/`mul`/`add`
without touching `EqFast.natOpResultFO` (`IxVM-C` closure untouched!). -/
def hNatOpSafe {md : Mode} (c : Key md) (a b : Nat) : Bool :=
  if keyEqFO c natAddName then
    hNatFitsHalfMax a && hNatFitsHalfMax b
  else if keyEqFO c natMulName then
    Nat.beq a 0 || Nat.beq b 0 || Nat.ble (hNatBitLenFast a + hNatBitLenFast b) hMaxNatBits
  else if keyEqFO c natPowName then
    Nat.beq b 0 || Nat.ble a 1 ||
      (Nat.ble b 16777216 && Nat.ble (hNatBitLenGo 30 a 0 * b) hMaxNatBits)
  else if keyEqFO c natShiftLeftName then
    Nat.beq a 0 || (Nat.ble b 16777216 && Nat.ble (hNatBitLenFast a + b) hMaxNatBits)
  else true

def hNatOpResult {md : Mode} (c : Key md) (n₁ n₂ : Nat) : Option (HExpr md) :=
  if !hNatOpSafe c n₁ n₂ then none
  else
    match natOpResultFO (md := md) c n₁ n₂ with
    | some (.lit l) => some (HExpr.mkLit l)
    | some (.const k us) => some (HExpr.mkConst k us)
    | some e => some (HExpr.ofExpr e)
    | none => none

def hStrLitToCtor {md : Mode} (s : String) : HExpr md :=
  HExpr.ofExpr (strLitToConstructorFO (md := md) s)

def hStrLitToCtorListNat {md : Mode} (s : String) : HExpr md :=
  HExpr.ofExpr (strLitToConstructorListNatFO (md := md) s)

@[inline] def hNatAddLit {md : Mode} (b : HExpr md) (k : Nat) : HExpr md :=
  if Nat.beq k 0 then b
  else HExpr.mkApp (HExpr.mkApp (HExpr.mkConst natAddName []) b) (HExpr.mkLit (.natVal k))

inductive HNatRedShape (md : Mode) where
  | succ (b : HExpr md)
  | pred (b : HExpr md)
  | bin (c : Key md) (a b : HExpr md)
  | none

def hClassifyNatRed {md : Mode} : HExpr md → HNatRedShape md
  | .app _ _ f b =>
    match f with
    | .const _ _ c [] =>
      if keyEqFO c natSuccName then .succ b
      else if keyEqFO c natPredName then .pred b
      else .none
    | .app _ _ (.const _ _ c []) a =>
      if isNatBinOp c then .bin c a b else .none
    | _ => .none
  | _ => .none

inductive HNatAddSuccView (md : Mode) where
  | step (b : HExpr md) (k : Nat)
  | none

def hMatchNatAddSucc {md : Mode} : HExpr md → HNatAddSuccView md
  | .app _ _ (.app _ _ (.const _ _ c _) b) (.lit _ _ (.natVal (k + 1))) =>
    if keyEqFO c natAddName then .step b k else .none
  | _ => .none

inductive HNatOffsetView (md : Mode) where
  | hit (base : HExpr md) (k : Nat) (usedAdd : Bool)
  | none

def hNatOffsetView {md : Mode} : HExpr md → HNatOffsetView md
  | .lit _ _ (.natVal n) => .hit (HExpr.mkLit (.natVal 0)) n false
  | .app _ _ (.const _ _ c _) arg =>
    if keyEqFO c natSuccName then
      match hNatOffsetView arg with
      | .hit b k ua => .hit b (k + 1) ua
      | .none => .hit arg 1 false
    else .none
  | .app _ _ (.app _ _ (.const _ _ c _) x) (.lit _ _ (.natVal m)) =>
    if keyEqFO c natAddName then
      match hNatOffsetView x with
      | .hit b k _ => .hit b (k + m) true
      | .none => .hit x m true
    else .none
  | _ => .none

inductive HNatOffsetPair (md : Mode) where
  | eq (ba bb : HExpr md) (needsAddTy : Bool)
  | zeroL (ba : HExpr md)
  | zeroR (bb : HExpr md)
  | none

def hMatchNatOffsetPair {md : Mode} (a b : HExpr md) : HNatOffsetPair md :=
  match hNatOffsetView a with
  | .hit ba ka uaa =>
    match hNatOffsetView b with
    | .hit bb kb uab =>
      if Nat.beq ka kb then .eq ba bb (uaa || uab)
      else if Nat.beq ka 0 && uaa then .zeroL ba
      else if Nat.beq kb 0 && uab then .zeroR bb
      else .none
    | .none => if Nat.beq ka 0 && uaa then .zeroL ba else .none
  | .none =>
    match hNatOffsetView b with
    | .hit bb kb uab => if Nat.beq kb 0 && uab then .zeroR bb else .none
    | .none => .none

def hMatchStringOfList {md : Mode} : HExpr md → Option (HExpr md)
  | .app _ _ (.const _ _ c []) x => if keyEqFO c stringOfListName then some x else none
  | _ => none

/-! ## Pure `.never`-gated β-peeling over `HExpr` -/

structure HBetaPeelStep (md : Mode) where
  expr : HExpr md
  subsRev : List (HExpr md)
  rest : List (HExpr md)

def hPeelBetaNever {md : Mode} (e : HExpr md) (subsRev : List (HExpr md))
    (args : List (HExpr md)) : HBetaPeelStep md :=
  match args with
  | [] => ⟨e, subsRev, []⟩
  | arg :: rest =>
    match e with
    | .lam _ _ _ body mb =>
      if mb.pw.isNever then
        let subs' := arg :: subsRev
        match rest with
        | [] => ⟨body, subs', []⟩
        | _ :: _ => hPeelBetaNever body subs' rest
      else ⟨e, subsRev, args⟩
    | _ => ⟨e, subsRev, args⟩

inductive HBetaPeelAction (md : Mode) where
  | done (e' : HExpr md)
  | cont (e' : HExpr md)
  | cert (lamFn : HExpr md) (subsRev : List (HExpr md)) (rest : List (HExpr md))

def hRunBetaPeelNever {md : Mode} (fn : HExpr md) (args : List (HExpr md)) : HBetaPeelAction md :=
  let bp := hPeelBetaNever fn [] args
  match bp.rest with
  | [] =>
    let e' := hInstListClosed bp.expr bp.subsRev 0
    if hExprIsLam e' then .done e' else .cont e'
  | _ :: _ =>
    if hExprIsLam bp.expr then .cert bp.expr bp.subsRev bp.rest
    else .cont (hMkAppN (hInstListClosed bp.expr bp.subsRev 0) bp.rest)

def hIotaApplyRhs {md : Mode} (rhsInst : HExpr md) (rhsArgs : List (HExpr md)) : HExpr md :=
  if hExprIsLam rhsInst && hAllBVarClosed rhsArgs then
    let bp := hPeelBetaNever rhsInst [] rhsArgs
    let body' := hInstListClosed bp.expr bp.subsRev 0
    match bp.rest with
    | [] => body'
    | _ :: _ => hMkAppN body' bp.rest
  else hMkAppN rhsInst rhsArgs

/-- Zero-allocation `.never`-gated β-peel result over an `Array` spine (`argsRev`). -/
structure HBetaPeelArr (md : Mode) where
  expr     : HExpr md
  consumed : Nat

def hPeelBetaNeverArrGo {md : Mode} (e : HExpr md) : Nat → Nat → HBetaPeelArr md
  | 0, consumed => ⟨e, consumed⟩
  | rem + 1, consumed =>
    match e with
    | .lam _ _ _ body mb =>
      if mb.pw.isNever then hPeelBetaNeverArrGo body rem (consumed + 1)
      else ⟨e, consumed⟩
    | _ => ⟨e, consumed⟩

@[inline] def hPeelBetaNeverArr {md : Mode} (e : HExpr md) (nArgs : Nat) : HBetaPeelArr md :=
  hPeelBetaNeverArrGo e nArgs 0

/-! ## Tail-recursive `.packed`-safe array initializers (rules 1–5 of `#1170`) -/

def cfMkFillU64Loop (v : UInt64) : Nat → Array UInt64 → Array UInt64
  | 0, acc => acc
  | n + 1, acc => cfMkFillU64Loop v n (acc.push v)

def cfMkFillU64 (n : Nat) (v : UInt64) : Array UInt64 :=
  cfMkFillU64Loop v n (Array.emptyWithCapacity n)

def cfMkFillU32Loop (v : UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | n + 1, acc => cfMkFillU32Loop v n (acc.push v)

@[noinline] def cfMkFillU32 (n : Nat) (v : UInt32) : Array UInt32 :=
  cfMkFillU32Loop v n (Array.emptyWithCapacity n)

@[noinline] def cfMkFillU32A (n : Nat) (v : UInt32) : Array UInt32 :=
  cfMkFillU32Loop v n (Array.emptyWithCapacity n)

@[noinline] def cfMkFillU32B (n : Nat) (v : UInt32) : Array UInt32 :=
  cfMkFillU32Loop v n (Array.emptyWithCapacity n)

@[noinline] def cfMkFillU32C (n : Nat) (v : UInt32) : Array UInt32 :=
  cfMkFillU32Loop v n (Array.emptyWithCapacity n)

def cfMkFillU8Loop (v : UInt8) : Nat → Array UInt8 → Array UInt8
  | 0, acc => acc
  | n + 1, acc => cfMkFillU8Loop v n (acc.push v)

def cfMkFillU8 (n : Nat) (v : UInt8) : Array UInt8 :=
  cfMkFillU8Loop v n (Array.emptyWithCapacity n)

def cfMkFillHExprLoop {md : Mode} (v : HExpr md) : Nat → Array (HExpr md) → Array (HExpr md)
  | 0, acc => acc
  | n + 1, acc => cfMkFillHExprLoop v n (acc.push v)

@[noinline] def cfMkFillHExpr {md : Mode} (n : Nat) : Array (HExpr md) :=
  cfMkFillHExprLoop HExpr.dummy n (Array.emptyWithCapacity n)

@[noinline] def cfMkFillHExprA {md : Mode} (n : Nat) : Array (HExpr md) :=
  cfMkFillHExprLoop HExpr.dummy n (Array.emptyWithCapacity n)

@[noinline] def cfMkFillHExprB {md : Mode} (n : Nat) : Array (HExpr md) :=
  cfMkFillHExprLoop HExpr.dummy n (Array.emptyWithCapacity n)

def cfMkFillLevelLoop (v : Level) : Nat → Array Level → Array Level
  | 0, acc => acc
  | n + 1, acc => cfMkFillLevelLoop v n (acc.push v)

def cfMkFillLevel (n : Nat) : Array Level :=
  cfMkFillLevelLoop .zero n (Array.emptyWithCapacity n)

def cfMkFillKeyLoop {md : Mode} (v : Key md) : Nat → Array (Key md) → Array (Key md)
  | 0, acc => acc
  | n + 1, acc => cfMkFillKeyLoop v n (acc.push v)

def cfMkFillKey {md : Mode} (n : Nat) : Array (Key md) :=
  cfMkFillKeyLoop (.role .nat) n (Array.emptyWithCapacity n)

def cfMkFillLevelListLoop (v : List Level) : Nat → Array (List Level) → Array (List Level)
  | 0, acc => acc
  | n + 1, acc => cfMkFillLevelListLoop v n (acc.push v)

def cfMkFillLevelList (n : Nat) : Array (List Level) :=
  cfMkFillLevelListLoop [] n (Array.emptyWithCapacity n)

/-! ## Pure-`Array` `.packed`-compatible growing open-addressed linear-probing caches -/

/-- Growing open-addressed linear-probing `HExpr → HExpr` cache with `.packed .w32` hash filter.
Doubles up to `524,288` slots at 50% load (16-probe cap); persistent across declarations in a batch
(sound by `CheckCache.Ok.weaken`); zero `epochs` array, zero `lean_box_uint64` heap allocation. -/
structure ExprCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (HExpr md)
  vals   : Array (HExpr md)
  mask   : UInt32
  live   : UInt32

namespace ExprCache

def empty {md : Mode} (pow2Cap : Nat := 8192) : ExprCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keys   := cfMkFillHExprA cap
    vals   := cfMkFillHExprB cap
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetLoop {md : Mode} (hs : Array UInt32) (ks vs : Array (HExpr md))
    (m h : UInt32) (e : HExpr md) : Nat → UInt32 → Option (HExpr md)
  | 0, _ => none
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && hexprEqFO (ks.getD idx HExpr.dummy) e then
      some (vs.getD idx HExpr.dummy)
    else probeGetLoop hs ks vs m h e fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def get? {md : Mode} (c : ExprCache md) (e : HExpr md) : Option (HExpr md) :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let slot := h &&& c.mask
  let idx := slot.toNat
  let sh := c.hashes.getD idx (0 : UInt32)
  if sh == (0 : UInt32) then none
  else if sh == h && hexprEqFO (c.keys.getD idx HExpr.dummy) e then
    some (c.vals.getD idx HExpr.dummy)
  else probeGetLoop c.hashes c.keys c.vals c.mask h e 15 ((slot + (1 : UInt32)) &&& c.mask)

def probeSetSlot {md : Mode} (hs : Array UInt32) (ks : Array (HExpr md))
    (m h : UInt32) (e : HExpr md) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && hexprEqFO (ks.getD idx HExpr.dummy) e then idx
    else probeSetSlot hs ks m h e fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : ExprCache md) (h : UInt32) (k v : HExpr md) : ExprCache md :=
  match dst with
  | ⟨hs, ks, vs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx k,
     vs.setIfInBounds idx v, m, lv'⟩

def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldKs oldVs : Array (HExpr md)) :
    Nat → Nat → ExprCache md → ExprCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKs oldVs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKs.getD i HExpr.dummy) (oldVs.getD i HExpr.dummy)
      rehashLoop oldHs oldKs oldVs fuel (i + 1) dst1

@[noinline] def growAndPut {md : Mode} (hs : Array UInt32) (ks vs : Array (HExpr md))
    (newCap : Nat) (h : UInt32) (e v : HExpr md) : ExprCache md :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs ks vs hs.size 0 dst0
  rehashPut dst1 h e v

@[inline] def set {md : Mode} (c : ExprCache md) (e v : HExpr md) : ExprCache md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  match c with
  | ⟨hs, ks, vs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 131072 then
      growAndPut hs ks vs (cap * 2) h e v
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs ks m h e fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e,
       vs.setIfInBounds idx v, m, lv'⟩

/-- Reset `ExprCache` once `live` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : ExprCache md → ExprCache md
  | ⟨hs, ks, vs, m, lv⟩ =>
    if Nat.blt limit.toNat lv.toNat then empty (m.toNat + 1)
    else ⟨hs, ks, vs, m, lv⟩

end ExprCache

/-- Monomorphic hit result for `AnnotCache` and `SubstMemo` (zero `Option (Prod ...)` boxing). -/
inductive HSubstHit (md : Mode) where
  | miss
  | hit (val : HExpr md) (changed : Bool)

/-- Growing open-addressed linear-probing `HExpr → (HExpr, changed : Bool)` cache for
`annotateCached`. Doubles up to `262,144` slots at 50% load; `.packed .w32` `hashes` +
`.packed .w8` `flags`. -/
structure AnnotCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (HExpr md)
  vals   : Array (HExpr md)
  flags  : Array UInt8
  mask   : UInt32
  live   : UInt32

namespace AnnotCache

def empty {md : Mode} (pow2Cap : Nat := 8192) : AnnotCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keys   := cfMkFillHExprA cap
    vals   := cfMkFillHExprB cap
    flags  := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetHitLoop {md : Mode} (hs : Array UInt32) (ks vs : Array (HExpr md))
    (fs : Array UInt8) (m h : UInt32) (e : HExpr md) : Nat → UInt32 → HSubstHit md
  | 0, _ => .miss
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then .miss
    else if sh == h && hexprEqFO (ks.getD idx HExpr.dummy) e then
      .hit (vs.getD idx HExpr.dummy) (fs.getD idx (0 : UInt8) != (0 : UInt8))
    else probeGetHitLoop hs ks vs fs m h e fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def getHit {md : Mode} (c : AnnotCache md) (e : HExpr md) : HSubstHit md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let slot := h &&& c.mask
  let idx := slot.toNat
  let sh := c.hashes.getD idx (0 : UInt32)
  if sh == (0 : UInt32) then .miss
  else if sh == h && hexprEqFO (c.keys.getD idx HExpr.dummy) e then
    .hit (c.vals.getD idx HExpr.dummy) (c.flags.getD idx (0 : UInt8) != (0 : UInt8))
  else probeGetHitLoop c.hashes c.keys c.vals c.flags c.mask h e 15 ((slot + (1 : UInt32)) &&& c.mask)

@[inline] def contains {md : Mode} (c : AnnotCache md) (e : HExpr md) : Bool :=
  match c.getHit e with
  | .hit _ _ => true
  | .miss => false

def probeSetSlot {md : Mode} (hs : Array UInt32) (ks : Array (HExpr md))
    (m h : UInt32) (e : HExpr md) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && hexprEqFO (ks.getD idx HExpr.dummy) e then idx
    else probeSetSlot hs ks m h e fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : AnnotCache md) (h : UInt32) (k v : HExpr md)
    (fl : UInt8) : AnnotCache md :=
  match dst with
  | ⟨hs, ks, vs, fs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx k,
     vs.setIfInBounds idx v, fs.setIfInBounds idx fl, m, lv'⟩

def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldKs oldVs : Array (HExpr md))
    (oldFs : Array UInt8) : Nat → Nat → AnnotCache md → AnnotCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKs oldVs oldFs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKs.getD i HExpr.dummy) (oldVs.getD i HExpr.dummy)
        (oldFs.getD i (0 : UInt8))
      rehashLoop oldHs oldKs oldVs oldFs fuel (i + 1) dst1

@[noinline] def growAndPut {md : Mode} (hs : Array UInt32) (ks vs : Array (HExpr md))
    (fs : Array UInt8) (newCap : Nat) (h : UInt32) (e v : HExpr md) (fl : UInt8) :
    AnnotCache md :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs ks vs fs hs.size 0 dst0
  rehashPut dst1 h e v fl

@[inline] def set {md : Mode} (c : AnnotCache md) (e v : HExpr md) (ch : Bool) : AnnotCache md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let fl : UInt8 := if ch then (1 : UInt8) else (0 : UInt8)
  match c with
  | ⟨hs, ks, vs, fs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 65536 then
      growAndPut hs ks vs fs (cap * 2) h e v fl
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs ks m h e fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e,
       vs.setIfInBounds idx v, fs.setIfInBounds idx fl, m, lv'⟩

/-- Reset `AnnotCache` once `live` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : AnnotCache md → AnnotCache md
  | ⟨hs, ks, vs, fs, m, lv⟩ =>
    if Nat.blt limit.toNat lv.toNat then empty (m.toNat + 1)
    else ⟨hs, ks, vs, fs, m, lv⟩

end AnnotCache

/-- Growing open-addressed linear-probing symmetric `(HExpr, HExpr) → UInt8`
(`0=empty`, `1=false`, `2=true`) cache. Doubles up to `524,288` slots at 50% load;
`.packed .w32` `hashes` + `.packed .w8` `vals`. -/
structure DefEqCache (md : Mode) where
  hashes : Array UInt32
  keysA  : Array (HExpr md)
  keysB  : Array (HExpr md)
  vals   : Array UInt8
  mask   : UInt32
  live   : UInt32

namespace DefEqCache

def empty {md : Mode} (pow2Cap : Nat := 16384) : DefEqCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keysA  := cfMkFillHExprA cap
    keysB  := cfMkFillHExprB cap
    vals   := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetLoop {md : Mode} (hs : Array UInt32) (ka kb : Array (HExpr md))
    (vs : Array UInt8) (m h : UInt32) (qa qb : HExpr md) : Nat → UInt32 → UInt8
  | 0, _ => (0 : UInt8)
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then (0 : UInt8)
    else if sh == h && hexprEqFO (ka.getD idx HExpr.dummy) qa &&
        hexprEqFO (kb.getD idx HExpr.dummy) qb then
      vs.getD idx (0 : UInt8)
    else probeGetLoop hs ka kb vs m h qa qb fuel ((slot + (1 : UInt32)) &&& m)

/-- Symmetric linear-probing lookup returning `0` (miss), `1` (cached `false`), or `2` (cached `true`). -/
@[inline] def getRaw {md : Mode} (c : DefEqCache md) (a b : HExpr md) : UInt8 :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let ha32 := hNonZeroHash32 ha
  let hb32 := hNonZeroHash32 hb
  let swap := u32LtFO hb32 ha32
  let h := hNonZeroHash32 (if swap then hMixHash hb ha else hMixHash ha hb)
  let qa := if swap then b else a
  let qb := if swap then a else b
  let slot := h &&& c.mask
  let idx := slot.toNat
  let sh := c.hashes.getD idx (0 : UInt32)
  if sh == (0 : UInt32) then (0 : UInt8)
  else if sh == h && hexprEqFO (c.keysA.getD idx HExpr.dummy) qa &&
      hexprEqFO (c.keysB.getD idx HExpr.dummy) qb then
    c.vals.getD idx (0 : UInt8)
  else probeGetLoop c.hashes c.keysA c.keysB c.vals c.mask h qa qb 15 ((slot + (1 : UInt32)) &&& c.mask)

def probeSetSlot {md : Mode} (hs : Array UInt32) (ka kb : Array (HExpr md))
    (m h : UInt32) (qa qb : HExpr md) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && hexprEqFO (ka.getD idx HExpr.dummy) qa &&
        hexprEqFO (kb.getD idx HExpr.dummy) qb then idx
    else probeSetSlot hs ka kb m h qa qb fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : DefEqCache md) (h : UInt32) (qa qb : HExpr md)
    (v : UInt8) : DefEqCache md :=
  match dst with
  | ⟨hs, ka, kb, vs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx qa,
     kb.setIfInBounds idx qb, vs.setIfInBounds idx v, m, lv'⟩

def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldKa oldKb : Array (HExpr md))
    (oldVs : Array UInt8) : Nat → Nat → DefEqCache md → DefEqCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKa oldKb oldVs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKa.getD i HExpr.dummy) (oldKb.getD i HExpr.dummy)
        (oldVs.getD i (0 : UInt8))
      rehashLoop oldHs oldKa oldKb oldVs fuel (i + 1) dst1

@[noinline] def growAndPut {md : Mode} (hs : Array UInt32) (ka kb : Array (HExpr md))
    (vs : Array UInt8) (newCap : Nat) (h : UInt32) (qa qb : HExpr md) (v : UInt8) :
    DefEqCache md :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs ka kb vs hs.size 0 dst0
  rehashPut dst1 h qa qb v

@[inline] def set {md : Mode} (c : DefEqCache md) (a b : HExpr md) (res : Bool) : DefEqCache md :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let ha32 := hNonZeroHash32 ha
  let hb32 := hNonZeroHash32 hb
  let swap := u32LtFO hb32 ha32
  let h := hNonZeroHash32 (if swap then hMixHash hb ha else hMixHash ha hb)
  let qa := if swap then b else a
  let qb := if swap then a else b
  let v : UInt8 := if res then (2 : UInt8) else (1 : UInt8)
  match c with
  | ⟨hs, ka, kb, vs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 131072 then
      growAndPut hs ka kb vs (cap * 2) h qa qb v
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs ka kb m h qa qb fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx qa,
       kb.setIfInBounds idx qb, vs.setIfInBounds idx v, m, lv'⟩

/-- Reset `DefEqCache` once `live` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : DefEqCache md → DefEqCache md
  | ⟨hs, ka, kb, vs, m, lv⟩ =>
    if Nat.blt limit.toNat lv.toNat then empty (m.toNat + 1)
    else ⟨hs, ka, kb, vs, m, lv⟩

end DefEqCache

/-- Growing open-addressed linear-probing `(Level, Level) → UInt8` (`0=empty`, `1=false`, `2=true`) cache.
Doubles up to `131,072` slots at 50% load. Distinct 6-field arity with `Array Level` prevents
`--anon` dedup with `DefEqCache`. -/
structure LvlEquivCache where
  hashes : Array UInt32
  keysA  : Array Level
  keysB  : Array Level
  vals   : Array UInt8
  mask   : UInt32
  live   : UInt32

namespace LvlEquivCache

def empty (pow2Cap : Nat := 4096) : LvlEquivCache :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysA  := cfMkFillLevel cap
    keysB  := cfMkFillLevel cap
    vals   := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetLoop (hs : Array UInt32) (ka kb : Array Level) (vs : Array UInt8)
    (m h : UInt32) (u v : Level) : Nat → UInt32 → UInt8
  | 0, _ => (0 : UInt8)
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then (0 : UInt8)
    else if sh == h && levelEqFO (ka.getD idx .zero) u && levelEqFO (kb.getD idx .zero) v then
      vs.getD idx (0 : UInt8)
    else probeGetLoop hs ka kb vs m h u v fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def getRaw (c : LvlEquivCache) (u v : Level) : UInt8 :=
  let h := hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v))
  probeGetLoop c.hashes c.keysA c.keysB c.vals c.mask h u v 16 (h &&& c.mask)

def probeSetSlot (hs : Array UInt32) (ka kb : Array Level)
    (m h : UInt32) (u v : Level) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && levelEqFO (ka.getD idx .zero) u && levelEqFO (kb.getD idx .zero) v then idx
    else probeSetSlot hs ka kb m h u v fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut (dst : LvlEquivCache) (h : UInt32) (u v : Level) (bv : UInt8) : LvlEquivCache :=
  match dst with
  | ⟨hs, ka, kb, vs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx u, kb.setIfInBounds idx v,
     vs.setIfInBounds idx bv, m, lv'⟩

def rehashLoop (oldHs : Array UInt32) (oldKa oldKb : Array Level) (oldVs : Array UInt8) :
    Nat → Nat → LvlEquivCache → LvlEquivCache
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKa oldKb oldVs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKa.getD i .zero) (oldKb.getD i .zero)
        (oldVs.getD i (0 : UInt8))
      rehashLoop oldHs oldKa oldKb oldVs fuel (i + 1) dst1

@[noinline] def growAndPut (hs : Array UInt32) (ka kb : Array Level) (vs : Array UInt8)
    (newCap : Nat) (h : UInt32) (u v : Level) (bv : UInt8) : LvlEquivCache :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs ka kb vs hs.size 0 dst0
  rehashPut dst1 h u v bv

@[inline] def set (c : LvlEquivCache) (u v : Level) (res : Bool) : LvlEquivCache :=
  let h := hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v))
  let bv : UInt8 := if res then (2 : UInt8) else (1 : UInt8)
  match c with
  | ⟨hs, ka, kb, vs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 131072 then
      growAndPut hs ka kb vs (cap * 2) h u v bv
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs ka kb m h u v fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx u, kb.setIfInBounds idx v,
       vs.setIfInBounds idx bv, m, lv'⟩

end LvlEquivCache

/-- Growing open-addressed linear-probing `(Key md, List Level) → HExpr md` cache for
universe-polymorphic constant types and definition values. Doubles up to `262,144` slots. -/
structure ConstInstCache (md : Mode) where
  hashes : Array UInt32
  keysK  : Array (Key md)
  keysU  : Array (List Level)
  vals   : Array (HExpr md)
  mask   : UInt32
  live   : UInt32

namespace ConstInstCache

def empty {md : Mode} (pow2Cap : Nat := 4096) : ConstInstCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysK  := cfMkFillKey cap
    keysU  := cfMkFillLevelList cap
    vals   := cfMkFillHExpr cap
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetLoop {md : Mode} (hs : Array UInt32) (kk : Array (Key md))
    (ku : Array (List Level)) (vs : Array (HExpr md)) (m h : UInt32)
    (k : Key md) (us : List Level) : Nat → UInt32 → Option (HExpr md)
  | 0, _ => none
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (kk.getD idx (.role .nat)) k &&
        levelListEqFO (ku.getD idx []) us then
      some (vs.getD idx HExpr.dummy)
    else probeGetLoop hs kk ku vs m h k us fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def get? {md : Mode} (c : ConstInstCache md) (k : Key md) (us : List Level) :
    Option (HExpr md) :=
  let h := hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us))
  probeGetLoop c.hashes c.keysK c.keysU c.vals c.mask h k us 16 (h &&& c.mask)

def probeSetSlot {md : Mode} (hs : Array UInt32) (kk : Array (Key md))
    (ku : Array (List Level)) (m h : UInt32) (k : Key md) (us : List Level)
    (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && keyEqArr (kk.getD idx (.role .nat)) k &&
        levelListEqFO (ku.getD idx []) us then idx
    else probeSetSlot hs kk ku m h k us fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : ConstInstCache md) (h : UInt32) (k : Key md)
    (us : List Level) (v : HExpr md) : ConstInstCache md :=
  match dst with
  | ⟨hs, kk, ku, vs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kk.setIfInBounds idx k, ku.setIfInBounds idx us,
     vs.setIfInBounds idx v, m, lv'⟩

def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldKk : Array (Key md))
    (oldKu : Array (List Level)) (oldVs : Array (HExpr md)) :
    Nat → Nat → ConstInstCache md → ConstInstCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKk oldKu oldVs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKk.getD i (.role .nat)) (oldKu.getD i [])
        (oldVs.getD i HExpr.dummy)
      rehashLoop oldHs oldKk oldKu oldVs fuel (i + 1) dst1

@[noinline] def growAndPut {md : Mode} (hs : Array UInt32) (kk : Array (Key md))
    (ku : Array (List Level)) (vs : Array (HExpr md)) (newCap : Nat) (h : UInt32)
    (k : Key md) (us : List Level) (v : HExpr md) : ConstInstCache md :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs kk ku vs hs.size 0 dst0
  rehashPut dst1 h k us v

@[inline] def set {md : Mode} (c : ConstInstCache md) (k : Key md) (us : List Level)
    (v : HExpr md) : ConstInstCache md :=
  let h := hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us))
  match c with
  | ⟨hs, kk, ku, vs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 262144 then
      growAndPut hs kk ku vs (cap * 2) h k us v
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs kk ku m h k us fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kk.setIfInBounds idx k, ku.setIfInBounds idx us,
       vs.setIfInBounds idx v, m, lv'⟩

end ConstInstCache

/-- Epoch-stamped 16-probe linear-probing DAG memo table for single-pass syntactic walks.
Uses `.packed .w32` `hashes` + packed `offsets` (`(d <<< 1) ||| changedBit`, eliminating a 6th array!),
zero `lean_box_uint64`, and adaptive doubling up to `262,144` slots on giant DAG walks. -/
structure SubstMemo (md : Mode) where
  epochs   : Array UInt32
  hashes   : Array UInt32
  offsets  : Array UInt32
  keys     : Array (HExpr md)
  vals     : Array (HExpr md)
  curEpoch : UInt32
  mask     : UInt32
  live     : UInt32

namespace SubstMemo

def empty {md : Mode} (pow2Cap : Nat := 8192) : SubstMemo md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { epochs   := cfMkFillU32A cap (0 : UInt32)
    hashes   := cfMkFillU32B cap (0 : UInt32)
    offsets  := cfMkFillU32C cap (0 : UInt32)
    keys     := cfMkFillHExprA cap
    vals     := cfMkFillHExprB cap
    curEpoch := (0 : UInt32)
    mask     := UInt32.ofNat (cap - 1)
    live     := (0 : UInt32) }

/-- Advance epoch in O(1) (retains grown capacity up to `131,072` without reallocating 5 arrays;
resets `epochs` only on 32-bit wrap). -/
@[inline] def bump {md : Mode} : SubstMemo md → SubstMemo md
  | ⟨eps, hs, offs, ks, vs, ep, m, _⟩ =>
    let ep' := ep + (1 : UInt32)
    if ep' == (0 : UInt32) then
      ⟨cfMkFillU32A (m.toNat + 1) (0 : UInt32), hs, offs, ks, vs, (1 : UInt32), m, (0 : UInt32)⟩
    else ⟨eps, hs, offs, ks, vs, ep', m, (0 : UInt32)⟩

/-- Reclaim oversized `SubstMemo` (`cap > 4096`) at declaration boundaries so hot tables
stay L2-resident (`2048` slots) after a giant declaration. -/
@[inline] def shrinkIfBig {md : Mode} (sm : SubstMemo md) : SubstMemo md :=
  if Nat.blt 4095 sm.mask.toNat then SubstMemo.empty 2048 else sm

def probeGetLoop {md : Mode} (eps hs offs : Array UInt32)
    (ks vs : Array (HExpr md)) (ep m h d32 : UInt32) (e : HExpr md) :
    Nat → UInt32 → Option (HExpr md)
  | 0, _ => none
  | fuel + 1, slot =>
    let idx := slot.toNat
    if eps.getD idx (0 : UInt32) != ep then none
    else if hs.getD idx (0 : UInt32) == h then
      let ow := offs.getD idx (0 : UInt32)
      if (ow >>> (1 : UInt32)) == d32 && hexprEqFO (ks.getD idx HExpr.dummy) e then
        if (ow &&& (1 : UInt32)) == (0 : UInt32) then some e
        else some (vs.getD idx HExpr.dummy)
      else probeGetLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)
    else probeGetLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)

def probeGetHitLoop {md : Mode} (eps hs offs : Array UInt32)
    (ks vs : Array (HExpr md)) (ep m h d32 : UInt32)
    (e : HExpr md) : Nat → UInt32 → HSubstHit md
  | 0, _ => .miss
  | fuel + 1, slot =>
    let idx := slot.toNat
    if eps.getD idx (0 : UInt32) != ep then .miss
    else if hs.getD idx (0 : UInt32) == h then
      let ow := offs.getD idx (0 : UInt32)
      if (ow >>> (1 : UInt32)) == d32 && hexprEqFO (ks.getD idx HExpr.dummy) e then
        if (ow &&& (1 : UInt32)) == (0 : UInt32) then .hit e false
        else .hit (vs.getD idx HExpr.dummy) true
      else probeGetHitLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)
    else probeGetHitLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def get? {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat) : Option (HExpr md) :=
  if Nat.blt d 1073741824 then
    let d32 := UInt32.ofNat d
    let h := hNonZeroHash32 (hMixHash (HExpr.hash e) d32.toUInt64)
    let slot := h &&& sm.mask
    let idx := slot.toNat
    if sm.epochs.getD idx (0 : UInt32) != sm.curEpoch then none
    else if sm.hashes.getD idx (0 : UInt32) == h then
      let ow := sm.offsets.getD idx (0 : UInt32)
      if (ow >>> (1 : UInt32)) == d32 && hexprEqFO (sm.keys.getD idx HExpr.dummy) e then
        if (ow &&& (1 : UInt32)) == (0 : UInt32) then some e
        else some (sm.vals.getD idx HExpr.dummy)
      else probeGetLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 15 ((slot + (1 : UInt32)) &&& sm.mask)
    else probeGetLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 15 ((slot + (1 : UInt32)) &&& sm.mask)
  else none

@[inline] def getHit {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat) : HSubstHit md :=
  if Nat.blt d 1073741824 then
    let d32 := UInt32.ofNat d
    let h := hNonZeroHash32 (hMixHash (HExpr.hash e) d32.toUInt64)
    let slot := h &&& sm.mask
    let idx := slot.toNat
    if sm.epochs.getD idx (0 : UInt32) != sm.curEpoch then .miss
    else if sm.hashes.getD idx (0 : UInt32) == h then
      let ow := sm.offsets.getD idx (0 : UInt32)
      if (ow >>> (1 : UInt32)) == d32 && hexprEqFO (sm.keys.getD idx HExpr.dummy) e then
        if (ow &&& (1 : UInt32)) == (0 : UInt32) then .hit e false
        else .hit (sm.vals.getD idx HExpr.dummy) true
      else probeGetHitLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 15 ((slot + (1 : UInt32)) &&& sm.mask)
    else probeGetHitLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 15 ((slot + (1 : UInt32)) &&& sm.mask)
  else .miss

def probeSetSlot {md : Mode} (eps hs offs : Array UInt32)
    (ks : Array (HExpr md)) (ep m h d32 : UInt32) (e : HExpr md)
    (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if eps.getD idx (0 : UInt32) != ep then idx
    else if hs.getD idx (0 : UInt32) == h &&
        (offs.getD idx (0 : UInt32) >>> (1 : UInt32)) == d32 &&
        hexprEqFO (ks.getD idx HExpr.dummy) e then idx
    else probeSetSlot eps hs offs ks ep m h d32 e fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (eps : Array UInt32) (ep m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if eps.getD idx (0 : UInt32) != ep then idx
    else probeEmptySlot eps ep m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : SubstMemo md) (h ow : UInt32) (k v : HExpr md) : SubstMemo md :=
  match dst with
  | ⟨eps, hs, offs, ks, vs, ep, m, lv⟩ =>
    let startSlot := h &&& m
    let idx0 := startSlot.toNat
    let idx :=
      if eps.getD idx0 (0 : UInt32) != ep then idx0
      else probeEmptySlot eps ep m idx0 15 ((startSlot + (1 : UInt32)) &&& m)
    let vs' := if (ow &&& (1 : UInt32)) == (0 : UInt32) then vs else vs.setIfInBounds idx v
    ⟨eps.setIfInBounds idx ep, hs.setIfInBounds idx (h ||| (0 : UInt32)),
     offs.setIfInBounds idx (ow ||| (0 : UInt32)), ks.setIfInBounds idx k,
     vs', ep, m, lv + (1 : UInt32)⟩

def rehashLoop {md : Mode} (oldEps oldHs oldOffs : Array UInt32)
    (oldKs oldVs : Array (HExpr md)) (ep : UInt32) :
    Nat → Nat → SubstMemo md → SubstMemo md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if oldEps.getD i (0 : UInt32) == ep then
      let ow := oldOffs.getD i (0 : UInt32)
      let v := if (ow &&& (1 : UInt32)) == (0 : UInt32) then HExpr.dummy else oldVs.getD i HExpr.dummy
      let dst1 := rehashPut dst (oldHs.getD i (0 : UInt32)) ow (oldKs.getD i HExpr.dummy) v
      rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1) dst1
    else
      rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1) dst

/-- Destructuring linear-RC 16-probe insert with packed `changed` bit and live-preserving doubling.
When `ch == false`, skips `vs.setIfInBounds` completely (zero dirty cache line / RC churn on `vals`). -/
def setFlag {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat)
    (v : HExpr md) (ch : Bool) : SubstMemo md :=
  if Nat.blt d 1073741824 then
    let d32 := UInt32.ofNat d
    let h := hNonZeroHash32 (hMixHash (HExpr.hash e) d32.toUInt64)
    let ow : UInt32 := (d32 <<< (1 : UInt32)) ||| (if ch then (1 : UInt32) else (0 : UInt32))
    match sm with
    | ⟨eps, hs, offs, ks, vs, ep, m, lv⟩ =>
      let cap := m.toNat + 1
      if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 131072 then
        let newCap := cap * 2
        let dst0 : SubstMemo md :=
          { epochs   := cfMkFillU32A newCap (0 : UInt32)
            hashes   := cfMkFillU32B newCap (0 : UInt32)
            offsets  := cfMkFillU32C newCap (0 : UInt32)
            keys     := cfMkFillHExprA newCap
            vals     := cfMkFillHExprB newCap
            curEpoch := ep
            mask     := UInt32.ofNat (newCap - 1)
            live     := (0 : UInt32) }
        let dst1 := rehashLoop eps hs offs ks vs ep cap 0 dst0
        rehashPut dst1 h ow e v
      else
        let startSlot := h &&& m
        let idx0 := startSlot.toNat
        let idx :=
          if eps.getD idx0 (0 : UInt32) != ep then idx0
          else probeEmptySlot eps ep m idx0 15 ((startSlot + (1 : UInt32)) &&& m)
        let vs' := if ch then vs.setIfInBounds idx v else vs
        ⟨eps.setIfInBounds idx ep, hs.setIfInBounds idx (h ||| (0 : UInt32)),
         offs.setIfInBounds idx (ow ||| (0 : UInt32)), ks.setIfInBounds idx e,
         vs', ep, m, lv + (1 : UInt32)⟩
  else sm

/-- Destructuring linear-RC 16-probe insert (for boolean/unit walks). -/
def set {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat)
    (v : HExpr md) : SubstMemo md :=
  sm.setFlag e d v false

end SubstMemo

/-- 4-way set-associative epoch-free persistent hash-consing intern table for compound
`HExpr` nodes (`>= 64` tree nodes). Fixed power-of-2 capacity with 4-way clock eviction
bounds per-worker memory strictly while preserving cross-declaration pointer sharing across
a batch (so repeated subterms hit `PtrEqReflect` in 2 instructions!). -/
structure InternCache (md : Mode) where
  hashes : Array UInt32
  vals   : Array (HExpr md)
  mask   : UInt32
  clock  : UInt32

/-- Monomorphic result of an `InternCache` lookup/insert (zero `Prod` boxing). -/
structure HInternRes (md : Mode) where
  val    : HExpr md
  intern : InternCache md

namespace InternCache

def empty {md : Mode} (pow2Cap : Nat := 65536) : InternCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    vals   := cfMkFillHExprA cap
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

/-- Reclaim oversized (`> 65,536` slots) or heavily churned (`> 65,535` evictions) `InternCache`
tables at declaration boundaries so worker RSS stays bounded, while keeping 16K–64K warm. -/
@[inline] def bump {md : Mode} : InternCache md → InternCache md
  | ⟨hs, vs, m, clk⟩ =>
    if Nat.blt 32767 m.toNat || Nat.blt 32767 clk.toNat then
      InternCache.empty 16384
    else
      ⟨hs, vs, m, clk⟩

@[inline] def slotEqApp {md : Mode} (slot : HExpr md) (h m : UInt64) (f a : HExpr md) : Bool :=
  match slot with
  | .app sh sm sf sa =>
    sh == h && sm == m && sa.hash == a.hash && sf.hash == f.hash &&
      hexprEqFO sa a && hexprEqFO sf f
  | _ => false

@[inline] def slotEqLam {md : Mode} (slot : HExpr md) (h m : UInt64)
    (ty b : HExpr md) (bm : BinderMeta) : Bool :=
  match slot with
  | .lam sh sm sty sb sbm =>
    sh == h && sm == m && binderMetaEqFO sbm bm &&
      sty.hash == ty.hash && sb.hash == b.hash && hexprEqFO sty ty && hexprEqFO sb b
  | _ => false

@[inline] def slotEqForallE {md : Mode} (slot : HExpr md) (h m : UInt64)
    (ty b : HExpr md) (bm : BinderMeta) : Bool :=
  match slot with
  | .forallE sh sm sty sb sbm =>
    sh == h && sm == m && binderMetaEqFO sbm bm &&
      sty.hash == ty.hash && sb.hash == b.hash && hexprEqFO sty ty && hexprEqFO sb b
  | _ => false

@[inline] def slotEqLetE {md : Mode} (slot : HExpr md) (h m : UInt64)
    (ty v b : HExpr md) (lm : LetMeta) : Bool :=
  match slot with
  | .letE sh sm sty sv sb slm =>
    sh == h && sm == m && letMetaEqFO slm lm &&
      sty.hash == ty.hash && sv.hash == v.hash && sb.hash == b.hash &&
      hexprEqFO sty ty && hexprEqFO sv v && hexprEqFO sb b
  | _ => false

@[inline] def slotEqProj {md : Mode} (slot : HExpr md) (h m : UInt64)
    (s : Key md) (i : Nat) (sub : HExpr md) : Bool :=
  match slot with
  | .proj sh sm ss si ssub =>
    sh == h && sm == m && Nat.beq si i && ssub.hash == sub.hash &&
      keyEqArr ss s && hexprEqFO ssub sub
  | _ => false

@[inline] def slotEqFVar {md : Mode} (slot : HExpr md) (h m : UInt64)
    (idx : Nat) (ty : HExpr md) : Bool :=
  match slot with
  | .fvar sh sm sidx sty =>
    sh == h && sm == m && Nat.beq sidx idx && sty.hash == ty.hash && hexprEqFO sty ty
  | _ => false

/-- Insert `(h, v)` into a freshly-sized destination `InternCache` during rehashing. -/
def rehashPut {md : Mode} (dst : InternCache md) (h : UInt32) (v : HExpr md) : InternCache md :=
  match dst with
  | ⟨hs, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let idx :=
      if hs.getD base (0 : UInt32) == (0 : UInt32) then base
      else if hs.getD (base + 1) (0 : UInt32) == (0 : UInt32) then base + 1
      else if hs.getD (base + 2) (0 : UInt32) == (0 : UInt32) then base + 2
      else if hs.getD (base + 3) (0 : UInt32) == (0 : UInt32) then base + 3
      else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx h, vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

/-- Copy all non-empty (`h != 0`) entries from `(oldHs, oldVs)` into a 2× `InternCache`. -/
def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldVs : Array (HExpr md)) :
    Nat → Nat → InternCache md → InternCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let h := oldHs.getD i (0 : UInt32)
    let dst' := if h == (0 : UInt32) then dst else rehashPut dst h (oldVs.getD i HExpr.dummy)
    rehashLoop oldHs oldVs fuel (i + 1) dst'

/-- Linear-RC direct insert into an empty `InternCache` slot. -/
def insertAt {md : Mode} (ic : InternCache md) (idx : Nat) (h : UInt32)
    (res : HExpr md) : HInternRes md :=
  match ic with
  | ⟨hs, vs, m, clk⟩ =>
    ⟨res, ⟨hs.setIfInBounds idx h, vs.setIfInBounds idx res, m, clk⟩⟩

/-- Linear-RC 4-way clock-evicting insert into a full `InternCache` bucket.
Doubles + rehashes live entries once bucket overflows reach `cap / 32` (capped at `262,144`
slots) so 99%+ of slices stay L3-friendly while giant-DAG Mathlib declarations avoid
thrashing without unbounded RSS growth. -/
def insertClock {md : Mode} (ic : InternCache md) (base : Nat) (h : UInt32)
    (res : HExpr md) : HInternRes md :=
  match ic with
  | ⟨hs, vs, m, clk⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (clk.toNat * 32) && Nat.blt cap 262144 then
      let newCap := cap * 2
      let dst0 : InternCache md :=
        { hashes := cfMkFillU32B newCap (0 : UInt32)
          vals   := cfMkFillHExprA newCap
          mask   := UInt32.ofNat (newCap - 1)
          clock  := (0 : UInt32) }
      let dst1 := rehashLoop hs vs cap 0 dst0
      ⟨res, rehashPut dst1 h res⟩
    else
      let idx := base + (clk &&& (3 : UInt32)).toNat
      ⟨res, ⟨hs.setIfInBounds idx h, vs.setIfInBounds idx res, m, clk + (1 : UInt32)⟩⟩

def internApp {md : Mode} (ic : InternCache md) (f a : HExpr md) : HInternRes md :=
  let h := hMixHash (17 : UInt64) (hMixHash f.hash a.hash)
  let m := hMergeMetaBin f.metaW a.metaW
  if !hShouldInternMeta m then ⟨.app h m f a, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.app h m f a)
  else if h0 == h32 && slotEqApp (ic.vals.getD i0 HExpr.dummy) h m f a then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.app h m f a)
    else if h1 == h32 && slotEqApp (ic.vals.getD i1 HExpr.dummy) h m f a then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.app h m f a)
      else if h2 == h32 && slotEqApp (ic.vals.getD i2 HExpr.dummy) h m f a then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.app h m f a)
        else if h3 == h32 && slotEqApp (ic.vals.getD i3 HExpr.dummy) h m f a then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.app h m f a)

def internLam {md : Mode} (ic : InternCache md) (ty b : HExpr md) (bm : BinderMeta) :
    HInternRes md :=
  let h := hMixHash (19 : UInt64) (hMixHash ty.hash (hMixHash b.hash (hHashPropWhen bm.pw)))
  let m := hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw)
  if !hShouldInternMeta m then ⟨.lam h m ty b bm, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.lam h m ty b bm)
  else if h0 == h32 && slotEqLam (ic.vals.getD i0 HExpr.dummy) h m ty b bm then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.lam h m ty b bm)
    else if h1 == h32 && slotEqLam (ic.vals.getD i1 HExpr.dummy) h m ty b bm then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.lam h m ty b bm)
      else if h2 == h32 && slotEqLam (ic.vals.getD i2 HExpr.dummy) h m ty b bm then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.lam h m ty b bm)
        else if h3 == h32 && slotEqLam (ic.vals.getD i3 HExpr.dummy) h m ty b bm then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.lam h m ty b bm)

def internForallE {md : Mode} (ic : InternCache md) (ty b : HExpr md) (bm : BinderMeta) :
    HInternRes md :=
  let h := hMixHash (23 : UInt64) (hMixHash ty.hash (hMixHash b.hash (hHashPropWhen bm.pw)))
  let m := hMergeMetaBinder ty.metaW b.metaW (hPwMaxParam bm.pw)
  if !hShouldInternMeta m then ⟨.forallE h m ty b bm, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.forallE h m ty b bm)
  else if h0 == h32 && slotEqForallE (ic.vals.getD i0 HExpr.dummy) h m ty b bm then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.forallE h m ty b bm)
    else if h1 == h32 && slotEqForallE (ic.vals.getD i1 HExpr.dummy) h m ty b bm then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.forallE h m ty b bm)
      else if h2 == h32 && slotEqForallE (ic.vals.getD i2 HExpr.dummy) h m ty b bm then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.forallE h m ty b bm)
        else if h3 == h32 && slotEqForallE (ic.vals.getD i3 HExpr.dummy) h m ty b bm then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.forallE h m ty b bm)

def internLetE {md : Mode} (ic : InternCache md) (ty v b : HExpr md) (lm : LetMeta) :
    HInternRes md :=
  let mt := ty.metaW; let mv := v.metaW; let mb := b.metaW
  let bv := hMaxU64 (hMaxU64 (hMetaBVarRaw mt) (hMetaBVarRaw mv)) (hSatPred16 (hMetaBVarRaw mb))
  let fv := hMaxU64 (hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mv)) (hMetaFVarRaw mb)
  let lp := hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mv)) (hMetaMaxLPRaw mb)
  let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mv + hMetaSizeRaw mb)
  let lmH : UInt64 := if lm.nonDep then 61 else 59
  let h := hMixHash (29 : UInt64) (hMixHash ty.hash (hMixHash v.hash (hMixHash b.hash lmH)))
  let m := hPackMeta bv fv lp true true sz true (hMetaHasLit mt || hMetaHasLit mv || hMetaHasLit mb)
  if !hShouldInternMeta m then ⟨.letE h m ty v b lm, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.letE h m ty v b lm)
  else if h0 == h32 && slotEqLetE (ic.vals.getD i0 HExpr.dummy) h m ty v b lm then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.letE h m ty v b lm)
    else if h1 == h32 && slotEqLetE (ic.vals.getD i1 HExpr.dummy) h m ty v b lm then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.letE h m ty v b lm)
      else if h2 == h32 && slotEqLetE (ic.vals.getD i2 HExpr.dummy) h m ty v b lm then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.letE h m ty v b lm)
        else if h3 == h32 && slotEqLetE (ic.vals.getD i3 HExpr.dummy) h m ty v b lm then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.letE h m ty v b lm)

def internProj {md : Mode} (ic : InternCache md) (s : Key md) (i : Nat)
    (sub : HExpr md) : HInternRes md :=
  let me := sub.metaW
  let h := hMixHash (37 : UInt64) (hMixHash (hHashKey s) (hMixHash (hHashNat i) sub.hash))
  let m := hPackMeta (hMetaBVarRaw me) (hMetaFVarRaw me) (hMetaMaxLPRaw me) (hMetaHasLet me) true
    (hSat10 ((1 : UInt64) + hMetaSizeRaw me)) true (hMetaHasLit me)
  if !hShouldInternMeta m then ⟨.proj h m s i sub, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.proj h m s i sub)
  else if h0 == h32 && slotEqProj (ic.vals.getD i0 HExpr.dummy) h m s i sub then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.proj h m s i sub)
    else if h1 == h32 && slotEqProj (ic.vals.getD i1 HExpr.dummy) h m s i sub then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.proj h m s i sub)
      else if h2 == h32 && slotEqProj (ic.vals.getD i2 HExpr.dummy) h m s i sub then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.proj h m s i sub)
        else if h3 == h32 && slotEqProj (ic.vals.getD i3 HExpr.dummy) h m s i sub then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.proj h m s i sub)

def internFVar {md : Mode} (ic : InternCache md) (idx : Nat) (ty : HExpr md) :
    HInternRes md :=
  let mt := ty.metaW
  let fv := hMaxU64 (hSatSucc16 idx) (hMetaFVarRaw mt)
  let h := hMixHash (5 : UInt64) (hMixHash (hHashNat idx) ty.hash)
  let m := hPackMeta 0 fv (hMetaMaxLPRaw mt) false false (hSat10 ((1 : UInt64) + hMetaSizeRaw mt)) false false
  if !hShouldInternMeta m then ⟨.fvar h m idx ty, ic⟩
  else
  let h32 := hNonZeroHash32 h
  let base := ((h32 &&& ic.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := ic.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then ic.insertAt i0 h32 (.fvar h m idx ty)
  else if h0 == h32 && slotEqFVar (ic.vals.getD i0 HExpr.dummy) h m idx ty then
    ⟨ic.vals.getD i0 HExpr.dummy, ic⟩
  else
    let i1 := base + 1
    let h1 := ic.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then ic.insertAt i1 h32 (.fvar h m idx ty)
    else if h1 == h32 && slotEqFVar (ic.vals.getD i1 HExpr.dummy) h m idx ty then
      ⟨ic.vals.getD i1 HExpr.dummy, ic⟩
    else
      let i2 := base + 2
      let h2 := ic.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then ic.insertAt i2 h32 (.fvar h m idx ty)
      else if h2 == h32 && slotEqFVar (ic.vals.getD i2 HExpr.dummy) h m idx ty then
        ⟨ic.vals.getD i2 HExpr.dummy, ic⟩
      else
        let i3 := base + 3
        let h3 := ic.hashes.getD i3 (0 : UInt32)
        if h3 == (0 : UInt32) then ic.insertAt i3 h32 (.fvar h m idx ty)
        else if h3 == h32 && slotEqFVar (ic.vals.getD i3 HExpr.dummy) h m idx ty then
          ⟨ic.vals.getD i3 HExpr.dummy, ic⟩
        else ic.insertClock base h32 (.fvar h m idx ty)

end InternCache

/-- Linear-RC `SubstMemo.getHit` gated by `treeSizeSat >= 16` (zero probe on small subtrees!). -/
@[inline] def SubstMemo.getHitSized {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat) :
    HSubstHit md :=
  if hIsSmallMeta e.metaW then .miss else sm.getHit e d

/-- Linear-RC `SubstMemo.setFlag` gated by `treeSizeSat >= 16` (zero 6-array write on small subtrees!). -/
@[inline] def SubstMemo.setFlagSized {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat)
    (v : HExpr md) (ch : Bool) : SubstMemo md :=
  if hIsSmallMeta e.metaW then sm else sm.setFlag e d v ch

def hListAllSmall {md : Mode} : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hIsSmallMeta e.metaW && hListAllSmall rest

/-- Monomorphic result of a `SubstMemo`+`InternCache` walk tracking whether any subterm changed. -/
structure HSubstRes (md : Mode) where
  val     : HExpr md
  changed : Bool
  memo    : SubstMemo md
  intern  : InternCache md

/-- Pointer-preserving, hash-consing DAG-memoized `hInst1` (linear RC=1!). -/
def hInst1MemoGo {md : Mode} (v : HExpr md) (d : Nat) (e : HExpr md)
    (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hBVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then ⟨hInst1 e v d, true, sm, ic⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.beq i d then ⟨v, true, sm, ic⟩
      else if Nat.blt d i then ⟨HExpr.mkBVar (i - 1), true, sm, ic⟩
      else ⟨e, false, sm, ic⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInst1MemoGo v d f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hInst1MemoGo v d a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInst1MemoGo v d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInst1MemoGo v (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInst1MemoGo v d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInst1MemoGo v (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInst1MemoGo v d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInst1MemoGo v d val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hInst1MemoGo v (d + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e d e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e d res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInst1MemoGo v d sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e d e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e d res true, ic2⟩

/-- Pointer-preserving, hash-consing DAG-memoized `hInstListClosed` (linear RC=1!). -/
def hInstListClosedMemoGo {md : Mode} (vs : List (HExpr md)) (d : Nat) (e : HExpr md)
    (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hBVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then ⟨hInstListClosed e vs d, true, sm, ic⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, false, sm, ic⟩
      else ⟨hInstBVarList d vs (i - d), true, sm, ic⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstListClosedMemoGo vs d f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hInstListClosedMemoGo vs d a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstListClosedMemoGo vs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstListClosedMemoGo vs (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstListClosedMemoGo vs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstListClosedMemoGo vs (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstListClosedMemoGo vs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstListClosedMemoGo vs d val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hInstListClosedMemoGo vs (d + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e d e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e d res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstListClosedMemoGo vs d sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e d e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e d res true, ic2⟩

/-- Pointer-preserving, hash-consing DAG-memoized `hAbstract1` (linear RC=1!). -/
def hAbstract1MemoGo {md : Mode} (d k : Nat) (e : HExpr md)
    (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hFVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then
    let r := hAbstract1Go d k e
    ⟨r, !hexprEqFO r e, sm, ic⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .fvar _ _ idx _ =>
      if Nat.beq idx d then ⟨HExpr.mkBVar k, true, sm, ic⟩ else ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e k with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstract1MemoGo d k f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hAbstract1MemoGo d k a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e k e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e k res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e k with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstract1MemoGo d k ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstract1MemoGo d (k + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e k e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e k res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e k with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstract1MemoGo d k ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstract1MemoGo d (k + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e k e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e k res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e k with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstract1MemoGo d k ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstract1MemoGo d k val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hAbstract1MemoGo d (k + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e k e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e k res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e k with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstract1MemoGo d k sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e k e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e k res true, ic2⟩

/-- Pointer-preserving, hash-consing DAG-memoized `hAbstractRange` (linear RC=1!). -/
def hAbstractRangeMemoGo {md : Mode} (d hi c : Nat) (e : HExpr md)
    (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hFVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then
    let r := hAbstractRangeGo d hi c e
    ⟨r, !hexprEqFO r e, sm, ic⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .fvar _ _ idx _ =>
      if Nat.ble d idx && Nat.blt idx hi then
        ⟨HExpr.mkBVar (c + (hi - 1 - idx)), true, sm, ic⟩
      else ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e c with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstractRangeMemoGo d hi c f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hAbstractRangeMemoGo d hi c a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e c e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e c res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e c with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstractRangeMemoGo d hi c ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstractRangeMemoGo d hi (c + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e c e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e c res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e c with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstractRangeMemoGo d hi c ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstractRangeMemoGo d hi (c + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e c e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e c res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e c with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstractRangeMemoGo d hi c ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hAbstractRangeMemoGo d hi c val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hAbstractRangeMemoGo d hi (c + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e c e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e c res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e c with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hAbstractRangeMemoGo d hi c sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e c e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e c res true, ic2⟩

/-- Pointer-preserving, hash-consing DAG-memoized `hInstLevelParams` (linear RC=1!). -/
def hInstLevelParamsMemoGo {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hMaxLPZero e then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then
    let r := hInstLevelParamsGo ks us e
    ⟨r, !hexprEqFO r e, sm, ic⟩
  else
    match e with
    | .bvar _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .sort _ _ u =>
      let u' := levelSubstFO ks us u
      if levelEqFO u' u then ⟨e, false, sm, ic⟩ else ⟨HExpr.mkSort u', true, sm, ic⟩
    | .const _ _ n vs =>
      let vs' := levelSubstListFO ks us vs
      if levelListEqFO vs' vs then ⟨e, false, sm, ic⟩ else ⟨HExpr.mkConst n vs', true, sm, ic⟩
    | .fvar _ _ idx ty =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          if !chT then ⟨e, false, sm1.setFlagSized e 0 e false, ic1⟩
          else
            match ic1.internFVar idx ty' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e 0 res true, ic2⟩
    | .app _ _ f a =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hInstLevelParamsMemoGo ks us a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e 0 e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e 0 res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstLevelParamsMemoGo ks us b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            let pw' := substPWFO ks us bm.pw
            if !chT && !chB && pwEqFO pw' bm.pw then ⟨e, false, sm2.setFlagSized e 0 e false, ic2⟩
            else
              match ic2.internLam ty' b' { bm with pw := pw' } with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e 0 res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstLevelParamsMemoGo ks us b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            let pw' := substPWFO ks us bm.pw
            if !chT && !chB && pwEqFO pw' bm.pw then ⟨e, false, sm2.setFlagSized e 0 e false, ic2⟩
            else
              match ic2.internForallE ty' b' { bm with pw := pw' } with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e 0 res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstLevelParamsMemoGo ks us val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hInstLevelParamsMemoGo ks us b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e 0 e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e 0 res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e 0 with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstLevelParamsMemoGo ks us sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e 0 e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e 0 res true, ic2⟩

/-- Growing open-addressed linear-probing `(recKey, ctorKey, List Level) → HExpr md` cache for
level-instantiated recursor rule RHSs (doubles up to `131,072` slots at 50% load). -/
structure RuleBodyCache (md : Mode) where
  hashes : Array UInt32
  keysR  : Array (Key md)
  keysC  : Array (Key md)
  keysU  : Array (List Level)
  vals   : Array (HExpr md)
  mask   : UInt32
  live   : UInt32

namespace RuleBodyCache

def empty {md : Mode} (pow2Cap : Nat := 4096) : RuleBodyCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysR  := cfMkFillKey cap
    keysC  := cfMkFillKey cap
    keysU  := cfMkFillLevelList cap
    vals   := cfMkFillHExpr cap
    mask   := UInt32.ofNat (cap - 1)
    live   := (0 : UInt32) }

def probeGetLoop {md : Mode} (hs : Array UInt32) (kr kc : Array (Key md))
    (ku : Array (List Level)) (vs : Array (HExpr md)) (m h : UInt32)
    (rk ck : Key md) (us : List Level) : Nat → UInt32 → Option (HExpr md)
  | 0, _ => none
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (kr.getD idx (.role .nat)) rk &&
        keyEqArr (kc.getD idx (.role .nat)) ck && levelListEqFO (ku.getD idx []) us then
      some (vs.getD idx HExpr.dummy)
    else probeGetLoop hs kr kc ku vs m h rk ck us fuel ((slot + (1 : UInt32)) &&& m)

@[inline] def get? {md : Mode} (c : RuleBodyCache md) (rk ck : Key md) (us : List Level) :
    Option (HExpr md) :=
  let h := hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us))
  probeGetLoop c.hashes c.keysR c.keysC c.keysU c.vals c.mask h rk ck us 16 (h &&& c.mask)

def probeSetSlot {md : Mode} (hs : Array UInt32) (kr kc : Array (Key md))
    (ku : Array (List Level)) (m h : UInt32) (rk ck : Key md) (us : List Level)
    (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    let sh := hs.getD idx (0 : UInt32)
    if sh == (0 : UInt32) then idx
    else if sh == h && keyEqArr (kr.getD idx (.role .nat)) rk &&
        keyEqArr (kc.getD idx (.role .nat)) ck && levelListEqFO (ku.getD idx []) us then idx
    else probeSetSlot hs kr kc ku m h rk ck us fallback fuel ((slot + (1 : UInt32)) &&& m)

def probeEmptySlot (hs : Array UInt32) (m : UInt32) (fallback : Nat) : Nat → UInt32 → Nat
  | 0, _ => fallback
  | fuel + 1, slot =>
    let idx := slot.toNat
    if hs.getD idx (0 : UInt32) == (0 : UInt32) then idx
    else probeEmptySlot hs m fallback fuel ((slot + (1 : UInt32)) &&& m)

def rehashPut {md : Mode} (dst : RuleBodyCache md) (h : UInt32) (rk ck : Key md)
    (us : List Level) (v : HExpr md) : RuleBodyCache md :=
  match dst with
  | ⟨hs, kr, kc, ku, vs, m, lv⟩ =>
    let startSlot := h &&& m
    let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
    let idx := probeEmptySlot hs m fallback 16 startSlot
    let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kr.setIfInBounds idx rk, kc.setIfInBounds idx ck,
     ku.setIfInBounds idx us, vs.setIfInBounds idx v, m, lv'⟩

def rehashLoop {md : Mode} (oldHs : Array UInt32) (oldKr oldKc : Array (Key md))
    (oldKu : Array (List Level)) (oldVs : Array (HExpr md)) :
    Nat → Nat → RuleBodyCache md → RuleBodyCache md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    let sh := oldHs.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      rehashLoop oldHs oldKr oldKc oldKu oldVs fuel (i + 1) dst
    else
      let dst1 := rehashPut dst sh (oldKr.getD i (.role .nat)) (oldKc.getD i (.role .nat))
        (oldKu.getD i []) (oldVs.getD i HExpr.dummy)
      rehashLoop oldHs oldKr oldKc oldKu oldVs fuel (i + 1) dst1

@[noinline] def growAndPut {md : Mode} (hs : Array UInt32) (kr kc : Array (Key md))
    (ku : Array (List Level)) (vs : Array (HExpr md)) (newCap : Nat) (h : UInt32)
    (rk ck : Key md) (us : List Level) (v : HExpr md) : RuleBodyCache md :=
  let dst0 := empty newCap
  let dst1 := rehashLoop hs kr kc ku vs hs.size 0 dst0
  rehashPut dst1 h rk ck us v

@[inline] def set {md : Mode} (c : RuleBodyCache md) (rk ck : Key md) (us : List Level)
    (v : HExpr md) : RuleBodyCache md :=
  let h := hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us))
  match c with
  | ⟨hs, kr, kc, ku, vs, m, lv⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (lv.toNat * 2) && Nat.blt cap 131072 then
      growAndPut hs kr kc ku vs (cap * 2) h rk ck us v
    else
      let startSlot := h &&& m
      let fallback := ((startSlot + (lv &&& (15 : UInt32))) &&& m).toNat
      let idx := probeSetSlot hs kr kc ku m h rk ck us fallback 16 startSlot
      let lv' := if hs.getD idx (0 : UInt32) == (0 : UInt32) then lv + (1 : UInt32) else lv
      ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kr.setIfInBounds idx rk, kc.setIfInBounds idx ck,
       ku.setIfInBounds idx us, vs.setIfInBounds idx v, m, lv'⟩

end RuleBodyCache

/-- Per-worker thread-local cache bundle kept warm across declarations in a batch.
Zero `Std.HashMap`, zero `String`, zero `USize`, 100% `.packed`-compatible. -/
structure CheckCache (md : Mode) where
  whnfCoreC      : ExprCache md
  whnfCoreCheapC : ExprCache md
  whnfC          : ExprCache md
  inferC         : ExprCache md
  inferIOC       : ExprCache md
  annotC         : AnnotCache md
  defeqC         : DefEqCache md
  lvlEquivC      : LvlEquivCache
  constTyC       : ConstInstCache md
  constValC      : ConstInstCache md
  ruleBodyC      : RuleBodyCache md
  substM         : SubstMemo md
  internC        : InternCache md

/-- Monomorphic result of a `CheckCache`-threaded substitution walk (zero error branch!). -/
structure HSubstCacheRes (md : Mode) where
  val   : HExpr md
  cache : CheckCache md

namespace CheckCache

def empty {md : Mode} (whnfCap : Nat := 16384) (inferCap : Nat := 32768)
    (defeqCap : Nat := 32768) (constCap : Nat := 8192) : CheckCache md :=
  { whnfCoreC      := ExprCache.empty whnfCap
    whnfCoreCheapC := ExprCache.empty (if Nat.blt whnfCap 32 then whnfCap else whnfCap / 2)
    whnfC          := ExprCache.empty whnfCap
    inferC         := ExprCache.empty inferCap
    inferIOC       := ExprCache.empty (if Nat.blt inferCap 32 then inferCap else inferCap / 4)
    annotC         := AnnotCache.empty (if Nat.blt inferCap 32 then inferCap else inferCap / 2)
    defeqC         := DefEqCache.empty defeqCap
    lvlEquivC      := LvlEquivCache.empty 1024
    constTyC       := ConstInstCache.empty constCap
    constValC      := ConstInstCache.empty (if Nat.blt constCap 32 then constCap else constCap / 2)
    ruleBodyC      := RuleBodyCache.empty (if Nat.blt constCap 32 then constCap else constCap / 4)
    substM         := SubstMemo.empty (if Nat.blt inferCap 32 then inferCap else 2048)
    internC        := InternCache.empty
      (if Nat.blt inferCap 512 then inferCap
       else if Nat.blt inferCap 4096 then 4096
       else 8192) }

/-- Destructuring linear-RC cache updaters (drop outer `CheckCache` box BEFORE
mutating inner `Array`s so `lean_array_fset` mutates in-place with RC=1, zero copy!). -/
def setWhnfCore {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc.set e v, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setWhnfCoreCheap {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wcc.set e v, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def exprCacheSetList {md : Mode} (v : HExpr md) : List (HExpr md) → ExprCache md → ExprCache md
  | [], m => m
  | k :: ks, m => exprCacheSetList v ks (m.set k v)

/-- Bulk linear-RC chain insert into `whnfCoreC` (and `whnfCoreCheapC` for cheap-safe keys). -/
def storeWhnfCoreChain {md : Mode} (pend pendC : List (HExpr md)) (v : HExpr md) :
    CheckCache md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    ⟨exprCacheSetList v pend wc, exprCacheSetList v pendC wcc,
     wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

/-- Bulk linear-RC chain insert into `whnfC` for intermediate δ/Nat redexes. -/
def storeWhnfChain {md : Mode} (pend : List (HExpr md)) (v : HExpr md) :
    CheckCache md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    ⟨wc, wcc, exprCacheSetList v pend wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setWhnf {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wcc, wf.set e v, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setInfer {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wcc, wf, inf.set e v, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setInferIO {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wcc, wf, inf, iio.set e v, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setAnnot {md : Mode} : CheckCache md → HExpr md → HExpr md → Bool → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v, ch =>
    ⟨wc, wcc, wf, inf, iio, ann.set e v ch, deq, lvl, cty, cval, rb, sm, ic⟩

def setDefeq {md : Mode} : CheckCache md → HExpr md → HExpr md → Bool → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, a, b, r =>
    ⟨wc, wcc, wf, inf, iio, ann, deq.set a b r, lvl, cty, cval, rb, sm, ic⟩

def setLvlEquiv {md : Mode} : CheckCache md → Level → Level → Bool → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, u, v, r =>
    ⟨wc, wcc, wf, inf, iio, ann, deq, lvl.set u v r, cty, cval, rb, sm, ic⟩

def setConstTy {md : Mode} : CheckCache md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, k, us, ty =>
    ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty.set k us ty, cval, rb, sm, ic⟩

def setConstVal {md : Mode} : CheckCache md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, k, us, v =>
    ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval.set k us v, rb, sm, ic⟩

def setRuleBody {md : Mode} : CheckCache md → Key md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, rk, ck, us, v =>
    ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb.set rk ck us v, sm, ic⟩

/-- Advance `InternCache` epoch and bound every flat `.packed` `ExprCache`/`AnnotCache`/
`DefEqCache` table at declaration boundaries (sound by `ExprCache.maybeReset_sound`,
`AnnotCache.maybeReset_sound`, `DefEqCache.maybeReset_sound`, `InternCache.bump_wf`). -/
@[inline] def bumpIntern {md : Mode} : CheckCache md → CheckCache md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
    ⟨wc.maybeReset 65536, wcc.maybeReset 32768, wf.maybeReset 65536,
     inf.maybeReset 65536, iio.maybeReset 32768, ann.maybeReset 32768,
     deq.maybeReset 65536, lvl, cty, cval, rb, sm.shrinkIfBig, ic.bump⟩

@[inline] def internAppC {md : Mode} : CheckCache md → HExpr md → HExpr md → HSubstCacheRes md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, f, a =>
    match ic.internApp f a with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internLamC {md : Mode} :
    CheckCache md → HExpr md → HExpr md → BinderMeta → HSubstCacheRes md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, ty, b, bm =>
    match ic.internLam ty b bm with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internForallEC {md : Mode} :
    CheckCache md → HExpr md → HExpr md → BinderMeta → HSubstCacheRes md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, ty, b, bm =>
    match ic.internForallE ty b bm with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internProjC {md : Mode} :
    CheckCache md → Key md → Nat → HExpr md → HSubstCacheRes md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, s, i, sub =>
    match ic.internProj s i sub with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internFVarC {md : Mode} :
    CheckCache md → Nat → HExpr md → HSubstCacheRes md
  | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, idx, ty =>
    match ic.internFVar idx ty with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

def mkAppNGo {md : Mode} (f : HExpr md) : List (HExpr md) → InternCache md → HInternRes md
  | [], ic => ⟨f, ic⟩
  | a :: rest, ic =>
    match ic.internApp f a with
    | ⟨fa, ic1⟩ => mkAppNGo fa rest ic1

@[inline] def mkAppNC {md : Mode} (f : HExpr md) (args : List (HExpr md))
    (c : CheckCache md) : HSubstCacheRes md :=
  match args with
  | [] => ⟨f, c⟩
  | _ :: _ =>
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNGo f args ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

def mkAppNArrRevGo {md : Mode} (f : HExpr md) (argsRev : Array (HExpr md)) :
    Nat → InternCache md → HInternRes md
  | 0, ic => ⟨f, ic⟩
  | rem + 1, ic =>
    match ic.internApp f (argsRev.getD rem HExpr.dummy) with
    | ⟨fa, ic1⟩ => mkAppNArrRevGo fa argsRev rem ic1

@[inline] def mkAppNArrRevC {md : Mode} (f : HExpr md) (argsRev : Array (HExpr md))
    (c : CheckCache md) : HSubstCacheRes md :=
  if Nat.beq argsRev.size 0 then ⟨f, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNArrRevGo f argsRev argsRev.size ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def mkAppNArrRevDropC {md : Mode} (f : HExpr md) (argsRev : Array (HExpr md))
    (need : Nat) (c : CheckCache md) : HSubstCacheRes md :=
  let rem := argsRev.size - need
  if Nat.beq rem 0 then ⟨f, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNArrRevGo f argsRev rem ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

/-- Small-term O(1)-indexed array substitution (`fvs` stored outermost-first, i.e. reverse of `subsRev`). -/
def hInstArrClosedGo {md : Mode} (fvs : Array (HExpr md)) (d : Nat) (e : HExpr md) : HExpr md :=
  if hBVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ i =>
      let rel := i - d
      if Nat.blt rel fvs.size then fvs.getD (fvs.size - 1 - rel) HExpr.dummy
      else HExpr.mkBVar (d + (rel - fvs.size))
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInstArrClosedGo fvs d f) (hInstArrClosedGo fvs d a)
    | .lam _ _ ty b bm =>
      HExpr.mkLam (hInstArrClosedGo fvs d ty) (hInstArrClosedGo fvs (d + 1) b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstArrClosedGo fvs d ty) (hInstArrClosedGo fvs (d + 1) b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstArrClosedGo fvs d ty) (hInstArrClosedGo fvs d val)
        (hInstArrClosedGo fvs (d + 1) b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstArrClosedGo fvs d sub)

/-- Pointer-preserving, hash-consing DAG-memoized O(1)-array substitution (`fvs` outermost-first). -/
def hInstArrClosedMemoGo {md : Mode} (fvs : Array (HExpr md)) (d : Nat) (e : HExpr md)
    (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hBVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then ⟨hInstArrClosedGo fvs d e, true, sm, ic⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, false, sm, ic⟩
      else
        let rel := i - d
        if Nat.blt rel fvs.size then
          ⟨fvs.getD (fvs.size - 1 - rel) HExpr.dummy, true, sm, ic⟩
        else
          ⟨HExpr.mkBVar (d + (rel - fvs.size)), true, sm, ic⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrClosedMemoGo fvs d f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hInstArrClosedMemoGo fvs d a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrClosedMemoGo fvs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrClosedMemoGo fvs (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrClosedMemoGo fvs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrClosedMemoGo fvs (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrClosedMemoGo fvs d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrClosedMemoGo fvs d val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hInstArrClosedMemoGo fvs (d + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e d e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e d res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrClosedMemoGo fvs d sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e d e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e d res true, ic2⟩

/-- Small-term O(1)-indexed array-slice substitution over `argsRev[base .. base + count - 1]`
(innermost-first, semantics identical to `hInstListClosed e ((argsRev.toList.drop base).take count) d`). -/
def hInstArrRevRangeGo {md : Mode} (argsRev : Array (HExpr md)) (base count : Nat)
    (d : Nat) (e : HExpr md) : HExpr md :=
  if hBVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ i =>
      let rel := i - d
      if Nat.blt rel count then argsRev.getD (base + rel) HExpr.dummy
      else HExpr.mkBVar (d + (rel - count))
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => e
    | .app _ _ f a =>
      HExpr.mkApp (hInstArrRevRangeGo argsRev base count d f)
        (hInstArrRevRangeGo argsRev base count d a)
    | .lam _ _ ty b bm =>
      HExpr.mkLam (hInstArrRevRangeGo argsRev base count d ty)
        (hInstArrRevRangeGo argsRev base count (d + 1) b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstArrRevRangeGo argsRev base count d ty)
        (hInstArrRevRangeGo argsRev base count (d + 1) b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstArrRevRangeGo argsRev base count d ty)
        (hInstArrRevRangeGo argsRev base count d val)
        (hInstArrRevRangeGo argsRev base count (d + 1) b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstArrRevRangeGo argsRev base count d sub)

/-- Pointer-preserving, hash-consing DAG-memoized O(1)-array-slice substitution over
`argsRev[base .. base + count - 1]` (zero `List` allocation, zero `Array` copy). -/
def hInstArrRevRangeMemoGo {md : Mode} (argsRev : Array (HExpr md)) (base count : Nat)
    (d : Nat) (e : HExpr md) (sm : SubstMemo md) (ic : InternCache md) : HSubstRes md :=
  if hBVarBoundLe e d then ⟨e, false, sm, ic⟩
  else if hIsSmallMeta e.metaW then ⟨hInstArrRevRangeGo argsRev base count d e, true, sm, ic⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, false, sm, ic⟩
      else
        let rel := i - d
        if Nat.blt rel count then
          ⟨argsRev.getD (base + rel) HExpr.dummy, true, sm, ic⟩
        else
          ⟨HExpr.mkBVar (d + (rel - count)), true, sm, ic⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, false, sm, ic⟩
    | .app _ _ f a =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrRevRangeMemoGo argsRev base count d f sm ic with
        | ⟨f', chF, sm1, ic1⟩ =>
          match hInstArrRevRangeMemoGo argsRev base count d a sm1 ic1 with
          | ⟨a', chA, sm2, ic2⟩ =>
            if !chF && !chA then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internApp f' a' with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .lam _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internLam ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .forallE _ _ ty b bm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm1 ic1 with
          | ⟨b', chB, sm2, ic2⟩ =>
            if !chT && !chB then ⟨e, false, sm2.setFlagSized e d e false, ic2⟩
            else
              match ic2.internForallE ty' b' bm with
              | ⟨res, ic3⟩ => ⟨res, true, sm2.setFlagSized e d res true, ic3⟩
    | .letE _ _ ty val b lm =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrRevRangeMemoGo argsRev base count d ty sm ic with
        | ⟨ty', chT, sm1, ic1⟩ =>
          match hInstArrRevRangeMemoGo argsRev base count d val sm1 ic1 with
          | ⟨val', chV, sm2, ic2⟩ =>
            match hInstArrRevRangeMemoGo argsRev base count (d + 1) b sm2 ic2 with
            | ⟨b', chB, sm3, ic3⟩ =>
              if !chT && !chV && !chB then ⟨e, false, sm3.setFlagSized e d e false, ic3⟩
              else
                match ic3.internLetE ty' val' b' lm with
                | ⟨res, ic4⟩ => ⟨res, true, sm3.setFlagSized e d res true, ic4⟩
    | .proj _ _ s i sub =>
      match sm.getHitSized e d with
      | .hit val ch => ⟨val, ch, sm, ic⟩
      | .miss =>
        match hInstArrRevRangeMemoGo argsRev base count d sub sm ic with
        | ⟨sub', chS, sm1, ic1⟩ =>
          if !chS then ⟨e, false, sm1.setFlagSized e d e false, ic1⟩
          else
            match ic1.internProj s i sub' with
            | ⟨res, ic2⟩ => ⟨res, true, sm1.setFlagSized e d res true, ic2⟩

/-- O(1)-bounded check (at most `rem` elements) that all entries have small metadata. -/
def hListSmallBounded {md : Mode} : Nat → List (HExpr md) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | rem + 1, v :: rest => hIsSmallMeta v.metaW && hListSmallBounded rem rest

/-- O(1)-bounded check that `vs.length > rem`. -/
def hListLongerThan {md : Mode} : Nat → List (HExpr md) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | rem + 1, _ :: rest => hListLongerThan rem rest

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hInst1`
(fast-paths small `< 63`-node terms with small `v` so `InternCache` sharing is preserved!). -/
@[inline] def inst1C {md : Mode} (e v : HExpr md) (d : Nat) (c : CheckCache md) :
    HSubstCacheRes md :=
  if hBVarBoundLe e d then ⟨e, c⟩
  else if hIsSmallMeta e.metaW then ⟨hInst1 e v d, c⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.beq i d then ⟨v, c⟩
      else if Nat.blt d i then ⟨HExpr.mkBVar (i - 1), c⟩
      else ⟨e, c⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hInst1MemoGo v d e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hybrid hash-consing DAG-memoized `hInstListClosed`:
- O(1)-bounded small-meta fast path (`≤ 8` small values) skips `SubstMemo.bump` while keeping
  `InternCache` sharing whenever any replacement is a large DAG;
- Converts `vs` to an O(1)-indexed `Array` ONCE (`hInstArrClosedMemoGo`) when `vs.length > 17`
  on large terms, keeping 0 `Array` heap allocs on the 99.9% 1–16 binder spines! -/
@[inline] def instListClosedC {md : Mode} (e : HExpr md) (vs : List (HExpr md)) (d : Nat)
    (c : CheckCache md) : HSubstCacheRes md :=
  match vs with
  | [] => ⟨e, c⟩
  | v :: rest =>
    if hBVarBoundLe e d then ⟨e, c⟩
    else if hIsSmallMeta e.metaW then
      match rest with
      | [] => ⟨hInst1 e v d, c⟩
      | _ :: _ => ⟨hInstListClosed e vs d, c⟩
    else
      match e with
      | .bvar _ _ i =>
        if Nat.blt i d then ⟨e, c⟩
        else ⟨hInstBVarList d vs (i - d), c⟩
      | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
      | _ =>
        match c with
        | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
          match rest with
          | [] =>
            match hInst1MemoGo v d e sm.bump ic with
            | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩
          | _ :: _ =>
            if hListLongerThan 16 rest then
              let fvs := vs.reverse.toArray
              match hInstArrClosedMemoGo fvs d e sm.bump ic with
              | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩
            else
              match hInstListClosedMemoGo vs d e sm.bump ic with
              | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded O(1)-array substitution for binder telescopes & spines
(`fvs` stored outermost-first, semantics identical to `instListClosedC e fvs.toList.reverse d`). -/
@[inline] def instArrRevC {md : Mode} (e : HExpr md) (fvs : Array (HExpr md)) (d : Nat)
    (c : CheckCache md) : HSubstCacheRes md :=
  if Nat.beq fvs.size 0 || hBVarBoundLe e d then ⟨e, c⟩
  else if Nat.beq fvs.size 1 then c.inst1C e (fvs.getD 0 HExpr.dummy) d
  else if hIsSmallMeta e.metaW then ⟨hInstArrClosedGo fvs d e, c⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, c⟩
      else
        let rel := i - d
        if Nat.blt rel fvs.size then ⟨fvs.getD (fvs.size - 1 - rel) HExpr.dummy, c⟩
        else ⟨HExpr.mkBVar (d + (rel - fvs.size)), c⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hInstArrClosedMemoGo fvs d e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded O(1)-array-slice substitution over `argsRev[base..base+count)`
(zero `List` allocation, zero `Array` copy, skips `SubstMemo.bump` on small bodies!). -/
@[inline] def instArrRevRangeC {md : Mode} (e : HExpr md) (argsRev : Array (HExpr md))
    (base count d : Nat) (c : CheckCache md) : HSubstCacheRes md :=
  if Nat.beq count 0 || hBVarBoundLe e d then ⟨e, c⟩
  else if Nat.beq count 1 then c.inst1C e (argsRev.getD base HExpr.dummy) d
  else if hIsSmallMeta e.metaW then ⟨hInstArrRevRangeGo argsRev base count d e, c⟩
  else
    match e with
    | .bvar _ _ i =>
      if Nat.blt i d then ⟨e, c⟩
      else
        let rel := i - d
        if Nat.blt rel count then ⟨argsRev.getD (base + rel) HExpr.dummy, c⟩
        else ⟨HExpr.mkBVar (d + (rel - count)), c⟩
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hInstArrRevRangeMemoGo argsRev base count d e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ =>
          ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hAbstract1`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def abstract1C {md : Mode} (e : HExpr md) (d k : Nat) (c : CheckCache md) :
    HSubstCacheRes md :=
  if hFVarBoundLe e d then ⟨e, c⟩
  else if hIsSmallMeta e.metaW then ⟨hAbstract1Go d k e, c⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | .fvar _ _ idx _ => if Nat.beq idx d then ⟨HExpr.mkBVar k, c⟩ else ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hAbstract1MemoGo d k e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hAbstractRange`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def abstractRangeC {md : Mode} (e : HExpr md) (d k ch : Nat) (c : CheckCache md) :
    HSubstCacheRes md :=
  if Nat.beq k 0 then ⟨e, c⟩
  else if hFVarBoundLe e d then ⟨e, c⟩
  else if Nat.beq k 1 then abstract1C e d ch c
  else if hIsSmallMeta e.metaW then ⟨hAbstractRangeGo d (d + k) ch e, c⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | .fvar _ _ idx _ =>
      let hi := d + k
      if Nat.ble d idx && Nat.blt idx hi then ⟨HExpr.mkBVar (ch + (hi - 1 - idx)), c⟩ else ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hAbstractRangeMemoGo d (d + k) ch e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hInstLevelParams`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def instLevelParamsC {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) (c : CheckCache md) : HSubstCacheRes md :=
  match ks with
  | [] => ⟨e, c⟩
  | _ :: _ =>
    if hMaxLPZero e then ⟨e, c⟩
    else if hIsSmallMeta e.metaW then ⟨hInstLevelParamsGo ks us e, c⟩
    else
      match e with
      | .bvar _ _ _ | .lit _ _ _ => ⟨e, c⟩
      | .sort _ _ u =>
        let u' := levelSubstFO ks us u
        if levelEqFO u' u then ⟨e, c⟩ else ⟨HExpr.mkSort u', c⟩
      | .const _ _ n vs =>
        let vs' := levelSubstListFO ks us vs
        if levelListEqFO vs' vs then ⟨e, c⟩ else ⟨HExpr.mkConst n vs', c⟩
      | _ =>
        match c with
        | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
          match hInstLevelParamsMemoGo ks us e sm.bump ic with
          | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

end CheckCache

/-- Monomorphic result for DAG-memoized boolean predicates over `SubstMemo`. -/
structure HBoolMemoRes (md : Mode) where
  ok   : Bool
  memo : SubstMemo md

/-- Monomorphic result for DAG-memoized boolean predicates over `CheckCache`. -/
structure HBoolCacheRes (md : Mode) where
  ok    : Bool
  cache : CheckCache md

/-- Monomorphic result for DAG-memoized fvar-leaf collection over `SubstMemo`. -/
structure HFvarListMemoRes (md : Mode) where
  leaves : List (Nat × HExpr md)
  memo   : SubstMemo md

/-- DAG-memoized `hFvarTypesWscoped` (`tag` parameter prevents constant-0 `probeGetHitLoop` unrolling, O(DAG size)). -/
def hFvarTypesWscopedMemoGo {md : Mode} (tag : Nat) (e : HExpr md) (sm : SubstMemo md) :
    HBoolMemoRes md :=
  if hFVarBoundZero e then ⟨true, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨true, sm⟩
    | .fvar _ _ idx ty =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        if !hFVarBoundLe ty idx then ⟨false, sm⟩
        else
          match hFvarTypesWscopedMemoGo tag ty sm with
          | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
          | ⟨false, sm1⟩ => ⟨false, sm1⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hFvarTypesWscopedMemoGo tag f sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hFvarTypesWscopedMemoGo tag a sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .lam _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hFvarTypesWscopedMemoGo tag ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hFvarTypesWscopedMemoGo tag b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .forallE _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hFvarTypesWscopedMemoGo tag ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hFvarTypesWscopedMemoGo tag b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .letE _ _ ty v b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hFvarTypesWscopedMemoGo tag ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hFvarTypesWscopedMemoGo tag v sm1 with
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
          | ⟨true, sm2⟩ =>
            match hFvarTypesWscopedMemoGo tag b sm2 with
            | ⟨true, sm3⟩ => ⟨true, sm3.set e tag e⟩
            | ⟨false, sm3⟩ => ⟨false, sm3⟩
    | .proj _ _ _ _ sub =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hFvarTypesWscopedMemoGo tag sub sm with
        | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
        | ⟨false, sm1⟩ => ⟨false, sm1⟩

def hFvarPairInList {md : Mode} (idx : Nat) (ty : HExpr md) : List (Nat × HExpr md) → Bool
  | [] => false
  | p :: rest => (Nat.beq p.1 idx && hexprEqFO p.2 ty) || hFvarPairInList idx ty rest

/-- DAG-memoized collection of distinct `(idx, ty)` `.fvar` leaves of `e` (O(DAG size)). -/
def hCollectFvarLeavesMemoGo {md : Mode} (tag : Nat) (e : HExpr md)
    (acc : List (Nat × HExpr md)) (sm : SubstMemo md) : HFvarListMemoRes md :=
  if hFVarBoundZero e then ⟨acc, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨acc, sm⟩
    | .fvar _ _ idx ty =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        let acc1 := if hFvarPairInList idx ty acc then acc else (idx, ty) :: acc
        match hCollectFvarLeavesMemoGo tag ty acc1 sm with
        | ⟨acc2, sm1⟩ => ⟨acc2, sm1.set e tag e⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        match hCollectFvarLeavesMemoGo tag f acc sm with
        | ⟨acc1, sm1⟩ =>
          match hCollectFvarLeavesMemoGo tag a acc1 sm1 with
          | ⟨acc2, sm2⟩ => ⟨acc2, sm2.set e tag e⟩
    | .lam _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        match hCollectFvarLeavesMemoGo tag ty acc sm with
        | ⟨acc1, sm1⟩ =>
          match hCollectFvarLeavesMemoGo tag b acc1 sm1 with
          | ⟨acc2, sm2⟩ => ⟨acc2, sm2.set e tag e⟩
    | .forallE _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        match hCollectFvarLeavesMemoGo tag ty acc sm with
        | ⟨acc1, sm1⟩ =>
          match hCollectFvarLeavesMemoGo tag b acc1 sm1 with
          | ⟨acc2, sm2⟩ => ⟨acc2, sm2.set e tag e⟩
    | .letE _ _ ty v b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        match hCollectFvarLeavesMemoGo tag ty acc sm with
        | ⟨acc1, sm1⟩ =>
          match hCollectFvarLeavesMemoGo tag v acc1 sm1 with
          | ⟨acc2, sm2⟩ =>
            match hCollectFvarLeavesMemoGo tag b acc2 sm2 with
            | ⟨acc3, sm3⟩ => ⟨acc3, sm3.set e tag e⟩
    | .proj _ _ _ _ sub =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨acc, sm⟩
      | .miss =>
        match hCollectFvarLeavesMemoGo tag sub acc sm with
        | ⟨acc1, sm1⟩ => ⟨acc1, sm1.set e tag e⟩

/-- DAG-memoized check that every `.fvar` leaf of `e` belongs to `allowed` (O(DAG size)). -/
def hCheckFvarLeavesInMemoGo {md : Mode} (tag : Nat) (allowed : List (Nat × HExpr md))
    (e : HExpr md) (sm : SubstMemo md) : HBoolMemoRes md :=
  if hFVarBoundZero e then ⟨true, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨true, sm⟩
    | .fvar _ _ idx ty =>
      if hFvarPairInList idx ty allowed then ⟨true, sm⟩ else ⟨false, sm⟩
    | .app _ _ f a =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hCheckFvarLeavesInMemoGo tag allowed f sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hCheckFvarLeavesInMemoGo tag allowed a sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .lam _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hCheckFvarLeavesInMemoGo tag allowed ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hCheckFvarLeavesInMemoGo tag allowed b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .forallE _ _ ty b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hCheckFvarLeavesInMemoGo tag allowed ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hCheckFvarLeavesInMemoGo tag allowed b sm1 with
          | ⟨true, sm2⟩ => ⟨true, sm2.set e tag e⟩
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
    | .letE _ _ ty v b _ =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hCheckFvarLeavesInMemoGo tag allowed ty sm with
        | ⟨false, sm1⟩ => ⟨false, sm1⟩
        | ⟨true, sm1⟩ =>
          match hCheckFvarLeavesInMemoGo tag allowed v sm1 with
          | ⟨false, sm2⟩ => ⟨false, sm2⟩
          | ⟨true, sm2⟩ =>
            match hCheckFvarLeavesInMemoGo tag allowed b sm2 with
            | ⟨true, sm3⟩ => ⟨true, sm3.set e tag e⟩
            | ⟨false, sm3⟩ => ⟨false, sm3⟩
    | .proj _ _ _ _ sub =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        match hCheckFvarLeavesInMemoGo tag allowed sub sm with
        | ⟨true, sm1⟩ => ⟨true, sm1.set e tag e⟩
        | ⟨false, sm1⟩ => ⟨false, sm1⟩

def hExprListAllFvarClosed {md : Mode} : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hFVarBoundZero e && hExprListAllFvarClosed rest

def hFvarTypesWscopedListMemoGo {md : Mode} (d : Nat) :
    List (HExpr md) → SubstMemo md → HBoolMemoRes md
  | [], sm => ⟨true, sm⟩
  | e :: rest, sm =>
    if !hFVarBoundLe e d then ⟨false, sm⟩
    else
      match hFvarTypesWscopedMemoGo 0 e sm with
      | ⟨false, sm1⟩ => ⟨false, sm1⟩
      | ⟨true, sm1⟩ => hFvarTypesWscopedListMemoGo d rest sm1

def hCheckFvarLeavesListMemoGo {md : Mode} (allowed : List (Nat × HExpr md)) :
    List (HExpr md) → SubstMemo md → HBoolMemoRes md
  | [], sm => ⟨true, sm⟩
  | e :: rest, sm =>
    match hCheckFvarLeavesInMemoGo 0 allowed e sm with
    | ⟨false, sm1⟩ => ⟨false, sm1⟩
    | ⟨true, sm1⟩ => hCheckFvarLeavesListMemoGo allowed rest sm1

/-- O(DAG size) linear-RC `CheckCache`-threaded `hWscoped`. -/
@[inline] def hWscopedC {md : Mode} (d : Nat) (e : HExpr md) (c : CheckCache md) :
    HBoolCacheRes md :=
  if !hFVarBoundLe e d then ⟨false, c⟩
  else if hFVarBoundZero e then ⟨true, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hFvarTypesWscopedMemoGo 0 e sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

/-- O(DAG size) linear-RC `CheckCache`-threaded `hExprListWscoped`. -/
@[inline] def hExprListWscopedC {md : Mode} (d : Nat) (es : List (HExpr md)) (c : CheckCache md) :
    HBoolCacheRes md :=
  if hExprListAllFvarClosed es then ⟨true, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hFvarTypesWscopedListMemoGo d es sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

/-- O(|DAG(target)| + |DAG(es)|) linear-RC `CheckCache`-threaded `hExprListFvarLeavesSub`. -/
@[inline] def hExprListFvarLeavesSubC {md : Mode} (target : HExpr md) (es : List (HExpr md))
    (c : CheckCache md) : HBoolCacheRes md :=
  if hExprListAllFvarClosed es then ⟨true, c⟩
  else if hFVarBoundZero target then ⟨false, c⟩
  else
    match c with
    | ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hCollectFvarLeavesMemoGo 0 target [] sm.bump with
      | ⟨leaves, sm1⟩ =>
        match hCheckFvarLeavesListMemoGo leaves es sm1.bump with
        | ⟨ok, sm2⟩ => ⟨ok, ⟨wc, wcc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm2, ic⟩⟩

/-! ## `HConstInfo` and immortal read-only `FinalHEnv` (O(1) role array + flat `KeyTable`) -/

structure HConstantVal (md : Mode) where
  name        : Key md
  levelParams : List LevelParam
  type        : HExpr md

inductive HRecRuleFire (md : Mode) where
  | inert
  | plain
  | nested (lvls : List Level) (pins : List (HExpr md))

def HRecRuleFire.toRecRuleFire {md : Mode} : HRecRuleFire md → RecRuleFire md
  | .inert => .inert
  | .plain => .plain
  | .nested lvls pins => .nested lvls (pins.map HExpr.toExpr)

def HRecRuleFire.ofRecRuleFire {md : Mode} : RecRuleFire md → HRecRuleFire md
  | .inert => .inert
  | .plain => .plain
  | .nested lvls pins => .nested lvls (pins.map HExpr.ofExpr)

structure HRecRule (md : Mode) where
  ctor        : Key md
  nfields     : Nat
  ctorParams  : Nat
  fire        : HRecRuleFire md
  rhs         : HExpr md
  k           : Bool := false
  eta         : Bool := false
  paramsBlind : Bool := false

@[inline] def HRecRule.compareParams {md : Mode} (rl : HRecRule md) : Bool :=
  match rl.fire with
  | .plain => !rl.paramsBlind
  | _ => true

structure HProjEntry (md : Mode) where
  structName  : Key md
  idx         : Nat
  levelParams : List LevelParam
  numParams   : Nat
  ctor        : Key md
  numFields   : Nat
  body        : HExpr md
  fieldSort   : Level
  structSort  : Level
  off         : Nat

structure HProjTable (md : Mode) where
  structName  : Key md
  levelParams : List LevelParam
  numParams   : Nat
  ctor        : Key md
  numFields   : Nat
  structSort  : Level
  bodies      : Array (HExpr md)
  guards      : List Level
  off         : Nat

@[inline] def hCtorInduct? {md : Mode} (ty : HExpr md) : Option (Key md) :=
  match hGetAppFn (hPiResult ty) with
  | .const _ _ T _ => some T
  | _ => none

@[inline] def hRecRulesIsK {md : Mode} : List (HRecRule md) → Bool
  | [rl] => rl.k
  | _ => false

inductive HConstInfo (md : Mode) where
  | axiomInfo (val : HConstantVal md)
  | defnInfo  (val : HConstantVal md) (value : HExpr md) (hint : ReducibilityHint)
  | thmInfo   (val : HConstantVal md) (value : HExpr md)
  | indInfo   (val : HConstantVal md) (caps : IndCaps md)
  | ctorInfo  (val : HConstantVal md) (numParams numFields : Nat)
      (induct : Option (Key md)) (slotsNever : Bool)
  | recInfo   (val : HConstantVal md) (majorIdx ruleParams : Nat)
      (rules : List (HRecRule md)) (isK : Bool)
  | projInfo  (tbl : HProjTable md)

def HConstantVal.toConstantVal {md : Mode} (cv : HConstantVal md) : ConstantVal md :=
  ⟨cv.name, cv.levelParams, cv.type.toExpr⟩

def HConstantVal.ofConstantVal {md : Mode} (cv : ConstantVal md) : HConstantVal md :=
  ⟨cv.name, cv.levelParams, HExpr.ofExpr cv.type⟩

def HRecRule.toRecRule {md : Mode} (r : HRecRule md) : RecRule md :=
  ⟨r.ctor, r.nfields, r.ctorParams, r.fire.toRecRuleFire, r.rhs.toExpr, r.k, r.eta, r.paramsBlind⟩

def HRecRule.ofRecRule {md : Mode} (r : RecRule md) : HRecRule md :=
  ⟨r.ctor, r.nfields, r.ctorParams, HRecRuleFire.ofRecRuleFire r.fire, HExpr.ofExpr r.rhs,
   r.k, r.eta, r.paramsBlind⟩

def HRecRule.toList {md : Mode} : List (HRecRule md) → List (RecRule md)
  | [] => []
  | r :: rs => r.toRecRule :: toList rs

def HRecRule.ofList {md : Mode} : List (RecRule md) → List (HRecRule md)
  | [] => []
  | r :: rs => ofRecRule r :: ofList rs

def HProjEntry.fireOk {md : Mode} (e : HProjEntry md) (us : List Level) : Bool :=
  if !Nat.beq e.structSort.evalOne 0 then true
  else Level.isAlwaysZero (levelSubstFO e.levelParams us e.fieldSort)

def HProjTable.entry? {md : Mode} (tbl : HProjTable md) (idx : Nat) : Option (HProjEntry md) :=
  if Nat.blt idx tbl.numFields then
    some ⟨tbl.structName, idx, tbl.levelParams, tbl.numParams, tbl.ctor, tbl.numFields,
      tbl.bodies.getD idx HExpr.dummy, tbl.guards.getD idx .zero, tbl.structSort, tbl.off⟩
  else none

def HProjTable.ofProjTableLoop {md : Mode} (src : Array (Expr md)) :
    Nat → Nat → Array (HExpr md) → Array (HExpr md)
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble src.size i then acc
    else ofProjTableLoop src fuel (i + 1) (acc.push (HExpr.ofExpr (src.getD i (.bvar 0))))

def HProjTable.ofProjTable {md : Mode} (tbl : ProjTable md) : HProjTable md :=
  let init := ((Array.emptyWithCapacity tbl.bodies.size).push HExpr.dummy).pop
  let bs := ofProjTableLoop tbl.bodies tbl.bodies.size 0 init
  ⟨tbl.structName, tbl.levelParams, tbl.numParams, tbl.ctor, tbl.numFields,
   tbl.structSort, bs, tbl.guards, tbl.off⟩

def HProjTable.toProjTableLoop {md : Mode} (src : Array (HExpr md)) :
    Nat → Nat → Array (Expr md) → Array (Expr md)
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble src.size i then acc
    else toProjTableLoop src fuel (i + 1) (acc.push (src.getD i HExpr.dummy).toExpr)

def HProjTable.toProjTable {md : Mode} (tbl : HProjTable md) : ProjTable md :=
  let init := ((Array.emptyWithCapacity tbl.bodies.size).push (.bvar 0)).pop
  let bs := toProjTableLoop tbl.bodies tbl.bodies.size 0 init
  ⟨tbl.structName, tbl.levelParams, tbl.numParams, tbl.ctor, tbl.numFields,
   tbl.structSort, bs, tbl.guards, tbl.off⟩

def HConstInfo.dummy {md : Mode} : HConstInfo md :=
  .axiomInfo ⟨.role .nat, [], HExpr.dummy⟩

instance {md : Mode} : Inhabited (HConstInfo md) := ⟨HConstInfo.dummy⟩

def HConstInfo.name {md : Mode} : HConstInfo md → Key md
  | .axiomInfo cv | .defnInfo cv _ _ | .thmInfo cv _ | .indInfo cv _
  | .ctorInfo cv _ _ _ _ | .recInfo cv _ _ _ _ => cv.name
  | .projInfo tbl => projTableName tbl.structName

def HConstInfo.toConstantVal {md : Mode} : HConstInfo md → HConstantVal md
  | .axiomInfo cv | .defnInfo cv _ _ | .thmInfo cv _ | .indInfo cv _
  | .ctorInfo cv _ _ _ _ | .recInfo cv _ _ _ _ => cv
  | .projInfo tbl => ⟨projTableName tbl.structName, tbl.levelParams, HExpr.mkSort (.succ .zero)⟩

def HConstInfo.isTowerEntry {md : Mode} : HConstInfo md → Bool
  | .projInfo _ => true | _ => false

def HConstInfo.toConstInfo {md : Mode} : HConstInfo md → ConstantInfo md
  | .axiomInfo cv => .axiomInfo cv.toConstantVal
  | .defnInfo cv v h => .defnInfo cv.toConstantVal v.toExpr h
  | .thmInfo cv v => .thmInfo cv.toConstantVal v.toExpr
  | .indInfo cv caps => .indInfo cv.toConstantVal caps
  | .ctorInfo cv nP nF _ _ => .ctorInfo cv.toConstantVal nP nF
  | .recInfo cv mI rP rs _ => .recInfo cv.toConstantVal mI rP (HRecRule.toList rs)
  | .projInfo tbl => .projInfo tbl.toProjTable

def HConstInfo.ofConstInfo {md : Mode} : ConstantInfo md → HConstInfo md
  | .axiomInfo cv => .axiomInfo (HConstantVal.ofConstantVal cv)
  | .defnInfo cv v h => .defnInfo (HConstantVal.ofConstantVal cv) (HExpr.ofExpr v) h
  | .thmInfo cv v => .thmInfo (HConstantVal.ofConstantVal cv) (HExpr.ofExpr v)
  | .indInfo cv caps => .indInfo (HConstantVal.ofConstantVal cv) caps
  | .ctorInfo cv nP nF =>
    let cvH := HConstantVal.ofConstantVal cv
    .ctorInfo cvH nP nF (hCtorInduct? cvH.type) (hSlotsNever cvH.type (nP + nF))
  | .recInfo cv mI rP rs =>
    let rsH := HRecRule.ofList rs
    .recInfo (HConstantVal.ofConstantVal cv) mI rP rsH (hRecRulesIsK rsH)
  | .projInfo tbl => .projInfo (HProjTable.ofProjTable tbl)

/-! ## Open-addressed flat `KeyTable md` (distinct 7-field arity from worker caches!) -/

def cfMkFillHConstInfoLoop {md : Mode} (v : HConstInfo md) :
    Nat → Array (HConstInfo md) → Array (HConstInfo md)
  | 0, acc => acc
  | n + 1, acc => cfMkFillHConstInfoLoop v n (acc.push v)

def cfMkFillHConstInfo {md : Mode} (n : Nat) : Array (HConstInfo md) :=
  cfMkFillHConstInfoLoop HConstInfo.dummy n (Array.emptyWithCapacity n)

def cfMkFillOptRoleLoop {md : Mode} (v : Option (UInt32 × HConstInfo md)) :
    Nat → Array (Option (UInt32 × HConstInfo md)) → Array (Option (UInt32 × HConstInfo md))
  | 0, acc => acc
  | n + 1, acc => cfMkFillOptRoleLoop v n (acc.push v)

/-- Open-addressed flat `Key md → (slot : UInt32) × HConstInfo md` table built in Phase A
and hardware-sealed (`mprotect(PROT_READ)`) before Phase B.
Distinct 7-field arity + `UInt32` counters prevent `--anon` dedup with worker caches. -/
structure KeyTable (md : Mode) where
  hashes : Array UInt32
  slots  : Array UInt32
  keys   : Array (Key md)
  vals   : Array (HConstInfo md)
  len    : UInt32
  cap    : UInt32
  mask   : UInt32

namespace KeyTable

def empty {md : Mode} (pow2Cap : Nat := 256) : KeyTable md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32A cap (0 : UInt32)
    slots  := cfMkFillU32B cap (0 : UInt32)
    keys   := cfMkFillKey cap
    vals   := cfMkFillHConstInfo cap
    len    := (0 : UInt32)
    cap    := UInt32.ofNat cap
    mask   := UInt32.ofNat (cap - 1) }

def probeGetLoop {md : Mode} (hashes slots : Array UInt32)
    (keys : Array (Key md)) (vals : Array (HConstInfo md)) (mask h : UInt32)
    (k : Key md) : Nat → UInt32 → Option (UInt32 × HConstInfo md)
  | 0, _ => none
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (keys.getD i (.role .nat)) k then
      some (slots.getD i (0 : UInt32), vals.getD i HConstInfo.dummy)
    else
      probeGetLoop hashes slots keys vals mask h k fuel ((idx + (1 : UInt32)) &&& mask)

def probeGetValLoop {md : Mode} (hashes : Array UInt32)
    (keys : Array (Key md)) (vals : Array (HConstInfo md)) (mask h : UInt32)
    (k : Key md) : Nat → UInt32 → Option (HConstInfo md)
  | 0, _ => none
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (keys.getD i (.role .nat)) k then
      some (vals.getD i HConstInfo.dummy)
    else
      probeGetValLoop hashes keys vals mask h k fuel ((idx + (1 : UInt32)) &&& mask)

def probeHasLoop {md : Mode} (hashes slots : Array UInt32)
    (keys : Array (Key md)) (mask h : UInt32) (limit : Nat)
    (k : Key md) : Nat → UInt32 → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then false
    else if sh == h && keyEqArr (keys.getD i (.role .nat)) k then
      Nat.ble (slots.getD i (0 : UInt32)).toNat limit
    else
      probeHasLoop hashes slots keys mask h limit k fuel ((idx + (1 : UInt32)) &&& mask)

@[inline] def findSlot? {md : Mode} (t : KeyTable md) (k : Key md) :
    Option (UInt32 × HConstInfo md) :=
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeGetLoop t.hashes t.slots t.keys t.vals t.mask h k t.cap.toNat idx

@[inline] def findSlotFast? {md : Mode} (t : KeyTable md) (k : Key md) :
    Option (UInt32 × HConstInfo md) :=
  if t.cap == (0 : UInt32) then none
  else
    let h := hNonZeroHash32 (hHashKey k)
    let idx := h &&& t.mask
    let i := idx.toNat
    let sh := t.hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (t.keys.getD i (.role .nat)) k then
      some (t.slots.getD i (0 : UInt32), t.vals.getD i HConstInfo.dummy)
    else
      probeGetLoop t.hashes t.slots t.keys t.vals t.mask h k (t.cap.toNat - 1) ((idx + (1 : UInt32)) &&& t.mask)

@[csimp] theorem findSlot?_eq_fast : @KeyTable.findSlot? = @KeyTable.findSlotFast? := by
  funext md t k
  unfold KeyTable.findSlot? KeyTable.findSlotFast?
  by_cases h0 : (t.cap == (0 : UInt32)) = true
  · rw [ite_eq_left h0]
    have hc : t.cap.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    rw [hc]; rfl
  · rw [ite_eq_right h0]
    have hne : t.cap.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp hz))
    cases hcap : t.cap.toNat with
    | zero => exact absurd hcap hne
    | succ fuel => rfl

@[inline] def find? {md : Mode} (t : KeyTable md) (k : Key md) : Option (HConstInfo md) :=
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeGetValLoop t.hashes t.keys t.vals t.mask h k t.cap.toNat idx

@[inline] def findFast? {md : Mode} (t : KeyTable md) (k : Key md) : Option (HConstInfo md) :=
  if t.cap == (0 : UInt32) then none
  else
    let h := hNonZeroHash32 (hHashKey k)
    let idx := h &&& t.mask
    let i := idx.toNat
    let sh := t.hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then none
    else if sh == h && keyEqArr (t.keys.getD i (.role .nat)) k then
      some (t.vals.getD i HConstInfo.dummy)
    else
      probeGetValLoop t.hashes t.keys t.vals t.mask h k (t.cap.toNat - 1) ((idx + (1 : UInt32)) &&& t.mask)

@[csimp] theorem find?_eq_fast : @KeyTable.find? = @KeyTable.findFast? := by
  funext md t k
  unfold KeyTable.find? KeyTable.findFast?
  by_cases h0 : (t.cap == (0 : UInt32)) = true
  · rw [ite_eq_left h0]
    have hc : t.cap.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    rw [hc]; rfl
  · rw [ite_eq_right h0]
    have hne : t.cap.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp hz))
    cases hcap : t.cap.toNat with
    | zero => exact absurd hcap hne
    | succ fuel => rfl

@[inline] def hasWithin {md : Mode} (t : KeyTable md) (limit : Nat) (k : Key md) : Bool :=
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeHasLoop t.hashes t.slots t.keys t.mask h limit k t.cap.toNat idx

@[inline] def hasWithinFast {md : Mode} (t : KeyTable md) (limit : Nat) (k : Key md) : Bool :=
  if t.cap == (0 : UInt32) then false
  else
    let h := hNonZeroHash32 (hHashKey k)
    let idx := h &&& t.mask
    let i := idx.toNat
    let sh := t.hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then false
    else if sh == h && keyEqArr (t.keys.getD i (.role .nat)) k then
      Nat.ble (t.slots.getD i (0 : UInt32)).toNat limit
    else
      probeHasLoop t.hashes t.slots t.keys t.mask h limit k (t.cap.toNat - 1) ((idx + (1 : UInt32)) &&& t.mask)

@[csimp] theorem hasWithin_eq_fast : @KeyTable.hasWithin = @KeyTable.hasWithinFast := by
  funext md t limit k
  unfold KeyTable.hasWithin KeyTable.hasWithinFast
  by_cases h0 : (t.cap == (0 : UInt32)) = true
  · rw [ite_eq_left h0]
    have hc : t.cap.toNat = 0 := congrArg UInt32.toNat (beq_iff_eq.mp h0)
    rw [hc]; rfl
  · rw [ite_eq_right h0]
    have hne : t.cap.toNat ≠ 0 := fun hz => h0 (beq_iff_eq.mpr (UInt32.toNat_inj.mp hz))
    cases hcap : t.cap.toNat with
    | zero => exact absurd hcap hne
    | succ fuel => rfl

/-- Direct-return monomorphic probe-insert returning `KeyTable md`. -/
def probeInsertLoop {md : Mode} (t : KeyTable md) (h : UInt32) (k : Key md)
    (slot : UInt32) (v : HConstInfo md) : Nat → UInt32 → KeyTable md
  | 0, _ => t
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := t.hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then
      match t with
      | .mk hs ss ks vs ln cp m =>
        .mk (hs.setIfInBounds i (h ||| (0 : UInt32)))
          (ss.setIfInBounds i (slot ||| (0 : UInt32)))
          (ks.setIfInBounds i k)
          (vs.setIfInBounds i v)
          (ln + (1 : UInt32)) cp m
    else if sh == h && keyEqArr (t.keys.getD i (.role .nat)) k then
      match t with
      | .mk hs ss ks vs ln cp m =>
        .mk hs (ss.setIfInBounds i (slot ||| (0 : UInt32)))
          ks (vs.setIfInBounds i v) ln cp m
    else
      probeInsertLoop t h k slot v fuel ((idx + (1 : UInt32)) &&& t.mask)

def rehashLoop {md : Mode} (old : KeyTable md) : Nat → Nat → KeyTable md → KeyTable md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if Nat.ble old.cap.toNat i then dst
    else
      let sh := old.hashes.getD i (0 : UInt32)
      if sh == (0 : UInt32) then rehashLoop old fuel (i + 1) dst
      else
        let k := old.keys.getD i (.role .nat)
        let s := old.slots.getD i (0 : UInt32)
        let v := old.vals.getD i HConstInfo.dummy
        let idx := sh &&& dst.mask
        let dst' := probeInsertLoop dst sh k s v dst.cap.toNat idx
        rehashLoop old fuel (i + 1) dst'

def rehash {md : Mode} (t : KeyTable md) : KeyTable md :=
  let newCap := t.cap.toNat * 2
  rehashLoop t t.cap.toNat 0 (empty newCap)

def insert {md : Mode} (t : KeyTable md) (k : Key md) (slot : UInt32)
    (v : HConstInfo md) : KeyTable md :=
  let t1 := if Nat.ble (t.cap.toNat * 5) ((t.len.toNat + 1) * 10) then t.rehash else t
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t1.mask
  probeInsertLoop t1 h k slot v t1.cap.toNat idx

def probeInternLoop {md : Mode} (hashes : Array UInt32) (keys : Array (Key md))
    (mask h : UInt32) (k : Key md) : Nat → UInt32 → Key md
  | 0, _ => k
  | fuel + 1, idx =>
    let i := idx.toNat
    let sh := hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then k
    else if sh == h && keyEqArr (keys.getD i (.role .nat)) k then
      keys.getD i (.role .nat)
    else
      probeInternLoop hashes keys mask h k fuel ((idx + (1 : UInt32)) &&& mask)

/-- Canonicalize `k` against existing keys in `t` so Phase-B `keyEqArr` hits `PtrEqReflect` in O(1). -/
@[inline] def internKey {md : Mode} (t : KeyTable md) (k : Key md) : Key md :=
  if t.cap == (0 : UInt32) then k
  else
    let h := hNonZeroHash32 (hHashKey k)
    let idx := h &&& t.mask
    let i := idx.toNat
    let sh := t.hashes.getD i (0 : UInt32)
    if sh == (0 : UInt32) then k
    else if sh == h && keyEqArr (t.keys.getD i (.role .nat)) k then
      t.keys.getD i (.role .nat)
    else
      probeInternLoop t.hashes t.keys t.mask h k (t.cap.toNat - 1) ((idx + (1 : UInt32)) &&& t.mask)

end KeyTable

/-- Immortal read-only Phase-A environment bundle for `Native`:
* `roles`: O(1) 128-slot direct array for all 108 `.role` keys (zero hashing!);
* `table`: flat open-addressed `KeyTable md` for `.id` and `.aux` keys;
* monotone capability flags (`hasNat`, `hasStr`, `hasPUnit`, `natOps`). -/
structure FinalHEnv (md : Mode) where
  roles    : Array (Option (UInt32 × HConstInfo md))
  table    : KeyTable md
  hasNat   : Bool
  hasStr   : Bool
  hasPUnit : Bool
  natOps   : Bool

namespace FinalHEnv

def empty {md : Mode} (capHint : Nat := 256) (natOps : Bool := true) : FinalHEnv md :=
  { roles    := cfMkFillOptRoleLoop none 128 (Array.emptyWithCapacity 128)
    table    := KeyTable.empty capHint
    hasNat   := false
    hasStr   := false
    hasPUnit := false
    natOps   := natOps }

/-- O(1) lookup returning `(slot, HConstInfo)` without `KeyTrie` cons allocation. -/
@[inline] def findSlot? {md : Mode} (ctx : FinalHEnv md) (k : Key md) :
    Option (UInt32 × HConstInfo md) :=
  match k with
  | .role r => ctx.roles.getD r.toIdx none
  | .id _ => ctx.table.findSlot? k
  | .aux _ _ => ctx.table.findSlot? k

/-- Limit-free lookup in `ctx` (zero `Prod` allocation on `KeyTable` hits). -/
@[inline] def find? {md : Mode} (ctx : FinalHEnv md) (k : Key md) : Option (HConstInfo md) :=
  match k with
  | .role r =>
    match ctx.roles.getD r.toIdx none with
    | some p => some p.2
    | none => none
  | .id _ => ctx.table.find? k
  | .aux _ _ => ctx.table.find? k

/-- Zero-allocation visibility-gated membership check at ceiling `limit`. -/
@[inline] def hasAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (k : Key md) : Bool :=
  match k with
  | .role r =>
    match ctx.roles.getD r.toIdx none with
    | some p => Nat.ble p.1.toNat limit
    | none => false
  | .id _ => ctx.table.hasWithin limit k
  | .aux _ _ => ctx.table.hasWithin limit k

/-- Visibility-gated lookup at declaration-boundary ceiling `limit`. -/
@[inline] def indexedFind? {md : Mode} (ctx : FinalHEnv md) (limit : Nat) (k : Key md) :
    Option (HConstInfo md) :=
  match ctx.findSlot? k with
  | some p => if Nat.ble p.1.toNat limit then some p.2 else none
  | none => none

/-- Limit-free projection-table entry lookup. -/
@[inline] def findProj? {md : Mode} (ctx : FinalHEnv md) (structName : Key md)
    (idx : Nat) : Option (HProjEntry md) :=
  match ctx.find? (projTableName structName) with
  | some (.projInfo tbl) => tbl.entry? idx
  | _ => none

/-- Visibility-gated projection-table entry lookup. -/
@[inline] def indexedFindProj? {md : Mode} (ctx : FinalHEnv md) (limit : Nat)
    (structName : Key md) (idx : Nat) : Option (HProjEntry md) :=
  match ctx.indexedFind? limit (projTableName structName) with
  | some (.projInfo tbl) => tbl.entry? idx
  | _ => none

/-- Insert `(slot, ci)` into `ctx` (Phase-A construction or sequential incremental mode). -/
def insertSlot {md : Mode} (ctx : FinalHEnv md) (slot : UInt32) (ci : HConstInfo md) :
    FinalHEnv md :=
  let k := ci.name
  match ctx with
  | ⟨rs, tbl, hN, hS, hP, nO⟩ =>
    match k with
    | .role r => ⟨rs.setIfInBounds r.toIdx (some (slot, ci)), tbl, hN, hS, hP, nO⟩
    | .id _ => ⟨rs, tbl.insert k slot ci, hN, hS, hP, nO⟩
    | .aux _ _ => ⟨rs, tbl.insert k slot ci, hN, hS, hP, nO⟩

def optHToCI {md : Mode} : Option (HConstInfo md) → Option (ConstantInfo md)
  | some hci => some hci.toConstInfo
  | none => none

/-- Zero-allocation direct `HExpr` pin checks for `natLitSupportedAt` / `strLitSupportedAt`
(never converts `String.ofList`/`Char.ofNat` definition values to `Expr`!). -/
def hIsSortOne {md : Mode} : HExpr md → Bool
  | .sort _ _ (.succ .zero) => true
  | _ => false

def hIsConstNil {md : Mode} (n : Key md) : HExpr md → Bool
  | .const _ _ k [] => keyEqFO k n
  | _ => false

def hIsSortSuccParam {md : Mode} (p : LevelParam) : HExpr md → Bool
  | .sort _ _ u => levelEqFO u (.succ (.param p))
  | _ => false

def hIsBVarIdx {md : Mode} (idx : Nat) : HExpr md → Bool
  | .bvar _ _ i => Nat.beq i idx
  | _ => false

def hIsListParamBVar {md : Mode} (p : LevelParam) (idx : Nat) : HExpr md → Bool
  | .app _ _ (.const _ _ l us) arg =>
    hIsBVarIdx idx arg && keyEqFO l listName && levelListEqFO us [.param p]
  | _ => false

def hNatIndOk {md : Mode} : Option (HConstInfo md) → Bool
  | some (.indInfo cv _) => cv.levelParams.isEmpty && hIsSortOne cv.type
  | _ => false

def hNatZeroOk {md : Mode} : Option (HConstInfo md) → Bool
  | some (.ctorInfo cv _ _ _ _) => cv.levelParams.isEmpty && hIsConstNil natName cv.type
  | _ => false

def hNatSuccOk {md : Mode} : Option (HConstInfo md) → Bool
  | some (.ctorInfo cv _ _ _ _) =>
    cv.levelParams.isEmpty &&
    match cv.type with
    | .forallE _ _ dom body _ => hIsConstNil natName dom && hIsConstNil natName body
    | _ => false
  | _ => false

def hSimpleTypeOneOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    let cv := ci.toConstantVal
    cv.levelParams.isEmpty && hIsSortOne cv.type
  | none => false

def hListTyOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      match ci.toConstantVal.type with
      | .forallE _ _ dom body _ => hIsSortSuccParam p dom && hIsSortSuccParam p body
      | _ => false
    | _ => false
  | none => false

def hListNilTyOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      match ci.toConstantVal.type with
      | .forallE _ _ dom body _ => hIsSortSuccParam p dom && hIsListParamBVar p 0 body
      | _ => false
    | _ => false
  | none => false

def hListConsTyOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    match ci.toConstantVal.levelParams with
    | [p] =>
      match ci.toConstantVal.type with
      | .forallE _ _ d1 (.forallE _ _ d2 (.forallE _ _ d3 b3 _) _) _ =>
        hIsSortSuccParam p d1 && hIsBVarIdx 0 d2 &&
        hIsListParamBVar p 1 d3 && hIsListParamBVar p 2 b3
      | _ => false
    | _ => false
  | none => false

def hCharOfNatTyOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
    match ci.toConstantVal.type with
    | .forallE _ _ dom body _ => hIsConstNil natName dom && hIsConstNil charName body
    | _ => false
  | none => false

def hStringOfListTyOk {md : Mode} : Option (HConstInfo md) → Bool
  | some ci =>
    ci.toConstantVal.levelParams.isEmpty &&
    match ci.toConstantVal.type with
    | .forallE _ _ (.app _ _ (.const _ _ l us) arg) body _ =>
      hIsConstNil stringName body && hIsConstNil charName arg &&
      keyEqFO l listName && levelListEqFO us [.zero]
    | _ => false
  | none => false

/-- Exact pin-verified `natLitSupported` at `(ctx, limit)` (zero `toExpr` allocations!). -/
def natLitSupportedAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : Bool :=
  hNatIndOk (ctx.indexedFind? limit natName) &&
    hNatZeroOk (ctx.indexedFind? limit natZeroName) &&
    hNatSuccOk (ctx.indexedFind? limit natSuccName)

/-- Exact pin-verified `strLitSupported` at `(ctx, limit)` (zero `toExpr` allocations!). -/
def strLitSupportedAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : Bool :=
  natLitSupportedAt ctx limit &&
    hSimpleTypeOneOk (ctx.indexedFind? limit stringName) &&
    hStringOfListTyOk (ctx.indexedFind? limit stringOfListName) &&
    hListTyOk (ctx.indexedFind? limit listName) &&
    hListNilTyOk (ctx.indexedFind? limit listNilName) &&
    hListConsTyOk (ctx.indexedFind? limit listConsName) &&
    hSimpleTypeOneOk (ctx.indexedFind? limit charName) &&
    hCharOfNatTyOk (ctx.indexedFind? limit charOfNatName)

def punitReadyAt {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : Bool :=
  (match ctx.indexedFind? limit punitName with
    | some (.indInfo _ _) => true | _ => false) &&
  (match ctx.indexedFind? limit punitRecName with
    | some (.recInfo _ mI rP [r] _) => Nat.beq mI rP && Nat.beq r.nfields 0
    | _ => false)

/-- Refresh monotone capability flags at `limit` (pointer-preserving once all three are `true`). -/
@[inline] def refreshCaps {md : Mode} (ctx : FinalHEnv md) (limit : Nat) : FinalHEnv md :=
  if ctx.hasNat && ctx.hasStr && ctx.hasPUnit then ctx
  else
    let hNat := ctx.hasNat || natLitSupportedAt ctx limit
    let hStr := ctx.hasStr || strLitSupportedAt ctx limit
    let hPU  := ctx.hasPUnit || punitReadyAt ctx limit
    if boolEqFO hNat ctx.hasNat && boolEqFO hStr ctx.hasStr && boolEqFO hPU ctx.hasPUnit then ctx
    else { ctx with hasNat := hNat, hasStr := hStr, hasPUnit := hPU }

/-- Compute power-of-two initial table capacity (`≥ 2 * n`). -/
def nextPow2Loop : Nat → Nat → Nat → Nat
  | 0, _, cur => cur
  | fuel + 1, target, cur =>
    if Nat.ble target cur then cur else nextPow2Loop fuel target (cur * 2)

def insertListAt {md : Mode} : FinalHEnv md → Nat → List (ConstantInfo md) → FinalHEnv md
  | ctx, _, [] => ctx
  | ctx, slot, ci :: rest =>
    insertListAt (ctx.insertSlot (UInt32.ofNat slot) (HConstInfo.ofConstInfo ci)) (slot + 1) rest

/-- Build an immortal `FinalHEnv` from `(env₀, plannedNew)` in one pass (Phase A).
Slot numbers match `mkFinalTrieFrom`: `env₀` occupies `1..env₀.consts.length` (chronological),
`plannedNew` occupies `env₀.consts.length + 1 .. env₀.consts.length + plannedNew.length`. -/
def ofEnvAndPlanned {md : Mode} (natOps : Bool) (env₀ : Env md)
    (plannedNew : List (ConstantInfo md)) : FinalHEnv md :=
  let total := env₀.consts.length + plannedNew.length
  let cap := nextPow2Loop 26 (total * 2 + 16) 256
  let ctx0 := empty cap natOps
  let ctx1 := insertListAt ctx0 1 env₀.consts.reverse
  let ctx2 := insertListAt ctx1 (env₀.consts.length + 1) plannedNew
  ctx2.refreshCaps env₀.consts.length

/-- Canonicalize `k` against keys already installed in `ctx` (zero copy, propositionally `= k`). -/
@[inline] def internKey {md : Mode} (ctx : FinalHEnv md) (k : Key md) : Key md :=
  match k with
  | .role _ => k
  | .id _ => ctx.table.internKey k
  | .aux _ _ => ctx.table.internKey k

end FinalHEnv

/-! ## Harvested Open-Addressed `ArenaMap64` & SoA `LevelArena` / `ExprArena` / `DualArena`

Harvested from `IxCK/Experimental/X86/{Table,Arena}.lean` for both native Lean
(`leanc -O3`) and certified `IxCC` x86-64 (`--nat-cells`) execution:
* `ArenaMap64`: growing open-addressed `.packed .w64 -> .w32` hash table with
  overflow-guarded doubling (`cap < 2^30`), zero `USize`, zero `UInt64.<`.
* `LevelArena`: hash-consed SoA universe level arena storing packed 3-bit flags
  (`hasParam | alwaysZero | neverZero`) for O(1) semantic queries.
* `ExprArena md`: lossless hash-consed SoA expression DAG arena parameterized by
  `Mode` (preserving exact `Key md`, `BinderMeta`, `LetMeta`, and packed UTF-8 bytes).
* `DualArena md`: immutable shared Phase-A base (`envLevels`, `envExprs`) +
  thread-local Phase-B overlay (`locLevels`, `locExprs`) with proved monotonicity.
-/

/-- Sentinel marking an empty `UInt32` slot or arena hash-cons miss (`2^32 - 1`). -/
def notFound32 : UInt32 := 0xFFFFFFFF

/-- Sentinel marking an empty `UInt64` slot (`2^63 - 1`, strictly `< 2^63`). -/
def emptyKey64 : UInt64 := 0x7FFFFFFFFFFFFFFF

/-- O(1) `UInt32` strict-less comparison via `Nat.blt` (`--nat-cells` safe). -/
@[inline] def arenaU32Lt (a b : UInt32) : Bool :=
  Nat.blt a.toNat b.toNat

/-- High-avalanche 64→32 bit mixer using `< 2^63` odd multipliers (`--nat-cells` safe). -/
@[inline] def arenaHash64 (k : UInt64) : UInt32 :=
  let x := k ^^^ (k >>> (30 : UInt64))
  let x := x * hHashMul1
  let x := x ^^^ (x >>> (27 : UInt64))
  let x := x * hHashMul2
  let x := x ^^^ (x >>> (31 : UInt64))
  x.toUInt32

/-- Pack a 4-bit tag (`< 16`) and two `< 2^29` `UInt32` IDs into one `< 2^63` `UInt64` key. -/
@[inline] def packTagPair32 (tag : UInt8) (a b : UInt32) : UInt64 :=
  let hi := ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) |||
            ((a.toUInt64 &&& (0x1FFFFFFF : UInt64)) <<< (29 : UInt64))
  hi ||| (b.toUInt64 &&& (0x1FFFFFFF : UInt64))

/-- Pack a 4-bit tag (`< 15`) and a 58-bit hash into one `< 2^63` `UInt64` key
disjoint from `emptyKey64` (`0x7FFFFFFFFFFFFFFF`). -/
@[inline] def packTagHash58 (tag : UInt8) (h : UInt64) : UInt64 :=
  ((tag.toUInt64 &&& (0x0F : UInt64)) <<< (58 : UInt64)) ||| (h &&& (0x03FFFFFFFFFFFFFF : UInt64))

/-- Growing open-addressed linear-probing `UInt64 → UInt32` hash table backed by
`.packed .w64` / `.packed .w32` arrays (zero `USize`, zero `UInt64.<`, overflow-guarded). -/
structure ArenaMap64 where
  keys : Array UInt64
  vals : Array UInt32
  len  : UInt32
  cap  : UInt32
  mask : UInt32
  deriving Inhabited

namespace ArenaMap64

/-- Create an empty `ArenaMap64` with power-of-two capacity `cap` (clamped to `≥ 8`). -/
def empty (cap : Nat := 64) : ArenaMap64 :=
  let c := if Nat.blt cap 8 then 8 else cap
  let c32 := UInt32.ofNat c
  { keys := cfMkFillU64 c emptyKey64
    vals := cfMkFillU32 c notFound32
    len  := (0 : UInt32)
    cap  := c32
    mask := c32 - (1 : UInt32) }

def probeGetLoop (keys : Array UInt64) (vals : Array UInt32) (mask : UInt32) (k : UInt64) :
    Nat → UInt32 → UInt32
  | 0, _ => notFound32
  | fuel + 1, idx =>
    let i := idx.toNat
    let cur := (keys.getD i emptyKey64) ||| (0 : UInt64)
    if cur == emptyKey64 then notFound32
    else if cur == k then (vals.getD i notFound32) ||| (0 : UInt32)
    else probeGetLoop keys vals mask k fuel ((idx + (1 : UInt32)) &&& mask)

/-- Lookup `k`, returning `notFound32` on miss (zero `Option` allocation). -/
@[inline] def getRaw (m : ArenaMap64) (k : UInt64) : UInt32 :=
  if k == emptyKey64 then notFound32
  else
    let idx : UInt32 := arenaHash64 k &&& m.mask
    probeGetLoop m.keys m.vals m.mask k m.cap.toNat idx

/-- Lookup `k` as `Option UInt32`. -/
@[inline] def get? (m : ArenaMap64) (k : UInt64) : Option UInt32 :=
  let v := m.getRaw k
  if v == notFound32 then none else some v

def probeInsertLoop (keys : Array UInt64) (vals : Array UInt32) (mask cap : UInt32)
    (k : UInt64) (v : UInt32) :
    Nat → UInt32 → UInt32 → ArenaMap64
  | 0, _, len => { keys, vals, len, cap, mask }
  | fuel + 1, idx, len =>
    let i := idx.toNat
    let cur := (keys.getD i emptyKey64) ||| (0 : UInt64)
    if cur == emptyKey64 then
      { keys := keys.setIfInBounds i (k ||| (0 : UInt64))
        vals := vals.setIfInBounds i (v ||| (0 : UInt32))
        len  := len + (1 : UInt32)
        cap, mask }
    else if cur == k then
      { keys, vals := vals.setIfInBounds i (v ||| (0 : UInt32)), len, cap, mask }
    else
      probeInsertLoop keys vals mask cap k v fuel ((idx + (1 : UInt32)) &&& mask) len

def rehashLoop (oldKeys : Array UInt64) (oldVals : Array UInt32)
    (oldCap newCap newMask : UInt32) :
    Nat → Nat → Array UInt64 → Array UInt32 → UInt32 → ArenaMap64
  | 0, _, nkeys, nvals, nlen =>
    { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
  | fuel + 1, i, nkeys, nvals, nlen =>
    if Nat.ble oldCap.toNat i then
      { keys := nkeys, vals := nvals, len := nlen, cap := newCap, mask := newMask }
    else
      let k := (oldKeys.getD i emptyKey64) ||| (0 : UInt64)
      if k == emptyKey64 then
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nkeys nvals nlen
      else
        let v := (oldVals.getD i (0 : UInt32)) ||| (0 : UInt32)
        let idx : UInt32 := arenaHash64 k &&& newMask
        let ⟨nk', nv', nl', _, _⟩ :=
          probeInsertLoop nkeys nvals newMask newCap k v newCap.toNat idx nlen
        rehashLoop oldKeys oldVals oldCap newCap newMask fuel (i + 1) nk' nv' nl'

/-- Double capacity and reinsert all live entries (overflow-guarded at `2^30`). -/
def rehash (m : ArenaMap64) : ArenaMap64 :=
  if !Nat.blt m.cap.toNat 0x40000000 then m
  else
    let ⟨oldKeys, oldVals, _, oldCap, _⟩ := m
    let newCap : UInt32 := oldCap * (2 : UInt32)
    let newMask : UInt32 := newCap - (1 : UInt32)
    let nkeys := cfMkFillU64 newCap.toNat emptyKey64
    let nvals := cfMkFillU32 newCap.toNat notFound32
    rehashLoop oldKeys oldVals oldCap newCap newMask oldCap.toNat 0 nkeys nvals (0 : UInt32)

/-- Insert or overwrite `(k, v)` with 62.5% load-factor growth (linear in-place update). -/
def insert (m : ArenaMap64) (k : UInt64) (v : UInt32) : ArenaMap64 :=
  let k := k ||| (0 : UInt64)
  let v := v ||| (0 : UInt32)
  if k == emptyKey64 then m
  else
    let m1 := if Nat.ble (m.cap.toNat * 5) ((m.len.toNat + 1) * 8) then m.rehash else m
    let ⟨keys, vals, len, cap, mask⟩ := m1
    let idx : UInt32 := arenaHash64 k &&& mask
    probeInsertLoop keys vals mask cap k v cap.toNat idx len

end ArenaMap64

/-! ### SoA Hash-Consed `LevelArena` -/

abbrev ArenaLevelId := UInt32
abbrev ArenaExprId  := UInt32

def ltagZero  : UInt8 := 0
def ltagSucc  : UInt8 := 1
def ltagMax   : UInt8 := 2
def ltagIMax  : UInt8 := 3
def ltagParam : UInt8 := 4

def lflagHasParam   : UInt8 := 1
def lflagAlwaysZero : UInt8 := 2
def lflagNeverZero  : UInt8 := 4

@[inline] def packLvlFlags (hp az nz : Bool) : UInt8 :=
  (if hp then lflagHasParam else 0) |||
  (if az then lflagAlwaysZero else 0) |||
  (if nz then lflagNeverZero else 0)

/-- Structure-of-Arrays hash-consed universe level arena.
When created via `LevelArena.empty`, slot `0` is always `.zero`.
`flags` stores packed 3-bit flags (`hasParam | alwaysZero | neverZero`) for O(1) queries. -/
structure LevelArena where
  tags  : Array UInt8
  arg0  : Array UInt32
  arg1  : Array UInt32
  flags : Array UInt8
  hc    : ArenaMap64
  deriving Inhabited

namespace LevelArena

/-- Empty local overlay arena (zero pre-inserted nodes). -/
def emptyLocal (cap : Nat := 32) : LevelArena :=
  let c := if Nat.blt cap 8 then 8 else cap
  { tags  := Array.emptyWithCapacity c
    arg0  := Array.emptyWithCapacity c
    arg1  := Array.emptyWithCapacity c
    flags := Array.emptyWithCapacity c
    hc    := ArenaMap64.empty (c * 2) }

/-- Empty root level arena with `.zero` interned at slot `0`. -/
def empty (cap : Nat := 32) : LevelArena :=
  let c := if Nat.blt cap 8 then 8 else cap
  { tags  := (Array.emptyWithCapacity c).push ltagZero
    arg0  := (Array.emptyWithCapacity c).push (0 : UInt32)
    arg1  := (Array.emptyWithCapacity c).push (0 : UInt32)
    flags := (Array.emptyWithCapacity c).push lflagAlwaysZero
    hc    := (ArenaMap64.empty (c * 2)).insert (packTagPair32 ltagZero 0 0) 0 }

@[inline] def size (a : LevelArena) : Nat := a.tags.size
@[inline] def tagAt (a : LevelArena) (i : Nat) : UInt8 := a.tags.getD i ltagZero
@[inline] def arg0At (a : LevelArena) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At (a : LevelArena) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def flagsAt (a : LevelArena) (i : Nat) : UInt8 := a.flags.getD i lflagAlwaysZero
@[inline] def hasParamAt (a : LevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagHasParam) != 0
@[inline] def isAlwaysZeroAt (a : LevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagAlwaysZero) != 0
@[inline] def isNeverZeroAt (a : LevelArena) (i : Nat) : Bool :=
  (a.flagsAt i &&& lflagNeverZero) != 0

@[inline] def fitsU31Idx (n : Nat) : Bool :=
  Nat.blt n 0x80000000

@[inline] def isExactTagPair (tag : UInt8) (a0 a1 : UInt32) : Bool :=
  (((a0 ||| a1) &&& (0xE0000000 : UInt32)) == (0 : UInt32)) &&
  ((tag &&& (0xF0 : UInt8)) == (0 : UInt8))

/-- Hash-cons a raw level node into `a` at index offset `base`. Exact `(tag, x, y)` match
guards every `hc` hit so hash collisions can never alias distinct levels. -/
def internRaw (a : LevelArena) (base : Nat) (tag : UInt8) (x y : UInt32) (fl : UInt8) :
    LevelArena × ArenaLevelId :=
  let tag := tag ||| (0 : UInt8)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let fl := fl ||| (0 : UInt8)
  if isExactTagPair tag x y then
    let key := packTagPair32 tag x y
    let hit := a.hc.getRaw key
    if hit != notFound32 && Nat.ble base hit.toNat &&
        Nat.blt (hit.toNat - base) a.tags.size &&
        a.tagAt (hit.toNat - base) == tag &&
        a.arg0At (hit.toNat - base) == x &&
        a.arg1At (hit.toNat - base) == y then (a, hit)
    else
      let idNat := base + a.tags.size
      if !fitsU31Idx idNat then (a, notFound32)
      else
        let ⟨tags, arg0, arg1, flags, hc⟩ := a
        let id := UInt32.ofNat idNat
        let hc' := if hit == notFound32 then hc.insert key id else hc
        (⟨tags.push tag, arg0.push x, arg1.push y, flags.push fl, hc'⟩, id)
  else
    let idNat := base + a.tags.size
    if !fitsU31Idx idNat then (a, notFound32)
    else
      let ⟨tags, arg0, arg1, flags, hc⟩ := a
      let id := UInt32.ofNat idNat
      (⟨tags.push tag, arg0.push x, arg1.push y, flags.push fl, hc⟩, id)

/-- Decode `id` from `LevelArena` to `Ix.Kernel.Level` (structural on `fuel`). -/
def toLevel : Nat → LevelArena → ArenaLevelId → Level
  | 0, _, _ => .zero
  | fuel + 1, a, id =>
    let i := id.toNat
    let t := a.tagAt i
    if t == ltagZero then .zero
    else if t == ltagSucc then .succ (toLevel fuel a (a.arg0At i))
    else if t == ltagMax then .max (toLevel fuel a (a.arg0At i)) (toLevel fuel a (a.arg1At i))
    else if t == ltagIMax then .imax (toLevel fuel a (a.arg0At i)) (toLevel fuel a (a.arg1At i))
    else if t == ltagParam then .param (a.arg0At i).toNat
    else .zero

/-- Intern an `Ix.Kernel.Level` into `LevelArena` (exact syntactic representation when
all parameter indices fit in `UInt32` and arena size fits in `< 2^31`). -/
def internLevel (a : LevelArena) : Level → LevelArena × ArenaLevelId
  | .zero => a.internRaw 0 ltagZero 0 0 lflagAlwaysZero
  | .succ u =>
    let (a1, idU) := a.internLevel u
    if idU == notFound32 then (a1, notFound32)
    else
      let fl := (a1.flagsAt idU.toNat &&& lflagHasParam) ||| lflagNeverZero
      a1.internRaw 0 ltagSucc idU 0 fl
  | .max u v =>
    let (a1, idU) := a.internLevel u
    if idU == notFound32 then (a1, notFound32)
    else
      let (a2, idV) := a1.internLevel v
      if idV == notFound32 then (a2, notFound32)
      else
        let fu := a2.flagsAt idU.toNat
        let fv := a2.flagsAt idV.toNat
        let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
        a2.internRaw 0 ltagMax idU idV fl
  | .imax u v =>
    let (a1, idU) := a.internLevel u
    if idU == notFound32 then (a1, notFound32)
    else
      let (a2, idV) := a1.internLevel v
      if idV == notFound32 then (a2, notFound32)
      else
        let fu := a2.flagsAt idU.toNat
        let fv := a2.flagsAt idV.toNat
        let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (6 : UInt8))
        a2.internRaw 0 ltagIMax idU idV fl
  | .param p =>
    if !Nat.blt p 0x100000000 then (a, notFound32)
    else a.internRaw 0 ltagParam (UInt32.ofNat p) 0 lflagHasParam

end LevelArena

/-! ### SoA Hash-Consed `ExprArena` -/

def etagBVar    : UInt8 := 0
def etagFVar    : UInt8 := 1
def etagSort    : UInt8 := 2
def etagConst   : UInt8 := 3
def etagApp     : UInt8 := 4
def etagLam     : UInt8 := 5
def etagForallE : UInt8 := 6
def etagLetE    : UInt8 := 7
def etagNatLit  : UInt8 := 8
def etagStrLit  : UInt8 := 9
def etagProj    : UInt8 := 10
def etagConst1  : UInt8 := 11

/-- Pack `(start, len)` for a level slice inside `lvlSlices` (26b start | 6b len). -/
@[inline] def packLvlSlice (start len : Nat) : UInt32 :=
  if Nat.blt start 0x03FFFFFF && Nat.blt len 64 then
    ((UInt32.ofNat len) <<< (26 : UInt32)) ||| (UInt32.ofNat start)
  else notFound32

@[inline] def lvlSliceStart (p : UInt32) : Nat := (p &&& (0x03FFFFFF : UInt32)).toNat
@[inline] def lvlSliceLen   (p : UInt32) : Nat := (p >>> (26 : UInt32)).toNat

/-- Lossless hash-consed Structure-of-Arrays expression DAG arena parameterized by `Mode`.
All hot node fields live in packed `.w8` / `.w32` arrays (`tags`, `arg0`, `arg1`, `metaLo`,
`metaHi`, `lvlSlices`, `extra0`, `extra1`, `strOff`, `strBytes`), while `keys`, `bmetas`,
`lmetas`, `natPool`, and `strLits` preserve exact `Ix.Kernel.Expr md` / `HExpr md` fidelity. -/
structure ExprArena (md : Mode) where
  tags      : Array UInt8
  arg0      : Array UInt32
  arg1      : Array UInt32
  metaLo    : Array UInt32
  metaHi    : Array UInt32
  lvlSlices : Array UInt32
  extra0    : Array UInt32
  extra1    : Array UInt32
  natPool   : Array Nat
  strOff    : Array UInt32
  strBytes  : Array UInt8
  strLits   : Array String
  keys      : Array (Key md)
  bmetas    : Array BinderMeta
  lmetas    : Array LetMeta
  hc        : ArenaMap64

namespace ExprArena

def empty {md : Mode} (cap : Nat := 128) : ExprArena md :=
  let c := if Nat.blt cap 16 then 16 else cap
  { tags      := Array.emptyWithCapacity c
    arg0      := Array.emptyWithCapacity c
    arg1      := Array.emptyWithCapacity c
    metaLo    := Array.emptyWithCapacity c
    metaHi    := Array.emptyWithCapacity c
    lvlSlices := Array.emptyWithCapacity 64
    extra0    := Array.emptyWithCapacity 16
    extra1    := Array.emptyWithCapacity 16
    natPool   := Array.emptyWithCapacity 16
    strOff    := Array.emptyWithCapacity 8
    strBytes  := Array.emptyWithCapacity 32
    strLits   := Array.emptyWithCapacity 8
    keys      := Array.emptyWithCapacity 16
    bmetas    := Array.emptyWithCapacity 16
    lmetas    := Array.emptyWithCapacity 8
    hc        := ArenaMap64.empty (c * 2) }

@[inline] def size {md : Mode} (a : ExprArena md) : Nat := a.tags.size
@[inline] def tagAt {md : Mode} (a : ExprArena md) (i : Nat) : UInt8 := a.tags.getD i etagBVar
@[inline] def arg0At {md : Mode} (a : ExprArena md) (i : Nat) : UInt32 := a.arg0.getD i 0
@[inline] def arg1At {md : Mode} (a : ExprArena md) (i : Nat) : UInt32 := a.arg1.getD i 0
@[inline] def metaLoAt {md : Mode} (a : ExprArena md) (i : Nat) : UInt32 := a.metaLo.getD i 0
@[inline] def metaHiAt {md : Mode} (a : ExprArena md) (i : Nat) : UInt32 := a.metaHi.getD i 0
@[inline] def metaAt {md : Mode} (a : ExprArena md) (i : Nat) : UInt64 :=
  ((a.metaHiAt i).toUInt64 <<< (32 : UInt64)) ||| (a.metaLoAt i).toUInt64

end ExprArena

/-! ### Shared Read-Only / Thread-Local Overlay `DualArena` -/

/-- Dual-region overlay arena splitting an immutable Phase-A base (`envLevels`, `envExprs`,
indexed `< lvlBase32` / `< exprBase32`) from a thread-local Phase-B overlay (`locLevels`,
`locExprs`, indexed `≥ lvlBase32` / `≥ exprBase32`). -/
structure DualArena (md : Mode) where
  envLevels  : LevelArena
  envExprs   : ExprArena md
  locLevels  : LevelArena
  locExprs   : ExprArena md
  lvlBase32  : UInt32
  exprBase32 : UInt32

namespace DualArena

def ofEnv {md : Mode} (envLevels : LevelArena) (envExprs : ExprArena md)
    (locCap : Nat := 128) : DualArena md :=
  { envLevels
    envExprs
    locLevels  := LevelArena.emptyLocal 32
    locExprs   := ExprArena.empty locCap
    lvlBase32  := if LevelArena.fitsU31Idx envLevels.size then UInt32.ofNat envLevels.size else notFound32
    exprBase32 := if LevelArena.fitsU31Idx envExprs.size then UInt32.ofNat envExprs.size else notFound32 }

def ofEmpty {md : Mode} (capHint : Nat := 128) : DualArena md :=
  ofEnv (LevelArena.empty 16) (ExprArena.empty 16) capHint

@[inline] def lvlBase {md : Mode} (d : DualArena md) : Nat := d.lvlBase32.toNat
@[inline] def exprBase {md : Mode} (d : DualArena md) : Nat := d.exprBase32.toNat

@[inline] def lvlTag {md : Mode} (d : DualArena md) (u : ArenaLevelId) : UInt8 :=
  if arenaU32Lt u d.lvlBase32 then d.envLevels.tagAt u.toNat
  else d.locLevels.tagAt (u - d.lvlBase32).toNat

@[inline] def lvlArg0 {md : Mode} (d : DualArena md) (u : ArenaLevelId) : UInt32 :=
  if arenaU32Lt u d.lvlBase32 then d.envLevels.arg0At u.toNat
  else d.locLevels.arg0At (u - d.lvlBase32).toNat

@[inline] def lvlArg1 {md : Mode} (d : DualArena md) (u : ArenaLevelId) : UInt32 :=
  if arenaU32Lt u d.lvlBase32 then d.envLevels.arg1At u.toNat
  else d.locLevels.arg1At (u - d.lvlBase32).toNat

@[inline] def lvlFlags {md : Mode} (d : DualArena md) (u : ArenaLevelId) : UInt8 :=
  if arenaU32Lt u d.lvlBase32 then d.envLevels.flagsAt u.toNat
  else d.locLevels.flagsAt (u - d.lvlBase32).toNat

@[inline] def lvlHasParam {md : Mode} (d : DualArena md) (u : ArenaLevelId) : Bool :=
  (d.lvlFlags u &&& lflagHasParam) != 0

@[inline] def lvlIsAlwaysZero {md : Mode} (d : DualArena md) (u : ArenaLevelId) : Bool :=
  (d.lvlFlags u &&& lflagAlwaysZero) != 0

@[inline] def lvlIsNeverZero {md : Mode} (d : DualArena md) (u : ArenaLevelId) : Bool :=
  (d.lvlFlags u &&& lflagNeverZero) != 0

@[inline] def exprTag {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt8 :=
  if arenaU32Lt e d.exprBase32 then d.envExprs.tagAt e.toNat
  else d.locExprs.tagAt (e - d.exprBase32).toNat

@[inline] def exprArg0 {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt32 :=
  if arenaU32Lt e d.exprBase32 then d.envExprs.arg0At e.toNat
  else d.locExprs.arg0At (e - d.exprBase32).toNat

@[inline] def exprArg1 {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt32 :=
  if arenaU32Lt e d.exprBase32 then d.envExprs.arg1At e.toNat
  else d.locExprs.arg1At (e - d.exprBase32).toNat

@[inline] def exprMetaLo {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt32 :=
  if arenaU32Lt e d.exprBase32 then d.envExprs.metaLoAt e.toNat
  else d.locExprs.metaLoAt (e - d.exprBase32).toNat

@[inline] def exprMetaHi {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt32 :=
  if arenaU32Lt e d.exprBase32 then d.envExprs.metaHiAt e.toNat
  else d.locExprs.metaHiAt (e - d.exprBase32).toNat

@[inline] def exprMeta {md : Mode} (d : DualArena md) (e : ArenaExprId) : UInt64 :=
  ((d.exprMetaHi e).toUInt64 <<< (32 : UInt64)) ||| (d.exprMetaLo e).toUInt64

@[inline] def lvlSliceAt {md : Mode} (d : DualArena md) (idx : Nat) : ArenaLevelId :=
  let b := d.envExprs.lvlSlices.size
  if Nat.blt idx b then d.envExprs.lvlSlices.getD idx 0
  else d.locExprs.lvlSlices.getD (idx - b) 0

@[inline] def extra0At {md : Mode} (d : DualArena md) (idx : Nat) : UInt32 :=
  let b := d.envExprs.extra0.size
  if Nat.blt idx b then d.envExprs.extra0.getD idx 0
  else d.locExprs.extra0.getD (idx - b) 0

@[inline] def extra1At {md : Mode} (d : DualArena md) (idx : Nat) : UInt32 :=
  let b := d.envExprs.extra1.size
  if Nat.blt idx b then d.envExprs.extra1.getD idx 0
  else d.locExprs.extra1.getD (idx - b) 0

@[inline] def natAt {md : Mode} (d : DualArena md) (idx : Nat) : Nat :=
  let b := d.envExprs.natPool.size
  if Nat.blt idx b then d.envExprs.natPool.getD idx 0
  else d.locExprs.natPool.getD (idx - b) 0

@[inline] def strOffAt {md : Mode} (d : DualArena md) (idx : Nat) : UInt32 :=
  let b := d.envExprs.strOff.size
  if Nat.blt idx b then d.envExprs.strOff.getD idx 0
  else d.locExprs.strOff.getD (idx - b) 0

@[inline] def strByteAt {md : Mode} (d : DualArena md) (idx : Nat) : UInt8 :=
  let b := d.envExprs.strBytes.size
  if Nat.blt idx b then d.envExprs.strBytes.getD idx 0
  else d.locExprs.strBytes.getD (idx - b) 0

@[inline] def strLitAt {md : Mode} (d : DualArena md) (idx : Nat) : String :=
  let b := d.envExprs.strLits.size
  if Nat.blt idx b then d.envExprs.strLits.getD idx default
  else d.locExprs.strLits.getD (idx - b) default

@[inline] def keyAt {md : Mode} (d : DualArena md) (idx : Nat) : Key md :=
  let b := d.envExprs.keys.size
  if Nat.blt idx b then d.envExprs.keys.getD idx (.role .nat)
  else d.locExprs.keys.getD (idx - b) (.role .nat)

@[inline] def binderMetaAt {md : Mode} (d : DualArena md) (idx : Nat) : BinderMeta :=
  let b := d.envExprs.bmetas.size
  if Nat.blt idx b then d.envExprs.bmetas.getD idx default
  else d.locExprs.bmetas.getD (idx - b) default

@[inline] def letMetaAt {md : Mode} (d : DualArena md) (idx : Nat) : LetMeta :=
  let b := d.envExprs.lmetas.size
  if Nat.blt idx b then d.envExprs.lmetas.getD idx default
  else d.locExprs.lmetas.getD (idx - b) default

/-- Intern a level in the thread-local overlay, checking immutable `envLevels.hc` first. -/
def mkLevel {md : Mode} (d : DualArena md) (tag : UInt8) (x y : UInt32) (fl : UInt8) :
    DualArena md × ArenaLevelId :=
  let tag := tag ||| (0 : UInt8)
  let x := x ||| (0 : UInt32)
  let y := y ||| (0 : UInt32)
  let fl := fl ||| (0 : UInt8)
  if LevelArena.isExactTagPair tag x y then
    let key := packTagPair32 tag x y
    let envHit := d.envLevels.hc.getRaw key
    if envHit != notFound32 && arenaU32Lt envHit d.lvlBase32 &&
        Nat.blt envHit.toNat d.envLevels.size &&
        d.envLevels.tagAt envHit.toNat == tag &&
        d.envLevels.arg0At envHit.toNat == x &&
        d.envLevels.arg1At envHit.toNat == y then (d, envHit)
    else
      let ⟨el, ee, ll, le, lb, eb⟩ := d
      let (ll', id) := ll.internRaw lb.toNat tag x y fl
      (⟨el, ee, ll', le, lb, eb⟩, id)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let (ll', id) := ll.internRaw lb.toNat tag x y fl
    (⟨el, ee, ll', le, lb, eb⟩, id)

@[inline] def mkLvlZero {md : Mode} (d : DualArena md) : DualArena md × ArenaLevelId :=
  (d, 0)

@[inline] def mkLvlSucc {md : Mode} (d : DualArena md) (u : ArenaLevelId) :
    DualArena md × ArenaLevelId :=
  d.mkLevel ltagSucc u 0 ((d.lvlFlags u &&& lflagHasParam) ||| lflagNeverZero)

@[inline] def mkLvlParam {md : Mode} (d : DualArena md) (p : UInt32) :
    DualArena md × ArenaLevelId :=
  d.mkLevel ltagParam p 0 lflagHasParam

/-- Normalized `max` pulling out common `succ`s and eliminating `zero`. -/
def mkLvlMaxCore {md : Mode} : Nat → DualArena md → ArenaLevelId → ArenaLevelId →
    DualArena md × ArenaLevelId
  | 0, d, u, v =>
    let fu := d.lvlFlags u
    let fv := d.lvlFlags v
    let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
    d.mkLevel ltagMax u v fl
  | fuel + 1, d, u, v =>
    if u == v then (d, u)
    else
      let fu := d.lvlFlags u
      if (fu &&& lflagAlwaysZero) != 0 then (d, v)
      else
        let fv := d.lvlFlags v
        if (fv &&& lflagAlwaysZero) != 0 then (d, u)
        else if d.lvlTag u == ltagSucc && d.lvlTag v == ltagSucc then
          let (d1, m) := mkLvlMaxCore fuel d (d.lvlArg0 u) (d.lvlArg0 v)
          d1.mkLvlSucc m
        else
          let fl := (fu ||| fv) &&& (5 : UInt8)
          d.mkLevel ltagMax u v fl

@[inline] def mkLvlMax {md : Mode} (d : DualArena md) (u v : ArenaLevelId) :
    DualArena md × ArenaLevelId :=
  mkLvlMaxCore (16 + d.lvlBase + d.locLevels.size) d u v

/-- Simplified `imax` (`imax u 0 = 0`, `imax 0 v = v`, `imax 1 v = v`, `imax u v = max u v` if `v ≠ 0`). -/
def mkLvlIMax {md : Mode} (d : DualArena md) (u v : ArenaLevelId) :
    DualArena md × ArenaLevelId :=
  let fv := d.lvlFlags v
  if (fv &&& lflagAlwaysZero) != 0 then (d, 0)
  else if (fv &&& lflagNeverZero) != 0 then d.mkLvlMax u v
  else
    let fu := d.lvlFlags u
    if (fu &&& lflagAlwaysZero) != 0 then (d, v)
    else if d.lvlTag u == ltagSucc && d.lvlIsAlwaysZero (d.lvlArg0 u) then (d, v)
    else if u == v then (d, u)
    else d.mkLevel ltagIMax u v ((fu ||| fv) &&& lflagHasParam)

/-- Intern an `Ix.Kernel.Level` into the local overlay of `DualArena md` (exact round-trip). -/
def internLevel {md : Mode} (d : DualArena md) : Level → DualArena md × ArenaLevelId
  | .zero => d.mkLevel ltagZero 0 0 lflagAlwaysZero
  | .succ u =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, notFound32)
    else d1.mkLvlSucc idU
  | .max u v =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, notFound32)
    else
      let (d2, idV) := d1.internLevel v
      if idV == notFound32 then (d2, notFound32)
      else
        let fu := d2.lvlFlags idU
        let fv := d2.lvlFlags idV
        let fl := ((fu ||| fv) &&& (5 : UInt8)) ||| ((fu &&& fv) &&& (2 : UInt8))
        d2.mkLevel ltagMax idU idV fl
  | .imax u v =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, notFound32)
    else
      let (d2, idV) := d1.internLevel v
      if idV == notFound32 then (d2, notFound32)
      else
        let fu := d2.lvlFlags idU
        let fv := d2.lvlFlags idV
        let fl := ((fu ||| fv) &&& lflagHasParam) ||| (fv &&& (6 : UInt8))
        d2.mkLevel ltagIMax idU idV fl
  | .param p =>
    if !Nat.blt p 0x100000000 then (d, notFound32)
    else d.mkLvlParam (UInt32.ofNat p)

/-- Decode a `LevelId` from `DualArena md` into `Ix.Kernel.Level` (structural on `fuel`). -/
def toLevel {md : Mode} : Nat → DualArena md → ArenaLevelId → Level
  | 0, _, _ => .zero
  | fuel + 1, d, u =>
    let t := d.lvlTag u
    if t == ltagZero then .zero
    else if t == ltagSucc then .succ (toLevel fuel d (d.lvlArg0 u))
    else if t == ltagMax then .max (toLevel fuel d (d.lvlArg0 u)) (toLevel fuel d (d.lvlArg1 u))
    else if t == ltagIMax then .imax (toLevel fuel d (d.lvlArg0 u)) (toLevel fuel d (d.lvlArg1 u))
    else if t == ltagParam then .param (d.lvlArg0 u).toNat
    else .zero

def toLevelSliceGo {md : Mode} (lvlFuel : Nat) (d : DualArena md) (start : Nat) :
    Nat → Nat → List Level → List Level
  | 0, _, acc => acc.reverse
  | rem + 1, i, acc =>
    toLevelSliceGo lvlFuel d start rem (i + 1) (d.toLevel lvlFuel (d.lvlSliceAt (start + i)) :: acc)

def toLevelSlice {md : Mode} (lvlFuel : Nat) (d : DualArena md) (packed : UInt32) : List Level :=
  toLevelSliceGo lvlFuel d (lvlSliceStart packed) (lvlSliceLen packed) 0 []

/-- Push a level slice `[u₀, ..., uₖ₋₁]` into `locExprs.lvlSlices` (linear in-place). -/
def pushLvlSliceLoop (us : Array ArenaLevelId) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if Nat.ble us.size i then acc
    else pushLvlSliceLoop us fuel (i + 1) (acc.push ((us.getD i 0) ||| (0 : UInt32)))

def pushLvlSlice {md : Mode} (d : DualArena md) (us : Array ArenaLevelId) :
    DualArena md × UInt32 :=
  if us.size == 0 then (d, 0)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let start := ee.lvlSlices.size + le.lvlSlices.size
    if !Nat.blt start 0x03FFFFFF || !Nat.blt us.size 64 || !Nat.blt (start + us.size) 0x04000000 then
      (⟨el, ee, ll, le, lb, eb⟩, notFound32)
    else
      let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
      let sl' := pushLvlSliceLoop us us.size 0 sl
      (⟨el, ee, ll, ⟨tags, arg0, arg1, mLo, mHi, sl', e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩, lb, eb⟩,
       packLvlSlice start us.size)

def appendBytesLoop (src : Array UInt8) : Nat → Nat → Array UInt8 → Array UInt8
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if Nat.ble src.size i then dst
    else appendBytesLoop src fuel (i + 1) (dst.push (src.getD i 0))

/-- Push a raw expression node into `locExprs`, optionally recording `hcKey`. -/
def pushNode {md : Mode} (d : DualArena md) (tag : UInt8) (a0 a1 : UInt32) (mw : UInt64)
    (hcKey : UInt64) (useHc : Bool) : DualArena md × ArenaExprId :=
  let idNat := d.exprBase32.toNat + d.locExprs.size
  if !LevelArena.fitsU31Idx idNat then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let id := UInt32.ofNat idNat
    let hc' := if useHc then hc.insert hcKey id else hc
    let lo := (mw &&& (0xFFFFFFFF : UInt64)).toUInt32
    let hi := (mw >>> (32 : UInt64)).toUInt32
    let le' : ExprArena md :=
      ⟨tags.push tag, arg0.push a0, arg1.push a1, mLo.push lo, mHi.push hi,
       sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc'⟩
    (⟨el, ee, ll, le', lb, eb⟩, id)

def pushKey {md : Mode} (d : DualArena md) (k : Key md) : DualArena md × UInt32 :=
  let idx := d.envExprs.keys.size + d.locExprs.keys.size
  if !LevelArena.fitsU31Idx idx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks.push k, bms, lms, hc⟩
    (⟨el, ee, ll, le', lb, eb⟩, UInt32.ofNat idx)

def pushBinderMeta {md : Mode} (d : DualArena md) (bm : BinderMeta) : DualArena md × UInt32 :=
  let idx := d.envExprs.bmetas.size + d.locExprs.bmetas.size
  if !LevelArena.fitsU31Idx idx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms.push bm, lms, hc⟩
    (⟨el, ee, ll, le', lb, eb⟩, UInt32.ofNat idx)

def pushLetMeta {md : Mode} (d : DualArena md) (lm : LetMeta) : DualArena md × UInt32 :=
  let idx := d.envExprs.lmetas.size + d.locExprs.lmetas.size
  if !LevelArena.fitsU31Idx idx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms.push lm, hc⟩
    (⟨el, ee, ll, le', lb, eb⟩, UInt32.ofNat idx)

def pushExtraPair {md : Mode} (d : DualArena md) (v0 v1 : UInt32) : DualArena md × UInt32 :=
  let idx := d.envExprs.extra0.size + d.locExprs.extra0.size
  if !LevelArena.fitsU31Idx idx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0.push v0, e1.push v1, np, so, sb, sLits, ks, bms, lms, hc⟩
    (⟨el, ee, ll, le', lb, eb⟩, UInt32.ofNat idx)

/-- Check `locExprs.hc` for an exact `(tag, a0, a1)` match (collision-safe). -/
@[inline] def findExactExpr2? {md : Mode} (d : DualArena md) (tag : UInt8) (a0 a1 : UInt32)
    (key : UInt64) : Option ArenaExprId :=
  let hit := d.locExprs.hc.getRaw key
  if hit != notFound32 && Nat.ble d.exprBase32.toNat hit.toNat &&
      Nat.blt (hit.toNat - d.exprBase32.toNat) d.locExprs.size &&
      d.exprTag hit == tag && d.exprArg0 hit == a0 && d.exprArg1 hit == a1 then
    some hit
  else none

def mkBVar {md : Mode} (d : DualArena md) (idx : Nat) : DualArena md × ArenaExprId :=
  let poolIdx := d.envExprs.natPool.size + d.locExprs.natPool.size
  if !LevelArena.fitsU31Idx poolIdx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np.push idx, so, sb, sLits, ks, bms, lms, hc⟩
    let d1 : DualArena md := ⟨el, ee, ll, le', lb, eb⟩
    let mw := hPackMeta (hSatSucc16 idx) 0 0 false false
    d1.pushNode etagBVar (UInt32.ofNat poolIdx) 0 mw 0 false

def mkSort {md : Mode} (d : DualArena md) (u : ArenaLevelId) (lvlFuel : Nat := 1024) :
    DualArena md × ArenaExprId :=
  let key := packTagPair32 etagSort u 0
  if LevelArena.isExactTagPair etagSort u 0 then
    match d.findExactExpr2? etagSort u 0 key with
    | some id => (d, id)
    | none =>
      let mw := hPackMeta 0 0 (hLevelMaxParam (d.toLevel lvlFuel u)) false false
      d.pushNode etagSort u 0 mw key true
  else
    let mw := hPackMeta 0 0 (hLevelMaxParam (d.toLevel lvlFuel u)) false false
    d.pushNode etagSort u 0 mw 0 false

def mkFVar {md : Mode} (d : DualArena md) (idx : Nat) (ty : ArenaExprId) :
    DualArena md × ArenaExprId :=
  let poolIdx := d.envExprs.natPool.size + d.locExprs.natPool.size
  if !LevelArena.fitsU31Idx poolIdx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np.push idx, so, sb, sLits, ks, bms, lms, hc⟩
    let d1 : DualArena md := ⟨el, ee, ll, le', lb, eb⟩
    let mt := d1.exprMeta ty
    let fv := hMaxU64 (hSatSucc16 idx) (hMetaFVarRaw mt)
    let mw := hPackMeta 0 fv (hMetaMaxLPRaw mt) false false
      (hSat10 ((1 : UInt64) + hMetaSizeRaw mt)) false false
    d1.pushNode etagFVar (UInt32.ofNat poolIdx) ty mw 0 false

def mkConst {md : Mode} (d : DualArena md) (k : Key md) (us : Array ArenaLevelId)
    (lvlFuel : Nat := 1024) : DualArena md × ArenaExprId :=
  let (d1, ki) := d.pushKey k
  if ki == notFound32 then (d1, notFound32)
  else
    let (d2, slp) := d1.pushLvlSlice us
    if slp == notFound32 then (d2, notFound32)
    else
      let lp := hLevelListMaxParam (d2.toLevelSlice lvlFuel slp)
      let mw := hPackMeta 0 0 lp false false
      d2.pushNode etagConst ki slp mw 0 false

def mkApp {md : Mode} (d : DualArena md) (fn arg : ArenaExprId) : DualArena md × ArenaExprId :=
  let key := packTagPair32 etagApp fn arg
  if LevelArena.isExactTagPair etagApp fn arg then
    match d.findExactExpr2? etagApp fn arg key with
    | some id => (d, id)
    | none =>
      let mw := hMergeMetaBin (d.exprMeta fn) (d.exprMeta arg)
      d.pushNode etagApp fn arg mw key true
  else
    let mw := hMergeMetaBin (d.exprMeta fn) (d.exprMeta arg)
    d.pushNode etagApp fn arg mw 0 false

def mkBinder {md : Mode} (d : DualArena md) (tag : UInt8) (ty body : ArenaExprId)
    (bm : BinderMeta) : DualArena md × ArenaExprId :=
  let (d1, bi) := d.pushBinderMeta bm
  if bi == notFound32 then (d1, notFound32)
  else
    let (d2, exTB) := d1.pushExtraPair ty body
    if exTB == notFound32 then (d2, notFound32)
    else
      let mw := hMergeMetaBinder (d2.exprMeta ty) (d2.exprMeta body) (hPwMaxParam bm.pw)
      d2.pushNode tag exTB bi mw 0 false

def mkLam {md : Mode} (d : DualArena md) (ty body : ArenaExprId) (bm : BinderMeta) :
    DualArena md × ArenaExprId :=
  d.mkBinder etagLam ty body bm

def mkForallE {md : Mode} (d : DualArena md) (ty body : ArenaExprId) (bm : BinderMeta) :
    DualArena md × ArenaExprId :=
  d.mkBinder etagForallE ty body bm

def mkLetE {md : Mode} (d : DualArena md) (ty val body : ArenaExprId) (lm : LetMeta) :
    DualArena md × ArenaExprId :=
  let (d1, li) := d.pushLetMeta lm
  if li == notFound32 then (d1, notFound32)
  else
    let (d2, ex1) := d1.pushExtraPair ty val
    if ex1 == notFound32 then (d2, notFound32)
    else
      let (d3, ex2) := d2.pushExtraPair body li
      if ex2 == notFound32 then (d3, notFound32)
      else
        let mt := d3.exprMeta ty
        let mv := d3.exprMeta val
        let mb := d3.exprMeta body
        let bv := hMaxU64 (hMaxU64 (hMetaBVarRaw mt) (hMetaBVarRaw mv)) (hSatPred16 (hMetaBVarRaw mb))
        let fv := hMaxU64 (hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mv)) (hMetaFVarRaw mb)
        let lp := hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mv)) (hMetaMaxLPRaw mb)
        let sz := hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mv + hMetaSizeRaw mb)
        let mw := hPackMeta bv fv lp true true sz true (hMetaHasLit mt || hMetaHasLit mv || hMetaHasLit mb)
        d3.pushNode etagLetE ex1 ex2 mw 0 false

def mkNatLit {md : Mode} (d : DualArena md) (n : Nat) : DualArena md × ArenaExprId :=
  let poolIdx := d.envExprs.natPool.size + d.locExprs.natPool.size
  if !LevelArena.fitsU31Idx poolIdx then (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np.push n, so, sb, sLits, ks, bms, lms, hc⟩
    let d1 : DualArena md := ⟨el, ee, ll, le', lb, eb⟩
    let mw : UInt64 := ((1 : UInt64) <<< (50 : UInt64)) ||| ((1 : UInt64) <<< (61 : UInt64))
    d1.pushNode etagNatLit (UInt32.ofNat poolIdx) 0 mw 0 false

def mkStrLit {md : Mode} (d : DualArena md) (s : String) : DualArena md × ArenaExprId :=
  let litIdx := d.envExprs.strLits.size + d.locExprs.strLits.size
  let offStart := d.envExprs.strBytes.size + d.locExprs.strBytes.size
  let bs := s.toByteArray.data
  if !LevelArena.fitsU31Idx litIdx || !Nat.blt offStart 0x03FFFFFF || !Nat.blt bs.size 0x04000000 then
    (d, notFound32)
  else
    let ⟨el, ee, ll, le, lb, eb⟩ := d
    let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
    let sb' := appendBytesLoop bs bs.size 0 sb
    let so' := so.push (UInt32.ofNat offStart)
    let le' : ExprArena md :=
      ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so', sb', sLits.push s, ks, bms, lms, hc⟩
    let d1 : DualArena md := ⟨el, ee, ll, le', lb, eb⟩
    let mw : UInt64 := ((1 : UInt64) <<< (50 : UInt64)) ||| ((1 : UInt64) <<< (61 : UInt64))
    d1.pushNode etagStrLit (UInt32.ofNat litIdx) (UInt32.ofNat bs.size) mw 0 false

def mkProj {md : Mode} (d : DualArena md) (s : Key md) (idx : Nat) (sub : ArenaExprId) :
    DualArena md × ArenaExprId :=
  let (d1, ki) := d.pushKey s
  if ki == notFound32 then (d1, notFound32)
  else
    let poolIdx := d1.envExprs.natPool.size + d1.locExprs.natPool.size
    if !LevelArena.fitsU31Idx poolIdx then (d1, notFound32)
    else
      let ⟨el, ee, ll, le, lb, eb⟩ := d1
      let ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np, so, sb, sLits, ks, bms, lms, hc⟩ := le
      let le' : ExprArena md :=
        ⟨tags, arg0, arg1, mLo, mHi, sl, e0, e1, np.push idx, so, sb, sLits, ks, bms, lms, hc⟩
      let d2 : DualArena md := ⟨el, ee, ll, le', lb, eb⟩
      let (d3, ex) := d2.pushExtraPair (UInt32.ofNat poolIdx) sub
      if ex == notFound32 then (d3, notFound32)
      else
        let me := d3.exprMeta sub
        let mw := hPackMeta (hMetaBVarRaw me) (hMetaFVarRaw me) (hMetaMaxLPRaw me)
          (hMetaHasLet me) true (hSat10 ((1 : UInt64) + hMetaSizeRaw me)) true (hMetaHasLit me)
        d3.pushNode etagProj ki ex mw 0 false

/-- Decode an `ArenaExprId` from `DualArena md` directly into `Ix.Kernel.Expr md`. -/
def toExpr {md : Mode} (lvlFuel : Nat := 1024) : Nat → DualArena md → ArenaExprId → Expr md
  | 0, _, _ => .sort .zero
  | fuel + 1, d, e =>
    let t := d.exprTag e
    let a0 := d.exprArg0 e
    let a1 := d.exprArg1 e
    if t == etagBVar then .bvar (d.natAt a0.toNat)
    else if t == etagFVar then .fvar (d.natAt a0.toNat) (toExpr lvlFuel fuel d a1)
    else if t == etagSort then .sort (d.toLevel lvlFuel a0)
    else if t == etagConst then .const (d.keyAt a0.toNat) (d.toLevelSlice lvlFuel a1)
    else if t == etagApp then .app (toExpr lvlFuel fuel d a0) (toExpr lvlFuel fuel d a1)
    else if t == etagLam then
      .lam (toExpr lvlFuel fuel d (d.extra0At a0.toNat))
           (toExpr lvlFuel fuel d (d.extra1At a0.toNat))
           (d.binderMetaAt a1.toNat)
    else if t == etagForallE then
      .forallE (toExpr lvlFuel fuel d (d.extra0At a0.toNat))
               (toExpr lvlFuel fuel d (d.extra1At a0.toNat))
               (d.binderMetaAt a1.toNat)
    else if t == etagLetE then
      .letE (toExpr lvlFuel fuel d (d.extra0At a0.toNat))
            (toExpr lvlFuel fuel d (d.extra1At a0.toNat))
            (toExpr lvlFuel fuel d (d.extra0At a1.toNat))
            (d.letMetaAt (d.extra1At a1.toNat).toNat)
    else if t == etagNatLit then .lit (.natVal (d.natAt a0.toNat))
    else if t == etagStrLit then .lit (.strVal (d.strLitAt a0.toNat))
    else if t == etagProj then
      .proj (d.keyAt a0.toNat) (d.natAt (d.extra0At a1.toNat).toNat)
            (toExpr lvlFuel fuel d (d.extra1At a1.toNat))
    else .sort .zero

/-- Decode an `ArenaExprId` from `DualArena md` directly into `Ix.Kernel.HExpr md`. -/
def toHExpr {md : Mode} (lvlFuel : Nat := 1024) : Nat → DualArena md → ArenaExprId → HExpr md
  | 0, _, _ => HExpr.mkSort .zero
  | fuel + 1, d, e =>
    let t := d.exprTag e
    let a0 := d.exprArg0 e
    let a1 := d.exprArg1 e
    if t == etagBVar then HExpr.mkBVar (d.natAt a0.toNat)
    else if t == etagFVar then HExpr.mkFVar (d.natAt a0.toNat) (toHExpr lvlFuel fuel d a1)
    else if t == etagSort then HExpr.mkSort (d.toLevel lvlFuel a0)
    else if t == etagConst then HExpr.mkConst (d.keyAt a0.toNat) (d.toLevelSlice lvlFuel a1)
    else if t == etagApp then HExpr.mkApp (toHExpr lvlFuel fuel d a0) (toHExpr lvlFuel fuel d a1)
    else if t == etagLam then
      HExpr.mkLam (toHExpr lvlFuel fuel d (d.extra0At a0.toNat))
                  (toHExpr lvlFuel fuel d (d.extra1At a0.toNat))
                  (d.binderMetaAt a1.toNat)
    else if t == etagForallE then
      HExpr.mkForallE (toHExpr lvlFuel fuel d (d.extra0At a0.toNat))
                      (toHExpr lvlFuel fuel d (d.extra1At a0.toNat))
                      (d.binderMetaAt a1.toNat)
    else if t == etagLetE then
      HExpr.mkLetE (toHExpr lvlFuel fuel d (d.extra0At a0.toNat))
                   (toHExpr lvlFuel fuel d (d.extra1At a0.toNat))
                   (toHExpr lvlFuel fuel d (d.extra0At a1.toNat))
                   (d.letMetaAt (d.extra1At a1.toNat).toNat)
    else if t == etagNatLit then HExpr.mkLit (.natVal (d.natAt a0.toNat))
    else if t == etagStrLit then HExpr.mkLit (.strVal (d.strLitAt a0.toNat))
    else if t == etagProj then
      HExpr.mkProj (d.keyAt a0.toNat) (d.natAt (d.extra0At a1.toNat).toNat)
                   (toHExpr lvlFuel fuel d (d.extra1At a1.toNat))
    else HExpr.mkSort .zero

def internLevelsList {md : Mode} : DualArena md → List Level → Array ArenaLevelId →
    DualArena md × Array ArenaLevelId × Bool
  | d, [], acc => (d, acc, true)
  | d, u :: us, acc =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, acc, false)
    else internLevelsList d1 us (acc.push idU)

/-- Intern any `Ix.Kernel.Expr md` into `DualArena md`. -/
def internExpr {md : Mode} (d : DualArena md) : Expr md → DualArena md × ArenaExprId
  | .bvar i => d.mkBVar i
  | .fvar idx ty =>
    let (d1, idTy) := d.internExpr ty
    if idTy == notFound32 then (d1, notFound32) else d1.mkFVar idx idTy
  | .sort u =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, notFound32) else d1.mkSort idU
  | .const k us =>
    let (d1, ids, ok) := internLevelsList d us (Array.emptyWithCapacity us.length)
    if !ok then (d1, notFound32) else d1.mkConst k ids
  | .app f a =>
    let (d1, idF) := d.internExpr f
    if idF == notFound32 then (d1, notFound32)
    else
      let (d2, idA) := d1.internExpr a
      if idA == notFound32 then (d2, notFound32) else d2.mkApp idF idA
  | .lam ty b bm =>
    let (d1, idTy) := d.internExpr ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idB) := d1.internExpr b
      if idB == notFound32 then (d2, notFound32) else d2.mkLam idTy idB bm
  | .forallE ty b bm =>
    let (d1, idTy) := d.internExpr ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idB) := d1.internExpr b
      if idB == notFound32 then (d2, notFound32) else d2.mkForallE idTy idB bm
  | .letE ty v b lm =>
    let (d1, idTy) := d.internExpr ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idV) := d1.internExpr v
      if idV == notFound32 then (d2, notFound32)
      else
        let (d3, idB) := d2.internExpr b
        if idB == notFound32 then (d3, notFound32) else d3.mkLetE idTy idV idB lm
  | .lit (.natVal n) => d.mkNatLit n
  | .lit (.strVal s) => d.mkStrLit s
  | .proj s i sub =>
    let (d1, idSub) := d.internExpr sub
    if idSub == notFound32 then (d1, notFound32) else d1.mkProj s i idSub

/-- Intern any `Ix.Kernel.HExpr md` directly into the ephemeral overlay of `DualArena md`
without materializing `HExpr.toExpr`. -/
def internHExprDirect {md : Mode} (d : DualArena md) : HExpr md → DualArena md × ArenaExprId
  | .bvar _ _ i => d.mkBVar i
  | .fvar _ _ idx ty =>
    let (d1, idTy) := d.internHExprDirect ty
    if idTy == notFound32 then (d1, notFound32) else d1.mkFVar idx idTy
  | .sort _ _ u =>
    let (d1, idU) := d.internLevel u
    if idU == notFound32 then (d1, notFound32) else d1.mkSort idU
  | .const _ _ k us =>
    let (d1, ids, ok) := internLevelsList d us (Array.emptyWithCapacity us.length)
    if !ok then (d1, notFound32) else d1.mkConst k ids
  | .app _ _ f a =>
    let (d1, idF) := d.internHExprDirect f
    if idF == notFound32 then (d1, notFound32)
    else
      let (d2, idA) := d1.internHExprDirect a
      if idA == notFound32 then (d2, notFound32) else d2.mkApp idF idA
  | .lam _ _ ty b bm =>
    let (d1, idTy) := d.internHExprDirect ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idB) := d1.internHExprDirect b
      if idB == notFound32 then (d2, notFound32) else d2.mkLam idTy idB bm
  | .forallE _ _ ty b bm =>
    let (d1, idTy) := d.internHExprDirect ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idB) := d1.internHExprDirect b
      if idB == notFound32 then (d2, notFound32) else d2.mkForallE idTy idB bm
  | .letE _ _ ty v b lm =>
    let (d1, idTy) := d.internHExprDirect ty
    if idTy == notFound32 then (d1, notFound32)
    else
      let (d2, idV) := d1.internHExprDirect v
      if idV == notFound32 then (d2, notFound32)
      else
        let (d3, idB) := d2.internHExprDirect b
        if idB == notFound32 then (d3, notFound32) else d3.mkLetE idTy idV idB lm
  | .lit _ _ (.natVal n) => d.mkNatLit n
  | .lit _ _ (.strVal s) => d.mkStrLit s
  | .proj _ _ s i sub =>
    let (d1, idSub) := d.internHExprDirect sub
    if idSub == notFound32 then (d1, notFound32) else d1.mkProj s i idSub

/-- Intern any `Ix.Kernel.HExpr md` into `DualArena md` (direct, zero `toExpr` blowup). -/
@[inline] def internHExpr {md : Mode} (d : DualArena md) (e : HExpr md) :
    DualArena md × ArenaExprId :=
  d.internHExprDirect e

/-- O(1) per-declaration reset of the ephemeral thread-local overlay (`locLevels`,
`locExprs`), leaving the long-lived immutable environment region (`envLevels`,
`envExprs`, `lvlBase32`, `exprBase32`) completely untouched. -/
@[inline] def resetLocal {md : Mode} (d : DualArena md) (locCap : Nat := 128) : DualArena md :=
  { d with locLevels := LevelArena.emptyLocal 32, locExprs := ExprArena.empty locCap }

/-- Intern a persistent level directly into the `envLevels` base of a `DualArena md`
while `locLevels` is empty (returns unchanged `d` if `locLevels` is non-empty). -/
def internEnvLevel {md : Mode} (d : DualArena md) (u : Level) :
    DualArena md × ArenaLevelId :=
  if !Nat.beq d.locLevels.size 0 then (d, notFound32)
  else
    let ⟨el, ee, ll, le, _, eb⟩ := d
    let (el', id) := el.internLevel u
    let lb' := if LevelArena.fitsU31Idx el'.size then UInt32.ofNat el'.size else notFound32
    (⟨el', ee, ll, le, lb', eb⟩, id)

/-- Promote a scratch `DualArena` built with an empty persistent base (`lvlBase32 = 1`,
`exprBase32 = 0`) into a new read-only environment base with an empty local overlay. -/
def sealLocalAsEnv {md : Mode} (d : DualArena md) (locCap : Nat := 128) : DualArena md :=
  ofEnv d.locLevels d.locExprs locCap

/-- Build a persistent `DualArena` holding a `List (HExpr md)` in its immutable base
(`envLevels`/`envExprs`) by staging into a local overlay and sealing it, ready for
O(1) per-declaration `resetLocal`. -/
def internEnvHExprsGo {md : Mode} : DualArena md → List (HExpr md) → DualArena md
  | d, [] => d
  | d, e :: rest =>
    let (d1, _) := d.internHExprDirect e
    internEnvHExprsGo d1 rest

def ofEnvHExprs {md : Mode} (envExprs : List (HExpr md)) (locCap : Nat := 128) : DualArena md :=
  let staged := internEnvHExprsGo (ofEnv (LevelArena.emptyLocal 32) (ExprArena.empty 128) locCap) envExprs
  if Nat.beq staged.locLevels.size 0 then
    ofEnv (LevelArena.empty 16) staged.locExprs locCap
  else
    staged.sealLocalAsEnv locCap

end DualArena

/-! ## `SubstRAL`-backed `HExpr` closed substitution helpers -/

/-- Guarded `HExpr` bulk instantiation for a `bvar`-closed `SubstRAL` at `d ≥ 1`
(`O(1)` closed skip + `O(log L)` lookup + `O(1)` stack depth). -/
def hInstRALClosedGo {md : Mode} (vs : SubstRAL (HExpr md)) (d : Nat) (e : HExpr md) : HExpr md :=
  if hBVarBoundLe e d then e
  else
    match e with
    | .bvar _ _ i =>
      match vs.data.lookup? (i - d) with
      | some r => r
      | none => HExpr.mkBVar (d + (i - d - vs.len))
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInstRALClosedGo vs d f) (hInstRALClosedGo vs d a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInstRALClosedGo vs d ty) (hInstRALClosedGo vs (d + 1) b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstRALClosedGo vs d ty) (hInstRALClosedGo vs (d + 1) b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstRALClosedGo vs d ty) (hInstRALClosedGo vs d val)
        (hInstRALClosedGo vs (d + 1) b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstRALClosedGo vs d sub)

/-- Specialized `d = 0` guarded `HExpr` bulk instantiation over `SubstRAL`. -/
def hInstRALClosedGo0 {md : Mode} (vs : SubstRAL (HExpr md)) (e : HExpr md) : HExpr md :=
  if hBVarBoundZero e then e
  else
    match e with
    | .bvar _ _ i =>
      match vs.data.lookup? i with
      | some r => r
      | none => HExpr.mkBVar (i - vs.len)
    | .fvar _ _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => e
    | .app _ _ f a => HExpr.mkApp (hInstRALClosedGo0 vs f) (hInstRALClosedGo0 vs a)
    | .lam _ _ ty b bm => HExpr.mkLam (hInstRALClosedGo0 vs ty) (hInstRALClosedGo vs 1 b) bm
    | .forallE _ _ ty b bm =>
      HExpr.mkForallE (hInstRALClosedGo0 vs ty) (hInstRALClosedGo vs 1 b) bm
    | .letE _ _ ty val b lm =>
      HExpr.mkLetE (hInstRALClosedGo0 vs ty) (hInstRALClosedGo0 vs val)
        (hInstRALClosedGo vs 1 b) lm
    | .proj _ _ s i sub => HExpr.mkProj s i (hInstRALClosedGo0 vs sub)

@[inline] def hInstRALClosed {md : Mode} (e : HExpr md) (vs : SubstRAL (HExpr md))
    (d : Nat := 0) : HExpr md :=
  if Nat.beq vs.len 0 then e
  else match d with
    | 0 => if hBVarBoundZero e then e else hInstRALClosedGo0 vs e
    | _ => if hBVarBoundLe e d then e else hInstRALClosedGo vs d e

end Ix.Kernel
