module

public import IxCK.Kernel.Checker.CoreFinal

@[expose] public section

/-!
# Hash-and-Metadata-Carrying Expressions, Pure-`Array` Caches, and Immortal `FinalHEnv`

Foundation for `IxCK/Kernel/Checker/CachedFinal.lean`, designed for BOTH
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

/-- Hash all 63-bit limbs of a `Nat` (handles arbitrary-precision `2^64`/`2^128`/`2^256`
without low-bit truncation collisions; structural on `fuel`). -/
def hHashNatLimbs : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => hNonZeroHash acc
  | fuel + 1, n, acc =>
    if Nat.beq n 0 then hNonZeroHash acc
    else
      let lo := UInt64.ofNat n &&& hHashMask63
      hHashNatLimbs fuel (n >>> 63) (hMixHash acc (lo + (1 : UInt64)))

/-- Hash a `Nat` into a non-zero 63-bit `UInt64` (O(1) for `< 2^63`, full-limb for big `Nat`). -/
@[inline] def hHashNat (n : Nat) : UInt64 :=
  let lo := UInt64.ofNat n &&& hHashMask63
  let h0 := hMixHash (0x13579bdf2468ace1 : UInt64) lo
  let hi := n >>> 63
  if Nat.beq hi 0 then h0 else hHashNatLimbs 64 hi h0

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

/-- Zero-allocation structural equality on `Address` (avoids `Array.toList`, `PtrEq-v2` certifiable!). -/
@[inline] def addressEqArr (a b : Address) : Bool :=
  let da := a.hash.data
  let db := b.hash.data
  let len := da.size
  if Nat.beq len db.size then bytesEqRev len da db else false

/-- Zero-allocation structural equality on `String` via UTF-8 `ByteArray` (`PtrEq-v2` certifiable!). -/
@[inline] def stringEqArr (a b : String) : Bool :=
  let da := a.toByteArray.data
  let db := b.toByteArray.data
  let len := da.size
  if Nat.beq len db.size then bytesEqRev len da db else false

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

/-- O(1) 1-instruction test: saturating tree size `>= 64` (engage `InternCache` hash-consing!). -/
@[inline] def hShouldInternMeta (m : UInt64) : Bool :=
  (m &&& (0x0F00000000000000 : UInt64)) != (0 : UInt64)

/-- Merge metadata words of two children (`.app f a`). -/
@[inline] def hMergeMetaBin (m1 m2 : UInt64) : UInt64 :=
  hPackMeta
    (hMaxU64 (hMetaBVarRaw m1) (hMetaBVarRaw m2))
    (hMaxU64 (hMetaFVarRaw m1) (hMetaFVarRaw m2))
    (hMaxU64 (hMetaMaxLPRaw m1) (hMetaMaxLPRaw m2))
    (hMetaHasLet m1 || hMetaHasLet m2)
    (hMetaHasLetProj m1 || hMetaHasLetProj m2)
    (hSat10 ((1 : UInt64) + hMetaSizeRaw m1 + hMetaSizeRaw m2))
    (hMetaHasBLP m1 || hMetaHasBLP m2)
    (hMetaHasLit m1 || hMetaHasLit m2)

/-- Merge metadata words for a binder (`ty`, `body`, `bm.pw`). -/
@[inline] def hMergeMetaBinder (mt mb : UInt64) (pwLP : UInt64) : UInt64 :=
  hPackMeta
    (hMaxU64 (hMetaBVarRaw mt) (hSatPred16 (hMetaBVarRaw mb)))
    (hMaxU64 (hMetaFVarRaw mt) (hMetaFVarRaw mb))
    (hMaxU64 (hMaxU64 (hMetaMaxLPRaw mt) (hMetaMaxLPRaw mb)) pwLP)
    (hMetaHasLet mt || hMetaHasLet mb)
    (hMetaHasLetProj mt || hMetaHasLetProj mb)
    (hSat10 ((1 : UInt64) + hMetaSizeRaw mt + hMetaSizeRaw mb))
    true
    (hMetaHasLit mt || hMetaHasLit mb)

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
@[inline] def hasFvar {md : Mode} (e : HExpr md) : Bool := !Nat.beq (fvarBound e) 0
@[inline] def looseBVarsBounded {md : Mode} (k : Nat) (e : HExpr md) : Bool :=
  match k with
  | 0 => Nat.beq (bvarBound e) 0
  | _ => Nat.ble (bvarBound e) k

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
  let k0 := fvarBound e
  if Nat.beq k0 0 then true else Nat.ble k0 k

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
      Nat.beq h₁.toNat h₂.toNat && binderMetaEqFO m₁ m₂ && hexprEqFO t₁ t₂ && hexprEqFO b₁ b₂
    | .bvar _ _ _ => false | .fvar _ _ _ _ => false | .sort _ _ _ => false
    | .const _ _ _ _ => false | .app _ _ _ _ => false | .forallE _ _ _ _ _ => false
    | .letE _ _ _ _ _ _ => false | .lit _ _ _ => false | .proj _ _ _ _ _ => false
  | .forallE h₁ _ t₁ b₁ m₁ =>
    match b with
    | .forallE h₂ _ t₂ b₂ m₂ =>
      Nat.beq h₁.toNat h₂.toNat && binderMetaEqFO m₁ m₂ && hexprEqFO t₁ t₂ && hexprEqFO b₁ b₂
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
  if Nat.ble (HExpr.bvarBound e) d then e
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
  if Nat.beq (HExpr.bvarBound e) 0 then e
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
  | 0 => if Nat.beq (HExpr.bvarBound e) 0 then e else hInst1Go0 v e
  | _ => if Nat.ble (HExpr.bvarBound e) d then e else hInst1Go v d e

/-- O(1)-guarded bulk instantiation for a closed replacement list `vs` at `d ≥ 1`. -/
def hInstListClosedGo {md : Mode} (vs : List (HExpr md)) (d : Nat) (e : HExpr md) : HExpr md :=
  if Nat.ble (HExpr.bvarBound e) d then e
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
  if Nat.beq (HExpr.bvarBound e) 0 then e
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
      if Nat.beq (HExpr.bvarBound e) 0 then e
      else match rest with
        | [] => hInst1Go0 v e
        | _ :: _ => hInstListClosedGo0 vs e
    | _ =>
      if Nat.ble (HExpr.bvarBound e) d then e
      else match rest with
        | [] => hInst1Go v d e
        | _ :: _ => hInstListClosedGo vs d e

/-- O(1)-bounded zero-allocation structural equality `ta == hInstListClosed e vs d`
(guarded by `!hShouldInternMeta e.metaW` i.e. `< 64` nodes so zero DAG blowup is possible;
explicit 10-constructor `HExpr` dispatch avoids wildcard join points in `IxCC`). -/
def hEqInstListClosedGo {md : Mode} (vs : List (HExpr md)) (d : Nat) (ta e : HExpr md) : Bool :=
  if Nat.ble (HExpr.bvarBound e) d then hexprEqFO ta e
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
    if Nat.ble (HExpr.bvarBound e) d then hexprEqFO ta e
    else if hShouldInternMeta e.metaW then false
    else hEqInstListClosedGo vs d ta e

/-- O(1)-guarded `abstract1` over `HExpr` with unchanged-child reuse. -/
def hAbstract1Go {md : Mode} (d k : Nat) (e : HExpr md) : HExpr md :=
  if Nat.ble (HExpr.fvarBound e) d then e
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
  if Nat.ble (HExpr.fvarBound e) d then e else hAbstract1Go d k e

/-- O(1)-guarded `abstractRange` over `HExpr` with unchanged-child reuse. -/
def hAbstractRangeGo {md : Mode} (d hi c : Nat) (e : HExpr md) : HExpr md :=
  if Nat.ble (HExpr.fvarBound e) d then e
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
  else if Nat.ble (HExpr.fvarBound e) d then e
  else if Nat.beq k 1 then hAbstract1Go d c e
  else hAbstractRangeGo d (d + k) c e

/-- O(1)-guarded level-parameter instantiation over `HExpr` with unchanged-child reuse. -/
def hInstLevelParamsGo {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) : HExpr md :=
  if Nat.beq (HExpr.maxLP e) 0 then e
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
  if Nat.beq (HExpr.maxLP e) 0 then true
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
  if Nat.beq (HExpr.fvarBound e) 0 then true
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => true
    | .fvar _ _ idx ty => Nat.ble (HExpr.fvarBound ty) idx && hFvarTypesWscoped ty
    | .app _ _ f a => hFvarTypesWscoped f && hFvarTypesWscoped a
    | .lam _ _ ty b _ => hFvarTypesWscoped ty && hFvarTypesWscoped b
    | .forallE _ _ ty b _ => hFvarTypesWscoped ty && hFvarTypesWscoped b
    | .letE _ _ ty v b _ => hFvarTypesWscoped ty && hFvarTypesWscoped v && hFvarTypesWscoped b
    | .proj _ _ _ _ sub => hFvarTypesWscoped sub

@[inline] def hWscoped {md : Mode} (d : Nat) (e : HExpr md) : Bool :=
  Nat.ble (HExpr.fvarBound e) d && hFvarTypesWscoped e

def hExprListWscoped {md : Mode} (d : Nat) : List (HExpr md) → Bool
  | [] => true
  | e :: rest => hWscoped d e && hExprListWscoped d rest

def hExprHasFvarLeaf {md : Mode} (idx : Nat) (ty : HExpr md) (e : HExpr md) : Bool :=
  if Nat.ble (HExpr.fvarBound e) idx then false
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
  if Nat.beq (HExpr.fvarBound e) 0 then true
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

/-! ## Pure-`Array` `.packed`-compatible fixed-size flat caches -/

/-- 4-way set-associative `HExpr → HExpr` cache with `.packed .w32` hash filter.
Persistent across declarations in a batch (sound by `CheckCache.Ok.weaken`);
zero `epochs` array, zero `lean_box_uint64` heap allocation, `.packed .w32` in `IxCC --nat-cells`. -/
structure ExprCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (HExpr md)
  vals   : Array (HExpr md)
  mask   : UInt32
  clock  : UInt32

namespace ExprCache

def empty {md : Mode} (pow2Cap : Nat := 8192) : ExprCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keys   := cfMkFillHExprA cap
    vals   := cfMkFillHExprB cap
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

@[inline] def get? {md : Mode} (c : ExprCache md) (e : HExpr md) : Option (HExpr md) :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := c.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then none
  else if h0 == h && hexprEqFO (c.keys.getD i0 HExpr.dummy) e then
    some (c.vals.getD i0 HExpr.dummy)
  else
    let i1 := base + 1
    let h1 := c.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then none
    else if h1 == h && hexprEqFO (c.keys.getD i1 HExpr.dummy) e then
      some (c.vals.getD i1 HExpr.dummy)
    else
      let i2 := base + 2
      let h2 := c.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then none
      else if h2 == h && hexprEqFO (c.keys.getD i2 HExpr.dummy) e then
        some (c.vals.getD i2 HExpr.dummy)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h && hexprEqFO (c.keys.getD i3 HExpr.dummy) e then
          some (c.vals.getD i3 HExpr.dummy)
        else none

@[inline] def set {md : Mode} (c : ExprCache md) (e v : HExpr md) : ExprCache md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  match c with
  | ⟨hs, ks, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) || (h0 == h && hexprEqFO (ks.getD i0 HExpr.dummy) e) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) || (h1 == h && hexprEqFO (ks.getD i1 HExpr.dummy) e) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) || (h2 == h && hexprEqFO (ks.getD i2 HExpr.dummy) e) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) || (h3 == h && hexprEqFO (ks.getD i3 HExpr.dummy) e) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e,
     vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

/-- Reset `ExprCache` once `clk` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : ExprCache md → ExprCache md
  | ⟨hs, ks, vs, m, clk⟩ =>
    if Nat.blt limit.toNat clk.toNat then empty (m.toNat + 1)
    else ⟨hs, ks, vs, m, clk⟩

end ExprCache

/-- Monomorphic hit result for `AnnotCache` and `SubstMemo` (zero `Option (Prod ...)` boxing). -/
inductive HSubstHit (md : Mode) where
  | miss
  | hit (val : HExpr md) (changed : Bool)

/-- 4-way set-associative `HExpr → (HExpr, changed : Bool)` cache for `annotateCached`.
Persistent across declarations in a batch (sound by `AnnotCache.Sound.weaken`);
zero `epochs` array, `.packed .w32` `hashes` + `.packed .w8` `flags`. -/
structure AnnotCache (md : Mode) where
  hashes : Array UInt32
  keys   : Array (HExpr md)
  vals   : Array (HExpr md)
  flags  : Array UInt8
  mask   : UInt32
  clock  : UInt32

namespace AnnotCache

def empty {md : Mode} (pow2Cap : Nat := 8192) : AnnotCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keys   := cfMkFillHExprA cap
    vals   := cfMkFillHExprB cap
    flags  := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

@[inline] def getHit {md : Mode} (c : AnnotCache md) (e : HExpr md) : HSubstHit md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := c.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then .miss
  else if h0 == h && hexprEqFO (c.keys.getD i0 HExpr.dummy) e then
    .hit (c.vals.getD i0 HExpr.dummy) (c.flags.getD i0 (0 : UInt8) != (0 : UInt8))
  else
    let i1 := base + 1
    let h1 := c.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then .miss
    else if h1 == h && hexprEqFO (c.keys.getD i1 HExpr.dummy) e then
      .hit (c.vals.getD i1 HExpr.dummy) (c.flags.getD i1 (0 : UInt8) != (0 : UInt8))
    else
      let i2 := base + 2
      let h2 := c.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then .miss
      else if h2 == h && hexprEqFO (c.keys.getD i2 HExpr.dummy) e then
        .hit (c.vals.getD i2 HExpr.dummy) (c.flags.getD i2 (0 : UInt8) != (0 : UInt8))
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h && hexprEqFO (c.keys.getD i3 HExpr.dummy) e then
          .hit (c.vals.getD i3 HExpr.dummy) (c.flags.getD i3 (0 : UInt8) != (0 : UInt8))
        else .miss

@[inline] def contains {md : Mode} (c : AnnotCache md) (e : HExpr md) : Bool :=
  match c.getHit e with
  | .hit _ _ => true
  | .miss => false

@[inline] def set {md : Mode} (c : AnnotCache md) (e v : HExpr md) (ch : Bool) : AnnotCache md :=
  let h := hNonZeroHash32 (e.hash ||| (0 : UInt64))
  let fl : UInt8 := if ch then (1 : UInt8) else (0 : UInt8)
  match c with
  | ⟨hs, ks, vs, fs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) || (h0 == h && hexprEqFO (ks.getD i0 HExpr.dummy) e) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) || (h1 == h && hexprEqFO (ks.getD i1 HExpr.dummy) e) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) || (h2 == h && hexprEqFO (ks.getD i2 HExpr.dummy) e) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) || (h3 == h && hexprEqFO (ks.getD i3 HExpr.dummy) e) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ks.setIfInBounds idx e,
     vs.setIfInBounds idx v, fs.setIfInBounds idx fl, m, clk + (1 : UInt32)⟩

/-- Reset `AnnotCache` once `clk` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : AnnotCache md → AnnotCache md
  | ⟨hs, ks, vs, fs, m, clk⟩ =>
    if Nat.blt limit.toNat clk.toNat then empty (m.toNat + 1)
    else ⟨hs, ks, vs, fs, m, clk⟩

end AnnotCache

/-- 4-way set-associative symmetric `(HExpr, HExpr) → UInt8` (`0=empty`, `1=false`, `2=true`) cache.
Persistent across declarations in a batch (sound by `DefEqCache.Sound.weaken`);
zero `epochs` array, `.packed .w32` `hashes` + `.packed .w8` `vals`. -/
structure DefEqCache (md : Mode) where
  hashes : Array UInt32
  keysA  : Array (HExpr md)
  keysB  : Array (HExpr md)
  vals   : Array UInt8
  mask   : UInt32
  clock  : UInt32

namespace DefEqCache

def empty {md : Mode} (pow2Cap : Nat := 16384) : DefEqCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32B cap (0 : UInt32)
    keysA  := cfMkFillHExprA cap
    keysB  := cfMkFillHExprB cap
    vals   := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

/-- Symmetric 4-way lookup returning `0` (miss), `1` (cached `false`), or `2` (cached `true`). -/
@[inline] def getRaw {md : Mode} (c : DefEqCache md) (a b : HExpr md) : UInt8 :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let ha32 := hNonZeroHash32 ha
  let hb32 := hNonZeroHash32 hb
  let swap := Nat.blt hb32.toNat ha32.toNat
  let h := hNonZeroHash32 (if swap then hMixHash hb ha else hMixHash ha hb)
  let qa := if swap then b else a
  let qb := if swap then a else b
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  let h0 := c.hashes.getD i0 (0 : UInt32)
  if h0 == (0 : UInt32) then (0 : UInt8)
  else if h0 == h &&
      hexprEqFO (c.keysA.getD i0 HExpr.dummy) qa && hexprEqFO (c.keysB.getD i0 HExpr.dummy) qb then
    c.vals.getD i0 (0 : UInt8)
  else
    let i1 := base + 1
    let h1 := c.hashes.getD i1 (0 : UInt32)
    if h1 == (0 : UInt32) then (0 : UInt8)
    else if h1 == h &&
        hexprEqFO (c.keysA.getD i1 HExpr.dummy) qa && hexprEqFO (c.keysB.getD i1 HExpr.dummy) qb then
      c.vals.getD i1 (0 : UInt8)
    else
      let i2 := base + 2
      let h2 := c.hashes.getD i2 (0 : UInt32)
      if h2 == (0 : UInt32) then (0 : UInt8)
      else if h2 == h &&
          hexprEqFO (c.keysA.getD i2 HExpr.dummy) qa && hexprEqFO (c.keysB.getD i2 HExpr.dummy) qb then
        c.vals.getD i2 (0 : UInt8)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h &&
            hexprEqFO (c.keysA.getD i3 HExpr.dummy) qa && hexprEqFO (c.keysB.getD i3 HExpr.dummy) qb then
          c.vals.getD i3 (0 : UInt8)
        else (0 : UInt8)

@[inline] def set {md : Mode} (c : DefEqCache md) (a b : HExpr md) (res : Bool) : DefEqCache md :=
  let ha := a.hash ||| (0 : UInt64)
  let hb := b.hash ||| (0 : UInt64)
  let ha32 := hNonZeroHash32 ha
  let hb32 := hNonZeroHash32 hb
  let swap := Nat.blt hb32.toNat ha32.toNat
  let h := hNonZeroHash32 (if swap then hMixHash hb ha else hMixHash ha hb)
  let qa := if swap then b else a
  let qb := if swap then a else b
  let v : UInt8 := if res then (2 : UInt8) else (1 : UInt8)
  match c with
  | ⟨hs, ka, kb, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) ||
          (h0 == h && hexprEqFO (ka.getD i0 HExpr.dummy) qa && hexprEqFO (kb.getD i0 HExpr.dummy) qb) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) ||
            (h1 == h && hexprEqFO (ka.getD i1 HExpr.dummy) qa && hexprEqFO (kb.getD i1 HExpr.dummy) qb) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) ||
              (h2 == h && hexprEqFO (ka.getD i2 HExpr.dummy) qa && hexprEqFO (kb.getD i2 HExpr.dummy) qb) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) ||
                (h3 == h && hexprEqFO (ka.getD i3 HExpr.dummy) qa && hexprEqFO (kb.getD i3 HExpr.dummy) qb) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx qa,
     kb.setIfInBounds idx qb, vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

/-- Reset `DefEqCache` once `clk` exceeds `limit`, releasing dead `HExpr` references. -/
@[inline] def maybeReset {md : Mode} (limit : UInt32) : DefEqCache md → DefEqCache md
  | ⟨hs, ka, kb, vs, m, clk⟩ =>
    if Nat.blt limit.toNat clk.toNat then empty (m.toNat + 1)
    else ⟨hs, ka, kb, vs, m, clk⟩

end DefEqCache

/-- 4-way set-associative `(Level, Level) → UInt8` (`0=empty`, `1=false`, `2=true`) cache.
Distinct 6-field arity with `Array Level` prevents `--anon` dedup with `DefEqCache`. -/
structure LvlEquivCache where
  hashes : Array UInt32
  keysA  : Array Level
  keysB  : Array Level
  vals   : Array UInt8
  mask   : UInt32
  clock  : UInt32

namespace LvlEquivCache

def empty (pow2Cap : Nat := 2048) : LvlEquivCache :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysA  := cfMkFillLevel cap
    keysB  := cfMkFillLevel cap
    vals   := cfMkFillU8 cap (0 : UInt8)
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

@[inline] def getRaw (c : LvlEquivCache) (u v : Level) : UInt8 :=
  let h := hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  if c.hashes.getD i0 (0 : UInt32) == h &&
      levelEqFO (c.keysA.getD i0 .zero) u && levelEqFO (c.keysB.getD i0 .zero) v then
    c.vals.getD i0 (0 : UInt8)
  else
    let i1 := base + 1
    if c.hashes.getD i1 (0 : UInt32) == h &&
        levelEqFO (c.keysA.getD i1 .zero) u && levelEqFO (c.keysB.getD i1 .zero) v then
      c.vals.getD i1 (0 : UInt8)
    else
      let i2 := base + 2
      if c.hashes.getD i2 (0 : UInt32) == h &&
          levelEqFO (c.keysA.getD i2 .zero) u && levelEqFO (c.keysB.getD i2 .zero) v then
        c.vals.getD i2 (0 : UInt8)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h &&
            levelEqFO (c.keysA.getD i3 .zero) u && levelEqFO (c.keysB.getD i3 .zero) v then
          c.vals.getD i3 (0 : UInt8)
        else (0 : UInt8)

@[inline] def set (c : LvlEquivCache) (u v : Level) (res : Bool) : LvlEquivCache :=
  let h := hNonZeroHash32 (hMixHash (hHashLevel u) (hHashLevel v))
  let bv : UInt8 := if res then (2 : UInt8) else (1 : UInt8)
  match c with
  | ⟨hs, ka, kb, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) ||
          (h0 == h && levelEqFO (ka.getD i0 .zero) u && levelEqFO (kb.getD i0 .zero) v) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) ||
            (h1 == h && levelEqFO (ka.getD i1 .zero) u && levelEqFO (kb.getD i1 .zero) v) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) ||
              (h2 == h && levelEqFO (ka.getD i2 .zero) u && levelEqFO (kb.getD i2 .zero) v) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) ||
                (h3 == h && levelEqFO (ka.getD i3 .zero) u && levelEqFO (kb.getD i3 .zero) v) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), ka.setIfInBounds idx u, kb.setIfInBounds idx v,
     vs.setIfInBounds idx bv, m, clk + (1 : UInt32)⟩

end LvlEquivCache

/-- 4-way set-associative `(Key md, List Level) → HExpr md` cache for universe-polymorphic
constant types and definition values. -/
structure ConstInstCache (md : Mode) where
  hashes : Array UInt32
  keysK  : Array (Key md)
  keysU  : Array (List Level)
  vals   : Array (HExpr md)
  mask   : UInt32
  clock  : UInt32

namespace ConstInstCache

def empty {md : Mode} (pow2Cap : Nat := 4096) : ConstInstCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysK  := cfMkFillKey cap
    keysU  := cfMkFillLevelList cap
    vals   := cfMkFillHExpr cap
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

@[inline] def get? {md : Mode} (c : ConstInstCache md) (k : Key md) (us : List Level) :
    Option (HExpr md) :=
  let h := hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  if c.hashes.getD i0 (0 : UInt32) == h &&
      keyEqArr (c.keysK.getD i0 (.role .nat)) k && levelListEqFO (c.keysU.getD i0 []) us then
    some (c.vals.getD i0 HExpr.dummy)
  else
    let i1 := base + 1
    if c.hashes.getD i1 (0 : UInt32) == h &&
        keyEqArr (c.keysK.getD i1 (.role .nat)) k && levelListEqFO (c.keysU.getD i1 []) us then
      some (c.vals.getD i1 HExpr.dummy)
    else
      let i2 := base + 2
      if c.hashes.getD i2 (0 : UInt32) == h &&
          keyEqArr (c.keysK.getD i2 (.role .nat)) k && levelListEqFO (c.keysU.getD i2 []) us then
        some (c.vals.getD i2 HExpr.dummy)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h &&
            keyEqArr (c.keysK.getD i3 (.role .nat)) k && levelListEqFO (c.keysU.getD i3 []) us then
          some (c.vals.getD i3 HExpr.dummy)
        else none

@[inline] def set {md : Mode} (c : ConstInstCache md) (k : Key md) (us : List Level)
    (v : HExpr md) : ConstInstCache md :=
  let h := hNonZeroHash32 (hMixHash (hHashKey k) (hHashLevelList us))
  match c with
  | ⟨hs, kk, ku, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) ||
          (h0 == h && keyEqArr (kk.getD i0 (.role .nat)) k && levelListEqFO (ku.getD i0 []) us) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) ||
            (h1 == h && keyEqArr (kk.getD i1 (.role .nat)) k && levelListEqFO (ku.getD i1 []) us) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) ||
              (h2 == h && keyEqArr (kk.getD i2 (.role .nat)) k && levelListEqFO (ku.getD i2 []) us) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) ||
                (h3 == h && keyEqArr (kk.getD i3 (.role .nat)) k && levelListEqFO (ku.getD i3 []) us) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kk.setIfInBounds idx k, ku.setIfInBounds idx us,
     vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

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

/-- Advance epoch in O(1) (shrinks back to `8,192` after a giant walk; resets `epochs` on 32-bit wrap). -/
@[inline] def bump {md : Mode} : SubstMemo md → SubstMemo md
  | ⟨eps, hs, offs, ks, vs, ep, m, _⟩ =>
    if Nat.blt 8191 m.toNat then
      { epochs := cfMkFillU32A 8192 (0 : UInt32)
        hashes := cfMkFillU32B 8192 (0 : UInt32)
        offsets := cfMkFillU32C 8192 (0 : UInt32)
        keys := cfMkFillHExprA 8192
        vals := cfMkFillHExprB 8192
        curEpoch := (1 : UInt32)
        mask := (8191 : UInt32)
        live := (0 : UInt32) }
    else
      let ep' := ep + (1 : UInt32)
      if ep' == (0 : UInt32) then
        ⟨cfMkFillU32A (m.toNat + 1) (0 : UInt32), hs, offs, ks, vs, (1 : UInt32), m, (0 : UInt32)⟩
      else ⟨eps, hs, offs, ks, vs, ep', m, (0 : UInt32)⟩

def probeGetLoop {md : Mode} (eps hs offs : Array UInt32)
    (ks vs : Array (HExpr md)) (ep m h d32 : UInt32) (e : HExpr md) :
    Nat → UInt32 → Option (HExpr md)
  | 0, _ => none
  | fuel + 1, slot =>
    let idx := slot.toNat
    if eps.getD idx (0 : UInt32) != ep then none
    else if hs.getD idx (0 : UInt32) == h &&
        (offs.getD idx (0 : UInt32) >>> (1 : UInt32)) == d32 &&
        hexprEqFO (ks.getD idx HExpr.dummy) e then
      some (vs.getD idx HExpr.dummy)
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
        .hit (vs.getD idx HExpr.dummy) ((ow &&& (1 : UInt32)) != (0 : UInt32))
      else probeGetHitLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)
    else probeGetHitLoop eps hs offs ks vs ep m h d32 e fuel ((slot + (1 : UInt32)) &&& m)

def get? {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat) : Option (HExpr md) :=
  if Nat.blt d 1073741824 then
    let d32 := UInt32.ofNat d
    let h := hNonZeroHash32 (hMixHash (HExpr.hash e) d32.toUInt64)
    let slot := h &&& sm.mask
    probeGetLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 16 slot
  else none

def getHit {md : Mode} (sm : SubstMemo md) (e : HExpr md) (d : Nat) : HSubstHit md :=
  if Nat.blt d 1073741824 then
    let d32 := UInt32.ofNat d
    let h := hNonZeroHash32 (hMixHash (HExpr.hash e) d32.toUInt64)
    let slot := h &&& sm.mask
    probeGetHitLoop sm.epochs sm.hashes sm.offsets sm.keys sm.vals sm.curEpoch sm.mask h d32 e 16 slot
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
    let idx := probeEmptySlot eps ep m startSlot.toNat 16 startSlot
    ⟨eps.setIfInBounds idx ep, hs.setIfInBounds idx (h ||| (0 : UInt32)),
     offs.setIfInBounds idx (ow ||| (0 : UInt32)), ks.setIfInBounds idx k,
     vs.setIfInBounds idx v, ep, m, lv + (1 : UInt32)⟩

def rehashLoop {md : Mode} (oldEps oldHs oldOffs : Array UInt32)
    (oldKs oldVs : Array (HExpr md)) (ep : UInt32) :
    Nat → Nat → SubstMemo md → SubstMemo md
  | 0, _, dst => dst
  | fuel + 1, i, dst =>
    if oldEps.getD i (0 : UInt32) == ep then
      let dst1 := rehashPut dst (oldHs.getD i (0 : UInt32)) (oldOffs.getD i (0 : UInt32))
        (oldKs.getD i HExpr.dummy) (oldVs.getD i HExpr.dummy)
      rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1) dst1
    else
      rehashLoop oldEps oldHs oldOffs oldKs oldVs ep fuel (i + 1) dst

/-- Destructuring linear-RC 16-probe insert with packed `changed` bit and live-preserving doubling. -/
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
        let idx := probeEmptySlot eps ep m startSlot.toNat 16 startSlot
        ⟨eps.setIfInBounds idx ep, hs.setIfInBounds idx (h ||| (0 : UInt32)),
         offs.setIfInBounds idx (ow ||| (0 : UInt32)), ks.setIfInBounds idx e,
         vs.setIfInBounds idx v, ep, m, lv + (1 : UInt32)⟩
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

/-- Persistent cross-declaration intern table: `bump` is a no-op (retains warm sharing). -/
@[inline] def bump {md : Mode} (ic : InternCache md) : InternCache md := ic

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
Doubles + rehashes live entries once bucket overflows reach `cap / 32` (capped at `524,288`
slots) so 99%+ of slices stay L3-friendly while giant-DAG Mathlib declarations avoid
thrashing without unbounded RSS growth. -/
def insertClock {md : Mode} (ic : InternCache md) (base : Nat) (h : UInt32)
    (res : HExpr md) : HInternRes md :=
  match ic with
  | ⟨hs, vs, m, clk⟩ =>
    let cap := m.toNat + 1
    if Nat.ble cap (clk.toNat * 32) && Nat.blt cap 524288 then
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
  if Nat.ble (HExpr.bvarBound e) d then ⟨e, false, sm, ic⟩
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
  if Nat.ble (HExpr.bvarBound e) d then ⟨e, false, sm, ic⟩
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
  if Nat.ble (HExpr.fvarBound e) d then ⟨e, false, sm, ic⟩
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
  if Nat.ble (HExpr.fvarBound e) d then ⟨e, false, sm, ic⟩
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
  if Nat.beq (HExpr.maxLP e) 0 then ⟨e, false, sm, ic⟩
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

/-- 4-way set-associative `(recKey, ctorKey, List Level) → HExpr md` cache for
level-instantiated recursor rule RHSs (avoids re-running `instLevelParamsC` on every ι step). -/
structure RuleBodyCache (md : Mode) where
  hashes : Array UInt32
  keysR  : Array (Key md)
  keysC  : Array (Key md)
  keysU  : Array (List Level)
  vals   : Array (HExpr md)
  mask   : UInt32
  clock  : UInt32

namespace RuleBodyCache

def empty {md : Mode} (pow2Cap : Nat := 4096) : RuleBodyCache md :=
  let cap := if Nat.blt pow2Cap 16 then 16 else pow2Cap
  { hashes := cfMkFillU32 cap (0 : UInt32)
    keysR  := cfMkFillKey cap
    keysC  := cfMkFillKey cap
    keysU  := cfMkFillLevelList cap
    vals   := cfMkFillHExpr cap
    mask   := UInt32.ofNat (cap - 1)
    clock  := (0 : UInt32) }

@[inline] def get? {md : Mode} (c : RuleBodyCache md) (rk ck : Key md) (us : List Level) :
    Option (HExpr md) :=
  let h := hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us))
  let base := ((h &&& c.mask) &&& (0xfffffffc : UInt32)).toNat
  let i0 := base
  if c.hashes.getD i0 (0 : UInt32) == h &&
      keyEqArr (c.keysR.getD i0 (.role .nat)) rk &&
      keyEqArr (c.keysC.getD i0 (.role .nat)) ck &&
      levelListEqFO (c.keysU.getD i0 []) us then
    some (c.vals.getD i0 HExpr.dummy)
  else
    let i1 := base + 1
    if c.hashes.getD i1 (0 : UInt32) == h &&
        keyEqArr (c.keysR.getD i1 (.role .nat)) rk &&
        keyEqArr (c.keysC.getD i1 (.role .nat)) ck &&
        levelListEqFO (c.keysU.getD i1 []) us then
      some (c.vals.getD i1 HExpr.dummy)
    else
      let i2 := base + 2
      if c.hashes.getD i2 (0 : UInt32) == h &&
          keyEqArr (c.keysR.getD i2 (.role .nat)) rk &&
          keyEqArr (c.keysC.getD i2 (.role .nat)) ck &&
          levelListEqFO (c.keysU.getD i2 []) us then
        some (c.vals.getD i2 HExpr.dummy)
      else
        let i3 := base + 3
        if c.hashes.getD i3 (0 : UInt32) == h &&
            keyEqArr (c.keysR.getD i3 (.role .nat)) rk &&
            keyEqArr (c.keysC.getD i3 (.role .nat)) ck &&
            levelListEqFO (c.keysU.getD i3 []) us then
          some (c.vals.getD i3 HExpr.dummy)
        else none

@[inline] def set {md : Mode} (c : RuleBodyCache md) (rk ck : Key md) (us : List Level)
    (v : HExpr md) : RuleBodyCache md :=
  let h := hNonZeroHash32 (hMixHash (hMixHash (hHashKey rk) (hHashKey ck)) (hHashLevelList us))
  match c with
  | ⟨hs, kr, kc, ku, vs, m, clk⟩ =>
    let base := ((h &&& m) &&& (0xfffffffc : UInt32)).toNat
    let i0 := base
    let h0 := hs.getD i0 (0 : UInt32)
    let idx :=
      if h0 == (0 : UInt32) ||
          (h0 == h && keyEqArr (kr.getD i0 (.role .nat)) rk &&
           keyEqArr (kc.getD i0 (.role .nat)) ck && levelListEqFO (ku.getD i0 []) us) then i0
      else
        let i1 := base + 1
        let h1 := hs.getD i1 (0 : UInt32)
        if h1 == (0 : UInt32) ||
            (h1 == h && keyEqArr (kr.getD i1 (.role .nat)) rk &&
             keyEqArr (kc.getD i1 (.role .nat)) ck && levelListEqFO (ku.getD i1 []) us) then i1
        else
          let i2 := base + 2
          let h2 := hs.getD i2 (0 : UInt32)
          if h2 == (0 : UInt32) ||
              (h2 == h && keyEqArr (kr.getD i2 (.role .nat)) rk &&
               keyEqArr (kc.getD i2 (.role .nat)) ck && levelListEqFO (ku.getD i2 []) us) then i2
          else
            let i3 := base + 3
            let h3 := hs.getD i3 (0 : UInt32)
            if h3 == (0 : UInt32) ||
                (h3 == h && keyEqArr (kr.getD i3 (.role .nat)) rk &&
                 keyEqArr (kc.getD i3 (.role .nat)) ck && levelListEqFO (ku.getD i3 []) us) then i3
            else base + (clk &&& (3 : UInt32)).toNat
    ⟨hs.setIfInBounds idx (h ||| (0 : UInt32)), kr.setIfInBounds idx rk, kc.setIfInBounds idx ck,
     ku.setIfInBounds idx us, vs.setIfInBounds idx v, m, clk + (1 : UInt32)⟩

end RuleBodyCache

/-- Per-worker thread-local cache bundle kept warm across declarations in a batch.
Zero `Std.HashMap`, zero `String`, zero `USize`, 100% `.packed`-compatible. -/
structure CheckCache (md : Mode) where
  whnfCoreC : ExprCache md
  whnfC     : ExprCache md
  inferC    : ExprCache md
  inferIOC  : ExprCache md
  annotC    : AnnotCache md
  defeqC    : DefEqCache md
  lvlEquivC : LvlEquivCache
  constTyC  : ConstInstCache md
  constValC : ConstInstCache md
  ruleBodyC : RuleBodyCache md
  substM    : SubstMemo md
  internC   : InternCache md

/-- Monomorphic result of a `CheckCache`-threaded substitution walk (zero error branch!). -/
structure HSubstCacheRes (md : Mode) where
  val   : HExpr md
  cache : CheckCache md

namespace CheckCache

def empty {md : Mode} (whnfCap : Nat := 16384) (inferCap : Nat := 32768)
    (defeqCap : Nat := 32768) (constCap : Nat := 8192) : CheckCache md :=
  { whnfCoreC := ExprCache.empty whnfCap
    whnfC     := ExprCache.empty whnfCap
    inferC    := ExprCache.empty inferCap
    inferIOC  := ExprCache.empty (if Nat.blt inferCap 32 then inferCap else inferCap / 4)
    annotC    := AnnotCache.empty (if Nat.blt inferCap 32 then inferCap else inferCap / 2)
    defeqC    := DefEqCache.empty defeqCap
    lvlEquivC := LvlEquivCache.empty 2048
    constTyC  := ConstInstCache.empty constCap
    constValC := ConstInstCache.empty (if Nat.blt constCap 32 then constCap else constCap / 2)
    ruleBodyC := RuleBodyCache.empty (if Nat.blt constCap 32 then constCap else constCap / 4)
    substM    := SubstMemo.empty (if Nat.blt inferCap 32 then inferCap else 8192)
    internC   := InternCache.empty
      (if Nat.blt inferCap 512 then inferCap
       else if Nat.blt inferCap 4096 then 4096
       else 16384) }

/-- Destructuring linear-RC cache updaters (drop outer `CheckCache` box BEFORE
mutating inner `Array`s so `lean_array_fset` mutates in-place with RC=1, zero copy!). -/
def setWhnfCore {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc.set e v, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setWhnf {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wf.set e v, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setInfer {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wf, inf.set e v, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setInferIO {md : Mode} : CheckCache md → HExpr md → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v =>
    ⟨wc, wf, inf, iio.set e v, ann, deq, lvl, cty, cval, rb, sm, ic⟩

def setAnnot {md : Mode} : CheckCache md → HExpr md → HExpr md → Bool → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, e, v, ch =>
    ⟨wc, wf, inf, iio, ann.set e v ch, deq, lvl, cty, cval, rb, sm, ic⟩

def setDefeq {md : Mode} : CheckCache md → HExpr md → HExpr md → Bool → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, a, b, r =>
    ⟨wc, wf, inf, iio, ann, deq.set a b r, lvl, cty, cval, rb, sm, ic⟩

def setLvlEquiv {md : Mode} : CheckCache md → Level → Level → Bool → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, u, v, r =>
    ⟨wc, wf, inf, iio, ann, deq, lvl.set u v r, cty, cval, rb, sm, ic⟩

def setConstTy {md : Mode} : CheckCache md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, k, us, ty =>
    ⟨wc, wf, inf, iio, ann, deq, lvl, cty.set k us ty, cval, rb, sm, ic⟩

def setConstVal {md : Mode} : CheckCache md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, k, us, v =>
    ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval.set k us v, rb, sm, ic⟩

def setRuleBody {md : Mode} : CheckCache md → Key md → Key md → List Level → HExpr md → CheckCache md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, rk, ck, us, v =>
    ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb.set rk ck us v, sm, ic⟩

@[inline] def bumpIntern {md : Mode} (c : CheckCache md) : CheckCache md := c

@[inline] def internAppC {md : Mode} : CheckCache md → HExpr md → HExpr md → HSubstCacheRes md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, f, a =>
    match ic.internApp f a with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internLamC {md : Mode} :
    CheckCache md → HExpr md → HExpr md → BinderMeta → HSubstCacheRes md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, ty, b, bm =>
    match ic.internLam ty b bm with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internForallEC {md : Mode} :
    CheckCache md → HExpr md → HExpr md → BinderMeta → HSubstCacheRes md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, ty, b, bm =>
    match ic.internForallE ty b bm with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internProjC {md : Mode} :
    CheckCache md → Key md → Nat → HExpr md → HSubstCacheRes md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, s, i, sub =>
    match ic.internProj s i sub with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def internFVarC {md : Mode} :
    CheckCache md → Nat → HExpr md → HSubstCacheRes md
  | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩, idx, ty =>
    match ic.internFVar idx ty with
    | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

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
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNGo f args ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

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
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNArrRevGo f argsRev argsRev.size ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

@[inline] def mkAppNArrRevDropC {md : Mode} (f : HExpr md) (argsRev : Array (HExpr md))
    (need : Nat) (c : CheckCache md) : HSubstCacheRes md :=
  let rem := argsRev.size - need
  if Nat.beq rem 0 then ⟨f, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match mkAppNArrRevGo f argsRev rem ic with
      | ⟨v, ic'⟩ => ⟨v, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic'⟩⟩

/-- Small-term O(1)-indexed array substitution (`fvs` stored outermost-first, i.e. reverse of `subsRev`). -/
def hInstArrClosedGo {md : Mode} (fvs : Array (HExpr md)) (d : Nat) (e : HExpr md) : HExpr md :=
  if Nat.ble (HExpr.bvarBound e) d then e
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
  if Nat.ble (HExpr.bvarBound e) d then ⟨e, false, sm, ic⟩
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
  if Nat.ble (HExpr.bvarBound e) d then ⟨e, c⟩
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
      | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hInst1MemoGo v d e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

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
    if Nat.ble (HExpr.bvarBound e) d then ⟨e, c⟩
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
        | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
          match rest with
          | [] =>
            match hInst1MemoGo v d e sm.bump ic with
            | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩
          | _ :: _ =>
            if hListLongerThan 16 rest then
              let fvs := vs.reverse.toArray
              match hInstArrClosedMemoGo fvs d e sm.bump ic with
              | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩
            else
              match hInstListClosedMemoGo vs d e sm.bump ic with
              | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded O(1)-array substitution for binder telescopes & spines
(`fvs` stored outermost-first, semantics identical to `instListClosedC e fvs.toList.reverse d`). -/
@[inline] def instArrRevC {md : Mode} (e : HExpr md) (fvs : Array (HExpr md)) (d : Nat)
    (c : CheckCache md) : HSubstCacheRes md :=
  if Nat.beq fvs.size 0 || Nat.ble (HExpr.bvarBound e) d then ⟨e, c⟩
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
      | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hInstArrClosedMemoGo fvs d e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hAbstract1`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def abstract1C {md : Mode} (e : HExpr md) (d k : Nat) (c : CheckCache md) :
    HSubstCacheRes md :=
  if Nat.ble (HExpr.fvarBound e) d then ⟨e, c⟩
  else if hIsSmallMeta e.metaW then ⟨hAbstract1Go d k e, c⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨e, c⟩
    | .fvar _ _ idx _ => if Nat.beq idx d then ⟨HExpr.mkBVar k, c⟩ else ⟨e, c⟩
    | _ =>
      match c with
      | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hAbstract1MemoGo d k e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hAbstractRange`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def abstractRangeC {md : Mode} (e : HExpr md) (d k ch : Nat) (c : CheckCache md) :
    HSubstCacheRes md :=
  if Nat.beq k 0 then ⟨e, c⟩
  else if Nat.ble (HExpr.fvarBound e) d then ⟨e, c⟩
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
      | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
        match hAbstractRangeMemoGo d (d + k) ch e sm.bump ic with
        | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

/-- Linear-RC `CheckCache`-threaded hash-consing DAG-memoized `hInstLevelParams`
(fast-paths small `< 16`-node terms with zero `SubstMemo.bump`!). -/
@[inline] def instLevelParamsC {md : Mode} (ks : List LevelParam) (us : List Level)
    (e : HExpr md) (c : CheckCache md) : HSubstCacheRes md :=
  match ks with
  | [] => ⟨e, c⟩
  | _ :: _ =>
    if Nat.beq (HExpr.maxLP e) 0 then ⟨e, c⟩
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
        | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
          match hInstLevelParamsMemoGo ks us e sm.bump ic with
          | ⟨val, _, sm', ic'⟩ => ⟨val, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic'⟩⟩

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
  if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
  else
    match e with
    | .bvar _ _ _ | .sort _ _ _ | .const _ _ _ _ | .lit _ _ _ => ⟨true, sm⟩
    | .fvar _ _ idx ty =>
      match sm.getHit e tag with
      | .hit _ _ => ⟨true, sm⟩
      | .miss =>
        if !Nat.ble (HExpr.fvarBound ty) idx then ⟨false, sm⟩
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
  if Nat.beq (HExpr.fvarBound e) 0 then ⟨acc, sm⟩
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
  if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, sm⟩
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
  | e :: rest => Nat.beq (HExpr.fvarBound e) 0 && hExprListAllFvarClosed rest

def hFvarTypesWscopedListMemoGo {md : Mode} (d : Nat) :
    List (HExpr md) → SubstMemo md → HBoolMemoRes md
  | [], sm => ⟨true, sm⟩
  | e :: rest, sm =>
    if !Nat.ble (HExpr.fvarBound e) d then ⟨false, sm⟩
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
  if !Nat.ble (HExpr.fvarBound e) d then ⟨false, c⟩
  else if Nat.beq (HExpr.fvarBound e) 0 then ⟨true, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hFvarTypesWscopedMemoGo 0 e sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

/-- O(DAG size) linear-RC `CheckCache`-threaded `hExprListWscoped`. -/
@[inline] def hExprListWscopedC {md : Mode} (d : Nat) (es : List (HExpr md)) (c : CheckCache md) :
    HBoolCacheRes md :=
  if hExprListAllFvarClosed es then ⟨true, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hFvarTypesWscopedListMemoGo d es sm.bump with
      | ⟨ok, sm'⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm', ic⟩⟩

/-- O(|DAG(target)| + |DAG(es)|) linear-RC `CheckCache`-threaded `hExprListFvarLeavesSub`. -/
@[inline] def hExprListFvarLeavesSubC {md : Mode} (target : HExpr md) (es : List (HExpr md))
    (c : CheckCache md) : HBoolCacheRes md :=
  if hExprListAllFvarClosed es then ⟨true, c⟩
  else if Nat.beq (HExpr.fvarBound target) 0 then ⟨false, c⟩
  else
    match c with
    | ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm, ic⟩ =>
      match hCollectFvarLeavesMemoGo 0 target [] sm.bump with
      | ⟨leaves, sm1⟩ =>
        match hCheckFvarLeavesListMemoGo leaves es sm1.bump with
        | ⟨ok, sm2⟩ => ⟨ok, ⟨wc, wf, inf, iio, ann, deq, lvl, cty, cval, rb, sm2, ic⟩⟩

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

inductive HConstInfo (md : Mode) where
  | axiomInfo (val : HConstantVal md)
  | defnInfo  (val : HConstantVal md) (value : HExpr md) (hint : ReducibilityHint)
  | thmInfo   (val : HConstantVal md) (value : HExpr md)
  | indInfo   (val : HConstantVal md) (caps : IndCaps md)
  | ctorInfo  (val : HConstantVal md) (numParams numFields : Nat)
  | recInfo   (val : HConstantVal md) (majorIdx ruleParams : Nat) (rules : List (HRecRule md))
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
  | .ctorInfo cv _ _ | .recInfo cv _ _ _ => cv.name
  | .projInfo tbl => projTableName tbl.structName

def HConstInfo.toConstantVal {md : Mode} : HConstInfo md → HConstantVal md
  | .axiomInfo cv | .defnInfo cv _ _ | .thmInfo cv _ | .indInfo cv _
  | .ctorInfo cv _ _ | .recInfo cv _ _ _ => cv
  | .projInfo tbl => ⟨projTableName tbl.structName, tbl.levelParams, HExpr.mkSort (.succ .zero)⟩

def HConstInfo.isTowerEntry {md : Mode} : HConstInfo md → Bool
  | .projInfo _ => true | _ => false

def HConstInfo.toConstInfo {md : Mode} : HConstInfo md → ConstantInfo md
  | .axiomInfo cv => .axiomInfo cv.toConstantVal
  | .defnInfo cv v h => .defnInfo cv.toConstantVal v.toExpr h
  | .thmInfo cv v => .thmInfo cv.toConstantVal v.toExpr
  | .indInfo cv caps => .indInfo cv.toConstantVal caps
  | .ctorInfo cv nP nF => .ctorInfo cv.toConstantVal nP nF
  | .recInfo cv mI rP rs => .recInfo cv.toConstantVal mI rP (HRecRule.toList rs)
  | .projInfo tbl => .projInfo tbl.toProjTable

def HConstInfo.ofConstInfo {md : Mode} : ConstantInfo md → HConstInfo md
  | .axiomInfo cv => .axiomInfo (HConstantVal.ofConstantVal cv)
  | .defnInfo cv v h => .defnInfo (HConstantVal.ofConstantVal cv) (HExpr.ofExpr v) h
  | .thmInfo cv v => .thmInfo (HConstantVal.ofConstantVal cv) (HExpr.ofExpr v)
  | .indInfo cv caps => .indInfo (HConstantVal.ofConstantVal cv) caps
  | .ctorInfo cv nP nF => .ctorInfo (HConstantVal.ofConstantVal cv) nP nF
  | .recInfo cv mI rP rs => .recInfo (HConstantVal.ofConstantVal cv) mI rP (HRecRule.ofList rs)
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

@[inline] def find? {md : Mode} (t : KeyTable md) (k : Key md) : Option (HConstInfo md) :=
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeGetValLoop t.hashes t.keys t.vals t.mask h k t.cap.toNat idx

@[inline] def hasWithin {md : Mode} (t : KeyTable md) (limit : Nat) (k : Key md) : Bool :=
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeHasLoop t.hashes t.slots t.keys t.mask h limit k t.cap.toNat idx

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
  let h := hNonZeroHash32 (hHashKey k)
  let idx := h &&& t.mask
  probeInternLoop t.hashes t.keys t.mask h k t.cap.toNat idx

end KeyTable

/-- Immortal read-only Phase-A environment bundle for `CachedFinal`:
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
  | some (.ctorInfo cv _ _) => cv.levelParams.isEmpty && hIsConstNil natName cv.type
  | _ => false

def hNatSuccOk {md : Mode} : Option (HConstInfo md) → Bool
  | some (.ctorInfo cv _ _) =>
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
    | some (.recInfo _ mI rP [r]) => Nat.beq mI rP && Nat.beq r.nfields 0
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

end Ix.Kernel
