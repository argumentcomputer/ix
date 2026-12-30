module

public import IxCK.Kernel.Rules.PrimEqn
public import IxCK.Kernel.Env.Indexed

@[expose] public section

/-!
# Pure first-order non-`Nat` primitive operations and classification (`PrimOps`)

Provides total, closure-free, first-order Lean implementations for all 19
non-`Nat` native kernel operations across:
* Family 6 (`Int`, 10 ops): canonical signed-magnitude `SignedNat` arithmetic
  matching `KernelPrim::int_*`;
* Family 3 (`BitVec`, 2 ops): `primBitVecToNat`, `primBitVecUlt` matching
  `KernelPrim::bitvec_*`;
* Family 2 (`String`/`Char`, 7 ops): UTF-8 byte-list primitives matching
  `KernelPrim::bytestream_*` / `KernelPrim::utf8_*`, plus `primCharUtf8Size`
  and `primBytesIsEmpty`.

Every arithmetic / bitwise / UTF-8 helper is pure stdlib logic (zero `IxCK`
typing rules inside) so `Schedule.lean` can dynamically link each helper to its
verified `KernelPrim` chip via `@[circuit_intrinsic "ixvm.prim.*"]`.

Correctness against Lean's `Int`, `BitVec`, `String`, and `Char` semantics is
proved in `IxCK/Kernel/Verify/PrimOps.lean`.
-/

namespace Ix.Kernel

/-! ## Canonical signed-magnitude integer representation (`SignedNat`) -/

/-- Canonical signed-magnitude integer `(neg, mag)` matching `KernelPrim`'s
`(sign : Field, mag : Lists::List<UInt64::U64>)` ABI (width 2, unboxed `Prod2Desc`):
`mag = 0 → neg = false`; positive `n` is `(false, n)`; negative `-n` (`n > 0`)
is `(true, n)`. -/
structure SignedNat where
  neg : Bool
  mag : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Normalize `(neg, mag)` so zero always carries `neg = false`. -/
@[inline] def SignedNat.norm (neg : Bool) (mag : Nat) : SignedNat :=
  if Nat.beq mag 0 then ⟨false, 0⟩ else ⟨neg, mag⟩

/-- Interpret a `SignedNat` as a Lean `Int`. -/
def SignedNat.toInt (s : SignedNat) : Int :=
  if s.mag = 0 then 0 else if s.neg then -(Int.ofNat s.mag) else Int.ofNat s.mag

/-- Encode a Lean `Int` as a normalized `SignedNat`. -/
def SignedNat.ofInt : Int → SignedNat
  | .ofNat n => ⟨false, n⟩
  | .negSucc k => ⟨true, k + 1⟩

/-- Convert a `SignedNat` to its canonical kernel expression `Int.ofNat n` or
`Int.negSucc (n - 1)`. -/
def mkIntExpr (s : SignedNat) : Expr md :=
  if Nat.beq s.mag 0 then
    .app (.const intOfNatName []) (.lit (.natVal 0))
  else if s.neg then
    .app (.const intNegSuccName []) (.lit (.natVal (s.mag - 1)))
  else
    .app (.const intOfNatName []) (.lit (.natVal s.mag))

/-! ## Pure first-order `Int` primitives (10 ops, targets of `ixvm.prim.int_*`) -/

/-- Signed negation (`ixvm.prim.int_neg`). -/
def primIntNeg (a : SignedNat) : SignedNat :=
  SignedNat.norm (!a.neg) a.mag

/-- Absolute value (`ixvm.prim.int_nat_abs`). -/
def primIntNatAbs (a : SignedNat) : Nat :=
  a.mag

/-- Signed addition (`ixvm.prim.int_add`). -/
def primIntAdd (a b : SignedNat) : SignedNat :=
  let sa := if Nat.beq a.mag 0 then false else a.neg
  let sb := if Nat.beq b.mag 0 then false else b.neg
  if boolEqFO sa sb then
    SignedNat.norm sa (a.mag + b.mag)
  else if Nat.ble a.mag b.mag then
    SignedNat.norm sb (b.mag - a.mag)
  else
    SignedNat.norm sa (a.mag - b.mag)

/-- Signed subtraction (`ixvm.prim.int_sub`). -/
def primIntSub (a b : SignedNat) : SignedNat :=
  primIntAdd a (primIntNeg b)

/-- Signed multiplication (`ixvm.prim.int_mul`). -/
def primIntMul (a b : SignedNat) : SignedNat :=
  let sa := if Nat.beq a.mag 0 then false else a.neg
  let sb := if Nat.beq b.mag 0 then false else b.neg
  SignedNat.norm (!boolEqFO sa sb) (a.mag * b.mag)

/-- Euclidean integer division (`ixvm.prim.int_ediv`). -/
def primIntEdiv (a b : SignedNat) : SignedNat :=
  if Nat.beq b.mag 0 then ⟨false, 0⟩
  else
    let sa := if Nat.beq a.mag 0 then false else a.neg
    let sb := b.neg
    let r := a.mag % b.mag
    let q := if sa && !Nat.beq r 0 then a.mag / b.mag + 1 else a.mag / b.mag
    SignedNat.norm (!boolEqFO sa sb) q

/-- Euclidean integer remainder (`ixvm.prim.int_emod`). -/
def primIntEmod (a b : SignedNat) : SignedNat :=
  if Nat.beq b.mag 0 then SignedNat.norm a.neg a.mag
  else
    let sa := if Nat.beq a.mag 0 then false else a.neg
    let r := a.mag % b.mag
    if sa && !Nat.beq r 0 then ⟨false, b.mag - r⟩ else ⟨false, r⟩

/-- Balanced integer remainder (`ixvm.prim.int_bmod`). -/
def primIntBmod (a : SignedNat) (m : Nat) : SignedNat :=
  if Nat.beq m 0 then SignedNat.norm a.neg a.mag
  else
    let sa := if Nat.beq a.mag 0 then false else a.neg
    let r0 := a.mag % m
    let r := if sa && !Nat.beq r0 0 then m - r0 else r0
    let half := (m + 1) / 2
    if Nat.ble half r then SignedNat.norm true (m - r) else ⟨false, r⟩

/-- Balanced integer division (`ixvm.prim.int_bdiv`). -/
def primIntBdiv (a : SignedNat) (m : Nat) : SignedNat :=
  if Nat.beq m 0 then ⟨false, 0⟩
  else
    let sa := if Nat.beq a.mag 0 then false else a.neg
    let r0 := a.mag % m
    let r := if sa && !Nat.beq r0 0 then m - r0 else r0
    let q0 := if sa && !Nat.beq r0 0 then a.mag / m + 1 else a.mag / m
    let q := SignedNat.norm sa q0
    let half := (m + 1) / 2
    if Nat.ble half r then primIntAdd q ⟨false, 1⟩ else q

/-- Signed integer exponentiation (`ixvm.prim.int_pow`). -/
def primIntPow (a : SignedNat) (e : Nat) : SignedNat :=
  let sa := if Nat.beq a.mag 0 then false else a.neg
  let odd := Nat.beq (e % 2) 1
  SignedNat.norm (sa && odd) (a.mag ^ e)

/-! ## Pure first-order `BitVec` primitives (2 ops, targets of `ixvm.prim.bitvec_*`) -/

/-- `BitVec.toNat w (BitVec.ofNat w n) = n % 2^w` (`ixvm.prim.bitvec_to_nat`). -/
def primBitVecToNat (w n : Nat) : Nat :=
  n % (2 ^ w)

/-- `BitVec.ult w (BitVec.ofNat w l) (BitVec.ofNat w r)` (`ixvm.prim.bitvec_ult`). -/
def primBitVecUlt (w l r : Nat) : Bool :=
  let m := 2 ^ w
  Nat.blt (l % m) (r % m)

/-! ## Pure first-order `String` / `Char` UTF-8 primitives (targets of `ixvm.prim.str_*`) -/

/-- UTF-8 byte-list equality (`ixvm.prim.str_eq`). -/
def primBytesEq (a b : List UInt8) : Bool :=
  uint8ListEq a b

/-- UTF-8 byte-list concatenation (`ixvm.prim.str_append`). -/
def primBytesAppend : List UInt8 → List UInt8 → List UInt8
  | [], ys => ys
  | x :: xs, ys => x :: primBytesAppend xs ys

/-- UTF-8 byte-list length (`ixvm.prim.str_byte_size`). -/
def primBytesLen : List UInt8 → Nat
  | [] => 0
  | _ :: xs => primBytesLen xs + 1

/-- Check whether a byte list is empty (`String.toByteArray ""`). -/
@[inline] def primBytesIsEmpty : List UInt8 → Bool
  | [] => true
  | _ :: _ => false

/-- 1-pass UTF-8 codepoint scanner accumulating the last decoded codepoint
(defaults to `'A'` = `65` on empty input). -/
def primUtf8LastGo (prev : Nat) : List UInt8 → Nat
  | [] => prev
  | b0 :: rest =>
    let n0 := b0.toNat
    if Nat.blt n0 128 then
      primUtf8LastGo n0 rest
    else if Nat.blt n0 224 then
      match rest with
      | b1 :: rest1 =>
        primUtf8LastGo ((n0 - 192) * 64 + (b1.toNat - 128)) rest1
      | [] => prev
    else if Nat.blt n0 240 then
      match rest with
      | b1 :: b2 :: rest2 =>
        primUtf8LastGo ((n0 - 224) * 4096 + (b1.toNat - 128) * 64 + (b2.toNat - 128)) rest2
      | _ => prev
    else
      match rest with
      | b1 :: b2 :: b3 :: rest3 =>
        primUtf8LastGo
          ((n0 - 240) * 262144 + (b1.toNat - 128) * 4096 + (b2.toNat - 128) * 64 + (b3.toNat - 128))
          rest3
      | _ => prev

/-- Last Unicode scalar codepoint of a valid UTF-8 byte list, or `65` (`'A'`)
when empty (`ixvm.prim.str_last_char`). -/
def primUtf8LastChar (bs : List UInt8) : Nat :=
  primUtf8LastGo 65 bs

/-- Encode a valid Unicode scalar value `cp` (`< 0x110000`, non-surrogate) as
1..4 UTF-8 bytes prepended onto `tl` (`ixvm.prim.str_utf8_encode`). -/
def primUtf8EncodePrepend (cp : Nat) (tl : List UInt8) : List UInt8 :=
  if Nat.ble cp 127 then
    UInt8.ofNat cp :: tl
  else if Nat.ble cp 2047 then
    UInt8.ofNat (cp / 64 % 32 + 192) :: UInt8.ofNat (cp % 64 + 128) :: tl
  else if Nat.ble cp 65535 then
    UInt8.ofNat (cp / 4096 % 16 + 224) :: UInt8.ofNat (cp / 64 % 64 + 128) ::
      UInt8.ofNat (cp % 64 + 128) :: tl
  else
    UInt8.ofNat (cp / 262144 % 8 + 240) :: UInt8.ofNat (cp / 4096 % 64 + 128) ::
      UInt8.ofNat (cp / 64 % 64 + 128) :: UInt8.ofNat (cp % 64 + 128) :: tl

/-- UTF-8 byte width (`1..4`) of a Unicode scalar codepoint (`Char.utf8Size`). -/
@[inline] def primCharUtf8Size (cp : Nat) : Nat :=
  if Nat.ble cp 127 then 1
  else if Nat.ble cp 2047 then 2
  else if Nat.ble cp 65535 then 3
  else 4

/-- Check whether `cp` is a valid Unicode scalar value (`< 0xD800` or in
`[0xE000, 0x110000)`). -/
@[inline] def isValidCharScalarFO (cp : Nat) : Bool :=
  Nat.blt cp 55296 || (Nat.ble 57344 cp && Nat.blt cp 1114112)

/-- Proof-carrying valid UTF-8 byte buffer (erased `valid : Prop` has zero
runtime width in compiled circuits, avoiding runtime UTF-8 re-validation). -/
structure Utf8Buf where
  bytes : List UInt8
  valid : (ByteArray.mk (Array.mk bytes)).IsValidUTF8

theorem primBytesAppend_eq : ∀ (a b : List UInt8), primBytesAppend a b = a ++ b
  | [], _ => rfl
  | x :: xs, ys => by simp only [primBytesAppend, List.cons_append, primBytesAppend_eq xs ys]

private theorem prim_ble_eq_true {a b : Nat} : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem prim_blt_eq_true {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  prim_ble_eq_true

private theorem prim_ble_eq_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) h

theorem primUtf8EncodePrepend_char (c : Char) (tl : List UInt8) :
    primUtf8EncodePrepend c.toNat tl = String.utf8EncodeChar c ++ tl := by
  unfold primUtf8EncodePrepend
  change (if Nat.ble c.toNat 127 then _ else _) =
    (if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
     else if c.toNat ≤ 2047 then
       [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
     else if c.toNat ≤ 65535 then
       [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
        UInt8.ofNat (c.toNat % 64 + 128)]
     else
       [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
        UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)]) ++ tl
  by_cases h1 : c.toNat ≤ 127
  · rw [if_pos (Nat.ble_eq_true_of_le h1), if_pos h1]; rfl
  · rw [if_neg (by rw [prim_ble_eq_false h1]; decide), if_neg h1]
    by_cases h2 : c.toNat ≤ 2047
    · rw [if_pos (Nat.ble_eq_true_of_le h2), if_pos h2]; rfl
    · rw [if_neg (by rw [prim_ble_eq_false h2]; decide), if_neg h2]
      by_cases h3 : c.toNat ≤ 65535
      · rw [if_pos (Nat.ble_eq_true_of_le h3), if_pos h3]; rfl
      · rw [if_neg (by rw [prim_ble_eq_false h3]; decide), if_neg h3]; rfl

theorem byteArray_mk_eq_toByteArray (bs : List UInt8) :
    (ByteArray.mk (Array.mk bs) : ByteArray) = bs.toByteArray :=
  ByteArray.ext (by simp)

private theorem utf8Encode_eq_flatMap (cs : List Char) :
    cs.utf8Encode = (cs.flatMap String.utf8EncodeChar).toByteArray := by
  rw [List.utf8Encode, ← byteArray_mk_eq_toByteArray]

theorem string_toByteArray_data_toList (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
  have h1 : s = String.ofList s.toList := String.ofList_toList.symm
  have h2 : s.toByteArray = (s.toList.flatMap String.utf8EncodeChar).toByteArray := by
    conv => lhs; rw [h1]
    rw [String.toByteArray_ofList, utf8Encode_eq_flatMap]
  have h3 : (ByteArray.mk (Array.mk s.toByteArray.data.toList) : ByteArray) = s.toByteArray := by
    cases s.toByteArray
    simp
  have h4 : s.toByteArray.data.toList.toByteArray =
      (s.toList.flatMap String.utf8EncodeChar).toByteArray :=
    (byteArray_mk_eq_toByteArray _).symm.trans (h3.trans h2)
  exact List.toByteArray_inj.mp h4

theorem utf8Buf_nil_valid : (ByteArray.mk (Array.mk ([] : List UInt8))).IsValidUTF8 :=
  ⟨[], (byteArray_mk_eq_toByteArray []).trans rfl⟩

/-- Empty valid UTF-8 buffer. -/
@[inline] def Utf8Buf.empty : Utf8Buf := ⟨[], utf8Buf_nil_valid⟩

theorem isValidCharScalarFO_valid {cp : Nat} (h : isValidCharScalarFO cp = true) :
    cp.isValidChar := by
  unfold isValidCharScalarFO at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, prim_blt_eq_true, prim_ble_eq_true] at h
  rcases h with h1 | ⟨h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, h3⟩

theorem uint32_ofNat_toNat_of_valid {cp : Nat} (h : isValidCharScalarFO cp = true) :
    (UInt32.ofNat cp).toNat = cp := by
  have hv := isValidCharScalarFO_valid h
  have hlt : cp < 2 ^ 32 := by
    rcases hv with h1 | ⟨_, h2⟩ <;> omega
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hlt

theorem utf8Buf_prepend_valid {cp : Nat} (hcp : isValidCharScalarFO cp = true)
    {tl : List UInt8} (htl : (ByteArray.mk (Array.mk tl)).IsValidUTF8) :
    (ByteArray.mk (Array.mk (primUtf8EncodePrepend (UInt32.ofNat cp).toNat tl))).IsValidUTF8 := by
  obtain ⟨cs, hcs⟩ := htl
  have htlEq : tl = cs.flatMap String.utf8EncodeChar := by
    have e : tl.toByteArray = (cs.flatMap String.utf8EncodeChar).toByteArray :=
      (byteArray_mk_eq_toByteArray tl).symm.trans (hcs.trans (utf8Encode_eq_flatMap cs))
    exact List.toByteArray_inj.mp e
  let ch : Char := Char.ofNatAux cp (isValidCharScalarFO_valid hcp)
  have hchNat : ch.toNat = cp := rfl
  refine ⟨ch :: cs, ?_⟩
  rw [byteArray_mk_eq_toByteArray, uint32_ofNat_toNat_of_valid hcp, ← hchNat,
    primUtf8EncodePrepend_char ch tl, htlEq, utf8Encode_eq_flatMap]
  rfl

/-- Prepend a validated Unicode scalar codepoint onto a `Utf8Buf`, passing a
`< 2^32` field `Nat` (`(UInt32.ofNat cp).toNat`) to `primUtf8EncodePrepend`. -/
@[inline] def Utf8Buf.prependChar (cp : Nat) (hcp : isValidCharScalarFO cp = true)
    (tl : Utf8Buf) : Utf8Buf :=
  ⟨primUtf8EncodePrepend (UInt32.ofNat cp).toNat tl.bytes,
   utf8Buf_prepend_valid hcp tl.valid⟩

/-- Convert a `Utf8Buf` to a Lean `String` without runtime UTF-8 re-validation. -/
@[inline] def Utf8Buf.toString (buf : Utf8Buf) : String :=
  String.fromUTF8 (ByteArray.mk (Array.mk buf.bytes)) buf.valid

theorem primStringAppend_valid (s₁ s₂ : String) :
    (ByteArray.mk (Array.mk
      (primBytesAppend s₁.toByteArray.data.toList s₂.toByteArray.data.toList))).IsValidUTF8 := by
  refine ⟨s₁.toList ++ s₂.toList, ?_⟩
  rw [byteArray_mk_eq_toByteArray, primBytesAppend_eq,
    string_toByteArray_data_toList s₁, string_toByteArray_data_toList s₂,
    ← List.flatMap_append, utf8Encode_eq_flatMap]

/-- Pure first-order string concatenation routed through `primBytesAppend`
(`ixvm.prim.str_append`). -/
@[inline] def primStringAppend (s₁ s₂ : String) : String :=
  String.fromUTF8
    (ByteArray.mk (Array.mk
      (primBytesAppend s₁.toByteArray.data.toList s₂.toByteArray.data.toList)))
    (primStringAppend_valid s₁ s₂)

/-! ## Monotone output-constructor capability predicates -/

/-- Whether `env` supports emitting canonical `Int` values (`Nat` literals,
`Int.ofNat`, and `Int.negSucc`). -/
def intCtorsSupported (env : Env md) : Bool :=
  natLitSupported env &&
  (env.find? intOfNatName).isSome &&
  (env.find? intNegSuccName).isSome

/-- Indexed twin of `intCtorsSupported`. -/
def intCtorsSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  natLitSupportedIdx final limit &&
  (indexedFind? final limit intOfNatName).isSome &&
  (indexedFind? final limit intNegSuccName).isSome

/-- Whether `env` supports emitting `Bool.true` and `Bool.false`. -/
def boolCtorsSupported (env : Env md) : Bool :=
  (env.find? boolTrueName).isSome &&
  (env.find? boolFalseName).isSome

/-- Indexed twin of `boolCtorsSupported`. -/
def boolCtorsSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  (indexedFind? final limit boolTrueName).isSome &&
  (indexedFind? final limit boolFalseName).isSome

/-- Whether `env` supports emitting `ByteArray.empty` (for `String.toByteArray ""`). -/
def strToBASupported (env : Env md) : Bool :=
  strLitSupported env &&
  (env.find? byteArrayEmptyName).isSome

/-- Indexed twin of `strToBASupported`. -/
def strToBASupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  strLitSupportedIdx final limit &&
  (indexedFind? final limit byteArrayEmptyName).isSome

/-- Whether `env` supports emitting `Decidable.isTrue (@Eq.{1} String s s) (@Eq.refl.{1} String s)`. -/
def strDecEqSupported (env : Env md) : Bool :=
  strLitSupported env &&
  (env.find? decidableIsTrueName).isSome &&
  (env.find? eqName).isSome &&
  (env.find? eqReflName).isSome

/-- Indexed twin of `strDecEqSupported`. -/
def strDecEqSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool :=
  strLitSupportedIdx final limit &&
  (indexedFind? final limit decidableIsTrueName).isSome &&
  (indexedFind? final limit eqName).isSome &&
  (indexedFind? final limit eqReflName).isSome

/-! ## Fast inline head classification for all 19 non-`Nat` native ops -/

/-- Check if a role index (`0..107`) is one of the 7 arity-1 non-`Nat` native ops
and enabled under `p`. -/
@[inline] def isPrimArity1Role (p : PrimEnable) (r : Role) : Bool :=
  let idx := r.toIdx
  if Nat.beq idx 38 then p.strOfList
  else if Nat.beq idx 75 || Nat.beq idx 79 then p.int
  else if Nat.beq idx 90 || Nat.beq idx 100 || Nat.beq idx 101 || Nat.beq idx 102 then p.str
  else false

/-- Check if a role index (`0..107`) is one of the 11 arity-2 non-`Nat` native ops
and enabled under `p`. -/
@[inline] def isPrimArity2Role (p : PrimEnable) (r : Role) : Bool :=
  let idx := r.toIdx
  if Nat.beq idx 76 || Nat.beq idx 77 || Nat.beq idx 78 ||
      Nat.beq idx 80 || Nat.beq idx 81 || Nat.beq idx 82 ||
      Nat.beq idx 98 || Nat.beq idx 99 then p.int
  else if Nat.beq idx 85 then p.bitVec
  else if Nat.beq idx 87 || Nat.beq idx 92 then p.str
  else false

/-- Check if a role index (`0..107`) is the arity-3 non-`Nat` native op
(`BitVec.ult`, idx 86) and enabled under `p`. -/
@[inline] def isPrimArity3Role (p : PrimEnable) (r : Role) : Bool :=
  if Nat.beq r.toIdx 86 then p.bitVec else false

/-- Fast inline pre-filter checking whether `e` is a head application of an enabled
non-`Nat` native operation (`arity ∈ {1, 2, 3}`, empty level list, role key).
Returns `false` immediately on all non-matching expressions with zero trie lookups. -/
@[inline] def isPrimRedCandidate (p : PrimEnable) : Expr md → Bool
  | .app f _ =>
    match f with
    | .const c us =>
      match us with
      | [] =>
        match c with
        | .role r => isPrimArity1Role p r
        | .id _ => false
        | .aux _ _ => false
      | _ :: _ => false
    | .app f₁ _ =>
      match f₁ with
      | .const c us =>
        match us with
        | [] =>
          match c with
          | .role r => isPrimArity2Role p r
          | .id _ => false
          | .aux _ _ => false
        | _ :: _ => false
      | .app f₂ _ =>
        match f₂ with
        | .const c us =>
          match us with
          | [] =>
            match c with
            | .role r => isPrimArity3Role p r
            | .id _ => false
            | .aux _ _ => false
          | _ :: _ => false
        | .bvar _ => false | .fvar _ _ => false | .sort _ => false
        | .app _ _ => false | .lam _ _ _ => false | .forallE _ _ _ => false
        | .letE _ _ _ _ => false | .lit _ => false | .proj _ _ _ => false
      | .bvar _ => false | .fvar _ _ => false | .sort _ => false
      | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
      | .lit _ => false | .proj _ _ _ => false
    | .bvar _ => false | .fvar _ _ => false | .sort _ => false
    | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
    | .lit _ => false | .proj _ _ _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .const _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Decoded head classification for `reducePrimFast` / `reducePrimFinal`. -/
inductive PrimRedClass (md : Mode) where
  | none
  | un1 (r : Role) (a : Expr md)
  | bin2 (r : Role) (a b : Expr md)
  | tri3 (r : Role) (a b c : Expr md)

/-- Classify an expression into a 1-, 2-, or 3-argument role-headed primitive
application with empty level list. -/
def classifyPrimRedFO (p : PrimEnable) : Expr md → PrimRedClass md
  | .app f a =>
    match f with
    | .const k us =>
      match us with
      | [] =>
        match k with
        | .role r => if isPrimArity1Role p r then .un1 r a else .none
        | .id _ => .none
        | .aux _ _ => .none
      | _ :: _ => .none
    | .app f₁ a₁ =>
      match f₁ with
      | .const k us =>
        match us with
        | [] =>
          match k with
          | .role r => if isPrimArity2Role p r then .bin2 r a₁ a else .none
          | .id _ => .none
          | .aux _ _ => .none
        | _ :: _ => .none
      | .app f₂ a₂ =>
        match f₂ with
        | .const k us =>
          match us with
          | [] =>
            match k with
            | .role r => if isPrimArity3Role p r then .tri3 r a₂ a₁ a else .none
            | .id _ => .none
            | .aux _ _ => .none
          | _ :: _ => .none
        | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
        | .app _ _ => .none | .lam _ _ _ => .none | .forallE _ _ _ => .none
        | .letE _ _ _ _ => .none | .lit _ => .none | .proj _ _ _ => .none
      | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
      | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
      | .lit _ => .none | .proj _ _ _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- Non-circularity key guard: true iff key `k` is one of the 18 equation-specified
primitive operation roles enabled under `p`. -/
@[inline] def keyIsEnabledPrimOpFO (p : PrimEnable) : Key md → Bool
  | .role r =>
    let idx := r.toIdx
    if p.int && (Nat.beq idx 75 || Nat.beq idx 76 || Nat.beq idx 77 || Nat.beq idx 78 ||
        Nat.beq idx 79 || Nat.beq idx 80 || Nat.beq idx 81 || Nat.beq idx 82 ||
        Nat.beq idx 98 || Nat.beq idx 99) then true
    else if p.bitVec && (Nat.beq idx 85 || Nat.beq idx 86) then true
    else if p.str && (Nat.beq idx 87 || Nat.beq idx 90 || Nat.beq idx 92 ||
        Nat.beq idx 100 || Nat.beq idx 101 || Nat.beq idx 102) then true
    else false
  | .id _ => false
  | .aux _ _ => false

/-- Check whether any `ConstantInfo` in `cis` touches an enabled equation-specified
primitive operation role. -/
def constListTouchesPrimOpFO (p : PrimEnable) : List (ConstantInfo md) → Bool
  | [] => false
  | ci :: rest => keyIsEnabledPrimOpFO p ci.name || constListTouchesPrimOpFO p rest

/-! ## Non-mutual shallow syntactic extractors & constructors for `reducePrim` -/

/-- Exponent/width cap (`2^24`) shared by `Int.pow`, `BitVec.toNat`, and `BitVec.ult`. -/
abbrev primCapMax : Nat := 16777216

/-- Syntactic constructor shape for `Int.ofNat a` / `Int.negSucc a`. -/
inductive IntCtorShape (md : Mode) where
  | none
  | ofNat (a : Expr md)
  | negSucc (a : Expr md)

/-- Match syntactic `Int.ofNat a` or `Int.negSucc a` at empty level list. -/
def matchIntCtorFO : Expr md → IntCtorShape md
  | .app f a =>
    match f with
    | .const c us =>
      match us with
      | [] =>
        if keyEqFO c intOfNatName then .ofNat a
        else if keyEqFO c intNegSuccName then .negSucc a
        else .none
      | _ :: _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .app _ _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- Syntactic parts of `BitVec.ofNat w n`. -/
structure BvOfNatParts (md : Mode) where
  width : Expr md
  val : Expr md

/-- Match syntactic `BitVec.ofNat w n` at empty level list. -/
def matchBvOfNatFO : Expr md → Option (BvOfNatParts md)
  | .app f₁ nE =>
    match f₁ with
    | .app f₀ wE =>
      match f₀ with
      | .const c us =>
        match us with
        | [] => if keyEqFO c bitVecOfNatName then some ⟨wE, nE⟩ else none
        | _ :: _ => none
      | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
      | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
      | .lit _ => none | .proj _ _ _ => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Match syntactic `Char.ofNat a` at empty level list. -/
def matchCharOfNatFO : Expr md → Option (Expr md)
  | .app f a =>
    match f with
    | .const c us =>
      match us with
      | [] => if keyEqFO c charOfNatName then some a else none
      | _ :: _ => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .app _ _ => none
    | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
    | .lit _ => none | .proj _ _ _ => none
  | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
  | .lam _ _ _ => none | .forallE _ _ _ => none | .letE _ _ _ _ => none
  | .lit _ => none | .proj _ _ _ => none

/-- Check whether `us` is `[Level.zero]`. -/
@[inline] def isLevelZero1FO : List Level → Bool
  | [u] =>
    match u with
    | .zero => true
    | .succ _ => false | .max _ _ => false | .imax _ _ => false | .param _ => false
  | [] => false
  | _ :: _ :: _ => false

/-- Check whether `e` is `.const charName []`. -/
@[inline] def isCharConstFO : Expr md → Bool
  | .const c us =>
    match us with
    | [] => keyEqFO c charName
    | _ :: _ => false
  | .bvar _ => false | .fvar _ _ => false | .sort _ => false | .app _ _ => false
  | .lam _ _ _ => false | .forallE _ _ _ => false | .letE _ _ _ _ => false
  | .lit _ => false | .proj _ _ _ => false

/-- Syntactic head of a `List Char` constructor (`List.nil.{0} ty` or
`List.cons.{0} ty ch tl`). -/
inductive CharListStep (md : Mode) where
  | none
  | nil (tyE : Expr md)
  | cons (tyE chE tlE : Expr md)

/-- Match syntactic `List.nil.{0} tyE` or `List.cons.{0} tyE chE tlE`. -/
def matchCharListHeadFO : Expr md → CharListStep md
  | .app f₁ lastArg =>
    match f₁ with
    | .const c us =>
      if isLevelZero1FO us && keyEqFO c listNilName then .nil lastArg else .none
    | .app f₂ chE =>
      match f₂ with
      | .app head tyE =>
        match head with
        | .const c us =>
          if isLevelZero1FO us && keyEqFO c listConsName then .cons tyE chE lastArg else .none
        | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .app _ _ => .none
        | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
        | .lit _ => .none | .proj _ _ _ => .none
      | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
      | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
      | .lit _ => .none | .proj _ _ _ => .none
    | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none
    | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
    | .lit _ => .none | .proj _ _ _ => .none
  | .bvar _ => .none | .fvar _ _ => .none | .sort _ => .none | .const _ _ => .none
  | .lam _ _ _ => .none | .forallE _ _ _ => .none | .letE _ _ _ _ => .none
  | .lit _ => .none | .proj _ _ _ => .none

/-- Construct `Decidable.isTrue (@Eq.{1} String s s) (@Eq.refl.{1} String s)`. -/
def mkStrDecEqReflExpr (s : String) : Expr md :=
  let sLit : Expr md := .lit (.strVal s)
  let strTy : Expr md := .const stringName []
  let lvl1 : List Level := [.succ .zero]
  let eqProp : Expr md := .app (.app (.app (.const eqName lvl1) strTy) sLit) sLit
  let reflPf : Expr md := .app (.app (.const eqReflName lvl1) strTy) sLit
  .app (.app (.const decidableIsTrueName []) eqProp) reflPf

/-! ## Non-mutual primitive evaluators and role group predicates -/

/-- True iff `r` is one of the 2 unary `Int` native ops (`neg`, `natAbs`). -/
def isIntUn1Role (r : Role) : Bool :=
  roleEqFO r .intNeg || roleEqFO r .intNatAbs

/-- Capability check for unary `Int` native ops. -/
def intUn1CapOk (hasIntCtors hasNat : Bool) (r : Role) : Bool :=
  if roleEqFO r .intNeg then hasIntCtors else hasNat

/-- Non-mutual evaluator for unary `Int` native ops (`neg`, `natAbs`). -/
def evalIntUn1Prim (r : Role) (sa : SignedNat) : Expr md :=
  if roleEqFO r .intNeg then mkIntExpr (primIntNeg sa)
  else .lit (.natVal (primIntNatAbs sa))

/-- True iff `r` is one of the 3 unary `String`-literal native ops
(`utf8ByteSize`, `back`, `toByteArray`). -/
def isStrLitUn1Role (r : Role) : Bool :=
  roleEqFO r .stringUtf8ByteSize || roleEqFO r .stringBack || roleEqFO r .stringToByteArray

/-- Capability check for unary `String`-literal native ops. -/
def strLitUn1CapOk (hasNat hasStr hasStrToBA : Bool) (r : Role) : Bool :=
  if roleEqFO r .stringUtf8ByteSize then hasNat
  else if roleEqFO r .stringBack then hasStr
  else hasStrToBA

/-- Non-mutual evaluator for unary `String`-literal native ops. -/
def evalStrLitUn1Prim (r : Role) (s : String) : Option (Expr md) :=
  if roleEqFO r .stringUtf8ByteSize then
    some (.lit (.natVal (primBytesLen s.toByteArray.data.toList)))
  else if roleEqFO r .stringBack then
    some (.app (.const charOfNatName [])
      (.lit (.natVal (primUtf8LastChar s.toByteArray.data.toList))))
  else if primBytesIsEmpty s.toByteArray.data.toList then
    some (.const byteArrayEmptyName [])
  else none

/-- True iff `r` is one of the 5 `(Int, Int) → Int` native ops. -/
def isIntBin2Role (r : Role) : Bool :=
  roleEqFO r .intAdd || roleEqFO r .intSub || roleEqFO r .intMul ||
  roleEqFO r .intEdiv || roleEqFO r .intEmod

/-- Non-mutual evaluator for the 5 `(Int, Int) → Int` native ops. -/
def evalIntBin2Prim (r : Role) (sa sb : SignedNat) : Expr md :=
  if roleEqFO r .intAdd then mkIntExpr (primIntAdd sa sb)
  else if roleEqFO r .intSub then mkIntExpr (primIntSub sa sb)
  else if roleEqFO r .intMul then mkIntExpr (primIntMul sa sb)
  else if roleEqFO r .intEdiv then mkIntExpr (primIntEdiv sa sb)
  else mkIntExpr (primIntEmod sa sb)

/-- True iff `r` is one of the 3 `(Int, Nat) → Int` native ops (`pow`, `bmod`, `bdiv`). -/
def isIntNatRole (r : Role) : Bool :=
  roleEqFO r .intPow || roleEqFO r .intBmod || roleEqFO r .intBdiv

/-- Non-mutual evaluator for the 3 `(Int, Nat) → Int` native ops. -/
def evalIntNatPrim (r : Role) (sa : SignedNat) (n : Nat) : Option (Expr md) :=
  if roleEqFO r .intPow then
    if Nat.ble n primCapMax &&
       (Nat.ble sa.mag 2 || Nat.ble n 1 || Nat.beq (Nat.shiftRight sa.mag (primCapMax / n)) 0) then
      some (mkIntExpr (primIntPow sa n))
    else none
  else if roleEqFO r .intBmod then some (mkIntExpr (primIntBmod sa n))
  else some (mkIntExpr (primIntBdiv sa n))

/-- True iff `r` is one of the 2 binary `String`-literal native ops (`decEq`, `append`). -/
def isStrLitBin2Role (r : Role) : Bool :=
  roleEqFO r .stringDecEq || roleEqFO r .stringAppend

/-- Capability check for binary `String`-literal native ops. -/
def strLitBin2CapOk (hasStr hasStrDecEq : Bool) (r : Role) : Bool :=
  if roleEqFO r .stringDecEq then hasStrDecEq else hasStr

/-- Non-mutual evaluator for binary `String`-literal native ops. -/
def evalStrLitBin2Prim (r : Role) (s₁ s₂ : String) : Option (Expr md) :=
  if roleEqFO r .stringDecEq then
    if primBytesEq s₁.toByteArray.data.toList s₂.toByteArray.data.toList then
      some (mkStrDecEqReflExpr s₁)
    else none
  else some (.lit (.strVal (primStringAppend s₁ s₂)))

end Ix.Kernel
