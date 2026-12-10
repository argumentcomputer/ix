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
@[inline] def SignedNat.norm (neg : Bool) (mag : Nat) : SignedNat := sorry

/-- Interpret a `SignedNat` as a Lean `Int`. -/
def SignedNat.toInt (s : SignedNat) : Int := sorry

/-- Encode a Lean `Int` as a normalized `SignedNat`. -/
def SignedNat.ofInt : Int → SignedNat := sorry

/-- Convert a `SignedNat` to its canonical kernel expression `Int.ofNat n` or
`Int.negSucc (n - 1)`. -/
def mkIntExpr (s : SignedNat) : Expr md := sorry

/-! ## Pure first-order `Int` primitives (10 ops, targets of `ixvm.prim.int_*`) -/

/-- Signed negation (`ixvm.prim.int_neg`). -/
def primIntNeg (a : SignedNat) : SignedNat := sorry

/-- Absolute value (`ixvm.prim.int_nat_abs`). -/
def primIntNatAbs (a : SignedNat) : Nat := sorry

/-- Signed addition (`ixvm.prim.int_add`). -/
def primIntAdd (a b : SignedNat) : SignedNat := sorry

/-- Signed subtraction (`ixvm.prim.int_sub`). -/
def primIntSub (a b : SignedNat) : SignedNat := sorry

/-- Signed multiplication (`ixvm.prim.int_mul`). -/
def primIntMul (a b : SignedNat) : SignedNat := sorry

/-- Euclidean integer division (`ixvm.prim.int_ediv`). -/
def primIntEdiv (a b : SignedNat) : SignedNat := sorry

/-- Euclidean integer remainder (`ixvm.prim.int_emod`). -/
def primIntEmod (a b : SignedNat) : SignedNat := sorry

/-- Balanced integer remainder (`ixvm.prim.int_bmod`). -/
def primIntBmod (a : SignedNat) (m : Nat) : SignedNat := sorry

/-- Balanced integer division (`ixvm.prim.int_bdiv`). -/
def primIntBdiv (a : SignedNat) (m : Nat) : SignedNat := sorry

/-- Signed integer exponentiation (`ixvm.prim.int_pow`). -/
def primIntPow (a : SignedNat) (e : Nat) : SignedNat := sorry

/-! ## Pure first-order `BitVec` primitives (2 ops, targets of `ixvm.prim.bitvec_*`) -/

/-- `BitVec.toNat w (BitVec.ofNat w n) = n % 2^w` (`ixvm.prim.bitvec_to_nat`). -/
def primBitVecToNat (w n : Nat) : Nat := sorry

/-- `BitVec.ult w (BitVec.ofNat w l) (BitVec.ofNat w r)` (`ixvm.prim.bitvec_ult`). -/
def primBitVecUlt (w l r : Nat) : Bool := sorry

/-! ## Pure first-order `String` / `Char` UTF-8 primitives (targets of `ixvm.prim.str_*`) -/

/-- UTF-8 byte-list equality (`ixvm.prim.str_eq`). -/
def primBytesEq (a b : List UInt8) : Bool := sorry

/-- UTF-8 byte-list concatenation (`ixvm.prim.str_append`). -/
def primBytesAppend : List UInt8 → List UInt8 → List UInt8 := sorry

/-- UTF-8 byte-list length (`ixvm.prim.str_byte_size`). -/
def primBytesLen : List UInt8 → Nat := sorry

/-- Check whether a byte list is empty (`String.toByteArray ""`). -/
@[inline] def primBytesIsEmpty : List UInt8 → Bool := sorry

/-- 1-pass UTF-8 codepoint scanner accumulating the last decoded codepoint
(defaults to `'A'` = `65` on empty input). -/
def primUtf8LastGo (prev : Nat) : List UInt8 → Nat := sorry

/-- Last Unicode scalar codepoint of a valid UTF-8 byte list, or `65` (`'A'`)
when empty (`ixvm.prim.str_last_char`). -/
def primUtf8LastChar (bs : List UInt8) : Nat := sorry

/-- Encode a valid Unicode scalar value `cp` (`< 0x110000`, non-surrogate) as
1..4 UTF-8 bytes prepended onto `tl` (`ixvm.prim.str_utf8_encode`). -/
def primUtf8EncodePrepend (cp : Nat) (tl : List UInt8) : List UInt8 := sorry

/-- UTF-8 byte width (`1..4`) of a Unicode scalar codepoint (`Char.utf8Size`). -/
@[inline] def primCharUtf8Size (cp : Nat) : Nat := sorry

/-- Check whether `cp` is a valid Unicode scalar value (`< 0xD800` or in
`[0xE000, 0x110000)`). -/
@[inline] def isValidCharScalarFO (cp : Nat) : Bool := sorry

/-- Proof-carrying valid UTF-8 byte buffer (erased `valid : Prop` has zero
runtime width in compiled circuits, avoiding runtime UTF-8 re-validation). -/
structure Utf8Buf where
  bytes : List UInt8
  valid : (ByteArray.mk (Array.mk bytes)).IsValidUTF8

theorem primBytesAppend_eq : ∀ (a b : List UInt8), primBytesAppend a b = a ++ b := sorry

private theorem prim_ble_eq_true {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := sorry

private theorem prim_blt_eq_true {a b : Nat} : Nat.blt a b = true ↔ a < b := sorry

private theorem prim_ble_eq_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := sorry

theorem primUtf8EncodePrepend_char (c : Char) (tl : List UInt8) :
    primUtf8EncodePrepend c.toNat tl = String.utf8EncodeChar c ++ tl := sorry

theorem byteArray_mk_eq_toByteArray (bs : List UInt8) :
    (ByteArray.mk (Array.mk bs) : ByteArray) = bs.toByteArray := sorry

theorem string_toByteArray_data_toList (s : String) :
    s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := sorry

theorem utf8Buf_nil_valid : (ByteArray.mk (Array.mk ([] : List UInt8))).IsValidUTF8 := sorry

/-- Empty valid UTF-8 buffer. -/
@[inline] def Utf8Buf.empty : Utf8Buf := sorry

theorem isValidCharScalarFO_valid {cp : Nat} (h : isValidCharScalarFO cp = true) :
    cp.isValidChar := sorry

theorem uint32_ofNat_toNat_of_valid {cp : Nat} (h : isValidCharScalarFO cp = true) :
    (UInt32.ofNat cp).toNat = cp := sorry

theorem utf8Buf_prepend_valid {cp : Nat} (hcp : isValidCharScalarFO cp = true)
    {tl : List UInt8} (htl : (ByteArray.mk (Array.mk tl)).IsValidUTF8) :
    (ByteArray.mk (Array.mk (primUtf8EncodePrepend (UInt32.ofNat cp).toNat tl))).IsValidUTF8 := sorry

/-- Prepend a validated Unicode scalar codepoint onto a `Utf8Buf`, passing a
`< 2^32` field `Nat` (`(UInt32.ofNat cp).toNat`) to `primUtf8EncodePrepend`. -/
@[inline] def Utf8Buf.prependChar (cp : Nat) (hcp : isValidCharScalarFO cp = true)
    (tl : Utf8Buf) : Utf8Buf := sorry

/-- Convert a `Utf8Buf` to a Lean `String` without runtime UTF-8 re-validation. -/
@[inline] def Utf8Buf.toString (buf : Utf8Buf) : String := sorry

theorem primStringAppend_valid (s₁ s₂ : String) :
    (ByteArray.mk (Array.mk
      (primBytesAppend s₁.toByteArray.data.toList s₂.toByteArray.data.toList))).IsValidUTF8 := sorry

/-- Pure first-order string concatenation routed through `primBytesAppend`
(`ixvm.prim.str_append`). -/
@[inline] def primStringAppend (s₁ s₂ : String) : String := sorry

/-! ## Monotone output-constructor capability predicates -/

/-- Whether `env` supports emitting canonical `Int` values (`Nat` literals,
`Int.ofNat`, and `Int.negSucc`). -/
def intCtorsSupported (env : Env md) : Bool := sorry

/-- Indexed twin of `intCtorsSupported`. -/
def intCtorsSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool := sorry

/-- Whether `env` supports emitting `Bool.true` and `Bool.false`. -/
def boolCtorsSupported (env : Env md) : Bool := sorry

/-- Indexed twin of `boolCtorsSupported`. -/
def boolCtorsSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool := sorry

/-- Whether `env` supports emitting `ByteArray.empty` (for `String.toByteArray ""`). -/
def strToBASupported (env : Env md) : Bool := sorry

/-- Indexed twin of `strToBASupported`. -/
def strToBASupportedIdx (final : FinalTrie md) (limit : Nat) : Bool := sorry

/-- Whether `env` supports emitting `Decidable.isTrue (@Eq.{1} String s s) (@Eq.refl.{1} String s)`. -/
def strDecEqSupported (env : Env md) : Bool := sorry

/-- Indexed twin of `strDecEqSupported`. -/
def strDecEqSupportedIdx (final : FinalTrie md) (limit : Nat) : Bool := sorry

/-! ## Fast inline head classification for all 19 non-`Nat` native ops -/

/-- Check if a role index (`0..107`) is one of the 7 arity-1 non-`Nat` native ops
and enabled under `p`. -/
@[inline] def isPrimArity1Role (p : PrimEnable) (r : Role) : Bool := sorry

/-- Check if a role index (`0..107`) is one of the 11 arity-2 non-`Nat` native ops
and enabled under `p`. -/
@[inline] def isPrimArity2Role (p : PrimEnable) (r : Role) : Bool := sorry

/-- Check if a role index (`0..107`) is the arity-3 non-`Nat` native op
(`BitVec.ult`, idx 86) and enabled under `p`. -/
@[inline] def isPrimArity3Role (p : PrimEnable) (r : Role) : Bool := sorry

/-- Fast inline pre-filter checking whether `e` is a head application of an enabled
non-`Nat` native operation (`arity ∈ {1, 2, 3}`, empty level list, role key).
Returns `false` immediately on all non-matching expressions with zero trie lookups. -/
@[inline] def isPrimRedCandidate (p : PrimEnable) : Expr md → Bool := sorry

/-- Decoded head classification for `reducePrimFast` / `reducePrimFinal`. -/
inductive PrimRedClass (md : Mode) where
  | none
  | un1 (r : Role) (a : Expr md)
  | bin2 (r : Role) (a b : Expr md)
  | tri3 (r : Role) (a b c : Expr md)

/-- Classify an expression into a 1-, 2-, or 3-argument role-headed primitive
application with empty level list. -/
def classifyPrimRedFO (p : PrimEnable) : Expr md → PrimRedClass md := sorry

/-- Non-circularity key guard: true iff key `k` is one of the 18 equation-specified
primitive operation roles enabled under `p`. -/
@[inline] def keyIsEnabledPrimOpFO (p : PrimEnable) : Key md → Bool := sorry

/-- Check whether any `ConstantInfo` in `cis` touches an enabled equation-specified
primitive operation role. -/
def constListTouchesPrimOpFO (p : PrimEnable) : List (ConstantInfo md) → Bool := sorry

/-! ## Non-mutual shallow syntactic extractors & constructors for `reducePrim` -/

/-- Exponent/width cap (`2^24`) shared by `Int.pow`, `BitVec.toNat`, and `BitVec.ult`. -/
abbrev primCapMax : Nat := 16777216

/-- Syntactic constructor shape for `Int.ofNat a` / `Int.negSucc a`. -/
inductive IntCtorShape (md : Mode) where
  | none
  | ofNat (a : Expr md)
  | negSucc (a : Expr md)

/-- Match syntactic `Int.ofNat a` or `Int.negSucc a` at empty level list. -/
def matchIntCtorFO : Expr md → IntCtorShape md := sorry

/-- Syntactic parts of `BitVec.ofNat w n`. -/
structure BvOfNatParts (md : Mode) where
  width : Expr md
  val : Expr md

/-- Match syntactic `BitVec.ofNat w n` at empty level list. -/
def matchBvOfNatFO : Expr md → Option (BvOfNatParts md) := sorry

/-- Match syntactic `Char.ofNat a` at empty level list. -/
def matchCharOfNatFO : Expr md → Option (Expr md) := sorry

/-- Check whether `us` is `[Level.zero]`. -/
@[inline] def isLevelZero1FO : List Level → Bool := sorry

/-- Check whether `e` is `.const charName []`. -/
@[inline] def isCharConstFO : Expr md → Bool := sorry

/-- Syntactic head of a `List Char` constructor (`List.nil.{0} ty` or
`List.cons.{0} ty ch tl`). -/
inductive CharListStep (md : Mode) where
  | none
  | nil (tyE : Expr md)
  | cons (tyE chE tlE : Expr md)

/-- Match syntactic `List.nil.{0} tyE` or `List.cons.{0} tyE chE tlE`. -/
def matchCharListHeadFO : Expr md → CharListStep md := sorry

/-- Construct `Decidable.isTrue (@Eq.{1} String s s) (@Eq.refl.{1} String s)`. -/
def mkStrDecEqReflExpr (s : String) : Expr md := sorry

/-! ## Non-mutual primitive evaluators and role group predicates -/

/-- True iff `r` is one of the 2 unary `Int` native ops (`neg`, `natAbs`). -/
def isIntUn1Role (r : Role) : Bool := sorry

/-- Capability check for unary `Int` native ops. -/
def intUn1CapOk (hasIntCtors hasNat : Bool) (r : Role) : Bool := sorry

/-- Non-mutual evaluator for unary `Int` native ops (`neg`, `natAbs`). -/
def evalIntUn1Prim (r : Role) (sa : SignedNat) : Expr md := sorry

/-- True iff `r` is one of the 3 unary `String`-literal native ops
(`utf8ByteSize`, `back`, `toByteArray`). -/
def isStrLitUn1Role (r : Role) : Bool := sorry

/-- Capability check for unary `String`-literal native ops. -/
def strLitUn1CapOk (hasNat hasStr hasStrToBA : Bool) (r : Role) : Bool := sorry

/-- Non-mutual evaluator for unary `String`-literal native ops. -/
def evalStrLitUn1Prim (r : Role) (s : String) : Option (Expr md) := sorry

/-- True iff `r` is one of the 5 `(Int, Int) → Int` native ops. -/
def isIntBin2Role (r : Role) : Bool := sorry

/-- Non-mutual evaluator for the 5 `(Int, Int) → Int` native ops. -/
def evalIntBin2Prim (r : Role) (sa sb : SignedNat) : Expr md := sorry

/-- True iff `r` is one of the 3 `(Int, Nat) → Int` native ops (`pow`, `bmod`, `bdiv`). -/
def isIntNatRole (r : Role) : Bool := sorry

/-- Non-mutual evaluator for the 3 `(Int, Nat) → Int` native ops. -/
def evalIntNatPrim (r : Role) (sa : SignedNat) (n : Nat) : Option (Expr md) := sorry

/-- True iff `r` is one of the 2 binary `String`-literal native ops (`decEq`, `append`). -/
def isStrLitBin2Role (r : Role) : Bool := sorry

/-- Capability check for binary `String`-literal native ops. -/
def strLitBin2CapOk (hasStr hasStrDecEq : Bool) (r : Role) : Bool := sorry

/-- Non-mutual evaluator for binary `String`-literal native ops. -/
def evalStrLitBin2Prim (r : Role) (s₁ s₂ : String) : Option (Expr md) := sorry

end Ix.Kernel
