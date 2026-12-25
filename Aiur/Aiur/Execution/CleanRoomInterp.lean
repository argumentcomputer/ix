import Aiur.Execution.Bytecode
import Aiur.Execution.Compile
import Aiur.Execution.TailCall
import Aiur.Eval
import Aiur.EvalCorrectness
import Aiur.Trace.Compile
import Aiur.Library.U32.Goldilocks

/-!
# Fence-0 Clean-Room `Aiur` Bytecode & Trace Interpreter (`CleanRoomInterp`)

Pure, total, fueled/tail-recursive `Aiur` `Program` / `Bytecode` demand & trace
interpreter living strictly inside **Fence-0 `Aiur/`** (ZERO imports of `IxCC*`,
`IxVM*`, `IxVM_A*`, `Ix.*`, or Rust FFI).

## Role in the Native `IxCC`-Compiled `Aiur` Architecture
1. **Non-circular `IxVM-A` bootstrap fallback:** Eliminates Stage-0 `IxCC`
   completeness/censorship circularity when `IxVM-A` certifies `IxCC`.
2. **Bit-exact differential conformance oracle:** Produces full witness/trace
   records (output values, `QueryMap` entries & multiplicities, interned ROM
   cells & multiplicities, `IOBuffer` state, instruction counts, and Stage-1
   `Trace.Operation` column evaluations) to cross-check `IxCCAiurNative`.
3. **Formal semantic guarantees (strictly `⊆ [propext, Classical.choice, Quot.sound]`):**
   - Exact Goldilocks field isomorphism `Fp.toZMod` against `ZMod goldilocksP`,
     plus primitive agreement with `Aiur.evalNeg` and `Aiur.evalBinOp`.
   - Full source-AST clean-room soundness (`evalCleanExpr_agrees_evalExprWith`,
     `evalCleanExpr_sound_exact`, `evalCleanProgram_sound_evalCall`) against
     `Aiur.evalExprWith`, `Aiur.ExactEvalExpr`, `Aiur.EvalExpr`, and `Aiur.EvalCall`.
   - Exact `NoMemo` `O(1)`-stack TCO equivalence (`cleanRoomTco_eq_normal`,
     `cleanRoomTco_stack_depth_const`, `cleanRoom_frameDepth_bounded`) via
     `Aiur.Execution.TailCall.MachineSpec`.
   - `QueryMap` dedup + multiplicity bump invariant, `AssertEq` fail-closed
     soundness, and `IOBuffer` algebraic round-trip theorems.
-/

set_option autoImplicit false

namespace Aiur.Execution.CleanRoom

open Aiur

/-! ## 1. Canonical Goldilocks Field `Fp` (`p = 2^64 - 2^32 + 1`) -/

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
abbrev goldilocksP : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- Mathlib `ZMod goldilocksP` field used by `Aiur`'s formal semantics. -/
abbrev GF : Type := Aiur.Library.U32.Goldilocks.F

theorem goldilocksP_pos : 0 < goldilocksP := by decide

theorem goldilocksP_lt_u64 : goldilocksP < UInt64.size := by decide

/-- Canonical Goldilocks field element backed by a machine `UInt64` with `< p`. -/
structure Fp where
  val : UInt64
  lt_p : val.toNat < goldilocksP
  deriving DecidableEq

instance : BEq Fp := instBEqOfDecidableEq
instance : LawfulBEq Fp := inferInstance

instance : Hashable Fp where
  hash a := hash a.val

instance : Repr Fp where
  reprPrec a _ := s!"Fp({a.val.toNat})"

def Fp.toNat (a : Fp) : Nat := a.val.toNat

def Fp.ofNat (n : Nat) : Fp :=
  let r := n % goldilocksP
  have hr : r < goldilocksP := Nat.mod_lt n goldilocksP_pos
  have hr64 : r < UInt64.size := Nat.lt_trans hr goldilocksP_lt_u64
  ⟨UInt64.ofNat r, by
    simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt hr64] using hr⟩

theorem Fp.toNat_ofNat (n : Nat) : (Fp.ofNat n).toNat = n % goldilocksP := by
  have hr : n % goldilocksP < goldilocksP := Nat.mod_lt n goldilocksP_pos
  have hr64 : n % goldilocksP < UInt64.size := Nat.lt_trans hr goldilocksP_lt_u64
  simp [Fp.ofNat, Fp.toNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hr64]

theorem Fp.ext {a b : Fp} (h : a.toNat = b.toNat) : a = b := by
  cases a with | mk va ha =>
  cases b with | mk vb hb =>
  have : va = vb := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  cases this; rfl

instance {n : Nat} : OfNat Fp n := ⟨Fp.ofNat n⟩
instance : Zero Fp := ⟨Fp.ofNat 0⟩
instance : One Fp := ⟨Fp.ofNat 1⟩
instance : NatCast Fp := ⟨Fp.ofNat⟩
instance : Inhabited Fp := ⟨0⟩

@[simp] theorem Fp.val_zero : (0 : Fp).val = 0 := rfl

@[simp] theorem Fp.toNat_zero : (0 : Fp).toNat = 0 := by
  change (Fp.ofNat 0).toNat = 0
  rw [Fp.toNat_ofNat]; rfl

@[simp] theorem Fp.toNat_one : (1 : Fp).toNat = 1 := by
  change (Fp.ofNat 1).toNat = 1
  rw [Fp.toNat_ofNat]; decide

def Fp.add (a b : Fp) : Fp := Fp.ofNat (a.val.toNat + b.val.toNat)
def Fp.sub (a b : Fp) : Fp := Fp.ofNat (a.val.toNat + goldilocksP - b.val.toNat)
def Fp.neg (a : Fp) : Fp := if a.val == 0 then 0 else Fp.ofNat (goldilocksP - a.val.toNat)
def Fp.mul (a b : Fp) : Fp := Fp.ofNat (a.val.toNat * b.val.toNat)
def Fp.eqZero (a : Fp) : Fp := if a.val == 0 then 1 else 0

/-- Total binary exponentiation in `Fp`. -/
def Fp.pow (x : Fp) : Nat → Fp
  | 0 => 1
  | e + 1 =>
    let half := Fp.pow x ((e + 1) / 2)
    let sq := half.mul half
    if (e + 1) % 2 == 0 then sq else sq.mul x

/-- Fermat multiplicative inverse `x^(p - 2)` in `Fp` (`0 ↦ 0`). -/
def Fp.inv (x : Fp) : Fp := x.pow (goldilocksP - 2)

/-- Checked Goldilocks field division (fail-closed `none` on division by zero). -/
def Fp.div? (a b : Fp) : Option Fp :=
  if b.val == 0 then none else some (a.mul b.inv)

/-- Canonical embedding into Mathlib's `ZMod goldilocksP`. -/
def Fp.toZMod (a : Fp) : GF := (a.toNat : GF)

/-- Inverse projection from `ZMod goldilocksP` into `Fp`. -/
def Fp.ofZMod (z : GF) : Fp := Fp.ofNat z.val

theorem Fp.toZMod_ofNat (n : Nat) : (Fp.ofNat n).toZMod = (n : GF) := by
  unfold Fp.toZMod
  rw [Fp.toNat_ofNat, ZMod.natCast_mod]

theorem Fp.toZMod_zero : (0 : Fp).toZMod = (0 : GF) := by
  change (Fp.ofNat 0).toZMod = 0
  rw [Fp.toZMod_ofNat]; simp

theorem Fp.toZMod_one : (1 : Fp).toZMod = (1 : GF) := by
  change (Fp.ofNat 1).toZMod = 1
  rw [Fp.toZMod_ofNat]; simp

theorem Fp.toZMod_val (a : Fp) : a.toZMod.val = a.toNat := by
  unfold Fp.toZMod
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt a.lt_p

theorem Fp.toZMod_injective : Function.Injective Fp.toZMod := by
  intro a b h
  apply Fp.ext
  have := congrArg ZMod.val h
  simpa [Fp.toZMod_val] using this

theorem Fp.ofZMod_toZMod (a : Fp) : Fp.ofZMod a.toZMod = a := by
  apply Fp.ext
  rw [Fp.ofZMod, Fp.toNat_ofNat, Fp.toZMod_val]
  exact Nat.mod_eq_of_lt a.lt_p

theorem Fp.toZMod_ofZMod (z : GF) : (Fp.ofZMod z).toZMod = z := by
  rw [Fp.ofZMod, Fp.toZMod_ofNat, ZMod.natCast_zmod_val]

theorem Fp.toZMod_add (a b : Fp) : (a.add b).toZMod = a.toZMod + b.toZMod := by
  unfold Fp.add
  rw [Fp.toZMod_ofNat]
  simp [Fp.toZMod, Fp.toNat]

theorem Fp.toZMod_sub (a b : Fp) : (a.sub b).toZMod = a.toZMod - b.toZMod := by
  unfold Fp.sub
  rw [Fp.toZMod_ofNat]
  have hle : b.val.toNat ≤ a.val.toNat + goldilocksP := by
    have := b.lt_p; omega
  have hcast : ((a.val.toNat + goldilocksP - b.val.toNat : Nat) : GF) =
      (a.val.toNat : GF) + (goldilocksP : GF) - (b.val.toNat : GF) := by
    rw [Nat.cast_sub hle, Nat.cast_add]
  rw [hcast, ZMod.natCast_self, add_zero]
  rfl

theorem Fp.toZMod_neg (a : Fp) : a.neg.toZMod = -a.toZMod := by
  unfold Fp.neg
  by_cases hz : a.val == 0
  · simp only [hz, ↓reduceIte]
    have ha : a = 0 := Fp.ext (by
      have hv : a.val = 0 := eq_of_beq hz
      simp [Fp.toNat, hv])
    subst ha
    simp [Fp.toZMod_zero]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rw [Fp.toZMod_ofNat, Nat.cast_sub (Nat.le_of_lt a.lt_p), ZMod.natCast_self, zero_sub]
    rfl

theorem Fp.toZMod_mul (a b : Fp) : (a.mul b).toZMod = a.toZMod * b.toZMod := by
  unfold Fp.mul
  rw [Fp.toZMod_ofNat]
  simp [Fp.toZMod, Fp.toNat]

theorem Fp.toZMod_pow (x : Fp) (e : Nat) : (x.pow e).toZMod = x.toZMod ^ e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    cases e with
    | zero =>
      simp [Fp.pow, Fp.toZMod_one]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hih := ih ((k + 1) / 2) hlt
      unfold Fp.pow
      simp only []
      split_ifs with heven
      · have hmod : (k + 1) % 2 = 0 := eq_of_beq heven
        rw [Fp.toZMod_mul, hih, ← pow_add]
        congr 1; omega
      · have hmod : (k + 1) % 2 = 1 := by
          have : (k + 1) % 2 ≠ 0 := fun h => heven (by simp [h])
          omega
        rw [Fp.toZMod_mul, Fp.toZMod_mul, hih, ← pow_add, ← pow_succ]
        congr 1; omega

private theorem zmod_pow_sub_one_eq_one {p : Nat} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p - 1) = 1 := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hu : u ^ (p - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  simpa [u] using congrArg Units.val hu

theorem Fp.toZMod_inv (x : Fp) : x.inv.toZMod = x.toZMod⁻¹ := by
  unfold Fp.inv
  rw [Fp.toZMod_pow]
  by_cases hx : x.toZMod = 0
  · rw [hx, inv_zero]
    have hpos : goldilocksP - 2 ≠ 0 := by decide
    exact zero_pow hpos
  · have hfermat : x.toZMod ^ (goldilocksP - 1) = 1 :=
      zmod_pow_sub_one_eq_one hx
    have hsplit : x.toZMod ^ (goldilocksP - 2) * x.toZMod = 1 := by
      rw [← pow_succ]
      have heq : goldilocksP - 2 + 1 = goldilocksP - 1 := by decide
      rw [heq]; exact hfermat
    exact eq_inv_of_mul_eq_one_left hsplit

theorem Fp.mul_inv_cancel {x : Fp} (hx : x ≠ 0) : x.mul x.inv = 1 := by
  apply Fp.toZMod_injective
  rw [Fp.toZMod_mul, Fp.toZMod_inv, Fp.toZMod_one]
  have hne : x.toZMod ≠ 0 := fun h => hx (Fp.toZMod_injective (by rw [h, Fp.toZMod_zero]))
  exact mul_inv_cancel₀ hne

theorem Fp.toZMod_eqZero (x : Fp) :
    x.eqZero.toZMod = if x.toZMod = 0 then 1 else 0 := by
  unfold Fp.eqZero
  by_cases hz : x.val == 0
  · have hx : x = 0 := Fp.ext (by
      have hv : x.val = 0 := eq_of_beq hz
      simp [Fp.toNat, hv])
    subst hx
    simp [hz, Fp.toZMod_one, Fp.toZMod_zero]
  · have hne : x.toZMod ≠ 0 := by
      intro h
      have hx : x = 0 := Fp.toZMod_injective (by rw [h, Fp.toZMod_zero])
      have hv : x.val = 0 := by
        have := congrArg Fp.val hx
        simpa using this
      exact hz (by simp [hv])
    simp [hz, hne, Fp.toZMod_zero]

theorem Fp.toZMod_div?_ok {a b q : Fp} (h : a.div? b = some q) :
    b.toZMod ≠ 0 ∧ q.toZMod = a.toZMod / b.toZMod := by
  unfold Fp.div? at h
  by_cases hz : b.val == 0
  · simp [hz] at h
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hne : b.toZMod ≠ 0 := by
      intro hb
      have : b = 0 := Fp.toZMod_injective (by rw [hb, Fp.toZMod_zero])
      have hv : b.val = 0 := by
        have := congrArg Fp.val this
        simpa using this
      exact hz (by simp [hv])
    exact ⟨hne, by rw [Fp.toZMod_mul, Fp.toZMod_inv, div_eq_mul_inv]⟩

theorem Fp.toZMod_div?_none {a b : Fp} : a.div? b = none ↔ b = 0 := by
  unfold Fp.div?
  constructor
  · intro h
    by_cases hz : b.val == 0
    · exact Fp.ext (by have hv : b.val = 0 := eq_of_beq hz; simp [Fp.toNat, hv])
    · simp [hz] at h
  · rintro rfl
    have hz : ((0 : Fp).val == 0) = true := by decide
    simp [hz]

/-- Primitive `Fp` unary negation matching `Aiur.evalNeg`. -/
def evalNegFp {A : Type} : Value Fp A → Except EvalError (Value Fp A)
  | .field x => .ok (.field x.neg)
  | _ => .error .expectedField

/-- Primitive `Fp` binary field arithmetic matching `Aiur.evalBinOp`. -/
def evalBinOpFp {A : Type} (op : BinOp) : Value Fp A → Value Fp A → Except EvalError (Value Fp A)
  | .field x, .field y =>
    match op with
    | .add => .ok (.field (x.add y))
    | .sub => .ok (.field (x.sub y))
    | .mul => .ok (.field (x.mul y))
    | .div =>
      match x.div? y with
      | some q => .ok (.field q)
      | none => .error .divisionByZero
  | _, _ => .error .expectedField

theorem evalNegFp_agrees_evalNeg (a : Fp) :
    Aiur.evalNeg (F := GF) (Address := Nat) (.field a.toZMod) = .ok (.field a.neg.toZMod) := by
  simp [Aiur.evalNeg, Fp.toZMod_neg]

theorem evalBinOpFp_agrees_evalBinOp_ok (op : BinOp) (a b c : Fp)
    (h : evalBinOpFp (A := Nat) op (.field a) (.field b) = .ok (.field c)) :
    Aiur.evalBinOp (F := GF) (Address := Nat) op (.field a.toZMod) (.field b.toZMod) =
      .ok (.field c.toZMod) := by
  cases op with
  | add =>
    simp [evalBinOpFp] at h; subst h
    simp [Aiur.evalBinOp, Fp.toZMod_add]
  | sub =>
    simp [evalBinOpFp] at h; subst h
    simp [Aiur.evalBinOp, Fp.toZMod_sub]
  | mul =>
    simp [evalBinOpFp] at h; subst h
    simp [Aiur.evalBinOp, Fp.toZMod_mul]
  | div =>
    simp only [evalBinOpFp] at h
    cases hd : a.div? b with
    | none => simp [hd] at h
    | some q =>
      simp only [hd, Except.ok.injEq, Value.field.injEq] at h
      subst h
      obtain ⟨hne, hq⟩ := Fp.toZMod_div?_ok hd
      simp [Aiur.evalBinOp, hne, hq]

theorem evalBinOpFp_div_zero_agrees (a : Fp) :
    evalBinOpFp (A := Nat) .div (.field a) (.field 0) = .error .divisionByZero ∧
    Aiur.evalBinOp (F := GF) (Address := Nat) .div (.field a.toZMod) (.field (0 : Fp).toZMod) =
      .error .divisionByZero := by
  have hnone : a.div? 0 = none := Fp.toZMod_div?_none.mpr rfl
  simp [evalBinOpFp, hnone, Aiur.evalBinOp, Fp.toZMod_zero]

/-! ## 2. Fence-0 `IOBuffer` (`ioGetInfo`, `ioSetInfo`, `ioRead`, `ioWrite`) -/

/-- Offset and length metadata for a keyed entry inside a channel arena. -/
structure IOKeyInfo where
  idx : Nat
  len : Nat
  deriving Repr, BEq, DecidableEq

/-- Fence-0 channel-keyed Goldilocks stream arena buffer (mirroring `Ix.Aiur.Protocol.IOBuffer`
with zero `Ix.*` imports). -/
structure IOBuffer where
  data : Std.HashMap Fp (Array Fp) := {}
  map : Std.HashMap (Fp × Array Fp) IOKeyInfo := {}
  deriving Inhabited

/-- Query `(idx, len)` metadata for `(channel, key)`. -/
def IOBuffer.ioGetInfo (buf : IOBuffer) (channel : Fp) (key : Array Fp) : Option IOKeyInfo :=
  buf.map[(channel, key)]?

/-- Bind `(channel, key)` to `info` in the metadata index. -/
def IOBuffer.ioSetInfo (buf : IOBuffer) (channel : Fp) (key : Array Fp)
    (info : IOKeyInfo) : IOBuffer :=
  { buf with map := buf.map.insert (channel, key) info }

/-- Bounds-checked slice read of `len` Goldilocks elements from `channel` at `offset`. -/
def IOBuffer.ioRead (buf : IOBuffer) (channel : Fp) (offset len : Nat) :
    Except String (Array Fp) :=
  match buf.data[channel]? with
  | none =>
    if len == 0 && offset == 0 then .ok #[]
    else .error s!"ioRead: missing channel {channel.toNat}"
  | some arena =>
    if offset + len ≤ arena.size then
      .ok (arena.extract offset (offset + len))
    else
      .error s!"ioRead: out of bounds ({offset} + {len} > {arena.size})"

/-- Append `values` to `channel`'s arena and bind `(channel, key)` to `{ idx, len }`. -/
def IOBuffer.ioWrite (buf : IOBuffer) (channel : Fp) (key values : Array Fp) :
    IOBuffer × IOKeyInfo :=
  let arena := buf.data.getD channel #[]
  let info : IOKeyInfo := { idx := arena.size, len := values.size }
  let buf' : IOBuffer :=
    { data := (buf.data.erase channel).insert channel (arena ++ values)
      map := buf.map.insert (channel, key) info }
  (buf', info)

theorem IOBuffer.ioGetInfo_ioSetInfo (buf : IOBuffer) (ch : Fp) (key : Array Fp)
    (info : IOKeyInfo) :
    (buf.ioSetInfo ch key info).ioGetInfo ch key = some info := by
  simp [IOBuffer.ioGetInfo, IOBuffer.ioSetInfo]

theorem IOBuffer.ioGetInfo_ioWrite (buf : IOBuffer) (ch : Fp) (key vals : Array Fp) :
    (buf.ioWrite ch key vals).1.ioGetInfo ch key =
      some { idx := (buf.data.getD ch #[]).size, len := vals.size } := by
  simp [IOBuffer.ioGetInfo, IOBuffer.ioWrite]

theorem IOBuffer.ioRead_ioWrite (buf : IOBuffer) (ch : Fp) (key vals : Array Fp) :
    let (buf', info) := buf.ioWrite ch key vals
    buf'.ioRead ch info.idx info.len = .ok vals := by
  dsimp only [IOBuffer.ioWrite, IOBuffer.ioRead]
  rw [Std.HashMap.getElem?_insert_self]
  set arena := buf.data.getD ch #[]
  have hle : arena.size + vals.size ≤ (arena ++ vals).size := by simp
  simp only [hle, ↓reduceIte, Except.ok.injEq]
  apply Array.ext
  · simp
  · intro i hi₁ hi₂
    simp only [Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right arena.size i)]
    congr 1; omega

theorem IOBuffer.ioRead_outOfBounds (buf : IOBuffer) (ch : Fp) (offset len : Nat)
    (arena : Array Fp) (hch : buf.data[ch]? = some arena)
    (hoob : arena.size < offset + len) :
    ∃ msg, buf.ioRead ch offset len = .error msg := by
  have hnot : ¬ (offset + len ≤ arena.size) := by omega
  refine ⟨s!"ioRead: out of bounds ({offset} + {len} > {arena.size})", ?_⟩
  unfold IOBuffer.ioRead
  simp [hch, hnot]

/-! ## 3. `U8` Direct Maps (13 Ops) & `U32`/`U64`/`IxCC`/`IO` Built-in Hints -/

/-- Closed-form `UInt8` static map evaluators matching `Aiur.Library.U8` and
`crates/aiur/src/execute/dispatch.rs`. -/
inductive DirectMapKind where
  | fromField
  | rangePair
  | rawXor
  | rawAnd
  | rawOr
  | rawLt
  | rawAdd
  | rawSub
  | rawMul
  | rawXorSplit4
  | rawXorSplit7
  | rawSumByte
  | rawBitDecomp
  deriving Repr, BEq, DecidableEq

/-- Recognize standard `UInt8::*` static map names. -/
def recognizeDirectMap (name : String) : Option DirectMapKind :=
  if name.endsWith "UInt8::from_field" then some .fromField
  else if name.endsWith "UInt8::range_pair" then some .rangePair
  else if name.endsWith "UInt8::raw_xor" then some .rawXor
  else if name.endsWith "UInt8::raw_and" then some .rawAnd
  else if name.endsWith "UInt8::raw_or" then some .rawOr
  else if name.endsWith "UInt8::raw_lt" then some .rawLt
  else if name.endsWith "UInt8::raw_add" then some .rawAdd
  else if name.endsWith "UInt8::raw_sub" then some .rawSub
  else if name.endsWith "UInt8::raw_mul" then some .rawMul
  else if name.endsWith "UInt8::raw_xor_split4" then some .rawXorSplit4
  else if name.endsWith "UInt8::raw_xor_split7" then some .rawXorSplit7
  else if name.endsWith "UInt8::raw_sum_byte" then some .rawSumByte
  else if name.endsWith "UInt8::raw_bit_decomposition" then some .rawBitDecomp
  else none

/-- Evaluate a `DirectMapKind` on flat `Fp` arguments, returning `(rowIndex, outputWords)`
or fail-closed error when any operand falls outside the static table domain. -/
def evalDirectMap (kind : DirectMapKind) (args : Array Fp) : Except String (Nat × Array Fp) :=
  let pairCheck : Except String (Nat × Nat × Nat) :=
    if h : args.size = 2 then
      let a := args[0].toNat
      let b := args[1].toNat
      if a < 256 && b < 256 then .ok (a, b, a * 256 + b)
      else .error "no table entry for map input"
    else .error "map arity mismatch"
  match kind with
  | .fromField =>
    if h : args.size = 1 then
      let x := args[0].toNat
      if x < 256 then .ok (x, #[args[0]])
      else .error "no table entry for map input"
    else .error "map arity mismatch"
  | .rangePair => do
    let (_, _, row) ← pairCheck
    return (row, #[])
  | .rawXor => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat (Nat.xor a b)])
  | .rawAnd => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat (a &&& b)])
  | .rawOr => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat (a ||| b)])
  | .rawLt => do
    let (a, b, row) ← pairCheck
    return (row, #[if a < b then 1 else 0])
  | .rawAdd => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat ((a + b) % 256), Fp.ofNat ((a + b) / 256)])
  | .rawSub => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat ((a + 256 - b) % 256), if a < b then 1 else 0])
  | .rawMul => do
    let (a, b, row) ← pairCheck
    return (row, #[Fp.ofNat ((a * b) % 256), Fp.ofNat ((a * b) / 256)])
  | .rawXorSplit4 => do
    let (a, b, row) ← pairCheck
    let x := Nat.xor a b
    return (row, #[Fp.ofNat (x / 16), Fp.ofNat ((x % 16) * 16)])
  | .rawXorSplit7 => do
    let (a, b, row) ← pairCheck
    let x := Nat.xor a b
    return (row, #[Fp.ofNat (x / 128), Fp.ofNat ((x % 128) * 2)])
  | .rawSumByte =>
    if h : args.size = 1 then
      let x := args[0].toNat
      if x < 768 then .ok (x, #[Fp.ofNat (x % 256)])
      else .error "no table entry for map input"
    else .error "map arity mismatch"
  | .rawBitDecomp =>
    if h : args.size = 1 then
      let x := args[0].toNat
      if x < 256 then
        let bits := Array.ofFn (n := 8) fun i => Fp.ofNat ((x >>> i.val) &&& 1)
        .ok (x, bits)
      else .error "no table entry for map input"
    else .error "map arity mismatch"

private def leBytes4 (w : Nat) : Array Fp :=
  #[Fp.ofNat (w % 256), Fp.ofNat ((w >>> 8) % 256),
    Fp.ofNat ((w >>> 16) % 256), Fp.ofNat ((w >>> 24) % 256)]

private def leBytes8 (w : Nat) : Array Fp :=
  Array.ofFn (n := 8) fun i => Fp.ofNat ((w >>> (8 * i.val)) % 256)

private def readLeBytes (arr : Array Fp) (start len : Nat) : Except String Nat :=
  let rec go : Nat → Nat → Except String Nat
    | 0, acc => .ok acc
    | k + 1, acc =>
      let idx := start + (len - (k + 1))
      match arr[idx]? with
      | none => .error "hint operand width mismatch"
      | some f =>
        let b := f.toNat
        if b < 256 then go k (acc + (b <<< (8 * (len - (k + 1)))))
        else .error s!"hint byte out of range: {b}"
  go len 0

/-- Evaluate built-in `U32`, `U64`, and `IxCC` word hints (`u32.*`, `bytes_le`,
`u64.add2`, `u64.add3`, `ixcc.divmod`, `ixcc.divmod64`). -/
def evalBuiltinHint (channel : String) (key : Array Fp) (outWidth : Nat) :
    Option (Except String (Array Fp)) :=
  let mod32 : Nat := 2 ^ 32
  let mod64 : Nat := 2 ^ 64
  match channel with
  | "u32.bytes" => some do
    if key.size != 1 || outWidth != 4 then throw "u32.bytes width mismatch"
    return leBytes4 (key[0]!.toNat % mod32)
  | "u32.sub" => some do
    if key.size != 2 || outWidth != 4 then throw "u32.sub width mismatch"
    let a := key[0]!.toNat % mod32
    let b := key[1]!.toNat % mod32
    return leBytes4 ((a + mod32 - b) % mod32)
  | "u32.add" => some do
    if key.size != 8 || outWidth != 4 then throw "u32.add width mismatch"
    let w0 ← readLeBytes key 0 4
    let w1 ← readLeBytes key 4 4
    return leBytes4 ((w0 + w1) % mod32)
  | "u32.add3" => some do
    if key.size != 12 || outWidth != 4 then throw "u32.add3 width mismatch"
    let w0 ← readLeBytes key 0 4
    let w1 ← readLeBytes key 4 4
    let w2 ← readLeBytes key 8 4
    return leBytes4 ((w0 + w1 + w2) % mod32)
  | "u32.lt" => some do
    if key.size != 2 || outWidth != 12 then throw "u32.lt width mismatch"
    let a := key[0]!.toNat % mod32
    let b := key[1]!.toNat % mod32
    return leBytes4 a ++ leBytes4 ((a + mod32 - b) % mod32) ++ leBytes4 b
  | "bytes_le" => some do
    if key.size != 1 || outWidth != 8 then throw "bytes_le width mismatch"
    return leBytes8 key[0]!.toNat
  | "u64.add2" => some do
    if key.size != 16 || outWidth != 8 then throw "u64.add2 width mismatch"
    let a ← readLeBytes key 0 8
    let b ← readLeBytes key 8 8
    return leBytes8 ((a + b) % mod64)
  | "u64.add3" => some do
    if key.size != 24 || outWidth != 8 then throw "u64.add3 width mismatch"
    let a ← readLeBytes key 0 8
    let b ← readLeBytes key 8 8
    let c ← readLeBytes key 16 8
    return leBytes8 ((a + b + c) % mod64)
  | "ixcc.divmod" => some do
    if key.size != 2 || outWidth != 2 then throw "ixcc.divmod width mismatch"
    let x := key[0]!.toNat
    let y := key[1]!.toNat
    let q := if y == 0 then 0 else x / y
    let r := if y == 0 then x else x % y
    return #[Fp.ofNat q, Fp.ofNat r]
  | "ixcc.divmod64" => some do
    if key.size != 16 || outWidth != 4 then throw "ixcc.divmod64 width mismatch"
    let x ← readLeBytes key 0 8
    let y ← readLeBytes key 8 8
    let q := if y == 0 then 0 else x / y
    let r := if y == 0 then x else x % y
    return #[Fp.ofNat (q % mod32), Fp.ofNat (q / mod32),
             Fp.ofNat (r % mod32), Fp.ofNat (r / mod32)]
  | _ => none

/-- Evaluate `IOBuffer` hint channels (`io.get_info`, `io.set_info`, `io.read`, `io.write`,
`ixvm.io.*`, `stark.io.read{1,8,64}`). -/
def evalIoHint (channel : String) (key : Array Fp) (outWidth : Nat) (io : IOBuffer) :
    Option (Except String (Array Fp × IOBuffer)) :=
  match channel with
  | "io.get_info" | "ixvm.io.get_info" => some do
    if key.size < 1 || outWidth != 2 then throw "io.get_info width mismatch"
    let ch := key[0]!
    let subKey := key.extract 1 key.size
    match io.ioGetInfo ch subKey with
    | some info => return (#[Fp.ofNat info.idx, Fp.ofNat info.len], io)
    | none => throw s!"io.get_info: missing key on channel {ch.toNat}"
  | "io.set_info" | "ixvm.io.set_info" => some do
    if key.size < 3 || outWidth != 0 then throw "io.set_info width mismatch"
    let ch := key[0]!
    let idx := key[1]!.toNat
    let len := key[2]!.toNat
    let subKey := key.extract 3 key.size
    return (#[], io.ioSetInfo ch subKey { idx, len })
  | "io.read" | "ixvm.io.read" => some do
    if key.size != 2 then throw "io.read key width mismatch"
    let vals ← io.ioRead key[0]! key[1]!.toNat outWidth
    return (vals, io)
  | "stark.io.read1" => some do
    if key.size != 2 || outWidth != 1 then throw "stark.io.read1 width mismatch"
    let vals ← io.ioRead key[0]! key[1]!.toNat 1
    return (vals, io)
  | "stark.io.read8" => some do
    if key.size != 2 || outWidth != 8 then throw "stark.io.read8 width mismatch"
    let vals ← io.ioRead key[0]! key[1]!.toNat 8
    return (vals, io)
  | "stark.io.read64" => some do
    if key.size != 2 || outWidth != 64 then throw "stark.io.read64 width mismatch"
    let vals ← io.ioRead key[0]! key[1]!.toNat 64
    return (vals, io)
  | "io.write" | "ixvm.io.write" => some do
    if key.size < 2 || outWidth != 2 then throw "io.write width mismatch"
    let ch := key[0]!
    let keyLen := key[1]!.toNat
    if 2 + keyLen > key.size then throw "io.write key length exceeds input"
    let subKey := key.extract 2 (2 + keyLen)
    let payload := key.extract (2 + keyLen) key.size
    let (io', info) := io.ioWrite ch subKey payload
    return (#[Fp.ofNat info.idx, Fp.ofNat info.len], io')
  | _ => none

/-! ## 4. Pure, Total, Fueled `Bytecode` Demand & Trace Interpreter with `NoMemo` TCO -/

/-- One recorded query entry in the clean-room execution trace. -/
structure QueryRecord where
  fnId : Nat
  name : String
  args : Array Fp
  output : Array Fp
  multiplicity : Nat
  deriving Repr, BEq

/-- One recorded ROM cell in the clean-room execution trace. -/
structure RomRecord where
  width : Nat
  address : Nat
  type : Ty
  value : Array Fp
  multiplicity : Nat
  deriving Repr, BEq

instance : Inhabited RomRecord := ⟨⟨0, 0, .field, #[], 0⟩⟩

/-- Complete clean-room execution witness & telemetry record. -/
structure ExecResult where
  output : Array Fp
  queries : Array QueryRecord
  memory : Array RomRecord
  ioBuffer : IOBuffer
  instructions : Nat
  maxStackDepth : Nat
  tcoJumps : Nat

/-- Fail-closed clean-room execution errors. -/
inductive ExecError where
  | unknownEntry (name : String)
  | invalidProgram (msg : String)
  | outOfFuel
  | frameDepthExceeded (depth maxDepth : Nat)
  | divisionByZero (funcName : String) (pc : Nat)
  | guardFailed (funcName : String) (pc : Nat) (msg : String)
  | assertionFailed (funcName : String) (pc : Nat) (msg : Option String)
  | fail (funcName : String) (pc : Nat) (msg : String)
  | danglingPointer (funcName : String) (pc : Nat) (addr : Nat)
  | recursiveCycle (funcName : String) (pc : Nat) (callee : String)
  | missingMapEntry (funcName : String) (pc : Nat) (mapName : String)
  | hintError (funcName : String) (pc : Nat) (msg : String)
  | invalidPc (funcName : String) (pc : Nat)
  | invalidCallable (funcName : String) (pc : Nat) (id : Nat)
  | emptyStack
  deriving Repr, BEq

/-- Clean-room interpreter configuration. -/
structure Config where
  fuel : Nat := 1_000_000
  maxFrameDepth : Nat := 1 <<< 20
  policy : Nat → TailCall.CallPolicy := fun _ => .memoRetained
  ioBuffer : IOBuffer := {}
  staticHints : Std.HashMap (String × List Fp) (List Fp) := {}
  dedupRom : Bool := true
  enforceAllAssertions : Bool := false

/-- Memoization slot state: `inProgress` detects recursive cycles fail-closed. -/
inductive QueryStatus where
  | inProgress
  | done (output : Array Fp)
  deriving Repr, BEq

structure QuerySlot where
  fnId : Nat
  name : String
  args : Array Fp
  status : QueryStatus
  multiplicity : Nat
  deriving Repr, BEq

/-- Flat, insertion-ordered `QueryMap` with `O(1)` hash-indexed lookup and
exact multiplicity counting. -/
structure QueryMapState where
  entries : Array QuerySlot := #[]
  index : Std.HashMap (Nat × Array Fp) Nat := {}

/-- Insert a new `inProgress` query slot, returning its stable slot index. -/
def QueryMapState.start (qm : QueryMapState) (fnId : Nat) (name : String)
    (args : Array Fp) : QueryMapState × Nat :=
  let slotIdx := qm.entries.size
  let slot : QuerySlot :=
    { fnId, name, args, status := .inProgress, multiplicity := 0 }
  ({ entries := qm.entries.push slot
     index := qm.index.insert (fnId, args) slotIdx }, slotIdx)

/-- Record a completed query result (setting initial multiplicity `1`). -/
def QueryMapState.finish (qm : QueryMapState) (slotIdx : Nat) (output : Array Fp) :
    QueryMapState :=
  if h : slotIdx < qm.entries.size then
    let slot := qm.entries[slotIdx]
    let updated : QuerySlot := { slot with status := .done output, multiplicity := slot.multiplicity + 1 }
    { qm with entries := qm.entries.set slotIdx updated }
  else qm

/-- Record a completed memo hit by bumping `multiplicity` without adding a new entry. -/
def QueryMapState.bumpHit (qm : QueryMapState) (slotIdx : Nat) : QueryMapState :=
  if h : slotIdx < qm.entries.size then
    let slot := qm.entries[slotIdx]
    let updated : QuerySlot := { slot with multiplicity := slot.multiplicity + 1 }
    { qm with entries := qm.entries.set slotIdx updated }
  else qm

/-- Record a static map call (deduped by `(callableId, args)` with exact multiplicity). -/
def QueryMapState.recordMapCall (qm : QueryMapState) (callableId : Nat) (name : String)
    (args output : Array Fp) : QueryMapState :=
  match qm.index[(callableId, args)]? with
  | some slotIdx => qm.bumpHit slotIdx
  | none =>
    let slotIdx := qm.entries.size
    let slot : QuerySlot :=
      { fnId := callableId, name, args, status := .done output, multiplicity := 1 }
    { entries := qm.entries.push slot
      index := qm.index.insert (callableId, args) slotIdx }

/-- Extract all completed `QueryRecord`s in insertion order. -/
def QueryMapState.toRecords (qm : QueryMapState) : Array QueryRecord :=
  qm.entries.foldl (init := #[]) fun acc s =>
    match s.status with
    | .done out => acc.push { fnId := s.fnId, name := s.name, args := s.args,
                              output := out, multiplicity := s.multiplicity }
    | .inProgress => acc

theorem QueryMapState.hit_dedup_and_bump (qm : QueryMapState) (slotIdx : Nat)
    (hIn : slotIdx < qm.entries.size) :
    (qm.bumpHit slotIdx).entries.size = qm.entries.size ∧
    ((qm.bumpHit slotIdx).entries[slotIdx]'(by
      simp [QueryMapState.bumpHit, hIn])).multiplicity =
      (qm.entries[slotIdx]'hIn).multiplicity + 1 := by
  simp [QueryMapState.bumpHit, hIn]

/-- Width-bucketed interned ROM state. -/
structure RomState where
  cells : Array RomRecord := #[]
  /-- Per-width count of allocated addresses. -/
  widthCounts : Std.HashMap Nat Nat := {}
  /-- Intern index `(width, words) ↦ cellIdx` into `cells`. -/
  internIndex : Std.HashMap (Nat × Array Fp) Nat := {}
  /-- Address index `(width, addr) ↦ cellIdx` into `cells`. -/
  addrIndex : Std.HashMap (Nat × Nat) Nat := {}

def RomState.store (rom : RomState) (ty : Ty) (vals : Array Fp) (dedup : Bool) :
    RomState × Nat :=
  let w := vals.size
  if dedup then
    match rom.internIndex[(w, vals)]? with
    | some cellIdx =>
      if h : cellIdx < rom.cells.size then
        let c := rom.cells[cellIdx]
        let cells' := rom.cells.set cellIdx ({ c with multiplicity := c.multiplicity + 1 })
        ({ rom with cells := cells' }, c.address)
      else (rom, 0)
    | none =>
      let addr := rom.widthCounts.getD w 0
      let cellIdx := rom.cells.size
      let rec' : RomRecord := { width := w, address := addr, type := ty, value := vals, multiplicity := 1 }
      ({ cells := rom.cells.push rec'
         widthCounts := rom.widthCounts.insert w (addr + 1)
         internIndex := rom.internIndex.insert (w, vals) cellIdx
         addrIndex := rom.addrIndex.insert (w, addr) cellIdx }, addr)
  else
    let addr := rom.widthCounts.getD w 0
    let cellIdx := rom.cells.size
    let rec' : RomRecord := { width := w, address := addr, type := ty, value := vals, multiplicity := 1 }
    ({ cells := rom.cells.push rec'
       widthCounts := rom.widthCounts.insert w (addr + 1)
       internIndex := rom.internIndex.insert (w, vals) cellIdx
       addrIndex := rom.addrIndex.insert (w, addr) cellIdx }, addr)

def RomState.load (rom : RomState) (width addr : Nat) : Option (RomState × Array Fp) :=
  match rom.addrIndex[(width, addr)]? with
  | none => none
  | some cellIdx =>
    if h : cellIdx < rom.cells.size then
      let c := rom.cells[cellIdx]
      let cells' := rom.cells.set cellIdx ({ c with multiplicity := c.multiplicity + 1 })
      some ({ rom with cells := cells' }, c.value)
    else none

/-- Detect a pure `copy`/`jump`/`ret` tail-return suffix following a `call` at `nextPc`
returning the exact `dest` registers, returning the exact folded instruction count `retSteps ≥ 1`
(matching `Aiur.Execution.TailCall` and `crates/aiur/src/execute/dispatch.rs`). -/
def detectTailRetAux (code : Array (Instruction Fp)) :
    Nat → Nat → List Register → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, pc, tracked, steps =>
    match code[pc]? with
    | some (.ret retRegs) =>
      if retRegs == tracked then some (steps + 1) else none
    | some (.jump target) =>
      detectTailRetAux code fuel target tracked (steps + 1)
    | some (.copy dst src) =>
      if src == tracked && dst.length == src.length && dst.Nodup then
        detectTailRetAux code fuel (pc + 1) dst (steps + 1)
      else none
    | _ => none

def detectTailRet (code : Array (Instruction Fp)) (nextPc : Nat) (dest : List Register) :
    Option Nat :=
  detectTailRetAux code (code.size + 1) nextPc dest 0

private def getReg (regs : Array Fp) (r : Register) : Fp :=
  regs.getD r 0

private def setReg (regs : Array Fp) (r : Register) (v : Fp) : Array Fp :=
  if h : r < regs.size then regs.set r v else regs

private def writeRegs (regs : Array Fp) : List Register → Array Fp → Nat → Array Fp
  | [], _, _ => regs
  | r :: rs, vals, idx =>
    writeRegs (setReg regs r (vals.getD idx 0)) rs vals (idx + 1)

private def readRegs (regs : Array Fp) (rs : List Register) : Array Fp :=
  rs.foldl (init := #[]) fun acc r => acc.push (getReg regs r)

private def initRegs (numRegs : Nat) (args : Array Fp) : Array Fp :=
  let n := max numRegs args.size
  let base := Array.replicate n (0 : Fp)
  let rec fill (i : Nat) (arr : Array Fp) : Array Fp :=
    if h : i < args.size then
      fill (i + 1) (setReg arr i args[i])
    else arr
  termination_by args.size - i
  fill 0 base

private def checkTests (regs : Array Fp) : List (Register × Fp) → Bool
  | [] => true
  | (r, expected) :: rest =>
    if getReg regs r == expected then checkTests regs rest else false

/-- Pre-indexed map table for `O(1)` generic static table lookups. -/
structure PreparedMap where
  name : String
  direct : Option DirectMapKind
  rows : Std.HashMap (Array Fp) (Array Fp)

/-- Pre-indexed bytecode program for fast, total, linear-ownership execution. -/
structure PreparedBytecode where
  functions : Array (Execution.Function Fp)
  maps : Array PreparedMap
  tailSteps : Array (Array (Option Nat))
  entries : Std.HashMap String Nat

def prepareBytecode (bc : Bytecode Fp) : PreparedBytecode :=
  let functions := bc.functions.toArray
  let tablesArr := bc.tables.toArray
  let maps := bc.maps.toArray.map fun m =>
    let direct := recognizeDirectMap m.name
    let rows : Std.HashMap (Array Fp) (Array Fp) :=
      match direct with
      | some _ => {}
      | none =>
        match tablesArr[m.input]?, tablesArr[m.output]? with
        | some inT, some outT =>
          (inT.rows.zip outT.rows).foldl (init := {}) fun acc (k, v) =>
            acc.insert k.toArray v.toArray
        | _, _ => {}
    { name := m.name, direct, rows }
  let tailSteps := functions.map fun func =>
    Array.ofFn (n := func.code.size) fun i =>
      match func.code[i] with
      | .call _ _ dest => detectTailRet func.code (i.val + 1) dest
      | _ => none
  let entries := bc.entries.foldl (init := {}) fun acc (name, idx) => acc.insert name idx
  { functions, maps, tailSteps, entries }

/-- Runtime activation frame on the explicit frame stack. -/
structure Frame where
  fnId : Nat
  pc : Nat
  regs : Array Fp
  dest : List Register
  isNoMemo : Bool
  querySlot : Option Nat

/-- Complete runtime state of the clean-room bytecode interpreter. -/
structure RuntimeState where
  frames : Array Frame
  queries : QueryMapState
  rom : RomState
  io : IOBuffer
  instructions : Nat
  maxStackDepth : Nat
  tcoJumps : Nat

/-- Fail-closed `AssertEq` predicate used by both bytecode execution and soundness lemmas. -/
def checkAssertEq (funcName : String) (pc : Nat) (left right : Array Fp)
    (assertion : Assertion) (enforceAll : Bool) : Except ExecError Unit :=
  if assertion.runtimeCheck || enforceAll then
    if left == right then .ok ()
    else .error (.assertionFailed funcName pc assertion.message)
  else .ok ()

theorem checkAssertEq_failClosed {funcName : String} {pc : Nat} {left right : Array Fp}
    {assertion : Assertion} {enforceAll : Bool}
    (hCheck : assertion.runtimeCheck = true ∨ enforceAll = true)
    (hNe : left ≠ right) :
    checkAssertEq funcName pc left right assertion enforceAll =
      .error (.assertionFailed funcName pc assertion.message) := by
  have hcond : (assertion.runtimeCheck || enforceAll) = true := by
    cases hCheck with
    | inl h => simp [h]
    | inr h => simp [h]
  have hbeq : (left == right) = false := by
    cases h : (left == right)
    · rfl
    · exact absurd (eq_of_beq h) hNe
  simp [checkAssertEq, hcond, hbeq]

/-- Tail-recursive, fuel-bounded bytecode execution loop with `O(1)`-stack `NoMemo` TCO,
exact `QueryMap` dedup + multiplicities, interned ROM, and `IOBuffer` hints. -/
def execLoop (pb : PreparedBytecode) (cfg : Config) :
    Nat → RuntimeState → Except ExecError ExecResult
  | 0, _ => .error .outOfFuel
  | fuel + 1, st =>
    let { frames, queries, rom, io, instructions, maxStackDepth, tcoJumps } := st
    if hEmpty : frames.size = 0 then
      .error .emptyStack
    else
      let frame := frames[frames.size - 1]'(by omega)
      let frames := frames.pop
      match pb.functions[frame.fnId]? with
      | none => .error (.invalidCallable "<unknown>" frame.pc frame.fnId)
      | some func =>
        match func.code[frame.pc]? with
        | none => .error (.invalidPc func.name frame.pc)
        | some instr =>
          let instructions := instructions + 1
          match instr with
          | .literal dest val =>
            let frame := { frame with pc := frame.pc + 1, regs := setReg frame.regs dest val }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .copy dest src =>
            let vals := readRegs frame.regs src
            let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest vals 0 }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .neg dest src =>
            let v := (getReg frame.regs src).neg
            let frame := { frame with pc := frame.pc + 1, regs := setReg frame.regs dest v }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .binary dest op left right =>
            let lv := getReg frame.regs left
            let rv := getReg frame.regs right
            let res? : Option Fp := match op with
              | .add => some (lv.add rv)
              | .sub => some (lv.sub rv)
              | .mul => some (lv.mul rv)
              | .div => lv.div? rv
            match res? with
            | none => .error (.divisionByZero func.name frame.pc)
            | some v =>
              let frame := { frame with pc := frame.pc + 1, regs := setReg frame.regs dest v }
              execLoop pb cfg fuel
                { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .guard tests msg =>
            if checkTests frame.regs tests then
              let frame := { frame with pc := frame.pc + 1 }
              execLoop pb cfg fuel
                { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
            else
              .error (.guardFailed func.name frame.pc msg)
          | .branch tests otherwise =>
            let nextPc := if checkTests frame.regs tests then frame.pc + 1 else otherwise
            let frame := { frame with pc := nextPc }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .jump target =>
            let frame := { frame with pc := target }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .ptrEq dest left right =>
            let v : Fp := if getReg frame.regs left == getReg frame.regs right then 1 else 0
            let frame := { frame with pc := frame.pc + 1, regs := setReg frame.regs dest v }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .assertEq left right assertion =>
            let lVals := readRegs frame.regs left
            let rVals := readRegs frame.regs right
            match checkAssertEq func.name frame.pc lVals rVals assertion cfg.enforceAllAssertions with
            | .error e => .error e
            | .ok () =>
              let frame := { frame with pc := frame.pc + 1 }
              execLoop pb cfg fuel
                { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .fail msg =>
            .error (.fail func.name frame.pc msg)
          | .store ty value dest =>
            let vals := readRegs frame.regs value
            let (rom, addr) := rom.store ty vals cfg.dedupRom
            let frame := { frame with pc := frame.pc + 1, regs := setReg frame.regs dest (Fp.ofNat addr) }
            execLoop pb cfg fuel
              { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .load _ty pointer dest =>
            let addr := (getReg frame.regs pointer).toNat
            match rom.load dest.length addr with
            | none => .error (.danglingPointer func.name frame.pc addr)
            | some (rom, vals) =>
              let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest vals 0 }
              execLoop pb cfg fuel
                { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .hint _ty _keyTy key dest channel =>
            let keyVals := readRegs frame.regs key
            let outW := dest.length
            match cfg.staticHints[(channel, keyVals.toList)]? with
            | some outVals =>
              if outVals.length != outW then
                .error (.hintError func.name frame.pc "static hint output width mismatch")
              else
                let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest outVals.toArray 0 }
                execLoop pb cfg fuel
                  { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
            | none =>
              match evalIoHint channel keyVals outW io with
              | some (.ok (outVals, io')) =>
                let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest outVals 0 }
                execLoop pb cfg fuel
                  { frames := frames.push frame, queries, rom, io := io', instructions, maxStackDepth, tcoJumps }
              | some (.error msg) => .error (.hintError func.name frame.pc msg)
              | none =>
                match evalBuiltinHint channel keyVals outW with
                | some (.ok outVals) =>
                  let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest outVals 0 }
                  execLoop pb cfg fuel
                    { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
                | some (.error msg) => .error (.hintError func.name frame.pc msg)
                | none =>
                  .error (.hintError func.name frame.pc s!"unavailable hint channel `{channel}`")
          | .ret value =>
            let retVals := readRegs frame.regs value
            let queries := match frame.querySlot with
              | some slotIdx => queries.finish slotIdx retVals
              | none => queries
            if hDone : frames.size = 0 then
              .ok {
                output := retVals
                queries := queries.toRecords
                memory := rom.cells
                ioBuffer := io
                instructions
                maxStackDepth
                tcoJumps
              }
            else
              let parent := frames[frames.size - 1]'(by omega)
              let frames := frames.pop
              let parent := { parent with regs := writeRegs parent.regs frame.dest retVals 0 }
              execLoop pb cfg fuel
                { frames := frames.push parent, queries, rom, io, instructions, maxStackDepth, tcoJumps }
          | .call callee args dest =>
            let argVals := readRegs frame.regs args
            match pb.functions[callee]? with
            | some calleeFn =>
              let calleePol := cfg.policy callee
              let calleeNoMemo := calleePol == .noMemo
              if calleeNoMemo then
                let tailRet := (pb.tailSteps[frame.fnId]?.bind (·[frame.pc]?)).join
                match frame.isNoMemo, tailRet with
                | true, some retSteps =>
                  -- `NoMemo -> NoMemo` O(1)-stack tail-call reuse matching `TailCall.stepTco`!
                  let reused : Frame := {
                    fnId := callee
                    pc := 0
                    regs := initRegs calleeFn.registers argVals
                    dest := frame.dest
                    isNoMemo := true
                    querySlot := none
                  }
                  execLoop pb cfg fuel {
                    frames := frames.push reused
                    queries, rom, io
                    instructions := instructions + retSteps
                    maxStackDepth
                    tcoJumps := tcoJumps + 1
                  }
                | _, _ =>
                  let curDepth := frames.size + 1
                  match TailCall.checkFrameDepth curDepth cfg.maxFrameDepth with
                  | .error _ => .error (.frameDepthExceeded curDepth cfg.maxFrameDepth)
                  | .ok () =>
                    let caller' := { frame with pc := frame.pc + 1 }
                    let child : Frame := {
                      fnId := callee
                      pc := 0
                      regs := initRegs calleeFn.registers argVals
                      dest
                      isNoMemo := true
                      querySlot := none
                    }
                    let frames := (frames.push caller').push child
                    execLoop pb cfg fuel {
                      frames, queries, rom, io, instructions
                      maxStackDepth := max maxStackDepth frames.size
                      tcoJumps
                    }
              else
                -- Memoized function call: check `QueryMap` for hit or cycle.
                match queries.index[(callee, argVals)]? with
                | some slotIdx =>
                  match queries.entries[slotIdx]? with
                  | some { status := .done outVals, .. } =>
                    let queries := queries.bumpHit slotIdx
                    let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest outVals 0 }
                    execLoop pb cfg fuel
                      { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }
                  | _ =>
                    .error (.recursiveCycle func.name frame.pc calleeFn.name)
                | none =>
                  let curDepth := frames.size + 1
                  match TailCall.checkFrameDepth curDepth cfg.maxFrameDepth with
                  | .error _ => .error (.frameDepthExceeded curDepth cfg.maxFrameDepth)
                  | .ok () =>
                    let (queries, slotIdx) := queries.start callee calleeFn.name argVals
                    let caller' := { frame with pc := frame.pc + 1 }
                    let child : Frame := {
                      fnId := callee
                      pc := 0
                      regs := initRegs calleeFn.registers argVals
                      dest
                      isNoMemo := false
                      querySlot := some slotIdx
                    }
                    let frames := (frames.push caller').push child
                    execLoop pb cfg fuel {
                      frames, queries, rom, io, instructions
                      maxStackDepth := max maxStackDepth frames.size
                      tcoJumps
                    }
            | none =>
              -- Static map call (`callee ≥ pb.functions.size`)
              let mapIdx := callee - pb.functions.size
              match pb.maps[mapIdx]? with
              | none => .error (.invalidCallable func.name frame.pc callee)
              | some mp =>
                let mapRes : Except String (Array Fp) :=
                  match mp.direct with
                  | some kind => (evalDirectMap kind argVals).map Prod.snd
                  | none =>
                    match mp.rows[argVals]? with
                    | some out => .ok out
                    | none => .error "no table entry for map input"
                match mapRes with
                | .error _ => .error (.missingMapEntry func.name frame.pc mp.name)
                | .ok outVals =>
                  let queries := queries.recordMapCall callee mp.name argVals outVals
                  let frame := { frame with pc := frame.pc + 1, regs := writeRegs frame.regs dest outVals 0 }
                  execLoop pb cfg fuel
                    { frames := frames.push frame, queries, rom, io, instructions, maxStackDepth, tcoJumps }

/-- Execute a compiled `Aiur.Execution.Bytecode Fp` from `entry` with flat `Fp` arguments. -/
def runBytecode (bc : Bytecode Fp) (entry : String) (args : Array Fp)
    (cfg : Config := {}) : Except ExecError ExecResult :=
  let pb := prepareBytecode bc
  match pb.entries[entry]? with
  | none => .error (.unknownEntry entry)
  | some entryId =>
    match pb.functions[entryId]? with
    | some entryFn =>
      let isNoMemo := cfg.policy entryId == .noMemo
      let (queries, slotOpt) :=
        if isNoMemo then ({}, none)
        else
          let (q, s) := ({} : QueryMapState).start entryId entryFn.name args
          (q, some s)
      let initFrame : Frame := {
        fnId := entryId
        pc := 0
        regs := initRegs entryFn.registers args
        dest := []
        isNoMemo
        querySlot := slotOpt
      }
      execLoop pb cfg cfg.fuel {
        frames := #[initFrame]
        queries
        rom := {}
        io := cfg.ioBuffer
        instructions := 0
        maxStackDepth := 1
        tcoJumps := 0
      }
    | none =>
      let mapIdx := entryId - pb.functions.size
      match pb.maps[mapIdx]? with
      | none => .error (.unknownEntry entry)
      | some mp =>
        let mapRes : Except String (Array Fp) :=
          match mp.direct with
          | some kind => (evalDirectMap kind args).map Prod.snd
          | none =>
            match mp.rows[args]? with
            | some out => .ok out
            | none => .error "no table entry for map input"
        match mapRes with
        | .error _ => .error (.missingMapEntry entry 0 mp.name)
        | .ok outVals =>
          let queries := ({} : QueryMapState).recordMapCall entryId mp.name args outVals
          .ok {
            output := outVals
            queries := queries.toRecords
            memory := #[]
            ioBuffer := cfg.ioBuffer
            instructions := 1
            maxStackDepth := 1
            tcoJumps := 0
          }

/-- Compile a top-level `Aiur.Program Fp` via `Aiur.Execution.compile` and run it
through the clean-room bytecode interpreter. -/
def runProgram (prog : Aiur.Program Fp) (entry : String) (args : Array Fp)
    (cfg : Config := {}) : Except ExecError ExecResult :=
  match Aiur.Execution.compile prog [entry] with
  | .error e => .error (.invalidProgram e)
  | .ok bc => runBytecode bc entry args cfg

/-! ## 5. Stage-1 Clean-Room Trace-Plan Row Evaluator (8 `Aiur.Trace.Operation` Ops) -/

/-- Evaluate a polynomial expression over a witness row in `Fp`. -/
def evalPolyFp (witnesses : Array Fp) : Aiur.Optimized.Polynomial Fp → Fp
  | .const c => c
  | .var id => witnesses.getD id 0
  | .add a b => (evalPolyFp witnesses a).add (evalPolyFp witnesses b)
  | .sub a b => (evalPolyFp witnesses a).sub (evalPolyFp witnesses b)
  | .mul a b => (evalPolyFp witnesses a).mul (evalPolyFp witnesses b)

/-- Build a name-and-argument query lookup table from a finished `ExecResult`. -/
def buildQueryLookup (res : ExecResult) : Std.HashMap (String × Array Fp) (Array Fp) :=
  res.queries.foldl (init := {}) fun acc q => acc.insert (q.name, q.args) q.output

/-- Build a frozen ROM lookup table from a finished `ExecResult`. -/
def buildRomLookup (res : ExecResult) :
    Std.HashMap (Nat × Array Fp) Nat × Std.HashMap (Nat × Nat) (Array Fp) :=
  res.memory.foldl (init := ({}, {})) fun (byVal, byAddr) c =>
    (byVal.insert (c.width, c.value) c.address, byAddr.insert (c.width, c.address) c.value)

/-- Populate one Stage-1 circuit witness row by interpreting all 8 `Aiur.Trace.Operation`
constructors against frozen `QueryMap`, ROM, and `IOBuffer` tables. -/
def evalTraceSteps
    (steps : Array (Aiur.Trace.Step Fp))
    (scopes : Array (Aiur.Optimized.Scope Fp))
    (initWitnesses : Array Fp)
    (queryLookup : Std.HashMap (String × Array Fp) (Array Fp))
    (romByVal : Std.HashMap (Nat × Array Fp) Nat)
    (romByAddr : Std.HashMap (Nat × Nat) (Array Fp))
    (io : IOBuffer := {})
    (staticHints : Std.HashMap (String × List Fp) (List Fp) := {}) :
    Except String (Array Fp) :=
  steps.foldlM (init := initWitnesses) fun w step => do
    let active : Bool :=
      match scopes[step.scope]? with
      | some sc => (evalPolyFp w sc.activation).val != 0
      | none => true
    if !active then
      return w
    match step.operation with
    | .assign dest polys =>
      let vals := polys.toArray.map (evalPolyFp w)
      return writeRegs w dest vals 0
    | .inverse dest poly =>
      let v := evalPolyFp w poly
      if v.val == 0 then throw "trace inverse of zero in active scope"
      return setReg w dest v.inv
    | .choose dest testGroups =>
      let rec pick (groups : List (List (Aiur.Optimized.Polynomial Fp)))
          (chosen : Bool) (acc : Array Fp) : Array Fp :=
        match groups with
        | [] => acc
        | g :: gs =>
          if chosen then pick gs true (acc.push 0)
          else
            let ok := g.all fun p => (evalPolyFp w p).val == 0
            if ok then pick gs true (acc.push 1)
            else pick gs false (acc.push 0)
      let indicators := pick testGroups false #[]
      return writeRegs w dest indicators 0
    | .failure dest diffs =>
      let vals := diffs.toArray.map fun p => (evalPolyFp w p).inv
      return writeRegs w dest vals 0
    | .call name argPolys dest =>
      let args := argPolys.toArray.map (evalPolyFp w)
      match queryLookup[(name, args)]? with
      | some out => return writeRegs w dest out 0
      | none => throw s!"trace call missing query `{name}`"
    | .store _ty valPolys dest =>
      let vals := valPolys.toArray.map (evalPolyFp w)
      match romByVal[(vals.size, vals)]? with
      | some addr => return setReg w dest (Fp.ofNat addr)
      | none => throw "trace store missing ROM cell"
    | .load _ty addrPoly dest =>
      let addr := (evalPolyFp w addrPoly).toNat
      match romByAddr[(dest.length, addr)]? with
      | some vals => return writeRegs w dest vals 0
      | none => throw s!"trace load missing ROM cell at {addr}"
    | .hint _site _ty _keyTy keyPolys dest channel =>
      let keyVals := keyPolys.toArray.map (evalPolyFp w)
      match staticHints[(channel, keyVals.toList)]? with
      | some out => return writeRegs w dest out.toArray 0
      | none =>
        match evalIoHint channel keyVals dest.length io with
        | some (.ok (out, _)) => return writeRegs w dest out 0
        | some (.error msg) => throw msg
        | none =>
          match evalBuiltinHint channel keyVals dest.length with
          | some (.ok out) => return writeRegs w dest out 0
          | some (.error msg) => throw msg
          | none => throw s!"trace hint unavailable `{channel}`"

/-! ## 6. Formal Soundness & Agreement Theorems -/

/-! ### 6.1 Source-AST Clean-Room Evaluator & Soundness Against `Aiur.Eval` / `Aiur.Semantics` -/

/-- Lift a `SourceValue Fp` to `SourceValue GF` by embedding field leaves via `Fp.toZMod`
while keeping `Nat` heap addresses intact. -/
def liftSourceValue : SourceValue Fp → SourceValue GF
  | .field x => .field x.toZMod
  | .tuple items => .tuple (items.map liftSourceValue)
  | .ptr target addr => .ptr target addr
  | .construct name ctor args => .construct name ctor (args.map liftSourceValue)
termination_by v => sizeOf v

/-- Project a `SourceValue GF` back to `SourceValue Fp` via `Fp.ofZMod`. -/
def projectSourceValue : SourceValue GF → SourceValue Fp
  | .field z => .field (Fp.ofZMod z)
  | .tuple items => .tuple (items.map projectSourceValue)
  | .ptr target addr => .ptr target addr
  | .construct name ctor args => .construct name ctor (args.map projectSourceValue)
termination_by v => sizeOf v

/-- Lift a `List (SourceValue Fp)` to `List (SourceValue GF)`. -/
def liftHeap (heap : Heap Fp) : Heap GF := heap.map liftSourceValue

/-- Lift a local `Environment Fp Nat` to `Environment GF Nat`. -/
def liftEnv (env : Environment Fp Nat) : Environment GF Nat :=
  env.map fun (k, v) => (k, liftSourceValue v)

/-- Clean-room hint provider over `Fp`. -/
abbrev CleanHintProvider (decls : Declarations) :=
  String → SourceValue Fp → (type : Ty) →
    Except HintError { value : Constant Fp // value.WellTyped decls type }

def CleanHintProvider.unavailable {decls : Declarations} : CleanHintProvider decls :=
  fun _ _ _ => .error .unavailable

/-- Clean-room monad over `Fp` heaps (exact `Fp` mirror of `Aiur.Evaluation`). -/
abbrev CleanEval := StateT (Heap Fp) (Except EvalError)

/-- `evalPtrEq` over `Fp` (matching `Aiur.evalPtrEq` over `GF`). -/
def evalPtrEqFp (heap : Heap Fp) (left right : SourceValue Fp) :
    Except EvalError (SourceValue Fp) :=
  match left, right with
  | .ptr t₁ a₁, .ptr t₂ a₂ =>
    if t₁ ≠ t₂ then .error (.memoryTypeMismatch t₁ t₂)
    else if a₁ ≥ heap.length then .error (.danglingPointer a₁)
    else if a₂ ≥ heap.length then .error (.danglingPointer a₂)
    else .ok (.field (if a₁ = a₂ then 1 else 0))
  | _, _ => .error .expectedPointer

/-- Clean-room fuel-bounded source evaluator over `Fp` (mirrors `Aiur.evalExprWith`
without requiring `Field Fp` or `ZMod` arithmetic at runtime). -/
def evalCleanExpr (program : Program Fp) (hints : CleanHintProvider program.enums)
    (locals : Environment Fp Nat) : Nat → Expr Fp → CleanEval (SourceValue Fp)
  | 0, _ => throw .outOfFuel
  | fuel + 1, expr => do
    match expr with
    | .literal value => return .field value
    | .var name =>
      let some (_, value) := locals.find? (·.1 == name) | throw (.unboundVariable name)
      return value
    | .tuple items => return .tuple (← items.mapM (evalCleanExpr program hints locals fuel))
    | .construct name ctor args =>
      return .construct name ctor (← args.mapM (evalCleanExpr program hints locals fuel))
    | .project value index => liftM (projectValue (← evalCleanExpr program hints locals fuel value) index)
    | .letValue pattern value body =>
      let value ← evalCleanExpr program hints locals fuel value
      let some bindings := pattern.bindings value | throw .patternMismatch
      evalCleanExpr program hints (bindings ++ locals) fuel body
    | .store value =>
      let value ← evalCleanExpr program hints locals fuel value
      let heap ← get
      set (heap ++ [value])
      return .ptr value.type heap.length
    | .load pointer =>
      let pointer ← evalCleanExpr program hints locals fuel pointer
      liftM (loadValue (← get) pointer)
    | .hint type key channel =>
      let key ← evalCleanExpr program hints locals fuel key
      let value ← liftM ((hints channel key type).mapError EvalError.hint)
      return value.val.toValue
    | .neg value => liftM (evalNegFp (← evalCleanExpr program hints locals fuel value))
    | .assertEq op left right =>
      liftM (evalAssertEq op (← evalCleanExpr program hints locals fuel left)
                             (← evalCleanExpr program hints locals fuel right))
    | .ptrEq left right =>
      let lv ← evalCleanExpr program hints locals fuel left
      let rv ← evalCleanExpr program hints locals fuel right
      liftM (evalPtrEqFp (← get) lv rv)
    | .binary op left right =>
      liftM (evalBinOpFp op (← evalCleanExpr program hints locals fuel left)
                            (← evalCleanExpr program hints locals fuel right))
    | .call name args =>
      let values ← args.mapM (evalCleanExpr program hints locals fuel)
      let (bindings, body) ← liftM (prepareCall program name values)
      evalCleanExpr program hints bindings fuel body
    | .matchValue scrutinee arms =>
      let value ← evalCleanExpr program hints locals fuel scrutinee
      let some (bindings, body) := selectArm value arms | throw .noMatchingArm
      evalCleanExpr program hints (bindings ++ locals) fuel body

/-- Clean-room top-level source evaluator over `Fp`. -/
def evalCleanProgram (program : Program Fp) (name : String)
    (args : List (SourceValue Fp)) (fuel : Nat := 1000)
    (hints : CleanHintProvider program.enums := CleanHintProvider.unavailable) :
    Except EvalError (SourceValue Fp × Heap Fp) := do
  checkEntry program name
  let (bindings, body) ← prepareCall program name args
  evalCleanExpr program hints bindings fuel body []

private theorem projectSourceValue_liftSourceValue (v : SourceValue Fp) :
    projectSourceValue (liftSourceValue v) = v := by
  induction v using Value.rec
    (motive_2 := fun vs => vs.map (fun x => projectSourceValue (liftSourceValue x)) = vs) with
  | field x => simp [liftSourceValue, projectSourceValue, Fp.ofZMod_toZMod]
  | ptr t a => simp [liftSourceValue, projectSourceValue]
  | tuple xs ih =>
    simp only [liftSourceValue, projectSourceValue, List.map_map, Function.comp_def]
    exact congrArg Value.tuple ih
  | construct n c xs ih =>
    simp only [liftSourceValue, projectSourceValue, List.map_map, Function.comp_def]
    exact congrArg (Value.construct n c) ih
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem liftSourceValue_injective : Function.Injective liftSourceValue := by
  intro a b h
  have := congrArg projectSourceValue h
  simpa [projectSourceValue_liftSourceValue] using this

private theorem liftSourceValue_type (v : SourceValue Fp) :
    (liftSourceValue v).type = v.type := by
  induction v using Value.rec
    (motive_2 := fun vs => vs.map (fun x => (liftSourceValue x).type) = vs.map Value.type) with
  | field x => simp [liftSourceValue, Value.type]
  | ptr t a => simp [liftSourceValue, Value.type]
  | tuple xs ih =>
    simp only [liftSourceValue, Value.type, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple ih
  | construct name ctor args _ => simp [liftSourceValue, Value.type]
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem liftSourceValue_pointerFree (v : SourceValue Fp) :
    (liftSourceValue v).pointerFree = v.pointerFree := by
  induction v using Value.rec
    (motive_2 := fun vs => vs.map (fun x => (liftSourceValue x).pointerFree) = vs.map Value.pointerFree) with
  | field x => simp [liftSourceValue, Value.pointerFree]
  | ptr t a => simp [liftSourceValue, Value.pointerFree]
  | tuple xs ih =>
    simp only [liftSourceValue, Value.pointerFree, List.map_map, Function.comp_def]
    exact congrArg (fun bs => bs.all id) ih
  | construct name ctor args ih =>
    simp only [liftSourceValue, Value.pointerFree, List.map_map, Function.comp_def]
    exact congrArg (fun bs => bs.all id) ih
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem liftSourceValue_constant_toValue (c : Constant Fp) :
    liftSourceValue c.toValue = (c.map Fp.toZMod).toValue := by
  induction c using Value.rec
    (motive_2 := fun cs => cs.map (fun x => liftSourceValue (Constant.toValue x)) =
      cs.map (fun x => Constant.toValue (Constant.map Fp.toZMod x))) with
  | field x => simp [Constant.toValue, Value.mapAddress, liftSourceValue, Constant.map]
  | ptr _ addr => nomatch addr
  | tuple xs ih =>
    simp only [Constant.toValue, Value.mapAddress, liftSourceValue, Constant.map,
      List.map_map, Function.comp_def] at ih ⊢
    exact congrArg Value.tuple ih
  | construct name ctor args ih =>
    simp only [Constant.toValue, Value.mapAddress, liftSourceValue, Constant.map,
      List.map_map, Function.comp_def] at ih ⊢
    exact congrArg (Value.construct name ctor) ih
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem constant_map_toExpr (c : Constant Fp) :
    (c.map Fp.toZMod).toExpr = c.toExpr.map Fp.toZMod := by
  induction c using Value.rec
    (motive_2 := fun cs => cs.map (fun x => Constant.toExpr (Constant.map Fp.toZMod x)) =
      cs.map (fun x => Expr.map Fp.toZMod (Constant.toExpr x))) with
  | field x => simp [Constant.map, Constant.toExpr, Expr.map]
  | ptr _ addr => nomatch addr
  | tuple xs ih =>
    simp only [Constant.map, Constant.toExpr, Expr.map, List.map_map, Function.comp_def]
    exact congrArg Expr.tuple ih
  | construct name ctor args ih =>
    simp only [Constant.map, Constant.toExpr, Expr.map, List.map_map, Function.comp_def]
    exact congrArg (Expr.construct name ctor) ih
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem constant_map_type (c : Constant Fp) :
    (Constant.map Fp.toZMod c).type = c.type := by
  induction c using Value.rec
    (motive_2 := fun cs => cs.map (fun x => (Constant.map Fp.toZMod x).type) = cs.map Value.type) with
  | field x => simp [Constant.map, Value.type]
  | ptr _ addr => nomatch addr
  | tuple xs ih =>
    simp only [Constant.map, Value.type, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple ih
  | construct name ctor args _ => simp [Constant.map, Value.type]
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem constant_map_wellFormed (decls : Declarations) (c : Constant Fp) :
    (Constant.map Fp.toZMod c).wellFormed decls = c.wellFormed decls := by
  induction c using Value.rec
    (motive_2 := fun cs => cs.map (fun x => (Constant.map Fp.toZMod x).wellFormed decls) =
      cs.map (Value.wellFormed decls)) with
  | field x => simp [Constant.map, Value.wellFormed]
  | ptr _ addr => nomatch addr
  | tuple xs ih =>
    simp only [Constant.map, Value.wellFormed, List.map_map, Function.comp_def]
    exact congrArg (fun bs => bs.all id) ih
  | construct name ctor args ih =>
    simp only [Constant.map, Value.wellFormed, List.map_map, Function.comp_def]
    cases decls.findConstructor? name ctor with
    | none => rfl
    | some cd =>
      simp only []
      have hty : args.map (fun x => (Constant.map Fp.toZMod x).type) = args.map Value.type :=
        List.map_congr_left fun x _ => constant_map_type x
      rw [hty, ih]
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem liftSourceValue_wellFormed (decls : Declarations) (v : SourceValue Fp) :
    (liftSourceValue v).wellFormed decls = v.wellFormed decls := by
  induction v using Value.rec
    (motive_2 := fun vs => vs.map (fun x => (liftSourceValue x).wellFormed decls) =
      vs.map (Value.wellFormed decls)) with
  | field x => simp [liftSourceValue, Value.wellFormed]
  | ptr t a => simp [liftSourceValue, Value.wellFormed]
  | tuple xs ih =>
    simp only [liftSourceValue, Value.wellFormed, List.map_map, Function.comp_def]
    exact congrArg (fun bs => bs.all id) ih
  | construct name ctor args ih =>
    simp only [liftSourceValue, Value.wellFormed, List.map_map, Function.comp_def]
    cases decls.findConstructor? name ctor with
    | none => rfl
    | some cd =>
      simp only []
      have hty : args.map (fun x => (liftSourceValue x).type) = args.map Value.type :=
        List.map_congr_left fun x _ => liftSourceValue_type x
      rw [hty, ih]
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem constant_map_hasType (decls : Declarations) (c : Constant Fp) (ty : Ty) :
    (Constant.map Fp.toZMod c).hasType decls ty = c.hasType decls ty := by
  unfold Value.hasType
  rw [constant_map_type, constant_map_wellFormed]

private theorem liftSourceValue_toConstant? (v : SourceValue Fp) :
    (liftSourceValue v).toConstant? = v.toConstant?.map (Constant.map Fp.toZMod) := by
  induction v using Value.rec
    (motive_2 := fun vs =>
      (vs.map liftSourceValue).mapM Value.toConstant? =
        (vs.mapM Value.toConstant?).map (List.map (Constant.map Fp.toZMod))) with
  | field x => simp [liftSourceValue, Value.toConstant?, Constant.map]
  | ptr t a => simp [liftSourceValue, Value.toConstant?]
  | tuple xs ih =>
    simp only [liftSourceValue, Value.toConstant?, ih]
    cases xs.mapM Value.toConstant? <;> simp [Constant.map]
  | construct name ctor args ih =>
    simp only [liftSourceValue, Value.toConstant?, ih]
    cases args.mapM Value.toConstant? <;> simp [Constant.map]
  | nil => rfl
  | cons x xs ihx ihxs =>
    simp only [List.map_cons, List.mapM_cons, ihx, ihxs]
    cases hx : x.toConstant? with
    | none => simp
    | some cx =>
      cases hxs : xs.mapM Value.toConstant? <;> simp

private theorem constant_map_ofZMod_toZMod (c : Constant Fp) :
    Constant.map Fp.ofZMod (Constant.map Fp.toZMod c) = c := by
  induction c using Value.rec
    (motive_2 := fun cs => cs.map (fun x => Constant.map Fp.ofZMod (Constant.map Fp.toZMod x)) = cs) with
  | field x => simp [Constant.map, Fp.ofZMod_toZMod]
  | ptr _ addr => nomatch addr
  | tuple xs ih =>
    simp only [Constant.map, List.map_map, Function.comp_def]
    exact congrArg Value.tuple ih
  | construct n c xs ih =>
    simp only [Constant.map, List.map_map, Function.comp_def]
    exact congrArg (Value.construct n c) ih
  | nil => rfl
  | cons x xs ihx ihxs => exact congrArg₂ List.cons ihx ihxs

private theorem constant_map_injective : Function.Injective (Constant.map Fp.toZMod) := by
  intro a b h
  have := congrArg (Constant.map Fp.ofZMod) h
  simpa [constant_map_ofZMod_toZMod] using this

private theorem pattern_bindings_lift (pat : Pattern Fp) (v : SourceValue Fp) :
    (pat.map Fp.toZMod).bindings (liftSourceValue v) =
      (pat.bindings v).map liftEnv := by
  cases pat with
  | wildcard => simp [Pattern.map, Pattern.bindings, liftEnv]
  | bind name => simp [Pattern.map, Pattern.bindings, liftEnv]
  | literal x =>
    cases v with
    | field y =>
      simp only [Pattern.map, liftSourceValue, Pattern.bindings]
      by_cases hxy : x = y
      · subst hxy; simp [liftEnv]
      · have hne : x.toZMod ≠ y.toZMod := fun h => hxy (Fp.toZMod_injective h)
        simp [hxy, hne]
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Pattern.map, liftSourceValue, Pattern.bindings]
  | tuple ps =>
    cases v with
    | tuple vs =>
      simp only [Pattern.map, liftSourceValue, Pattern.bindings]
      exact pattern_bindingsList_lift ps vs
    | field _ | ptr _ _ | construct _ _ _ => simp [Pattern.map, liftSourceValue, Pattern.bindings]
  | construct n c ps =>
    cases v with
    | construct n' c' vs =>
      simp only [Pattern.map, liftSourceValue, Pattern.bindings]
      split_ifs with hnc
      · exact pattern_bindingsList_lift ps vs
      · rfl
    | field _ | tuple _ | ptr _ _ => simp [Pattern.map, liftSourceValue, Pattern.bindings]
termination_by sizeOf pat
where
  pattern_bindingsList_lift (ps : List (Pattern Fp)) (vs : List (SourceValue Fp)) :
      Pattern.bindingsList (ps.map (Pattern.map Fp.toZMod)) (vs.map liftSourceValue) =
        (Pattern.bindingsList ps vs).map liftEnv := by
    cases ps with
    | nil => cases vs <;> simp [Pattern.bindingsList, liftEnv]
    | cons p ps' =>
      cases vs with
      | nil => simp [Pattern.bindingsList]
      | cons v vs' =>
        simp only [List.map_cons, Pattern.bindingsList]
        rw [pattern_bindings_lift p v, pattern_bindingsList_lift ps' vs']
        cases h1 : p.bindings v with
        | none => simp
        | some b1 =>
          cases h2 : Pattern.bindingsList ps' vs' with
          | none => simp
          | some b2 => simp [liftEnv]
  termination_by sizeOf ps

private theorem selectArm_lift (v : SourceValue Fp) (arms : List (Pattern Fp × Expr Fp)) :
    selectArm (liftSourceValue v) (arms.map fun arm => (arm.1.map Fp.toZMod, arm.2.map Fp.toZMod)) =
      (selectArm v arms).map fun (b, e) => (liftEnv b, e.map Fp.toZMod) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    rcases arm with ⟨p, e⟩
    simp only [List.map_cons, selectArm, pattern_bindings_lift]
    cases p.bindings v with
    | none => simpa using ih
    | some b => rfl

private theorem find_liftEnv (env : Environment Fp Nat) (name : String) :
    (liftEnv env).find? (·.1 == name) =
      (env.find? (·.1 == name)).map fun (k, v) => (k, liftSourceValue v) := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [liftEnv, List.map_cons, List.find?_cons]
    cases (k == name) <;> simpa [liftEnv] using ih

private theorem forIn_zip_map {α β γ : Type} {m : Type → Type} [Monad m]
    (g : β → γ)
    (f₁ : α × γ → PUnit → m (ForInStep PUnit))
    (f₂ : α × β → PUnit → m (ForInStep PUnit))
    (hfg : ∀ a b, f₁ (a, g b) PUnit.unit = f₂ (a, b) PUnit.unit) :
    ∀ (xs : List α) (ys : List β),
      forIn (xs.zip (ys.map g)) PUnit.unit f₁ = forIn (xs.zip ys) PUnit.unit f₂
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, List.zip_cons_cons, List.forIn_cons, hfg x y]
    congr 1; funext s
    cases s with
    | done _ => rfl
    | yield u => cases u; exact forIn_zip_map g f₁ f₂ hfg xs ys

private theorem lookupMap_lift (program : Program Fp) (name : String)
    (args : List (SourceValue Fp)) (res : Constant Fp)
    (h : lookupMap program name args = .ok res) :
    lookupMap (program.map Fp.toZMod) name (args.map liftSourceValue) =
      .ok (res.map Fp.toZMod) := by
  unfold lookupMap at h ⊢
  have hMap : (program.map Fp.toZMod).findMap? name = program.findMap? name := rfl
  rw [hMap]
  cases hm : program.findMap? name with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, bind, Except.bind, pure, Except.pure] at h ⊢
    by_cases hlen : (m.params.length != args.length) = true
    · simp [hlen] at h
    · simp only [List.length_map, hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · cases h
      · rename_i heq
        split
        · rename_i heqG
          have hEq := heqG.symm.trans ((forIn_zip_map liftSourceValue _ _ (fun a b => by
            simp only [liftSourceValue_type, liftSourceValue_wellFormed]; rfl) m.params args).trans heq)
          cases hEq
        have htc : (Value.tuple (args.map liftSourceValue)).toConstant? =
            (Value.tuple args).toConstant?.map (Constant.map Fp.toZMod) := by
          simpa [liftSourceValue] using liftSourceValue_toConstant? (.tuple args)
        rw [htc]
        cases hk : (Value.tuple args).toConstant? with
        | none => simp [hk] at h
        | some key =>
          simp only [hk, Option.map_some] at h ⊢
          have hrows : (program.map Fp.toZMod).mapRows m =
              (program.mapRows m).map fun (r1, r2) => (r1.map Fp.toZMod, r2.map Fp.toZMod) := by
            unfold Program.mapRows Program.findTable? Program.map
            simp only []
            have hfind : ∀ (ts : List (Aiur.Table Fp)) (tn : String),
                (ts.map fun t => { t with rows := t.rows.map (Constant.map Fp.toZMod) }).find? (·.name == tn) =
                (ts.find? (·.name == tn)).map fun t => { t with rows := t.rows.map (Constant.map Fp.toZMod) } := by
              intro ts tn
              induction ts with
              | nil => rfl
              | cons t ts' ih =>
                simp only [List.map_cons, List.find?_cons]
                cases (t.name == tn) <;> simpa using ih
            rw [hfind program.tables m.input, hfind program.tables m.output]
            cases program.tables.find? (·.name == m.input) with
            | none => rfl
            | some tin =>
              cases program.tables.find? (·.name == m.output) with
              | none => rfl
              | some tout =>
                simp only [Option.map_some]
                clear * -
                generalize tin.rows = r1
                generalize tout.rows = r2
                induction r1 generalizing r2 with
                | nil => rfl
                | cons a as ih =>
                  cases r2 with
                  | nil => rfl
                  | cons b bs => simp [List.zip_cons_cons, ih]
          rw [hrows]
          have hfindRow : ∀ (rs : List (Constant Fp × Constant Fp)),
              (rs.map fun (r1, r2) => (r1.map Fp.toZMod, r2.map Fp.toZMod)).find?
                (fun row => decide (row.1 = key.map Fp.toZMod)) =
              (rs.find? (fun row => decide (row.1 = key))).map
                fun (r1, r2) => (r1.map Fp.toZMod, r2.map Fp.toZMod) := by
            intro rs
            induction rs with
            | nil => rfl
            | cons r rs' ih =>
              rcases r with ⟨r1, r2⟩
              simp only [List.map_cons, List.find?_cons]
              by_cases heq : r1 = key
              · subst heq; simp
              · have hne : r1.map Fp.toZMod ≠ key.map Fp.toZMod :=
                  fun h' => heq (constant_map_injective h')
                simp [heq, hne, ih]
          rw [hfindRow]
          cases hrow : (program.mapRows m).find? (fun row => decide (row.1 = key)) with
          | none => simp [hrow] at h
          | some pair =>
            rcases pair with ⟨r1, r2⟩
            simp only [hrow, Option.map_some] at h ⊢
            change (if !(r2.map Fp.toZMod).hasType program.enums m.result then
                throw (EvalError.invalidMap name) else pure (r2.map Fp.toZMod)) = Except.ok (res.map Fp.toZMod)
            rw [constant_map_hasType]
            by_cases hty : r2.hasType program.enums m.result
            · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                pure, Except.pure, Except.ok.injEq] at h ⊢
              rw [h]
            · simp [hty] at h

private theorem findFunction_map (program : Program Fp) (name : String) :
    (program.map Fp.toZMod).findFunction? name =
      (program.findFunction? name).map (Function.map Fp.toZMod) := by
  unfold Program.findFunction? Program.map
  simp only []
  induction program.functions with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hname : (Function.map Fp.toZMod f).name = f.name := rfl
    rw [hname]
    cases (f.name == name) <;> simp [ih]

private theorem prepareCall_lift (program : Program Fp) (name : String)
    (args : List (SourceValue Fp)) (locals : Environment Fp Nat) (body : Expr Fp)
    (h : prepareCall program name args = .ok (locals, body)) :
    prepareCall (program.map Fp.toZMod) name (args.map liftSourceValue) =
      .ok (liftEnv locals, body.map Fp.toZMod) := by
  unfold prepareCall at h ⊢
  rw [findFunction_map]
  cases hf : program.findFunction? name with
  | none =>
    simp only [hf, Option.map_none, bind, Except.bind, pure, Except.pure] at h ⊢
    cases hl : lookupMap program name args with
    | error e => simp [hl] at h
    | ok c =>
      simp only [hl, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [lookupMap_lift program name args c hl]
      simp [liftEnv, constant_map_toExpr]
  | some func =>
    simp only [hf, Option.map_some, Function.map, bind, Except.bind, pure, Except.pure] at h ⊢
    by_cases hlen : (func.params.length != args.length) = true
    · simp [hlen] at h
    · simp only [List.length_map, hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · cases h
      · rename_i heq
        split
        · rename_i heqG
          have hEq := heqG.symm.trans ((forIn_zip_map liftSourceValue _ _ (fun a b => by
            simp only [liftSourceValue_type, liftSourceValue_wellFormed]; rfl) func.params args).trans heq)
          cases hEq
        simp only [Except.ok.injEq, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        clear * -
        unfold liftEnv
        generalize func.params.map Prod.fst = ns
        induction ns generalizing args with
        | nil => rfl
        | cons n ns' ih =>
          cases args with
          | nil => rfl
          | cons a as' => simp [List.zip_cons_cons, ih]

/-- Lift a clean-room `Fp` hint provider to a `GF` `HintProvider`. -/
def liftHintProvider {decls : Declarations} (h : CleanHintProvider decls) :
    HintProvider GF decls :=
  fun channel key ty =>
    match h channel (projectSourceValue key) ty with
    | .error e => .error e
    | .ok ⟨c, hc⟩ =>
      .ok ⟨c.map Fp.toZMod, by
        change (Constant.map Fp.toZMod c).hasType decls ty = true
        rw [constant_map_hasType]
        exact hc⟩

private theorem liftHintProvider_apply {decls : Declarations} (h : CleanHintProvider decls)
    (ch : String) (k : SourceValue Fp) (ty : Ty) (c : Constant Fp) (hc : c.WellTyped decls ty)
    (hok : h ch k ty = .ok ⟨c, hc⟩) :
    liftHintProvider h ch (liftSourceValue k) ty =
      .ok ⟨c.map Fp.toZMod, by
        change (Constant.map Fp.toZMod c).hasType decls ty = true
        rw [constant_map_hasType]; exact hc⟩ := by
  simp [liftHintProvider, projectSourceValue_liftSourceValue, hok]

private theorem CleanEval.bind_ok {α β : Type} {first : CleanEval α} {next : α → CleanEval β}
    {before after : Heap Fp} {result : β} :
    (first >>= next) before = .ok (result, after) ↔
      ∃ value middle, first before = .ok (value, middle) ∧ next value middle = .ok (result, after) :=
  Aiur.Evaluation.bind_ok

/-- **Main Source-Semantics Agreement Theorem**: Every successful clean-room `Fp`
evaluation agrees bit-for-bit with `Aiur.evalExprWith` over `ZMod goldilocksP`. -/
theorem evalCleanExpr_agrees_evalExprWith
    (program : Program Fp) (hints : CleanHintProvider program.enums)
    (locals : Environment Fp Nat) (fuel : Nat) (expr : Expr Fp)
    (before after : Heap Fp) (result : SourceValue Fp)
    (h : evalCleanExpr program hints locals fuel expr before = .ok (result, after)) :
    Aiur.evalExprWith (program.map Fp.toZMod) (liftHintProvider hints)
      (liftEnv locals) fuel (expr.map Fp.toZMod) (liftHeap before) =
      .ok (liftSourceValue result, liftHeap after) := by
  induction fuel generalizing locals expr before after result with
  | zero => simp [evalCleanExpr] at h
  | succ fuel ih =>
    have hMapM : ∀ (es : List (Expr Fp)) (b a : Heap Fp) (vs : List (SourceValue Fp)),
        es.mapM (evalCleanExpr program hints locals fuel) b = .ok (vs, a) →
        (es.map (Expr.map Fp.toZMod)).mapM
          (Aiur.evalExprWith (program.map Fp.toZMod) (liftHintProvider hints) (liftEnv locals) fuel)
          (liftHeap b) = .ok (vs.map liftSourceValue, liftHeap a) := by
      intro es
      induction es with
      | nil =>
        intro b a vs hm
        obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp hm
        rfl
      | cons hd tl ihL =>
        intro b a vs hm
        rw [List.mapM_cons] at hm
        obtain ⟨v, mid, hhd, hrest⟩ := CleanEval.bind_ok.mp hm
        obtain ⟨vs', last, htl, hfin⟩ := CleanEval.bind_ok.mp hrest
        obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp hfin
        simp only [List.map_cons, List.mapM_cons]
        rw [Evaluation.bind_ok]
        refine ⟨liftSourceValue v, liftHeap mid, ih locals hd b mid v hhd, ?_⟩
        rw [Evaluation.bind_ok]
        exact ⟨vs'.map liftSourceValue, liftHeap last, ihL mid last vs' htl, rfl⟩
    cases expr with
    | literal c =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp h
      rw [Expr.map]
      simp [Aiur.evalExprWith, liftSourceValue, pure, StateT.pure, Except.pure]
    | var name =>
      dsimp only [evalCleanExpr] at h
      cases hfind : locals.find? (·.1 == name) with
      | none => simp [hfind, Evaluation.throw_apply] at h
      | some kv =>
        rcases kv with ⟨k, v⟩
        simp only [hfind] at h
        obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp h
        rw [Expr.map]
        dsimp only [Aiur.evalExprWith]
        rw [find_liftEnv, hfind]
        rfl
    | tuple items =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨vs, mid, hm, hfin⟩ := CleanEval.bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp hfin
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨vs.map liftSourceValue, liftHeap mid, hMapM items before mid vs hm, ?_⟩
      simp [liftSourceValue, pure, StateT.pure, Except.pure]
    | construct name ctor args =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨vs, mid, hm, hfin⟩ := CleanEval.bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp hfin
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨vs.map liftSourceValue, liftHeap mid, hMapM args before mid vs hm, ?_⟩
      simp [liftSourceValue, pure, StateT.pure, Except.pure]
    | project e idx =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨v, mid, he, hproj⟩ := CleanEval.bind_ok.mp h
      obtain ⟨hp, rfl⟩ := Evaluation.lift_ok.mp hproj
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue v, liftHeap mid, ih locals e before mid v he, ?_⟩
      rw [Evaluation.lift_ok]
      refine ⟨?_, rfl⟩
      cases v with
      | tuple xs =>
        simp only [projectValue] at hp ⊢
        cases hget : xs[idx]? with
        | none => simp [hget] at hp
        | some r =>
          simp only [hget, pure, Except.pure, Except.ok.injEq] at hp
          subst hp
          simp [liftSourceValue, hget]
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hp
    | letValue pat val body =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨v, mid, hv, hrest⟩ := CleanEval.bind_ok.mp h
      cases hpat : pat.bindings v with
      | none => simp [hpat] at hrest
      | some bs =>
        simp only [hpat] at hrest
        rw [Expr.map]
        dsimp only [Aiur.evalExprWith]
        rw [Evaluation.bind_ok]
        refine ⟨liftSourceValue v, liftHeap mid, ih locals val before mid v hv, ?_⟩
        simp only [pattern_bindings_lift, hpat, Option.map_some]
        have hcat : liftEnv bs ++ liftEnv locals = liftEnv (bs ++ locals) := by
          simp [liftEnv]
        rw [hcat]
        exact ih (bs ++ locals) body mid after result hrest
    | store e =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨v, mid, he, hst⟩ := CleanEval.bind_ok.mp h
      have hsame : (Value.ptr v.type mid.length, mid ++ [v]) = (result, after) := by
        simpa [bind, StateT.bind, Evaluation.get_apply, set, StateT.set,
          pure, StateT.pure, Except.pure, Except.bind] using hst
      cases hsame
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue v, liftHeap mid, ih locals e before mid v he, ?_⟩
      simp [bind, StateT.bind, Evaluation.get_apply, set, StateT.set,
        pure, StateT.pure, Except.pure, Except.bind, liftSourceValue, liftHeap, liftSourceValue_type]
    | load e =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨p, mid, he, hld⟩ := CleanEval.bind_ok.mp h
      have hlift : (liftM (loadValue mid p) : CleanEval _) mid = .ok (result, after) := by
        simpa [bind, StateT.bind, Evaluation.get_apply, Except.bind] using hld
      obtain ⟨hlok, rfl⟩ := Evaluation.lift_ok.mp hlift
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue p, liftHeap mid, ih locals e before mid p he, ?_⟩
      have hloadLift : loadValue (liftHeap mid) (liftSourceValue p) = .ok (liftSourceValue result) := by
        cases p with
        | ptr t addr =>
          simp only [loadValue, liftSourceValue, liftHeap, List.getElem?_map] at hlok ⊢
          cases hget : mid[addr]? with
          | none => simp [hget] at hlok
          | some cell =>
            simp only [hget, Option.map_some, liftSourceValue_type] at hlok ⊢
            by_cases ht : cell.type ≠ t
            · simp [ht] at hlok
            · simp only [ht, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hlok ⊢
              rw [hlok]
        | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hlok
      simp [bind, StateT.bind, Evaluation.get_apply, Except.bind, Evaluation.lift_apply,
        Except.map, hloadLift]
    | hint ty keyExpr ch =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨k, mid, hk, hrest⟩ := CleanEval.bind_ok.mp h
      obtain ⟨w, last, hsup, hfin⟩ := CleanEval.bind_ok.mp hrest
      obtain ⟨hs, rfl⟩ := Evaluation.lift_ok.mp hsup
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp hfin
      cases hhi : hints ch k ty with
      | error e => simp [hhi, Except.mapError] at hs
      | ok val =>
        rcases val with ⟨c, hc⟩
        simp only [hhi, Except.mapError, Except.ok.injEq] at hs
        subst hs
        rw [Expr.map]
        dsimp only [Aiur.evalExprWith]
        rw [Evaluation.bind_ok]
        refine ⟨liftSourceValue k, liftHeap mid, ih locals keyExpr before mid k hk, ?_⟩
        rw [Evaluation.bind_ok]
        have hliftH := liftHintProvider_apply hints ch k ty c hc hhi
        refine ⟨⟨c.map Fp.toZMod, by
            change (Constant.map Fp.toZMod c).hasType program.enums ty = true
            rw [constant_map_hasType]; exact hc⟩,
          liftHeap mid, ?_, ?_⟩
        · rw [Evaluation.lift_ok]
          refine ⟨?_, rfl⟩
          exact congrArg (Except.mapError EvalError.hint) hliftH
        · simp [Evaluation.pure_ok, liftSourceValue_constant_toValue]
    | neg e =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨v, mid, he, hneg⟩ := CleanEval.bind_ok.mp h
      obtain ⟨hn, rfl⟩ := Evaluation.lift_ok.mp hneg
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue v, liftHeap mid, ih locals e before mid v he, ?_⟩
      rw [Evaluation.lift_ok]
      cases v with
      | field x =>
        simp only [evalNegFp, Except.ok.injEq] at hn
        subst hn
        exact ⟨by simpa [liftSourceValue] using evalNegFp_agrees_evalNeg x, rfl⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [evalNegFp] at hn
    | assertEq op lhs rhs =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨lv, mid, hl, hrest⟩ := CleanEval.bind_ok.mp h
      obtain ⟨rv, last, hr, haeq⟩ := CleanEval.bind_ok.mp hrest
      obtain ⟨ha, rfl⟩ := Evaluation.lift_ok.mp haeq
      obtain ⟨hfree, rfl, rfl⟩ := evalAssertEq_ok.mp ha
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue lv, liftHeap mid, ih locals lhs before mid lv hl, ?_⟩
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue lv, liftHeap last, ih locals rhs mid last lv hr, ?_⟩
      rw [Evaluation.lift_ok]
      refine ⟨evalAssertEq_ok.mpr ⟨by rw [liftSourceValue_pointerFree, hfree], rfl,
        by simp [liftSourceValue]⟩, rfl⟩
    | ptrEq lhs rhs =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨lv, mid, hl, hrest⟩ := CleanEval.bind_ok.mp h
      obtain ⟨rv, last, hr, hpe⟩ := CleanEval.bind_ok.mp hrest
      have hlift : (liftM (evalPtrEqFp last lv rv) : CleanEval _) last = .ok (result, after) := by
        simpa [bind, StateT.bind, Evaluation.get_apply, Except.bind] using hpe
      obtain ⟨hpok, rfl⟩ := Evaluation.lift_ok.mp hlift
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue lv, liftHeap mid, ih locals lhs before mid lv hl, ?_⟩
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue rv, liftHeap last, ih locals rhs mid last rv hr, ?_⟩
      have hpeLift : evalPtrEq (F := GF) (liftHeap last) (liftSourceValue lv) (liftSourceValue rv) =
          .ok (liftSourceValue result) := by
        cases lv <;> cases rv <;> simp [evalPtrEqFp] at hpok
        rename_i t₁ a₁ t₂ a₂
        by_cases ht : t₁ = t₂
        · subst ht
          by_cases h1 : a₁ < last.length
          · by_cases h2 : a₂ < last.length
            · have h1' : ¬ (last.length ≤ a₁) := by omega
              have h2' : ¬ (last.length ≤ a₂) := by omega
              simp only [↓reduceIte, h1', h2', Except.ok.injEq] at hpok
              subst hpok
              simp only [evalPtrEq, liftSourceValue, liftHeap, List.length_map, ne_eq,
                not_true_eq_false, ↓reduceIte, ge_iff_le, h1', h2']
              split_ifs <;> simp [Fp.toZMod_one, Fp.toZMod_zero]
            · have h1' : ¬ (last.length ≤ a₁) := by omega
              have h2' : last.length ≤ a₂ := by omega
              simp [h1', h2'] at hpok
          · have h1' : last.length ≤ a₁ := by omega
            simp [h1'] at hpok
        · simp [ht] at hpok
      simp [bind, StateT.bind, Evaluation.get_apply, Except.bind, Evaluation.lift_apply,
        Except.map, hpeLift]
    | binary op lhs rhs =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨lv, mid, hl, hrest⟩ := CleanEval.bind_ok.mp h
      obtain ⟨rv, last, hr, hop⟩ := CleanEval.bind_ok.mp hrest
      obtain ⟨hok, rfl⟩ := Evaluation.lift_ok.mp hop
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue lv, liftHeap mid, ih locals lhs before mid lv hl, ?_⟩
      rw [Evaluation.bind_ok]
      refine ⟨liftSourceValue rv, liftHeap last, ih locals rhs mid last rv hr, ?_⟩
      rw [Evaluation.lift_ok]
      cases lv <;> cases rv <;> try (simp [evalBinOpFp] at hok; done)
      rename_i x y
      cases op with
      | add =>
        simp only [evalBinOpFp, Except.ok.injEq] at hok; subst hok
        exact ⟨by simpa [liftSourceValue] using evalBinOpFp_agrees_evalBinOp_ok .add x y (x.add y) rfl, rfl⟩
      | sub =>
        simp only [evalBinOpFp, Except.ok.injEq] at hok; subst hok
        exact ⟨by simpa [liftSourceValue] using evalBinOpFp_agrees_evalBinOp_ok .sub x y (x.sub y) rfl, rfl⟩
      | mul =>
        simp only [evalBinOpFp, Except.ok.injEq] at hok; subst hok
        exact ⟨by simpa [liftSourceValue] using evalBinOpFp_agrees_evalBinOp_ok .mul x y (x.mul y) rfl, rfl⟩
      | div =>
        simp only [evalBinOpFp] at hok
        cases hd : x.div? y with
        | none => simp [hd] at hok
        | some q =>
          simp only [hd, Except.ok.injEq] at hok; subst hok
          exact ⟨by simpa [liftSourceValue] using
            evalBinOpFp_agrees_evalBinOp_ok .div x y q (by simp [evalBinOpFp, hd]), rfl⟩
    | call name args =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨vs, mid, hargs, hrest⟩ := CleanEval.bind_ok.mp h
      obtain ⟨⟨bs, body⟩, last, hprep, hbody⟩ := CleanEval.bind_ok.mp hrest
      obtain ⟨hpok, rfl⟩ := Evaluation.lift_ok.mp hprep
      rw [Expr.map]
      dsimp only [Aiur.evalExprWith]
      rw [Evaluation.bind_ok]
      refine ⟨vs.map liftSourceValue, liftHeap mid, hMapM args before mid vs hargs, ?_⟩
      rw [Evaluation.bind_ok]
      refine ⟨(liftEnv bs, body.map Fp.toZMod), liftHeap mid, ?_, ?_⟩
      · rw [Evaluation.lift_ok]
        exact ⟨prepareCall_lift program name vs bs body hpok, rfl⟩
      · exact ih bs body mid after result hbody
    | matchValue scrut arms =>
      dsimp only [evalCleanExpr] at h
      obtain ⟨v, mid, hs, hrest⟩ := CleanEval.bind_ok.mp h
      cases hsel : selectArm v arms with
      | none => simp [hsel] at hrest
      | some pair =>
        rcases pair with ⟨bs, body⟩
        simp only [hsel] at hrest
        rw [Expr.map]
        dsimp only [Aiur.evalExprWith]
        rw [Evaluation.bind_ok]
        refine ⟨liftSourceValue v, liftHeap mid, ih locals scrut before mid v hs, ?_⟩
        simp only [selectArm_lift, hsel, Option.map_some]
        have hcat : liftEnv bs ++ liftEnv locals = liftEnv (bs ++ locals) := by
          simp [liftEnv]
        rw [hcat]
        exact ih (bs ++ locals) body mid after result hrest

/-- Clean-room evaluation implies exact-address fuel-free `Aiur.ExactEvalExpr`. -/
theorem evalCleanExpr_sound_exact
    (program : Program Fp) (hints : CleanHintProvider program.enums)
    (locals : Environment Fp Nat) (fuel : Nat) (expr : Expr Fp)
    (before after : Heap Fp) (result : SourceValue Fp)
    (h : evalCleanExpr program hints locals fuel expr before = .ok (result, after)) :
    ExactEvalExpr (program.map Fp.toZMod) (liftEnv locals) (expr.map Fp.toZMod)
      (liftHeap before) (liftSourceValue result) (liftHeap after) :=
  evalExpr_spec_exact (evalCleanExpr_agrees_evalExprWith program hints locals fuel expr before after result h)

/-- Clean-room evaluation implies fuel-free `Aiur.EvalExpr`. -/
theorem evalCleanExpr_sound
    (program : Program Fp) (hints : CleanHintProvider program.enums)
    (locals : Environment Fp Nat) (fuel : Nat) (expr : Expr Fp)
    (before after : Heap Fp) (result : SourceValue Fp)
    (h : evalCleanExpr program hints locals fuel expr before = .ok (result, after)) :
    EvalExpr (program.map Fp.toZMod) (liftEnv locals) (expr.map Fp.toZMod)
      (liftHeap before) (liftSourceValue result) (liftHeap after) :=
  (evalCleanExpr_sound_exact program hints locals fuel expr before after result h).toEvalExpr

/-- End-to-end clean-room entry evaluation implies `Aiur.EvalCall` over `ZMod goldilocksP`. -/
theorem evalCleanProgram_sound_evalCall
    (program : Program Fp) (name : String) (args : List (SourceValue Fp))
    (fuel : Nat) (hints : CleanHintProvider program.enums)
    (result : SourceValue Fp) (heap : Heap Fp)
    (h : evalCleanProgram program name args fuel hints = .ok (result, heap)) :
    EvalCall (program.map Fp.toZMod) name (args.map liftSourceValue) (liftSourceValue result) := by
  unfold evalCleanProgram at h
  cases hentry : checkEntry program name with
  | error e => simp [hentry, bind, Except.bind] at h
  | ok u =>
    cases u
    simp only [hentry, bind, Except.bind] at h
    cases hprep : prepareCall program name args with
    | error e => simp [hprep] at h
    | ok pair =>
      rcases pair with ⟨locals, body⟩
      simp only [hprep] at h
      have hentry' : checkEntry (program.map Fp.toZMod) name = .ok () := by
        unfold checkEntry Program.findSignature? at hentry ⊢
        rw [findFunction_map]
        cases hf : program.findFunction? name with
        | some func =>
          simp only [hf, Option.map_some, Function.map, bind, Except.bind] at hentry ⊢
          exact hentry
        | none =>
          simp only [hf, Option.map_none, Program.findMap?, Program.map, bind, Except.bind] at hentry ⊢
          exact hentry
      exact ⟨hentry', liftHeap heap,
        .intro (prepareCall_lift program name args locals body hprep)
          (evalCleanExpr_sound program hints locals fuel body [] heap result h)⟩

/-! ### 6.2 `TailCall.lean` `NoMemo` TCO Exact Equivalence & `O(1)` Stack Space -/

/-- Pure folded-return `TailCall.MachineSpec` instantiation for `Bytecode Fp`:
any `NoMemo` bytecode function whose `call` is followed by a direct `.ret [dest]`
(1-word return) satisfies `TailCall.MachineSpec`, yielding exact TCO equivalence
and constant-stack preservation as direct corollaries of `TailCall.lean`. -/
def cleanScalarTcoSpec
    (pb : PreparedBytecode) (policy : Nat → TailCall.CallPolicy) :
    TailCall.MachineSpec Fp RomState where
  policy := policy
  initRegs := fun fnId args =>
    let n := match pb.functions[fnId]? with | some func => func.registers | none => 0
    (initRegs n args.toArray).toList
  writeDest := fun regs dest v => (setReg regs.toArray dest v).toList
  stepFn := fun frame rom =>
    match pb.functions[frame.fnId]? with
    | none => .fail "invalid function"
    | some func =>
      let regs := frame.regs.toArray
      match func.code[frame.pc]? with
      | none => .fail "invalid pc"
      | some (.literal dst v) =>
        .local (frame.pc + 1) (setReg regs dst v).toList rom 1
      | some (.copy dst src) =>
        let vals := readRegs regs src
        .local (frame.pc + 1) (writeRegs regs dst vals 0).toList rom 1
      | some (.neg dst src) =>
        .local (frame.pc + 1) (setReg regs dst (getReg regs src).neg).toList rom 1
      | some (.binary dst op l r) =>
        let lv := getReg regs l; let rv := getReg regs r
        match op with
        | .add => .local (frame.pc + 1) (setReg regs dst (lv.add rv)).toList rom 1
        | .sub => .local (frame.pc + 1) (setReg regs dst (lv.sub rv)).toList rom 1
        | .mul => .local (frame.pc + 1) (setReg regs dst (lv.mul rv)).toList rom 1
        | .div =>
          match lv.div? rv with
          | some q => .local (frame.pc + 1) (setReg regs dst q).toList rom 1
          | none => .fail "division by zero"
      | some (.guard tests msg) =>
        if checkTests regs tests then .local (frame.pc + 1) frame.regs rom 1
        else .fail msg
      | some (.branch tests otherwise) =>
        let nxt := if checkTests regs tests then frame.pc + 1 else otherwise
        .local nxt frame.regs rom 1
      | some (.jump target) =>
        .local target frame.regs rom 1
      | some (.ptrEq dst l r) =>
        let v : Fp := if getReg regs l == getReg regs r then 1 else 0
        .local (frame.pc + 1) (setReg regs dst v).toList rom 1
      | some (.assertEq l r a) =>
        if a.runtimeCheck && readRegs regs l != readRegs regs r then
          .fail (a.message.getD "assertion failed")
        else .local (frame.pc + 1) frame.regs rom 1
      | some (.store ty vals dst) =>
        let (rom', addr) := rom.store ty (readRegs regs vals) true
        .local (frame.pc + 1) (setReg regs dst (Fp.ofNat addr)).toList rom' 1
      | some (.load _ty ptr dst) =>
        match rom.load dst.length (getReg regs ptr).toNat with
        | none => .fail "dangling pointer"
        | some (rom', vals) => .local (frame.pc + 1) (writeRegs regs dst vals 0).toList rom' 1
      | some (.call callee args [dst]) =>
        let tailRet : Option Nat :=
          if dst < regs.size then
            match func.code[frame.pc + 1]? with
            | some (.ret [r]) => if r == dst then some 1 else none
            | _ => none
          else none
        .call callee (readRegs regs args).toList (frame.pc + 1) dst 1 tailRet
      | some (.ret [r]) =>
        .ret (getReg regs r) 1
      | some (.fail msg) => .fail msg
      | _ => .fail "unsupported multi-word step in scalar TCO model"
  destIndep := by
    intro f d h
    rfl
  tailRetSound := by
    intro f h callee args nextPc dest instrs retSteps hCall v h'
    dsimp only at hCall ⊢
    cases hfn : pb.functions[f.fnId]? with
    | none => simp [hfn] at hCall
    | some func =>
      simp only [hfn] at hCall ⊢
      cases hc : func.code[f.pc]? with
      | none => simp [hc] at hCall
      | some instr =>
        cases instr with
        | literal | copy | neg | guard | branch | jump | ptrEq | assertEq | store | fail | hint =>
          simp [hc] at hCall
          all_goals (try split at hCall <;> simp at hCall)
        | ret rs =>
          cases rs with
          | nil => simp [hc] at hCall
          | cons r rs' => cases rs' <;> simp [hc] at hCall
        | load _ty ptr dst =>
          simp only [hc] at hCall
          split at hCall <;> simp at hCall
        | binary dst op l r =>
          cases op <;> simp [hc] at hCall
          split at hCall <;> simp at hCall
        | call c a ds =>
          cases ds with
          | nil => simp [hc] at hCall
          | cons dst ds' =>
            cases ds' with
            | cons _ _ => simp [hc] at hCall
            | nil =>
              simp only [hc] at hCall
              split at hCall
              · rename_i hlt
                cases hnext : func.code[f.pc + 1]? with
                | none => simp [hnext] at hCall
                | some ni =>
                  cases ni with
                  | ret rs =>
                    cases rs with
                    | nil => simp [hnext] at hCall
                    | cons r rs' =>
                      cases rs' with
                      | cons _ _ => simp [hnext] at hCall
                      | nil =>
                        simp only [hnext] at hCall
                        by_cases heq : (r == dst) = true
                        · simp only [heq, ↓reduceIte, TailCall.StepAction.call.injEq, Option.some.injEq] at hCall
                          rcases hCall with ⟨_, _, rfl, rfl, _, rfl⟩
                          have hrd : r = dst := eq_of_beq heq
                          subst hrd
                          simp only [hnext, TailCall.StepAction.ret.injEq, and_true]
                          have hlt' : r < f.regs.length := by simpa using hlt
                          simp [getReg, Array.getD, setReg, hlt']
                        · simp [heq] at hCall
                  | literal | copy | neg | binary | guard | branch | jump | call | store | load | hint | assertEq | fail | ptrEq =>
                    simp [hnext] at hCall
              · simp at hCall

/-- **Exact `NoMemo` TCO Soundness Theorem**: Running `cleanScalarTcoSpec` with TCO
agrees identically on return value, final ROM, and exact instruction count with
non-TCO execution. -/
theorem cleanRoomTco_eq_normal
    (pb : PreparedBytecode) (policy : Nat → TailCall.CallPolicy)
    (f : TailCall.ExecFrame Fp) (rest : List (TailCall.ExecFrame Fp))
    (rom : RomState) (instrs fuel : Nat) (out : TailCall.Outcome Fp RomState)
    (hTco : TailCall.runTco (cleanScalarTcoSpec pb policy) fuel ⟨f :: rest, rom, instrs⟩ = out)
    (hNe : out ≠ .outOfFuel) :
    ∃ extra, TailCall.runNormal (cleanScalarTcoSpec pb policy) (fuel + extra)
      ⟨f :: rest, rom, instrs⟩ = out :=
  TailCall.runTco_eq_runNormal (cleanScalarTcoSpec pb policy) f rest rom instrs fuel out hTco hNe

/-- **`O(1)` Stack-Depth Preservation Theorem**: Every `NoMemo → NoMemo` tail call
keeps `frames.length` strictly unchanged. -/
theorem cleanRoomTco_stack_depth_const
    (pb : PreparedBytecode) (policy : Nat → TailCall.CallPolicy)
    (f : TailCall.ExecFrame Fp) (rest : List (TailCall.ExecFrame Fp))
    (rom : RomState) (instrs callee nextPc dest n retSteps : Nat) (args : List Fp)
    (hNoMemo : f.isNoMemo = true) (hPol : policy callee = .noMemo)
    (hStep : (cleanScalarTcoSpec pb policy).stepFn f rom =
      .call callee args nextPc dest n (some retSteps)) :
    ∃ st', TailCall.stepTco (cleanScalarTcoSpec pb policy) ⟨f :: rest, rom, instrs⟩ = .inr st' ∧
      st'.frames.length = (f :: rest).length :=
  TailCall.tco_stack_depth_const (cleanScalarTcoSpec pb policy) f rest rom instrs
    callee args nextPc dest n retSteps hNoMemo hPol hStep

/-- Depth-guard preservation theorem lifted from `TailCall.checkFrameDepth_bounded`. -/
theorem cleanRoom_frameDepth_bounded {currentDepth maxDepth : Nat}
    (hOk : TailCall.checkFrameDepth currentDepth maxDepth = .ok ()) :
    currentDepth + 1 ≤ maxDepth :=
  TailCall.checkFrameDepth_bounded hOk

/-! ## 7. Executable Clean-Room Verification Suite (`#guard`) -/

namespace Tests

-- 1. Goldilocks `Fp` arithmetic & Fermat `inv`
#guard (Fp.ofNat (goldilocksP - 1)).add (Fp.ofNat 1) == 0
#guard (Fp.ofNat 0).sub (Fp.ofNat 1) == Fp.ofNat (goldilocksP - 1)
#guard (Fp.ofNat 7).mul (Fp.ofNat 7).inv == 1
#guard (Fp.ofNat (goldilocksP - 1)).mul (Fp.ofNat (goldilocksP - 1)).inv == 1
#guard (Fp.ofNat (2 ^ 32)).mul (Fp.ofNat (2 ^ 32)).inv == 1
#guard (Fp.ofNat (2 ^ 63 + 1234567)).mul (Fp.ofNat (2 ^ 63 + 1234567)).inv == 1
#guard (Fp.ofNat 0).inv == 0
#guard (Fp.ofNat 5).div? (Fp.ofNat 0) == none
#guard (Fp.ofNat 0).eqZero == 1 && (Fp.ofNat 42).eqZero == 0

-- 2. All 13 `U8` DirectMapOps + out-of-range fail-closed
#guard evalDirectMap .fromField #[Fp.ofNat 200] == .ok (200, #[Fp.ofNat 200])
#guard (evalDirectMap .fromField #[Fp.ofNat 256]).isOk == false
#guard evalDirectMap .rangePair #[Fp.ofNat 3, Fp.ofNat 5] == .ok (3 * 256 + 5, #[])
#guard evalDirectMap .rawXor #[Fp.ofNat 0xAA, Fp.ofNat 0x55] == .ok (0xAA * 256 + 0x55, #[Fp.ofNat 0xFF])
#guard evalDirectMap .rawAnd #[Fp.ofNat 0xF0, Fp.ofNat 0x3C] == .ok (0xF0 * 256 + 0x3C, #[Fp.ofNat 0x30])
#guard evalDirectMap .rawOr #[Fp.ofNat 0xF0, Fp.ofNat 0x0F] == .ok (0xF0 * 256 + 0x0F, #[Fp.ofNat 0xFF])
#guard evalDirectMap .rawLt #[Fp.ofNat 10, Fp.ofNat 20] == .ok (10 * 256 + 20, #[1])
#guard evalDirectMap .rawAdd #[Fp.ofNat 200, Fp.ofNat 100] == .ok (200 * 256 + 100, #[Fp.ofNat 44, 1])
#guard evalDirectMap .rawSub #[Fp.ofNat 10, Fp.ofNat 20] == .ok (10 * 256 + 20, #[Fp.ofNat 246, 1])
#guard evalDirectMap .rawMul #[Fp.ofNat 20, Fp.ofNat 20] == .ok (20 * 256 + 20, #[Fp.ofNat 144, 1])
#guard evalDirectMap .rawXorSplit4 #[Fp.ofNat 0xAB, Fp.ofNat 0x00] == .ok (0xAB * 256, #[Fp.ofNat 0x0A, Fp.ofNat 0xB0])
#guard evalDirectMap .rawXorSplit7 #[Fp.ofNat 0x85, Fp.ofNat 0x00] == .ok (0x85 * 256, #[Fp.ofNat 1, Fp.ofNat 10])
#guard evalDirectMap .rawSumByte #[Fp.ofNat 513] == .ok (513, #[Fp.ofNat 1])
#guard evalDirectMap .rawBitDecomp #[Fp.ofNat 0b10110010] == .ok (0b10110010, #[0, 1, 0, 0, 1, 1, 0, 1])

-- 3. `U32` / `U64` / `IxCC` Direct Hints
#guard evalBuiltinHint "u32.bytes" #[Fp.ofNat 0x12345678] 4 == some (.ok #[Fp.ofNat 0x78, Fp.ofNat 0x56, Fp.ofNat 0x34, Fp.ofNat 0x12])
#guard evalBuiltinHint "u32.sub" #[Fp.ofNat 1, Fp.ofNat 2] 4 == some (.ok #[Fp.ofNat 0xFF, Fp.ofNat 0xFF, Fp.ofNat 0xFF, Fp.ofNat 0xFF])
#guard evalBuiltinHint "u32.add" #[Fp.ofNat 0xFF, 0, 0, 0, 1, 0, 0, 0] 4 == some (.ok #[0, 1, 0, 0])
#guard evalBuiltinHint "u32.add3" #[Fp.ofNat 0xFF, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0] 4 == some (.ok #[2, 1, 0, 0])
#guard evalBuiltinHint "u64.add2"
  #[Fp.ofNat 0xFF, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] 8 ==
  some (.ok #[1, 1, 0, 0, 0, 0, 0, 0])
#guard evalBuiltinHint "ixcc.divmod" #[Fp.ofNat 100, Fp.ofNat 7] 2 == some (.ok #[Fp.ofNat 14, Fp.ofNat 2])
#guard evalBuiltinHint "ixcc.divmod" #[Fp.ofNat 100, Fp.ofNat 0] 2 == some (.ok #[0, Fp.ofNat 100])

-- 4. Deep `NoMemo` TCO loop: 100,000 iterations with strictly `O(1)` stack (`maxStackDepth == 1`)!
private def tcoSumBytecode : Bytecode Fp := {
  functions := [{
    name := "tco_sum"
    params := [.field, .field]
    result := .field
    registers := 5
    code := #[
      .branch [(0, 0)] 2,          -- pc 0: if n == 0 fallthrough else pc 2
      .ret [1],                    -- pc 1: return acc
      .literal 2 1,                -- pc 2: r2 = 1
      .binary 3 .sub 0 2,          -- pc 3: r3 = n - 1
      .binary 4 .add 1 0,          -- pc 4: r4 = acc + n
      .call 0 [3, 4] [4],          -- pc 5: tail call tco_sum(r3, r4)
      .ret [4]                     -- pc 6: return r4
    ]
  }]
  enums := []
  tables := []
  maps := []
  entries := [("tco_sum", 0)]
}

#guard
  match runBytecode tcoSumBytecode "tco_sum" #[Fp.ofNat 100_000, 0]
      { fuel := 700_000, maxFrameDepth := 8, policy := fun _ => .noMemo } with
  | .ok res =>
    res.output == #[Fp.ofNat 5_000_050_000] &&
    res.maxStackDepth == 1 &&
    res.tcoJumps == 100_000
  | .error _ => false

-- 5. Mutual `NoMemo` TCO loop (`even` <-> `odd`, 100,000 hops) with `maxStackDepth == 1`!
private def mutualTcoBytecode : Bytecode Fp := {
  functions := [
    { name := "is_even"
      params := [.field]
      result := .field
      registers := 4
      code := #[
        .branch [(0, 0)] 3,
        .literal 1 1,
        .ret [1],
        .literal 2 1,
        .binary 3 .sub 0 2,
        .call 1 [3] [3],
        .copy [1] [3],
        .jump 8,
        .ret [1]
      ] },
    { name := "is_odd"
      params := [.field]
      result := .field
      registers := 4
      code := #[
        .branch [(0, 0)] 3,
        .literal 1 0,
        .ret [1],
        .literal 2 1,
        .binary 3 .sub 0 2,
        .call 0 [3] [3],
        .ret [3]
      ] }
  ]
  enums := []
  tables := []
  maps := []
  entries := [("is_even", 0), ("is_odd", 1)]
}

#guard
  match runBytecode mutualTcoBytecode "is_even" #[Fp.ofNat 100_000]
      { fuel := 700_000, maxFrameDepth := 4, policy := fun _ => .noMemo } with
  | .ok res =>
    res.output == #[1] && res.maxStackDepth == 1 && res.tcoJumps == 100_000
  | .error _ => false

-- 6. `Memo` deduplication + exact multiplicity counts (`fib(15)` + cycle rejection)
private def fibBytecode : Bytecode Fp := {
  functions := [{
    name := "fib"
    params := [.field]
    result := .field
    registers := 7
    code := #[
      .branch [(0, 0)] 2,       -- if n == 0 -> ret 0
      .ret [0],
      .branch [(0, 1)] 4,       -- if n == 1 -> ret 1
      .ret [0],
      .literal 1 1,
      .binary 2 .sub 0 1,       -- r2 = n - 1
      .call 0 [2] [3],          -- r3 = fib(n - 1)
      .literal 4 2,
      .binary 5 .sub 0 4,       -- r5 = n - 2
      .call 0 [5] [6],          -- r6 = fib(n - 2)
      .binary 6 .add 3 6,       -- r6 = r3 + r6
      .ret [6]
    ]
  }]
  enums := []
  tables := []
  maps := []
  entries := [("fib", 0)]
}

#guard
  match runBytecode fibBytecode "fib" #[Fp.ofNat 15] with
  | .ok res =>
    let q15 := res.queries.find? (fun q => q.args == #[Fp.ofNat 15])
    let q13 := res.queries.find? (fun q => q.args == #[Fp.ofNat 13])
    let q2  := res.queries.find? (fun q => q.args == #[Fp.ofNat 2])
    res.output == #[Fp.ofNat 610] &&
    res.queries.size == 16 &&
    (q15.map (·.multiplicity)) == some 1 &&
    (q13.map (·.multiplicity)) == some 2 &&
    (q2.map (·.multiplicity)) == some 2
  | .error _ => false

-- Cyclic memoized call must fail closed!
private def cycleBytecode : Bytecode Fp := {
  functions := [{
    name := "cycle"
    params := [.field]
    result := .field
    registers := 2
    code := #[.call 0 [0] [1], .ret [1]]
  }]
  enums := [], tables := [], maps := [], entries := [("cycle", 0)]
}

#guard
  match runBytecode cycleBytecode "cycle" #[1] with
  | .error (.recursiveCycle "cycle" 0 "cycle") => true
  | _ => false

-- 7. Interned ROM `Store` / `Load` / `PtrEq` + memoized call multiplicity
private def romBytecode : Bytecode Fp := {
  functions := [
    { name := "loaded"
      params := [.ptr (.tuple [.field, .field])]
      result := .field
      registers := 4
      code := #[
        .load (.tuple [.field, .field]) 0 [1, 2],
        .binary 3 .add 1 2,
        .ret [3]
      ] },
    { name := "memory"
      params := [.field]
      result := .tuple [.field, .field]
      registers := 8
      code := #[
        .literal 1 1,
        .binary 2 .add 0 1,                           -- r2 = x + 1
        .store (.tuple [.field, .field]) [0, 2] 3,    -- p = &[x, x+1] (mult=1)
        .store (.tuple [.field, .field]) [0, 2] 4,    -- q = &[x, x+1] (interned hit, mult=2)
        .ptrEq 5 3 4,                                 -- ptrEq(p, q) == 1
        .call 0 [3] [6],                              -- loaded(p) (loads ROM -> mult=3)
        .call 0 [4] [7],                              -- loaded(q) (cache hit! loaded mult=2)
        .binary 6 .add 6 7,
        .ret [6, 5]
      ] }
  ]
  enums := [], tables := [], maps := [], entries := [("memory", 1)]
}

#guard
  match runBytecode romBytecode "memory" #[Fp.ofNat 4] with
  | .ok res =>
    let qLoaded := res.queries.find? (fun q => q.name == "loaded")
    res.output == #[Fp.ofNat 18, 1] &&
    res.memory.size == 1 &&
    res.memory[0]!.multiplicity == 3 &&
    (qLoaded.map (·.multiplicity)) == some 2
  | .error _ => false

-- 8. `IOBuffer` read/write (`io.write`, `io.get_info`, `io.read`, `stark.io.read1`) + OOB fail-closed
private def ioBytecode : Bytecode Fp := {
  functions := [{
    name := "io_roundtrip"
    params := [.field]
    result := .tuple [.field, .field, .field]
    registers := 12
    code := #[
      .literal 1 7,        -- channel = 7
      .literal 2 1,        -- keyLen = 1
      .literal 3 99,       -- key = [99]
      .literal 4 111,      -- payload[0] = 111
      -- io.write(channel=7, keyLen=1, key=[99], payload=[111, arg0]) -> [idx, len]
      .hint (.tuple [.field, .field]) (.tuple [.field, .field, .field, .field, .field])
            [1, 2, 3, 4, 0] [5, 6] "io.write",
      -- io.get_info(channel=7, key=[99]) -> [idx2, len2]
      .hint (.tuple [.field, .field]) (.tuple [.field, .field]) [1, 3] [7, 8] "io.get_info",
      .assertEq [5, 6] [7, 8] { message := some "io info mismatch", runtimeCheck := true },
      -- io.read(channel=7, offset=idx2) -> 2 words [r9, r10]
      .hint (.tuple [.field, .field]) (.tuple [.field, .field]) [1, 7] [9, 10] "io.read",
      -- stark.io.read1(channel=7, offset=idx2+1) -> [r11]
      .binary 5 .add 7 2,
      .hint .field (.tuple [.field, .field]) [1, 5] [11] "stark.io.read1",
      .ret [9, 10, 11]
    ]
  }]
  enums := [], tables := [], maps := [], entries := [("io_roundtrip", 0)]
}

#guard
  match runBytecode ioBytecode "io_roundtrip" #[Fp.ofNat 222] with
  | .ok res =>
    res.output == #[Fp.ofNat 111, Fp.ofNat 222, Fp.ofNat 222] &&
    res.ioBuffer.ioGetInfo (Fp.ofNat 7) #[Fp.ofNat 99] == some { idx := 0, len := 2 } &&
    res.ioBuffer.ioRead (Fp.ofNat 7) 0 2 == .ok #[Fp.ofNat 111, Fp.ofNat 222] &&
    !(res.ioBuffer.ioRead (Fp.ofNat 7) 1 5).isOk
  | .error _ => false

-- 9. `AssertEq` fail-closed negative control
private def assertEqBytecode : Bytecode Fp := {
  functions := [{
    name := "check_four"
    params := [.field]
    result := .field
    registers := 3
    code := #[
      .literal 1 4,
      .assertEq [0] [1] { message := some "expected four", runtimeCheck := true },
      .literal 2 9,
      .ret [2]
    ]
  }]
  enums := [], tables := [], maps := [], entries := [("check_four", 0)]
}

#guard
  (match runBytecode assertEqBytecode "check_four" #[Fp.ofNat 4] with
   | .ok res => res.output == #[Fp.ofNat 9]
   | .error _ => false) &&
  (match runBytecode assertEqBytecode "check_four" #[Fp.ofNat 3] with
   | .error (.assertionFailed "check_four" 1 (some "expected four")) => true
   | _ => false)

-- 10. Differential agreement: `runProgram` (`Aiur.Execution.compile` -> `runBytecode`) vs `evalCleanProgram`
private def sampleProgram : Program Fp := {
  functions := [
    { name := "sq"
      params := [("x", .field)]
      result := .field
      body := .binary .mul (.var "x") (.var "x") },
    { name := "main"
      params := [("a", .field), ("b", .field)]
      result := .field
      body :=
        .letValue (.bind "s") (.call "sq" [.var "a"])
          (.matchValue (.var "b") [
            (.literal 0, .var "s"),
            (.wildcard, .binary .add (.var "s") (.call "sq" [.var "b"]))
          ]) }
  ]
}

#guard
  match runProgram sampleProgram "main" #[Fp.ofNat 5, Fp.ofNat 12],
        evalCleanProgram sampleProgram "main" [.field (Fp.ofNat 5), .field (Fp.ofNat 12)] 100 with
  | .ok bcRes, .ok (.field cleanVal, _) =>
    bcRes.output == #[cleanVal] && cleanVal == Fp.ofNat 169
  | _, _ => false

-- 11. Stage-1 `evalTraceSteps` on `Aiur.Trace.Operation`
#guard
  let steps : Array (Aiur.Trace.Step Fp) := #[
    ⟨0, .assign [1] [.add (.var 0) (.const (Fp.ofNat 3))]⟩,
    ⟨0, .inverse 2 (.var 1)⟩,
    ⟨0, .assign [3] [.mul (.var 1) (.var 2)]⟩
  ]
  let scopes : Array (Aiur.Optimized.Scope Fp) := #[⟨.const 1, []⟩]
  match evalTraceSteps steps scopes #[Fp.ofNat 4, 0, 0, 0] {} {} {} with
  | .ok w => w[1]! == Fp.ofNat 7 && w[3]! == 1
  | .error _ => false

end Tests

end Aiur.Execution.CleanRoom
