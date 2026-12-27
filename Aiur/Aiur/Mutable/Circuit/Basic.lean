import Aiur.Mutable.AST
import Aiur.Mutable.Memory
import Aiur.Scalar.Circuit.Basic
import Aiur.Scalar.Circuit.CompileFacts
import Aiur.Mutable.Circuit.Telescoping
import Aiur.Mutable.Circuit.Slice

set_option backward.do.legacy false

/-! # Mutable Aiur Circuit IR (`Aiur.Mutable.Circuit.Basic`)

Core circuit structures for Mutable Aiur, extending the immutable Aiur circuit IR with:
- Timestamp-carrying mutable call messages (`MutMessage`, `MutSend`),
- Offline-checked mutable RAM operations (`RamOpKind`, `RamOp`, `RamOpEval`),
- 48-bit 3-limb timestamp difference range checks (`TsRangeCheck`) and general
  48-bit 3-limb `<RANGE16>` bounds checks (`Range48Check`),
- `<SLICE_INIT:w>` bulk slice allocation operations (`SliceInitOp`, `SliceInitOpEval`),
- Chronologically ordered mutable event trees (`MutEvent`) flattening into
  `Telescoping.MutStep`s, active `RamOp`s, and active `SliceInitOp`s in exact evaluation order,
- Activation padding (`MutChip.activate`, `MutSystem.activate`) fixing receive multiplicity
  to `active` for mutable chips and for all chips when global `system.noMemoize = true`.
-/

namespace Aiur.Mutable

/-- Decode every decodable entry of a `MutWireROM` into a `MutROM`. -/
def MutWireROM.decode [NatCast F] [Zero F] [DecidableEq F]
    (decls : MutDeclarations) (rom : MutWireROM F) : MutROM F :=
  ⟨rom.entries.filterMap fun entry => (entry.2.decode decls).map fun v => (entry.1, v)⟩

theorem MutWireROM.mem_decode [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutWireROM F} {addr : F} {val : MutValue F} :
    (addr, val) ∈ (rom.decode decls).entries ↔
      ∃ wire, (addr, wire) ∈ rom.entries ∧ wire.decode decls = some val := by
  simp only [MutWireROM.decode, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, w⟩, hmem, hmap⟩
    cases hdec : w.decode decls with
    | none => simp [hdec] at hmap
    | some v =>
        simp only [hdec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl⟩
        exact ⟨w, hmem, hdec⟩
  · rintro ⟨w, hmem, hdec⟩
    exact ⟨(addr, w), hmem, by simp [hdec]⟩

theorem MutWireROM.decode_valid [NatCast F] [Zero F] [DecidableEq F]
    {decls : MutDeclarations} {rom : MutWireROM F} (hvalid : rom.Valid) :
    (rom.decode decls).Valid := by
  intro a ha b hb haddr hty
  rcases a with ⟨a₁, v₁⟩
  rcases b with ⟨a₂, v₂⟩
  dsimp only at haddr hty
  subst haddr
  obtain ⟨w₁, hw₁, hdec₁⟩ := MutWireROM.mem_decode.mp ha
  obtain ⟨w₂, hw₂, hdec₂⟩ := MutWireROM.mem_decode.mp hb
  have hwt₁ := (MutWireValue.decode_spec hdec₁).1
  have hwt₂ := (MutWireValue.decode_spec hdec₂).1
  have hwEq : w₁ = w₂ := hvalid (a₁, w₁) hw₁ (a₁, w₂) hw₂ rfl (by rw [← hwt₁, ← hwt₂, hty])
  subst hwEq
  have hvEq : v₁ = v₂ := Option.some.inj (hdec₁.symm.trans hdec₂)
  subst hvEq
  rfl

end Aiur.Mutable

namespace Aiur.Mutable.Circuit

abbrev Var := Scalar.Circuit.Var
abbrev ArithExpr := Scalar.Circuit.ArithExpr
abbrev Constraint := Scalar.Circuit.Constraint
abbrev Satisfies [Field F] (constraints : List (Constraint F)) (assignment : Var → F) :=
  Scalar.Circuit.Satisfies constraints assignment
abbrev Row := Scalar.Circuit.Row

namespace ArithExpr
export Aiur.Scalar.Circuit.ArithExpr (const var add sub mul)
abbrev denote [Field F] (assignment : Var → F) (expr : ArithExpr F) : F :=
  Scalar.Circuit.ArithExpr.denote assignment expr
abbrev inBounds (numVars : Nat) (expr : ArithExpr F) : Bool :=
  Scalar.Circuit.ArithExpr.inBounds numVars expr
end ArithExpr

namespace Row
abbrev assignment [Zero F] (row : Row F) (id : Var) : F :=
  Scalar.Circuit.Row.assignment row id
end Row

/-- Payload of a call claim without timestamps, used as the `Msg` parameter of `Telescoping`. -/
abbrev MutCallPayload (F : Type) := String × List (MutWireValue F) × MutWireValue F

/-- A call claim; pure calls carry `timing = none`, mutable calls carry `timing = some (tIn, tOut)`. -/
structure MutMessage (F : Type) where
  channel : String
  args : List (MutWireValue F)
  result : MutWireValue F
  timing : Option (F × F) := none
  deriving Repr, BEq, DecidableEq

def MutMessage.payload (msg : MutMessage F) : MutCallPayload F :=
  (msg.channel, msg.args, msg.result)

def MutMessage.callClaim? (msg : MutMessage F) :
    Option (Telescoping.CallClaim (MutCallPayload F) F) :=
  msg.timing.map fun (tIn, tOut) => ⟨msg.payload, tIn, tOut⟩

/-- A call site emitted by a chip; mutable calls carry `timing = some (tInExpr, tOutVar)`. -/
structure MutSend (F : Type) where
  channel : String
  args : List (MutWireValue (ArithExpr F))
  result : MutWireValue Var
  timing : Option (ArithExpr F × Var) := none
  enable : ArithExpr F
  deriving Repr, BEq

def MutSend.message [Field F] (send : MutSend F) (assignment : Var → F) : MutMessage F :=
  { channel := send.channel
    args := send.args.map (MutWireValue.map (ArithExpr.denote assignment))
    result := send.result.map assignment
    timing := send.timing.map fun (tIn, tOut) => (tIn.denote assignment, assignment tOut) }

def MutSend.callClaim? [Field F] (send : MutSend F) (assignment : Var → F) :
    Option (Telescoping.CallClaim (MutCallPayload F) F) :=
  (send.message assignment).callClaim?

def MutSend.inBounds (numVars : Nat) (send : MutSend F) : Bool :=
  send.result.words.all (· < numVars) &&
  send.enable.inBounds numVars &&
  (send.args.flatMap MutWireValue.words).all (ArithExpr.inBounds numVars) &&
  match send.timing with
  | none => true
  | some (tIn, tOut) => tIn.inBounds numVars && decide (tOut < numVars)

theorem MutSend.inBounds_mono {send : MutSend F} {before after : Nat}
    (h : before ≤ after) (hb : send.inBounds before = true) :
    send.inBounds after = true := by
  simp only [MutSend.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  refine ⟨⟨⟨fun id hm => lt_of_lt_of_le (hb.1.1.1 id hm) h,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.2⟩,
    fun p hm => Scalar.Circuit.ArithExpr.inBounds_mono h (hb.1.2 p hm)⟩, ?_⟩
  cases htim : send.timing with
  | none => rfl
  | some pair =>
      rcases pair with ⟨tIn, tOut⟩
      simp only [htim, Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      exact ⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.2.1, lt_of_lt_of_le hb.2.2 h⟩

/-- Immutable ROM cell lookup (shared by `store` and `load`). -/
structure MutMemoryLookup (F : Type) where
  address : ArithExpr F
  value : MutWireValue (ArithExpr F)
  enable : ArithExpr F
  deriving Repr, BEq

def MutMemoryLookup.inBounds (numVars : Nat) (lookup : MutMemoryLookup F) : Bool :=
  lookup.address.inBounds numVars &&
  lookup.enable.inBounds numVars &&
  lookup.value.words.all (ArithExpr.inBounds numVars)

theorem MutMemoryLookup.inBounds_mono {lookup : MutMemoryLookup F} {before after : Nat}
    (h : before ≤ after) (hb : lookup.inBounds before = true) :
    lookup.inBounds after = true := by
  simp only [MutMemoryLookup.inBounds, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  exact ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.2⟩,
    fun p hm => Scalar.Circuit.ArithExpr.inBounds_mono h (hb.2 p hm)⟩

def MutMemoryLookup.Valid [Field F] (rom : MutWireROM F) (assignment : Var → F)
    (lookup : MutMemoryLookup F) : Prop :=
  lookup.enable.denote assignment = 1 →
    (lookup.address.denote assignment, lookup.value.map (ArithExpr.denote assignment)) ∈ rom.entries

/-- Mutable RAM operation kind. -/
inductive RamOpKind where
  | alloc
  | read
  | write
  deriving Repr, BEq, DecidableEq

/-- Symbolic mutable RAM operation emitted by a chip. -/
structure RamOp (F : Type) where
  kind : RamOpKind
  width : Nat
  address : ArithExpr F
  prevTs : ArithExpr F
  curTs : ArithExpr F
  oldValue : MutWireValue (ArithExpr F)
  newValue : MutWireValue (ArithExpr F)
  enable : ArithExpr F
  deriving Repr, BEq

def RamOp.inBounds (numVars : Nat) (op : RamOp F) : Bool :=
  op.address.inBounds numVars &&
  op.prevTs.inBounds numVars &&
  op.curTs.inBounds numVars &&
  op.oldValue.words.all (ArithExpr.inBounds numVars) &&
  op.newValue.words.all (ArithExpr.inBounds numVars) &&
  op.enable.inBounds numVars

theorem RamOp.inBounds_mono {op : RamOp F} {before after : Nat}
    (h : before ≤ after) (hb : op.inBounds before = true) :
    op.inBounds after = true := by
  simp only [RamOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  exact ⟨⟨⟨⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1.1.1,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1.1.2⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1.2⟩,
    fun p hm => Scalar.Circuit.ArithExpr.inBounds_mono h (hb.1.1.2 p hm)⟩,
    fun p hm => Scalar.Circuit.ArithExpr.inBounds_mono h (hb.1.2 p hm)⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.2⟩

/-- Concrete evaluated RAM operation under a row assignment. -/
structure RamOpEval (F : Type) where
  kind : RamOpKind
  width : Nat
  address : F
  prevTs : F
  curTs : F
  oldValue : MutWireValue F
  newValue : MutWireValue F
  deriving Repr, BEq, DecidableEq

def RamOp.eval [Field F] (op : RamOp F) (a : Var → F) : RamOpEval F :=
  { kind := op.kind
    width := op.width
    address := op.address.denote a
    prevTs := op.prevTs.denote a
    curTs := op.curTs.denote a
    oldValue := op.oldValue.map (ArithExpr.denote a)
    newValue := op.newValue.map (ArithExpr.denote a) }

/-- 48-bit 3-limb timestamp difference range check:
when enabled, `curTs - prevTs - 1 = l0 + 2^16 * l1 + 2^32 * l2` with each `l_i ∈ [0, 2^16)`. -/
structure TsRangeCheck (F : Type) where
  curTs : ArithExpr F
  prevTs : ArithExpr F
  limbs : List Var
  enable : ArithExpr F
  deriving Repr, BEq

def TsRangeCheck.inBounds (numVars : Nat) (chk : TsRangeCheck F) : Bool :=
  chk.curTs.inBounds numVars &&
  chk.prevTs.inBounds numVars &&
  chk.limbs.all (· < numVars) &&
  chk.enable.inBounds numVars

theorem TsRangeCheck.inBounds_mono {chk : TsRangeCheck F} {before after : Nat}
    (h : before ≤ after) (hb : chk.inBounds before = true) :
    chk.inBounds after = true := by
  simp only [TsRangeCheck.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  exact ⟨⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.2⟩,
    fun v hm => lt_of_lt_of_le (hb.1.2 v hm) h⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.2⟩

/-- Validity of a 48-bit 3-limb timestamp difference range check under assignment `a`. -/
def TsRangeCheck.Valid [Field F] (a : Var → F) (chk : TsRangeCheck F) : Prop :=
  chk.enable.denote a = 1 →
    (∀ v ∈ chk.limbs, ∃ n : Nat, n < 2 ^ 16 ∧ a v = (n : F)) ∧
    match chk.limbs with
    | [l0, l1, l2] =>
        chk.curTs.denote a - chk.prevTs.denote a - 1 =
          a l0 + ((2 ^ 16 : Nat) : F) * a l1 + ((2 ^ 32 : Nat) : F) * a l2
    | _ => False

/-- A valid 3-limb timestamp check certifies that `curTs - prevTs = ((d + 1 : Nat) : F)`
for some natural number `d < 2^48`. -/
theorem TsRangeCheck.valid_implies_diff_bound [Field F] {a : Var → F} {chk : TsRangeCheck F}
    (hvalid : chk.Valid a) (hen : chk.enable.denote a = 1) (hlen : chk.limbs.length = 3) :
    ∃ d : Nat, d < 2 ^ 48 ∧ chk.curTs.denote a - chk.prevTs.denote a = ((d + 1 : Nat) : F) := by
  rcases hlimbs : chk.limbs with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | rest⟩⟩⟩
  · simp [hlimbs] at hlen
  · simp [hlimbs] at hlen
  · simp [hlimbs] at hlen
  · obtain ⟨hbound, heq⟩ := hvalid hen
    simp only [hlimbs] at hbound heq
    obtain ⟨n0, hn0, hl0⟩ := hbound l0 (by simp)
    obtain ⟨n1, hn1, hl1⟩ := hbound l1 (by simp)
    obtain ⟨n2, hn2, hl2⟩ := hbound l2 (by simp)
    refine ⟨n0 + 2 ^ 16 * n1 + 2 ^ 32 * n2, by omega, ?_⟩
    rw [hl0, hl1, hl2] at heq
    push_cast
    linear_combination heq
  · simp [hlimbs] at hlen

/-- Completeness helper: any natural difference `prevTs < curTs` with `curTs - prevTs - 1 < 2^48`
has 3 16-bit limbs satisfying `TsRangeCheck.Valid`. -/
theorem TsRangeCheck.valid_of_nat_diff [Field F] {a : Var → F} {chk : TsRangeCheck F}
    {l0 l1 l2 : Var} {cur prev : Nat}
    (hlimbs : chk.limbs = [l0, l1, l2])
    (hcur : chk.curTs.denote a = (cur : F))
    (hprev : chk.prevTs.denote a = (prev : F))
    (hlt : prev < cur) (hsmall : cur - prev - 1 < 2 ^ 48)
    (hl0 : a l0 = (((cur - prev - 1) % 2 ^ 16 : Nat) : F))
    (hl1 : a l1 = ((((cur - prev - 1) / 2 ^ 16) % 2 ^ 16 : Nat) : F))
    (hl2 : a l2 = (((cur - prev - 1) / 2 ^ 32 : Nat) : F)) :
    chk.Valid a := by
  intro _
  rw [hlimbs]
  dsimp only
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨(cur - prev - 1) % 2 ^ 16, by omega, hl0⟩
    · exact ⟨((cur - prev - 1) / 2 ^ 16) % 2 ^ 16, by omega, hl1⟩
    · exact ⟨(cur - prev - 1) / 2 ^ 32, by omega, hl2⟩
  · rw [hcur, hprev, hl0, hl1, hl2]
    have hnat : cur = prev + 1 + ((cur - prev - 1) % 2 ^ 16 +
        2 ^ 16 * (((cur - prev - 1) / 2 ^ 16) % 2 ^ 16) +
        2 ^ 32 * ((cur - prev - 1) / 2 ^ 32)) := by omega
    have hcast : (cur : F) = (prev : F) + 1 +
        (((cur - prev - 1) % 2 ^ 16 : Nat) : F) +
        ((2 ^ 16 : Nat) : F) * ((((cur - prev - 1) / 2 ^ 16) % 2 ^ 16 : Nat) : F) +
        ((2 ^ 32 : Nat) : F) * (((cur - prev - 1) / 2 ^ 32 : Nat) : F) := by
      have := congrArg (fun n : Nat => (n : F)) hnat
      push_cast at this
      linear_combination this
    linear_combination hcast

/-- General 48-bit 3×16-bit `<RANGE16>` range check: when `enable ≠ 0`, `limbs = [l0, l1, l2]`
each lie in `[0, 65536)` and `value = l0 + 2^16 * l1 + 2^32 * l2`. -/
structure Range48Check (F : Type) where
  value : ArithExpr F
  limbs : List Var
  enable : ArithExpr F
  deriving Repr, BEq

def Range48Check.inBounds (numVars : Nat) (chk : Range48Check F) : Bool :=
  chk.value.inBounds numVars &&
  chk.limbs.all (· < numVars) &&
  chk.enable.inBounds numVars

theorem Range48Check.inBounds_mono {chk : Range48Check F} {before after : Nat}
    (h : before ≤ after) (hb : chk.inBounds before = true) :
    chk.inBounds after = true := by
  simp only [Range48Check.inBounds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb ⊢
  exact ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1,
    fun v hm => lt_of_lt_of_le (hb.1.2 v hm) h⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.2⟩

/-- Validity of a 48-bit 3-limb range check under assignment `a`: whenever `enable ≠ 0`,
`limbs` has 3 16-bit limbs summing to `value`. -/
def Range48Check.Valid [Field F] (a : Var → F) (chk : Range48Check F) : Prop :=
  chk.enable.denote a ≠ 0 →
    (∀ v ∈ chk.limbs, ∃ n : Nat, n < 2 ^ 16 ∧ a v = (n : F)) ∧
    match chk.limbs with
    | [l0, l1, l2] =>
        chk.value.denote a =
          a l0 + ((2 ^ 16 : Nat) : F) * a l1 + ((2 ^ 32 : Nat) : F) * a l2
    | _ => False

/-- Any enabled valid `Range48Check` certifies `Slice.InRange48 F (chk.value.denote a)`. -/
theorem Range48Check.valid_implies_inRange48 [Field F] {a : Var → F} {chk : Range48Check F}
    (hvalid : chk.Valid a) (hen : chk.enable.denote a ≠ 0) :
    Slice.InRange48 F (chk.value.denote a) := by
  obtain ⟨hbound, hmatch⟩ := hvalid hen
  rcases hlimbs : chk.limbs with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | rest⟩⟩⟩
  · simp [hlimbs] at hmatch
  · simp [hlimbs] at hmatch
  · simp [hlimbs] at hmatch
  · simp only [hlimbs] at hbound hmatch
    obtain ⟨n0, hn0, hl0⟩ := hbound l0 (by simp)
    obtain ⟨n1, hn1, hl1⟩ := hbound l1 (by simp)
    obtain ⟨n2, hn2, hl2⟩ := hbound l2 (by simp)
    refine ⟨n0, n1, n2, by omega, by omega, by omega, ?_⟩
    rw [hmatch, hl0, hl1, hl2]
    push_cast
    norm_num
  · simp [hlimbs] at hmatch

/-- Completeness helper: any natural value `val < 2^48` decomposed into 3 16-bit limbs
satisfies `Range48Check.Valid`. -/
theorem Range48Check.valid_of_nat [Field F] {a : Var → F} {chk : Range48Check F}
    {l0 l1 l2 : Var} {val : Nat}
    (hlimbs : chk.limbs = [l0, l1, l2])
    (hval : chk.value.denote a = (val : F))
    (hsmall : val < 2 ^ 48)
    (hl0 : a l0 = ((val % 2 ^ 16 : Nat) : F))
    (hl1 : a l1 = (((val / 2 ^ 16) % 2 ^ 16 : Nat) : F))
    (hl2 : a l2 = ((val / 2 ^ 32 : Nat) : F)) :
    chk.Valid a := by
  intro _
  rw [hlimbs]
  dsimp only
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨val % 2 ^ 16, by omega, hl0⟩
    · exact ⟨(val / 2 ^ 16) % 2 ^ 16, by omega, hl1⟩
    · exact ⟨val / 2 ^ 32, by omega, hl2⟩
  · rw [hval, hl0, hl1, hl2]
    have hnat : val = val % 2 ^ 16 +
        2 ^ 16 * ((val / 2 ^ 16) % 2 ^ 16) +
        2 ^ 32 * (val / 2 ^ 32) := by omega
    have hcast := congrArg (fun n : Nat => (n : F)) hnat
    push_cast at hcast
    linear_combination hcast

/-- Canonical channel name for `<SLICE_INIT:w>` segments in `Telescoping` call claims. -/
def sliceInitChannel (w : Nat) : String :=
  s!"<SLICE_INIT:{w}>"

/-- Symbolic `<SLICE_INIT:w>` operation emitted by `.allocSlice` when `len ≠ 0`. -/
structure SliceInitOp (F : Type) where
  width : Nat
  tIn : ArithExpr F
  len : ArithExpr F
  init : MutWireValue (ArithExpr F)
  base : ArithExpr F
  tOut : ArithExpr F
  enable : ArithExpr F
  deriving Repr, BEq

def SliceInitOp.inBounds (numVars : Nat) (op : SliceInitOp F) : Bool :=
  op.tIn.inBounds numVars &&
  op.len.inBounds numVars &&
  op.init.words.all (ArithExpr.inBounds numVars) &&
  op.base.inBounds numVars &&
  op.tOut.inBounds numVars &&
  op.enable.inBounds numVars

theorem SliceInitOp.inBounds_mono {op : SliceInitOp F} {before after : Nat}
    (h : before ≤ after) (hb : op.inBounds before = true) :
    op.inBounds after = true := by
  simp only [SliceInitOp.inBounds, Bool.and_eq_true, List.all_eq_true] at hb ⊢
  exact ⟨⟨⟨⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1.1.1,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.1.1.2⟩,
    fun p hm => Scalar.Circuit.ArithExpr.inBounds_mono h (hb.1.1.1.2 p hm)⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1.2⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.2⟩,
    Scalar.Circuit.ArithExpr.inBounds_mono h hb.2⟩

/-- Concrete evaluated `<SLICE_INIT:w>` operation under a row assignment. -/
structure SliceInitOpEval (F : Type) where
  width : Nat
  tIn : F
  len : F
  init : MutWireValue F
  base : F
  tOut : F
  deriving Repr, BEq, DecidableEq

def SliceInitOp.eval [Field F] (op : SliceInitOp F) (a : Var → F) : SliceInitOpEval F :=
  { width := op.width
    tIn := op.tIn.denote a
    len := op.len.denote a
    init := op.init.map (ArithExpr.denote a)
    base := op.base.denote a
    tOut := op.tOut.denote a }

def SliceInitOp.callPayload [Field F] (op : SliceInitOp F) (a : Var → F) : MutCallPayload F :=
  (sliceInitChannel op.width,
   [⟨.field, [op.len.denote a]⟩, op.init.map (ArithExpr.denote a)],
   ⟨.field, [op.base.denote a]⟩)

def SliceInitOp.callClaim [Field F] (op : SliceInitOp F) (a : Var → F) :
    Telescoping.CallClaim (MutCallPayload F) F :=
  ⟨op.callPayload a, op.tIn.denote a, op.tOut.denote a⟩

/-- Chronologically ordered trace of mutable operations recorded by the compiler in exact
source evaluation order. -/
inductive MutEvent (F : Type) where
  | ram (op : RamOp F)
  | call (send : MutSend F)
  | sliceInit (op : SliceInitOp F)
  | choice (arms : List (ArithExpr F × List (MutEvent F)))
  deriving Repr

/-- A single flattened active mutable event (RAM operation, mutable call, or `<SLICE_INIT:w>`). -/
inductive ActiveEvent (F : Type) where
  | ram (op : RamOp F)
  | call (send : MutSend F)
  | sliceInit (op : SliceInitOp F)
  deriving Repr

mutual
  def MutEvent.inBounds (numVars : Nat) : MutEvent F → Bool
    | .ram op => op.inBounds numVars
    | .call send => send.inBounds numVars && send.timing.isSome
    | .sliceInit op => op.inBounds numVars
    | .choice arms => MutEvent.armsInBounds numVars arms
  termination_by e => sizeOf e

  def MutEvent.listInBounds (numVars : Nat) : List (MutEvent F) → Bool
    | [] => true
    | e :: es => e.inBounds numVars && MutEvent.listInBounds numVars es
  termination_by es => sizeOf es

  def MutEvent.armsInBounds (numVars : Nat) : List (ArithExpr F × List (MutEvent F)) → Bool
    | [] => true
    | (sel, evs) :: rest =>
        sel.inBounds numVars && MutEvent.listInBounds numVars evs &&
          MutEvent.armsInBounds numVars rest
  termination_by arms => sizeOf arms
end

@[simp] theorem MutEvent.listInBounds_nil (numVars : Nat) :
    MutEvent.listInBounds (F := F) numVars [] = true := by
  simp [MutEvent.listInBounds]

@[simp] theorem MutEvent.listInBounds_cons (numVars : Nat) (e : MutEvent F) (es : List (MutEvent F)) :
    MutEvent.listInBounds numVars (e :: es) =
      (e.inBounds numVars && MutEvent.listInBounds numVars es) := by
  simp [MutEvent.listInBounds]

theorem MutEvent.listInBounds_append (numVars : Nat) (xs ys : List (MutEvent F)) :
    MutEvent.listInBounds numVars (xs ++ ys) =
      (MutEvent.listInBounds numVars xs && MutEvent.listInBounds numVars ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

mutual
  theorem MutEvent.inBounds_mono {e : MutEvent F} {before after : Nat}
      (h : before ≤ after) (hb : e.inBounds before = true) :
      e.inBounds after = true := by
    cases e with
    | ram op =>
        simp only [MutEvent.inBounds] at hb ⊢
        exact RamOp.inBounds_mono h hb
    | call send =>
        simp only [MutEvent.inBounds, Bool.and_eq_true] at hb ⊢
        exact ⟨MutSend.inBounds_mono h hb.1, hb.2⟩
    | sliceInit op =>
        simp only [MutEvent.inBounds] at hb ⊢
        exact SliceInitOp.inBounds_mono h hb
    | choice arms =>
        simp only [MutEvent.inBounds] at hb ⊢
        exact MutEvent.armsInBounds_mono h hb
  termination_by sizeOf e

  theorem MutEvent.listInBounds_mono {es : List (MutEvent F)} {before after : Nat}
      (h : before ≤ after) (hb : MutEvent.listInBounds before es = true) :
      MutEvent.listInBounds after es = true := by
    cases es with
    | nil => simp
    | cons e es =>
        simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb ⊢
        exact ⟨MutEvent.inBounds_mono h hb.1, MutEvent.listInBounds_mono h hb.2⟩
  termination_by sizeOf es

  theorem MutEvent.armsInBounds_mono {arms : List (ArithExpr F × List (MutEvent F))}
      {before after : Nat} (h : before ≤ after) (hb : MutEvent.armsInBounds before arms = true) :
      MutEvent.armsInBounds after arms = true := by
    match arms with
    | [] => simp [MutEvent.armsInBounds]
    | (sel, evs) :: rest =>
        simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb ⊢
        exact ⟨⟨Scalar.Circuit.ArithExpr.inBounds_mono h hb.1.1,
          MutEvent.listInBounds_mono h hb.1.2⟩,
          MutEvent.armsInBounds_mono h hb.2⟩
  termination_by sizeOf arms
end

mutual
  /-- Flatten one mutable event into its enabled `ActiveEvent`s in evaluation order. -/
  def MutEvent.activeEventsOf [Field F] [DecidableEq F] (a : Var → F) :
      MutEvent F → List (ActiveEvent F)
    | .ram op => if op.enable.denote a = 1 then [.ram op] else []
    | .call send => if send.enable.denote a = 1 then [.call send] else []
    | .sliceInit op => if op.enable.denote a ≠ 0 then [.sliceInit op] else []
    | .choice arms => MutEvent.activeEventsArms a arms
  termination_by e => sizeOf e

  /-- Flatten a list of mutable events into enabled `ActiveEvent`s in evaluation order. -/
  def MutEvent.activeEvents [Field F] [DecidableEq F] (a : Var → F) :
      List (MutEvent F) → List (ActiveEvent F)
    | [] => []
    | e :: es => e.activeEventsOf a ++ MutEvent.activeEvents a es
  termination_by es => sizeOf es

  def MutEvent.activeEventsArms [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (MutEvent F)) → List (ActiveEvent F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then MutEvent.activeEvents a evs else []) ++
          MutEvent.activeEventsArms a rest
  termination_by arms => sizeOf arms
end

@[simp] theorem MutEvent.activeEvents_nil [Field F] [DecidableEq F] (a : Var → F) :
    MutEvent.activeEvents a [] = [] := by
  simp [MutEvent.activeEvents]

@[simp] theorem MutEvent.activeEvents_cons [Field F] [DecidableEq F] (a : Var → F)
    (e : MutEvent F) (es : List (MutEvent F)) :
    MutEvent.activeEvents a (e :: es) = e.activeEventsOf a ++ MutEvent.activeEvents a es := by
  simp [MutEvent.activeEvents]

theorem MutEvent.activeEvents_append [Field F] [DecidableEq F] (a : Var → F)
    (xs ys : List (MutEvent F)) :
    MutEvent.activeEvents a (xs ++ ys) =
      MutEvent.activeEvents a xs ++ MutEvent.activeEvents a ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

mutual
  /-- Flatten one mutable event into `Telescoping.MutStep`s for enabled operations.
  Enabled `.sliceInit` operations emit a `Telescoping.MutStep.mutCall` on
  `sliceInitChannel op.width`, so `<SLICE_INIT:w>` segments enter `Telescoping`
  directly as leaf `ActiveMutRow`s with zero changes to `Telescoping.lean`. -/
  def MutEvent.activeStepsOf [Field F] [DecidableEq F] (a : Var → F) :
      MutEvent F → List (Telescoping.MutStep (MutCallPayload F) F)
    | .ram op => if op.enable.denote a = 1 then [.ramTick (op.curTs.denote a)] else []
    | .call send =>
        if send.enable.denote a = 1 then
          match send.callClaim? a with
          | some claim => [.mutCall claim]
          | none => []
        else []
    | .sliceInit op =>
        if op.enable.denote a ≠ 0 then [.mutCall (op.callClaim a)] else []
    | .choice arms => MutEvent.activeStepsArms a arms
  termination_by e => sizeOf e

  /-- Flatten a list of mutable events into `Telescoping.MutStep`s in evaluation order. -/
  def MutEvent.activeSteps [Field F] [DecidableEq F] (a : Var → F) :
      List (MutEvent F) → List (Telescoping.MutStep (MutCallPayload F) F)
    | [] => []
    | e :: es => e.activeStepsOf a ++ MutEvent.activeSteps a es
  termination_by es => sizeOf es

  def MutEvent.activeStepsArms [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (MutEvent F)) →
      List (Telescoping.MutStep (MutCallPayload F) F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then MutEvent.activeSteps a evs else []) ++
          MutEvent.activeStepsArms a rest
  termination_by arms => sizeOf arms
end

@[simp] theorem MutEvent.activeSteps_nil [Field F] [DecidableEq F] (a : Var → F) :
    MutEvent.activeSteps a [] = [] := by
  simp [MutEvent.activeSteps]

@[simp] theorem MutEvent.activeSteps_cons [Field F] [DecidableEq F] (a : Var → F)
    (e : MutEvent F) (es : List (MutEvent F)) :
    MutEvent.activeSteps a (e :: es) = e.activeStepsOf a ++ MutEvent.activeSteps a es := by
  simp [MutEvent.activeSteps]

theorem MutEvent.activeSteps_append [Field F] [DecidableEq F] (a : Var → F)
    (xs ys : List (MutEvent F)) :
    MutEvent.activeSteps a (xs ++ ys) =
      MutEvent.activeSteps a xs ++ MutEvent.activeSteps a ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

mutual
  /-- Flatten one mutable event into its enabled `RamOp`s in evaluation order. -/
  def MutEvent.activeRamOpsOf [Field F] [DecidableEq F] (a : Var → F) :
      MutEvent F → List (RamOp F)
    | .ram op => if op.enable.denote a = 1 then [op] else []
    | .call _ => []
    | .sliceInit _ => []
    | .choice arms => MutEvent.activeRamOpsArms a arms
  termination_by e => sizeOf e

  /-- Flatten a list of mutable events into enabled `RamOp`s in evaluation order. -/
  def MutEvent.activeRamOps [Field F] [DecidableEq F] (a : Var → F) :
      List (MutEvent F) → List (RamOp F)
    | [] => []
    | e :: es => e.activeRamOpsOf a ++ MutEvent.activeRamOps a es
  termination_by es => sizeOf es

  def MutEvent.activeRamOpsArms [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (MutEvent F)) → List (RamOp F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then MutEvent.activeRamOps a evs else []) ++
          MutEvent.activeRamOpsArms a rest
  termination_by arms => sizeOf arms
end

@[simp] theorem MutEvent.activeRamOps_nil [Field F] [DecidableEq F] (a : Var → F) :
    MutEvent.activeRamOps a [] = [] := by
  simp [MutEvent.activeRamOps]

@[simp] theorem MutEvent.activeRamOps_cons [Field F] [DecidableEq F] (a : Var → F)
    (e : MutEvent F) (es : List (MutEvent F)) :
    MutEvent.activeRamOps a (e :: es) = e.activeRamOpsOf a ++ MutEvent.activeRamOps a es := by
  simp [MutEvent.activeRamOps]

theorem MutEvent.activeRamOps_append [Field F] [DecidableEq F] (a : Var → F)
    (xs ys : List (MutEvent F)) :
    MutEvent.activeRamOps a (xs ++ ys) =
      MutEvent.activeRamOps a xs ++ MutEvent.activeRamOps a ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

mutual
  /-- Flatten one mutable event into its enabled `SliceInitOp`s in evaluation order. -/
  def MutEvent.activeSliceInitsOf [Field F] [DecidableEq F] (a : Var → F) :
      MutEvent F → List (SliceInitOp F)
    | .ram _ => []
    | .call _ => []
    | .sliceInit op => if op.enable.denote a ≠ 0 then [op] else []
    | .choice arms => MutEvent.activeSliceInitsArms a arms
  termination_by e => sizeOf e

  /-- Flatten a list of mutable events into enabled `SliceInitOp`s in evaluation order. -/
  def MutEvent.activeSliceInits [Field F] [DecidableEq F] (a : Var → F) :
      List (MutEvent F) → List (SliceInitOp F)
    | [] => []
    | e :: es => e.activeSliceInitsOf a ++ MutEvent.activeSliceInits a es
  termination_by es => sizeOf es

  def MutEvent.activeSliceInitsArms [Field F] [DecidableEq F] (a : Var → F) :
      List (ArithExpr F × List (MutEvent F)) → List (SliceInitOp F)
    | [] => []
    | (sel, evs) :: rest =>
        (if sel.denote a = 1 then MutEvent.activeSliceInits a evs else []) ++
          MutEvent.activeSliceInitsArms a rest
  termination_by arms => sizeOf arms
end

@[simp] theorem MutEvent.activeSliceInits_nil [Field F] [DecidableEq F] (a : Var → F) :
    MutEvent.activeSliceInits a [] = [] := by
  simp [MutEvent.activeSliceInits]

@[simp] theorem MutEvent.activeSliceInits_cons [Field F] [DecidableEq F] (a : Var → F)
    (e : MutEvent F) (es : List (MutEvent F)) :
    MutEvent.activeSliceInits a (e :: es) =
      e.activeSliceInitsOf a ++ MutEvent.activeSliceInits a es := by
  simp [MutEvent.activeSliceInits]

theorem MutEvent.activeSliceInits_append [Field F] [DecidableEq F] (a : Var → F)
    (xs ys : List (MutEvent F)) :
    MutEvent.activeSliceInits a (xs ++ ys) =
      MutEvent.activeSliceInits a xs ++ MutEvent.activeSliceInits a ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

mutual
  theorem MutEvent.activeStepsOf_ramTicks [Field F] [DecidableEq F] (a : Var → F) (e : MutEvent F) :
      (e.activeStepsOf a).filterMap Telescoping.MutStep.ramTimestamp? =
        (e.activeRamOpsOf a).map (fun op => op.curTs.denote a) := by
    cases e with
    | ram op =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeRamOpsOf]
        split <;> simp [Telescoping.MutStep.ramTimestamp?]
    | call send =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeRamOpsOf]
        split
        · cases send.callClaim? a <;> simp [Telescoping.MutStep.ramTimestamp?]
        · simp
    | sliceInit op =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeRamOpsOf]
        split <;> simp [Telescoping.MutStep.ramTimestamp?]
    | choice arms =>
        simp only [MutEvent.activeStepsOf, MutEvent.activeRamOpsOf]
        exact MutEvent.activeStepsArms_ramTicks a arms
  termination_by sizeOf e

  theorem MutEvent.activeSteps_ramTicks [Field F] [DecidableEq F] (a : Var → F)
      (es : List (MutEvent F)) :
      (MutEvent.activeSteps a es).filterMap Telescoping.MutStep.ramTimestamp? =
        (MutEvent.activeRamOps a es).map (fun op => op.curTs.denote a) := by
    cases es with
    | nil => simp
    | cons e es =>
        simp only [MutEvent.activeSteps_cons, MutEvent.activeRamOps_cons, List.filterMap_append,
          List.map_append]
        rw [MutEvent.activeStepsOf_ramTicks, MutEvent.activeSteps_ramTicks]
  termination_by sizeOf es

  theorem MutEvent.activeStepsArms_ramTicks [Field F] [DecidableEq F] (a : Var → F)
      (arms : List (ArithExpr F × List (MutEvent F))) :
      (MutEvent.activeStepsArms a arms).filterMap Telescoping.MutStep.ramTimestamp? =
        (MutEvent.activeRamOpsArms a arms).map (fun op => op.curTs.denote a) := by
    match arms with
    | [] => simp [MutEvent.activeStepsArms, MutEvent.activeRamOpsArms]
    | (sel, evs) :: rest =>
        simp only [MutEvent.activeStepsArms, MutEvent.activeRamOpsArms, List.filterMap_append,
          List.map_append]
        rw [MutEvent.activeStepsArms_ramTicks a rest]
        split
        · rw [MutEvent.activeSteps_ramTicks a evs]
        · simp
  termination_by sizeOf arms
end

theorem MutEvent.activeSteps_filter_isRamTick_length [Field F] [DecidableEq F]
    (a : Var → F) (es : List (MutEvent F)) :
    ((MutEvent.activeSteps a es).filter Telescoping.MutStep.isRamTick).length =
      (MutEvent.activeRamOps a es).length := by
  rw [← Telescoping.ramTimestamp_length_eq_filter_isRamTick,
    MutEvent.activeSteps_ramTicks, List.length_map]

/-- Sequential composition of `Telescoping.ValidSteps` across appended step lists. -/
theorem validSteps_append {Msg F : Type} [Add F] [One F] {cur mid fin : F}
    {s₁ s₂ : List (Telescoping.MutStep Msg F)}
    (h₁ : Telescoping.ValidSteps cur s₁ mid)
    (h₂ : Telescoping.ValidSteps mid s₂ fin) :
    Telescoping.ValidSteps cur (s₁ ++ s₂) fin := by
  induction s₁ generalizing cur with
  | nil =>
      simp only [Telescoping.ValidSteps] at h₁
      subst h₁
      exact h₂
  | cons step rest ih =>
      cases step with
      | ramTick ts =>
          rcases h₁ with ⟨hts, hrest⟩
          exact ⟨hts, ih hrest⟩
      | mutCall c =>
          rcases h₁ with ⟨hin, hrest⟩
          exact ⟨hin, ih hrest⟩

/-- A compiled Mutable Aiur function chip. Pure functions have `isMutable = false`,
`tIn = none`, `tOut = none`, `ramOps = []`, `tsChecks = []`, `sliceInits = []`, and
`events = []` (pure functions may still carry `rangeChecks` from `.sliceSub`).
Global `noMemoize` lives on `MutSystem`. -/
structure MutChip (F : Type) where
  name : String
  isMutable : Bool
  inputs : List (MutWireValue Var)
  output : MutWireValue (ArithExpr F)
  tIn : Option Var
  tOut : Option (ArithExpr F)
  numVars : Nat
  constraints : List (Constraint F)
  sends : List (MutSend F)
  memory : List (MutMemoryLookup F)
  ramOps : List (RamOp F)
  tsChecks : List (TsRangeCheck F)
  rangeChecks : List (Range48Check F) := []
  sliceInits : List (SliceInitOp F) := []
  events : List (MutEvent F)
  deriving Repr

def MutChip.wellFormed (chip : MutChip F) : Bool :=
  (chip.inputs.flatMap MutWireValue.words).all (· < chip.numVars) &&
  chip.output.words.all (ArithExpr.inBounds chip.numVars) &&
  (match chip.isMutable, chip.tIn, chip.tOut with
   | true, some v, some e => decide (v < chip.numVars) && e.inBounds chip.numVars
   | false, none, none =>
       chip.ramOps.isEmpty && chip.tsChecks.isEmpty && chip.sliceInits.isEmpty &&
       chip.events.isEmpty && chip.sends.all (fun s => s.timing.isNone)
   | _, _, _ => false) &&
  chip.constraints.all (ArithExpr.inBounds chip.numVars) &&
  chip.sends.all (MutSend.inBounds chip.numVars) &&
  chip.memory.all (MutMemoryLookup.inBounds chip.numVars) &&
  chip.ramOps.all (RamOp.inBounds chip.numVars) &&
  chip.tsChecks.all (TsRangeCheck.inBounds chip.numVars) &&
  chip.rangeChecks.all (Range48Check.inBounds chip.numVars) &&
  chip.sliceInits.all (SliceInitOp.inBounds chip.numVars) &&
  MutEvent.listInBounds chip.numVars chip.events

def MutChip.ValidRow [Field F] (chip : MutChip F) (rom : MutWireROM F) (row : Row F) : Prop :=
  chip.wellFormed = true ∧
  row.values.length = chip.numVars ∧
  Satisfies chip.constraints row.assignment ∧
  (∀ lookup ∈ chip.memory, lookup.Valid rom row.assignment) ∧
  (∀ chk ∈ chip.tsChecks, chk.Valid row.assignment) ∧
  (∀ rc ∈ chip.rangeChecks, rc.Valid row.assignment)

def MutChip.receive [Field F] (chip : MutChip F) (row : Row F) : MutMessage F :=
  { channel := chip.name
    args := chip.inputs.map (MutWireValue.map row.assignment)
    result := chip.output.map (ArithExpr.denote row.assignment)
    timing := match chip.tIn, chip.tOut with
      | some v, some e => some (row.assignment v, e.denote row.assignment)
      | _, _ => none }

def MutChip.premises [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (MutMessage F) :=
  chip.sends.filterMap fun send =>
    if send.enable.denote row.assignment = 1 then some (send.message row.assignment) else none

/-- Construct the `Telescoping.ActiveMutRow` corresponding to an assignment of a mutable chip. -/
def MutChip.toActiveMutRowAssign [Field F] [DecidableEq F] (chip : MutChip F) (a : Var → F) :
    Telescoping.ActiveMutRow (MutCallPayload F) F :=
  let payload : MutCallPayload F :=
    (chip.name,
     chip.inputs.map (MutWireValue.map a),
     chip.output.map (ArithExpr.denote a))
  let tInVal := match chip.tIn with | some v => a v | none => 0
  let tOutVal := match chip.tOut with | some e => e.denote a | none => 0
  { claim := ⟨payload, tInVal, tOutVal⟩
    steps := MutEvent.activeSteps a chip.events }

/-- Construct the `Telescoping.ActiveMutRow` for a concrete `Row` of a mutable chip. -/
def MutChip.toActiveMutRow [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    Telescoping.ActiveMutRow (MutCallPayload F) F :=
  chip.toActiveMutRowAssign row.assignment

/-- Active RAM operations of a chip row in exact chronological evaluation order. -/
def MutChip.activeRamOps [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (RamOp F) :=
  MutEvent.activeRamOps row.assignment chip.events

/-- Active `<SLICE_INIT:w>` operations of a chip row in exact chronological evaluation order. -/
def MutChip.activeSliceInits [Field F] [DecidableEq F] (chip : MutChip F) (row : Row F) :
    List (SliceInitOp F) :=
  MutEvent.activeSliceInits row.assignment chip.events

/-! ### Activation Padding (`MutChip.activate`, `MutSystem.activate`) -/

/-- Replace the constant term of `p` by `p(0) * sel`, preserving `p` when `sel = 1`
and making the all-zero row vanish. -/
def activatePoly [Field F] (sel : Var) (p : ArithExpr F) : ArithExpr F :=
  .sub p (.mul (.const (p.denote fun _ => 0)) (.sub (.const 1) (.var sel)))

def booleanPoly [Field F] (sel : Var) : ArithExpr F :=
  .mul (.var sel) (.sub (.var sel) (.const 1))

def silentPoly [Field F] (sel : Var) (e : ArithExpr F) : ArithExpr F :=
  .mul (.sub (.const 1) (.var sel)) e

@[simp] theorem activatePoly_active [Field F] (sel : Var) (p : ArithExpr F)
    (a : Var → F) (hact : a sel = 1) :
    (activatePoly sel p).denote a = p.denote a := by
  simp [activatePoly, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hact]

@[simp] theorem activatePoly_zero [Field F] (sel : Var) (p : ArithExpr F) :
    (activatePoly sel p).denote (fun _ => 0) = 0 := by
  simp [activatePoly, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote]

theorem activatePoly_inBounds [Field F] {sel bound : Nat} {p : ArithExpr F}
    (hsel : sel < bound) (hp : p.inBounds bound = true) :
    (activatePoly sel p).inBounds bound = true := by
  simp [activatePoly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, hsel, hp]

def activateSend [Field F] (sel : Var) (s : MutSend F) : MutSend F :=
  { s with enable := activatePoly sel s.enable }

def activateMemory [Field F] (sel : Var) (m : MutMemoryLookup F) : MutMemoryLookup F :=
  { m with enable := activatePoly sel m.enable }

def activateRamOp [Field F] (sel : Var) (op : RamOp F) : RamOp F :=
  { op with enable := activatePoly sel op.enable }

def activateTsCheck [Field F] (sel : Var) (chk : TsRangeCheck F) : TsRangeCheck F :=
  { chk with enable := activatePoly sel chk.enable }

def activateRangeCheck [Field F] (sel : Var) (chk : Range48Check F) : Range48Check F :=
  { chk with enable := activatePoly sel chk.enable }

def activateSliceInitOp [Field F] (sel : Var) (op : SliceInitOp F) : SliceInitOp F :=
  { op with enable := activatePoly sel op.enable }

mutual
  def MutEvent.activate [Field F] (sel : Var) : MutEvent F → MutEvent F
    | .ram op => .ram (activateRamOp sel op)
    | .call send => .call (activateSend sel send)
    | .sliceInit op => .sliceInit (activateSliceInitOp sel op)
    | .choice arms => .choice (MutEvent.activateArms sel arms)
  termination_by e => sizeOf e

  def MutEvent.activateList [Field F] (sel : Var) : List (MutEvent F) → List (MutEvent F)
    | [] => []
    | e :: es => e.activate sel :: MutEvent.activateList sel es
  termination_by es => sizeOf es

  def MutEvent.activateArms [Field F] (sel : Var) :
      List (ArithExpr F × List (MutEvent F)) → List (ArithExpr F × List (MutEvent F))
    | [] => []
    | (armSel, evs) :: rest =>
        (activatePoly sel armSel, MutEvent.activateList sel evs) ::
          MutEvent.activateArms sel rest
  termination_by arms => sizeOf arms
end

mutual
  def MutEvent.enables : MutEvent F → List (ArithExpr F)
    | .ram op => [op.enable]
    | .call send => [send.enable]
    | .sliceInit op => [op.enable]
    | .choice arms => MutEvent.armsEnables arms
  termination_by e => sizeOf e

  def MutEvent.listEnables : List (MutEvent F) → List (ArithExpr F)
    | [] => []
    | e :: es => e.enables ++ MutEvent.listEnables es
  termination_by es => sizeOf es

  def MutEvent.armsEnables : List (ArithExpr F × List (MutEvent F)) → List (ArithExpr F)
    | [] => []
    | (armSel, evs) :: rest => armSel :: MutEvent.listEnables evs ++ MutEvent.armsEnables rest
  termination_by arms => sizeOf arms
end

/-- All enable / arm-selector polynomials guarded by `(1 - active) * g = 0` under activation. -/
def MutChip.activationGuards [Field F] (chip : MutChip F) : List (ArithExpr F) :=
  let sel := chip.numVars
  (chip.sends.map fun s => activatePoly sel s.enable) ++
  (chip.memory.map fun m => activatePoly sel m.enable) ++
  (chip.ramOps.map fun op => activatePoly sel op.enable) ++
  (chip.tsChecks.map fun chk => activatePoly sel chk.enable) ++
  (chip.rangeChecks.map fun rc => activatePoly sel rc.enable) ++
  (chip.sliceInits.map fun op => activatePoly sel op.enable) ++
  (MutEvent.listEnables chip.events).map (activatePoly sel)

/-- Activation padding with selector column `chip.numVars`.
Active rows (`a chip.numVars = 1`) satisfy the exact original chip; inactive rows
(`a chip.numVars = 0`) silence every send, ROM lookup, RAM op, timestamp check,
range check, slice-init op, and event.
For mutable chips (`isMutable = true`) and for all chips when global `noMemoize = true`,
the receive multiplicity is fixed to `active` (`MutChip.receiveMultiplicity`), never a free `multCol`. -/
def MutChip.activate [Field F] (chip : MutChip F) : MutChip F :=
  let sel := chip.numVars
  { chip with
    numVars := chip.numVars + 1
    constraints := booleanPoly sel ::
      chip.constraints.map (activatePoly sel) ++
      (chip.activationGuards).map (silentPoly sel)
    sends := chip.sends.map (activateSend sel)
    memory := chip.memory.map (activateMemory sel)
    ramOps := chip.ramOps.map (activateRamOp sel)
    tsChecks := chip.tsChecks.map (activateTsCheck sel)
    rangeChecks := chip.rangeChecks.map (activateRangeCheck sel)
    sliceInits := chip.sliceInits.map (activateSliceInitOp sel)
    events := MutEvent.activateList sel chip.events }

/-- True iff this chip uses fixed `active` receive multiplicity (append-only push log)
under global `noMemoize`: either a mutable chip (`isMutable = true`) or any chip when
`noMemoize = true`. -/
def MutChip.usesFixedActiveReceive (chip : MutChip F) (noMemoize : Bool := false) : Bool :=
  chip.isMutable || noMemoize

/-- Receive multiplicity expression for an activated chip lowered to MultiStark:
for mutable chips (`isMutable = true`) or when global `noMemoize = true`, fixed to
`.var actCol` (enforcing unit multiplicity per active row); for memoized pure chips,
`.var multCol`. -/
def MutChip.receiveMultiplicity (chip : MutChip F) (noMemoize : Bool) (actCol multCol : Var) :
    ArithExpr F :=
  if chip.usesFixedActiveReceive noMemoize then .var actCol else .var multCol

@[simp] theorem MutChip.activate_isMutable [Field F] (chip : MutChip F) :
    chip.activate.isMutable = chip.isMutable := rfl

@[simp] theorem MutChip.activate_usesFixedActiveReceive [Field F] (chip : MutChip F)
    (noMemoize : Bool) :
    chip.activate.usesFixedActiveReceive noMemoize = chip.usesFixedActiveReceive noMemoize := rfl

mutual
  private theorem MutEvent.enables_inBounds {e : MutEvent F} {bound : Nat}
      (hb : e.inBounds bound = true) :
      ∀ p ∈ e.enables, p.inBounds bound = true := by
    cases e with
    | ram op =>
        intro p hp
        simp only [MutEvent.enables, List.mem_singleton] at hp
        subst hp
        simp only [MutEvent.inBounds, RamOp.inBounds, Bool.and_eq_true] at hb
        exact hb.2
    | call send =>
        intro p hp
        simp only [MutEvent.enables, List.mem_singleton] at hp
        subst hp
        simp only [MutEvent.inBounds, MutSend.inBounds, Bool.and_eq_true] at hb
        exact hb.1.1.1.2
    | sliceInit op =>
        intro p hp
        simp only [MutEvent.enables, List.mem_singleton] at hp
        subst hp
        simp only [MutEvent.inBounds, SliceInitOp.inBounds, Bool.and_eq_true] at hb
        exact hb.2
    | choice arms =>
        simp only [MutEvent.inBounds] at hb
        simp only [MutEvent.enables]
        exact MutEvent.armsEnables_inBounds hb
  termination_by sizeOf e

  private theorem MutEvent.listEnables_inBounds {es : List (MutEvent F)} {bound : Nat}
      (hb : MutEvent.listInBounds bound es = true) :
      ∀ p ∈ MutEvent.listEnables es, p.inBounds bound = true := by
    cases es with
    | nil =>
        intro _ hp
        simp [MutEvent.listEnables] at hp
    | cons e es =>
        intro p hp
        simp only [MutEvent.listInBounds_cons, Bool.and_eq_true] at hb
        simp only [MutEvent.listEnables, List.mem_append] at hp
        rcases hp with hp | hp
        · exact MutEvent.enables_inBounds hb.1 p hp
        · exact MutEvent.listEnables_inBounds hb.2 p hp
  termination_by sizeOf es

  private theorem MutEvent.armsEnables_inBounds {arms : List (ArithExpr F × List (MutEvent F))}
      {bound : Nat} (hb : MutEvent.armsInBounds bound arms = true) :
      ∀ p ∈ MutEvent.armsEnables arms, p.inBounds bound = true := by
    match arms with
    | [] =>
        intro _ hp
        simp [MutEvent.armsEnables] at hp
    | (armSel, evs) :: rest =>
        intro p hp
        simp only [MutEvent.armsInBounds, Bool.and_eq_true] at hb
        simp only [MutEvent.armsEnables, List.mem_append, List.mem_cons] at hp
        rcases hp with (rfl | hp) | hp
        · exact hb.1.1
        · exact MutEvent.listEnables_inBounds hb.1.2 p hp
        · exact MutEvent.armsEnables_inBounds hb.2 p hp
  termination_by sizeOf arms
end

mutual
  private theorem MutEvent.activate_inBounds [Field F] {sel bound : Nat} (hsel : sel < bound)
      {e : MutEvent F} (hb : e.inBounds bound = true) :
      (e.activate sel).inBounds bound = true := by
    cases e with
    | ram op =>
        simp only [MutEvent.activate, MutEvent.inBounds, activateRamOp, RamOp.inBounds,
          Bool.and_eq_true] at hb ⊢
        exact ⟨hb.1, activatePoly_inBounds hsel hb.2⟩
    | call send =>
        simp only [MutEvent.activate, MutEvent.inBounds, activateSend, MutSend.inBounds,
          Bool.and_eq_true] at hb ⊢
        exact ⟨⟨⟨⟨hb.1.1.1.1, activatePoly_inBounds hsel hb.1.1.1.2⟩, hb.1.1.2⟩, hb.1.2⟩, hb.2⟩
    | sliceInit op =>
        simp only [MutEvent.activate, MutEvent.inBounds, activateSliceInitOp, SliceInitOp.inBounds,
          Bool.and_eq_true] at hb ⊢
        exact ⟨hb.1, activatePoly_inBounds hsel hb.2⟩
    | choice arms =>
        simp only [MutEvent.activate, MutEvent.inBounds] at hb ⊢
        exact MutEvent.activateArms_inBounds hsel hb
  termination_by sizeOf e

  private theorem MutEvent.activateList_inBounds [Field F] {sel bound : Nat} (hsel : sel < bound)
      {es : List (MutEvent F)} (hb : MutEvent.listInBounds bound es = true) :
      MutEvent.listInBounds bound (MutEvent.activateList sel es) = true := by
    cases es with
    | nil => simp [MutEvent.activateList]
    | cons e es =>
        simp only [MutEvent.activateList, MutEvent.listInBounds_cons, Bool.and_eq_true] at hb ⊢
        exact ⟨MutEvent.activate_inBounds hsel hb.1, MutEvent.activateList_inBounds hsel hb.2⟩
  termination_by sizeOf es

  private theorem MutEvent.activateArms_inBounds [Field F] {sel bound : Nat} (hsel : sel < bound)
      {arms : List (ArithExpr F × List (MutEvent F))}
      (hb : MutEvent.armsInBounds bound arms = true) :
      MutEvent.armsInBounds bound (MutEvent.activateArms sel arms) = true := by
    match arms with
    | [] => simp [MutEvent.activateArms, MutEvent.armsInBounds]
    | (armSel, evs) :: rest =>
        simp only [MutEvent.activateArms, MutEvent.armsInBounds, Bool.and_eq_true] at hb ⊢
        exact ⟨⟨activatePoly_inBounds hsel hb.1.1,
          MutEvent.activateList_inBounds hsel hb.1.2⟩,
          MutEvent.activateArms_inBounds hsel hb.2⟩
  termination_by sizeOf arms
end

/-- Activation preserves chip well-formedness. -/
theorem MutChip.activate_wellFormed [Field F] {chip : MutChip F}
    (hwf : chip.wellFormed = true) :
    chip.activate.wellFormed = true := by
  have hle : chip.numVars ≤ chip.numVars + 1 := Nat.le_succ _
  have hlt : chip.numVars < chip.numVars + 1 := Nat.lt_succ_self _
  simp only [MutChip.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, hOut⟩, hMut⟩, hCon⟩, hSends⟩, hMem⟩, hRam⟩, hTs⟩, hRc⟩, hSi⟩, hEvs⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro id hm
    exact lt_of_lt_of_le (hIn id hm) hle
  · intro p hm
    exact Scalar.Circuit.ArithExpr.inBounds_mono hle (hOut p hm)
  · simp only [MutChip.activate]
    cases hM : chip.isMutable <;> cases hI : chip.tIn <;> cases hO : chip.tOut <;>
      simp only [hM, hI, hO, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hMut ⊢
    all_goals try exact hMut
    · rcases hMut with ⟨⟨⟨⟨hRamEmpty, hTsEmpty⟩, hSiEmpty⟩, hEvsEmpty⟩, hNoTim⟩
      cases hR : chip.ramOps with
      | cons => simp [hR] at hRamEmpty
      | nil =>
      cases hT : chip.tsChecks with
      | cons => simp [hT] at hTsEmpty
      | nil =>
      cases hS : chip.sliceInits with
      | cons => simp [hS] at hSiEmpty
      | nil =>
      cases hE : chip.events with
      | cons => simp [hE] at hEvsEmpty
      | nil =>
      refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, by simp [MutEvent.activateList]⟩, ?_⟩
      intro s hs
      obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
      exact hNoTim orig horig
    · exact ⟨decide_eq_true (lt_of_lt_of_le hMut.1 hle),
        Scalar.Circuit.ArithExpr.inBounds_mono hle hMut.2⟩
  · intro p hp
    simp only [MutChip.activate, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨g, hg, rfl⟩
    · simp [MutChip.activate, booleanPoly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds, hlt]
    · exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle (hCon q hq))
    · simp only [MutChip.activate, silentPoly, ArithExpr.inBounds, Scalar.Circuit.ArithExpr.inBounds,
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨trivial, hlt⟩, ?_⟩
      simp only [MutChip.activationGuards, List.mem_append, List.mem_map] at hg
      rcases hg with ((((((⟨s, hs, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨op, hop, rfl⟩) |
          ⟨chk, hchk, rfl⟩) | ⟨rc, hrc, rfl⟩) | ⟨op, hop, rfl⟩) | ⟨e, he, rfl⟩)
      · have hs' := hSends s hs
        simp only [MutSend.inBounds, Bool.and_eq_true] at hs'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hs'.1.1.2)
      · have hm' := hMem m hm
        simp only [MutMemoryLookup.inBounds, Bool.and_eq_true] at hm'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hm'.1.2)
      · have hop' := hRam op hop
        simp only [RamOp.inBounds, Bool.and_eq_true] at hop'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hop'.2)
      · have hchk' := hTs chk hchk
        simp only [TsRangeCheck.inBounds, Bool.and_eq_true] at hchk'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hchk'.2)
      · have hrc' := hRc rc hrc
        simp only [Range48Check.inBounds, Bool.and_eq_true] at hrc'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hrc'.2)
      · have hop' := hSi op hop
        simp only [SliceInitOp.inBounds, Bool.and_eq_true] at hop'
        exact activatePoly_inBounds hlt (Scalar.Circuit.ArithExpr.inBounds_mono hle hop'.2)
      · exact activatePoly_inBounds hlt
          (Scalar.Circuit.ArithExpr.inBounds_mono hle (MutEvent.listEnables_inBounds hEvs e he))
  · intro s hs
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hs
    have ho := MutSend.inBounds_mono hle (hSends orig horig)
    simp only [activateSend, MutSend.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨⟨⟨ho.1.1.1, activatePoly_inBounds hlt ho.1.1.2⟩, ho.1.2⟩, ho.2⟩
  · intro m hm
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hm
    have ho := MutMemoryLookup.inBounds_mono hle (hMem orig horig)
    simp only [activateMemory, MutMemoryLookup.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨⟨ho.1.1, activatePoly_inBounds hlt ho.1.2⟩, ho.2⟩
  · intro op hop
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hop
    have ho := RamOp.inBounds_mono hle (hRam orig horig)
    simp only [activateRamOp, RamOp.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1, activatePoly_inBounds hlt ho.2⟩
  · intro chk hchk
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hchk
    have ho := TsRangeCheck.inBounds_mono hle (hTs orig horig)
    simp only [activateTsCheck, TsRangeCheck.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1, activatePoly_inBounds hlt ho.2⟩
  · intro rc hrc
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hrc
    have ho := Range48Check.inBounds_mono hle (hRc orig horig)
    simp only [activateRangeCheck, Range48Check.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1, activatePoly_inBounds hlt ho.2⟩
  · intro op hop
    obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hop
    have ho := SliceInitOp.inBounds_mono hle (hSi orig horig)
    simp only [activateSliceInitOp, SliceInitOp.inBounds, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1, activatePoly_inBounds hlt ho.2⟩
  · exact MutEvent.activateList_inBounds hlt (MutEvent.listInBounds_mono hle hEvs)

theorem MutChip.activate_selector_boolean [Field F] {chip : MutChip F} {a : Var → F}
    (hsat : Satisfies chip.activate.constraints a) :
    a chip.numVars = 0 ∨ a chip.numVars = 1 := by
  have h := hsat (booleanPoly chip.numVars) (by simp [MutChip.activate])
  exact Scalar.Circuit.selector_boolean h

theorem MutChip.activate_guard_zero [Field F] {chip : MutChip F} {a : Var → F}
    (hsat : Satisfies chip.activate.constraints a) (hinact : a chip.numVars = 0)
    {g : ArithExpr F} (hg : g ∈ chip.activationGuards) :
    g.denote a = 0 := by
  have h := hsat (silentPoly chip.numVars g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  simpa [silentPoly, ArithExpr.denote, Scalar.Circuit.ArithExpr.denote, hinact] using h

mutual
  private theorem MutEvent.activate_activeStepsOf_active [Field F] [DecidableEq F]
      (sel : Var) (a : Var → F) (hact : a sel = 1) (e : MutEvent F) :
      (e.activate sel).activeStepsOf a = e.activeStepsOf a := by
    cases e with
    | ram op => simp [MutEvent.activate, MutEvent.activeStepsOf, activateRamOp, hact]
    | call send =>
        simp [MutEvent.activate, MutEvent.activeStepsOf, activateSend, MutSend.callClaim?,
          MutSend.message, hact]
    | sliceInit op =>
        simp [MutEvent.activate, MutEvent.activeStepsOf, activateSliceInitOp,
          SliceInitOp.callClaim, SliceInitOp.callPayload, hact]
    | choice arms =>
        simp only [MutEvent.activate, MutEvent.activeStepsOf]
        exact MutEvent.activateArms_activeStepsArms_active sel a hact arms
  termination_by sizeOf e

  theorem MutEvent.activateList_activeSteps_active [Field F] [DecidableEq F]
      (sel : Var) (a : Var → F) (hact : a sel = 1) (es : List (MutEvent F)) :
      MutEvent.activeSteps a (MutEvent.activateList sel es) = MutEvent.activeSteps a es := by
    cases es with
    | nil => simp [MutEvent.activateList]
    | cons e es =>
        simp only [MutEvent.activateList, MutEvent.activeSteps_cons]
        rw [MutEvent.activate_activeStepsOf_active sel a hact e,
          MutEvent.activateList_activeSteps_active sel a hact es]
  termination_by sizeOf es

  private theorem MutEvent.activateArms_activeStepsArms_active [Field F] [DecidableEq F]
      (sel : Var) (a : Var → F) (hact : a sel = 1)
      (arms : List (ArithExpr F × List (MutEvent F))) :
      MutEvent.activeStepsArms a (MutEvent.activateArms sel arms) =
        MutEvent.activeStepsArms a arms := by
    match arms with
    | [] => simp [MutEvent.activateArms, MutEvent.activeStepsArms]
    | (armSel, evs) :: rest =>
        simp only [MutEvent.activateArms, MutEvent.activeStepsArms, activatePoly_active _ _ _ hact]
        rw [MutEvent.activateList_activeSteps_active sel a hact evs,
          MutEvent.activateArms_activeStepsArms_active sel a hact rest]
  termination_by sizeOf arms
end

private theorem MutEvent.activateArms_activeStepsArms_inactive [Field F] [DecidableEq F]
    (sel : Var) (a : Var → F) (arms : List (ArithExpr F × List (MutEvent F)))
    (hzero : ∀ p ∈ MutEvent.armsEnables arms, (activatePoly sel p).denote a = 0) :
    MutEvent.activeStepsArms a (MutEvent.activateArms sel arms) = [] := by
  match arms with
  | [] => simp [MutEvent.activateArms, MutEvent.activeStepsArms]
  | (armSel, evs) :: rest =>
      have hselz := hzero armSel (by simp [MutEvent.armsEnables])
      simp only [MutEvent.activateArms, MutEvent.activeStepsArms, hselz,
        zero_ne_one, ↓reduceIte, List.nil_append]
      exact MutEvent.activateArms_activeStepsArms_inactive sel a rest
        (fun p hp => hzero p (by simp [MutEvent.armsEnables, hp]))

private theorem MutEvent.activate_activeStepsOf_inactive [Field F] [DecidableEq F]
    (sel : Var) (a : Var → F) (e : MutEvent F)
    (hzero : ∀ p ∈ e.enables, (activatePoly sel p).denote a = 0) :
    (e.activate sel).activeStepsOf a = [] := by
  cases e with
  | ram op =>
      have hz := hzero op.enable (by simp [MutEvent.enables])
      simp [MutEvent.activate, MutEvent.activeStepsOf, activateRamOp, hz]
  | call send =>
      have hz := hzero send.enable (by simp [MutEvent.enables])
      simp [MutEvent.activate, MutEvent.activeStepsOf, activateSend, hz]
  | sliceInit op =>
      have hz := hzero op.enable (by simp [MutEvent.enables])
      simp [MutEvent.activate, MutEvent.activeStepsOf, activateSliceInitOp, hz]
  | choice arms =>
      simp only [MutEvent.activate, MutEvent.activeStepsOf]
      exact MutEvent.activateArms_activeStepsArms_inactive sel a arms
        (by simpa only [MutEvent.enables] using hzero)

theorem MutEvent.activateList_activeSteps_inactive [Field F] [DecidableEq F]
    (sel : Var) (a : Var → F) (es : List (MutEvent F))
    (hzero : ∀ p ∈ MutEvent.listEnables es, (activatePoly sel p).denote a = 0) :
    MutEvent.activeSteps a (MutEvent.activateList sel es) = [] := by
  induction es with
  | nil => simp [MutEvent.activateList]
  | cons e es ih =>
      simp only [MutEvent.activateList, MutEvent.activeSteps_cons]
      rw [MutEvent.activate_activeStepsOf_inactive sel a e
            (fun p hp => hzero p (by simp [MutEvent.listEnables, hp])),
          ih (fun p hp => hzero p (by simp [MutEvent.listEnables, hp]))]
      rfl

theorem MutChip.activate_active_constraints_iff [Field F] {chip : MutChip F} {a : Var → F}
    (hact : a chip.numVars = 1) :
    Satisfies chip.activate.constraints a ↔ Satisfies chip.constraints a := by
  constructor
  · intro hsat p hp
    have h := hsat (activatePoly chip.numVars p)
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    simpa [hact] using h
  · intro hsat p hp
    simp only [MutChip.activate, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨g, _, rfl⟩
    · simp [booleanPoly, Scalar.Circuit.ArithExpr.denote, hact]
    · simpa [hact] using hsat q hq
    · simp [silentPoly, Scalar.Circuit.ArithExpr.denote, hact]

theorem MutChip.activate_zero_satisfies [Field F] (chip : MutChip F) (rom : MutWireROM F) :
    Satisfies chip.activate.constraints (fun _ => 0) ∧
    (∀ lookup ∈ chip.activate.memory, lookup.Valid rom (fun _ => 0)) ∧
    (∀ chk ∈ chip.activate.tsChecks, chk.Valid (fun _ => 0)) ∧
    (∀ rc ∈ chip.activate.rangeChecks, rc.Valid (fun _ => 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [MutChip.activate, List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, _, rfl⟩) | ⟨g, hg, rfl⟩
    · simp [booleanPoly, Scalar.Circuit.ArithExpr.denote]
    · exact activatePoly_zero _ _
    · have hg0 : g.denote (fun _ => 0) = 0 := by
        simp only [MutChip.activationGuards, List.mem_append, List.mem_map] at hg
        rcases hg with ((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
            ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
          exact activatePoly_zero _ _
      simp [silentPoly, Scalar.Circuit.ArithExpr.denote, hg0]
  · intro lookup hm
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hm
    intro hen
    simp [activateMemory] at hen
  · intro chk hchk
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hchk
    intro hen
    simp [activateTsCheck] at hen
  · intro rc hrc
    obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hrc
    intro hen
    simp [activateRangeCheck] at hen

/-- A compiled Mutable Aiur circuit system with global `noMemoize` mode.
When `noMemoize = true`, pure chips also use fixed receive multiplicity `active`
(with no free `mult_col`). -/
structure MutSystem (F : Type) where
  chips : List (MutChip F)
  enums : MutDeclarations := []
  tables : List (MutTable F) := []
  maps : List MutMapDecl := []
  noMemoize : Bool := false
  deriving Repr

def MutSystem.findChip? (system : MutSystem F) (name : String) : Option (MutChip F) :=
  system.chips.find? (·.name == name)

/-- Activate every chip in a `MutSystem`, preserving `noMemoize` and all metadata. -/
def MutSystem.activate [Field F] (system : MutSystem F) : MutSystem F :=
  { system with chips := system.chips.map MutChip.activate }

/-- True iff `chip` in `system` uses fixed `active` receive multiplicity (no free `mult_col`). -/
def MutSystem.usesFixedActiveReceive (system : MutSystem F) (chip : MutChip F) : Bool :=
  chip.usesFixedActiveReceive system.noMemoize

/-- Receive multiplicity expression for `chip` in `system`. -/
def MutSystem.receiveMultiplicity (system : MutSystem F) (chip : MutChip F)
    (actCol multCol : Var) : ArithExpr F :=
  chip.receiveMultiplicity system.noMemoize actCol multCol

@[simp] theorem MutSystem.activate_noMemoize [Field F] (system : MutSystem F) :
    system.activate.noMemoize = system.noMemoize := rfl

theorem MutSystem.activate_wellFormed [Field F] {system : MutSystem F}
    (hwf : ∀ chip ∈ system.chips, chip.wellFormed = true) :
    ∀ chip ∈ system.activate.chips, chip.wellFormed = true := by
  intro chip hmem
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hmem
  exact MutChip.activate_wellFormed (hwf orig horig)

def encodeMutMapEntry [NatCast F] [Zero F] (decls : MutDeclarations) (name : String)
    (entry : MutMapEntry F) : Option (MutMessage F) := do
  let args ← entry.args.mapM (fun value => value.toValue.encode decls)
  let result ← entry.result.toValue.encode decls
  return ⟨name, args, result, none⟩

/-- Precommitted pure map claims supplied by the tables/maps of a `MutSystem`. -/
def MutSystem.mapClaims [NatCast F] [Zero F] (system : MutSystem F) : List (MutMessage F) :=
  let data : MutProgram F := {
    functions := []
    enums := system.enums
    tables := system.tables
    maps := system.maps
  }
  system.maps.flatMap fun map =>
    (data.mapEntries map).filterMap (encodeMutMapEntry system.enums map.name)

def MutSystem.MapClaim [NatCast F] [Zero F] (system : MutSystem F) (message : MutMessage F) : Prop :=
  message ∈ system.mapClaims

end Aiur.Mutable.Circuit
