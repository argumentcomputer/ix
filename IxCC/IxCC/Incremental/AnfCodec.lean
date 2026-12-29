import IxCC.Incremental.Codec
import IxCC.Anf.Syntax

/-!
# Stage-1 Front-End / ANF Per-Constant Binary Codec (`IxCC.Incremental.AnfCodec`)

Canonical, total, deterministic binary serialization and deserialization for
`Anf.GDef` (plus canonical hashing encoders for `Lam.Global` and `Key.GKey`)
used by the Stage-1 Front-End / ANF delta cache, with a kernel-proved round-trip
theorem `decodeAnfGDef_encodeAnfGDef`.

All mutual recursive decoders (`Key.CtorKey`/`GKey`/`ArgKey` and
`Anf.Bind`/`Exp`/`Alt`) are fuel-bounded (`maxKeyDepth := 256`,
`maxAnfDepth := 4096`) and total with zero `partial`/`unsafe`/`sorry`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.AnfCodec

open IxCC.Ixon
open IxCC.Lir.Opt.TraceCodec
  (Put Dec enc Reads Appends fail
   putByte getByte putNat getNat getNatBig putBool getBool
   putList getList putOption getOption
   natFits bigNatFits listFits
   putByte_eq size_enc_putByte getByte_reads putNat_eq size_enc_putNat_pos
   getNat_reads getNatBig_reads
   appends_putNat appends_putBool appends_putList appends_putOption
   getBool_reads getList_reads getOption_reads)
open IxCC.Incremental.Codec
  (decodeExact decodeExact_of_reads reads_tag reads_tag_pure
   stringFits putString getString appends_putString getString_reads size_enc_putString_pos)

/-- Maximum recursion depth for `Key.{CtorKey, GKey, ArgKey}` decoding. -/
def maxKeyDepth : Nat := 256

/-- Maximum recursion depth for `Anf.{Bind, Exp, Alt}` decoding. -/
def maxAnfDepth : Nat := 4096

/-! ## `Src` & `Lam` Scalar Enums -/

def putSrcWidth : Src.Width → Put
  | .w8 => putByte 0 | .w16 => putByte 1 | .w32 => putByte 2 | .w64 => putByte 3

def getSrcWidth : Dec Src.Width := do
  match ← getByte with
  | 0 => pure .w8 | 1 => pure .w16 | 2 => pure .w32 | 3 => pure .w64
  | _ => fail

theorem appends_putSrcWidth : Appends putSrcWidth := by
  intro w out; cases w <;> exact putByte_eq _ out

theorem getSrcWidth_reads (w : Src.Width) : Reads getSrcWidth w (enc putSrcWidth w) := by
  cases w with
  | w8 => exact reads_tag_pure 0 _ Src.Width.w8 rfl
  | w16 => exact reads_tag_pure 1 _ Src.Width.w16 rfl
  | w32 => exact reads_tag_pure 2 _ Src.Width.w32 rfl
  | w64 => exact reads_tag_pure 3 _ Src.Width.w64 rfl

def primOpTag : Src.PrimOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .pow => 5 | .gcd => 6
  | .beq => 7 | .ble => 8 | .land => 9 | .lor => 10 | .xor => 11 | .shiftLeft => 12
  | .shiftRight => 13 | .pred => 14

def primOpOfTag? : UInt8 → Option Src.PrimOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div | 4 => some .mod
  | 5 => some .pow | 6 => some .gcd | 7 => some .beq | 8 => some .ble | 9 => some .land
  | 10 => some .lor | 11 => some .xor | 12 => some .shiftLeft | 13 => some .shiftRight
  | 14 => some .pred | _ => none

theorem primOpOfTag?_tag (op : Src.PrimOp) : primOpOfTag? (primOpTag op) = some op := by
  cases op <;> rfl

def putPrimOp (op : Src.PrimOp) : Put := putByte (primOpTag op)
def getPrimOp : Dec Src.PrimOp := do
  match primOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putPrimOp : Appends putPrimOp := fun op out => putByte_eq (primOpTag op) out
theorem getPrimOp_reads (op : Src.PrimOp) : Reads getPrimOp op (enc putPrimOp op) := by
  have hk : Reads (match primOpOfTag? (primOpTag op) with | some x => pure x | none => fail)
      op .empty := by rw [primOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match primOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (primOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def wordOpTag : Src.WordOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .land => 5 | .lor => 6
  | .xor => 7 | .shiftLeft => 8 | .shiftRight => 9 | .complement => 10 | .neg => 11
  | .decEq => 12 | .decLt => 13 | .decLe => 14 | .ofNat => 15 | .toNat => 16
  | .convert .w8 => 17 | .convert .w16 => 18 | .convert .w32 => 19 | .convert .w64 => 20
  | .clz64 => 21 | .mulWideLo => 22 | .mulWideHi => 23 | .divWideQ => 24 | .divWideR => 25
  | .addCarryLo => 26 | .addCarryOut => 27 | .subBorrowLo => 28 | .subBorrowOut => 29

def wordOpOfTag? : UInt8 → Option Src.WordOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div | 4 => some .mod
  | 5 => some .land | 6 => some .lor | 7 => some .xor | 8 => some .shiftLeft
  | 9 => some .shiftRight | 10 => some .complement | 11 => some .neg | 12 => some .decEq
  | 13 => some .decLt | 14 => some .decLe | 15 => some .ofNat | 16 => some .toNat
  | 17 => some (.convert .w8) | 18 => some (.convert .w16) | 19 => some (.convert .w32)
  | 20 => some (.convert .w64) | 21 => some .clz64 | 22 => some .mulWideLo
  | 23 => some .mulWideHi | 24 => some .divWideQ | 25 => some .divWideR
  | 26 => some .addCarryLo | 27 => some .addCarryOut | 28 => some .subBorrowLo
  | 29 => some .subBorrowOut | _ => none

theorem wordOpOfTag?_tag (op : Src.WordOp) : wordOpOfTag? (wordOpTag op) = some op := by
  cases op with
  | convert w => cases w <;> rfl
  | _ => rfl

def putWordOp (op : Src.WordOp) : Put := putByte (wordOpTag op)
def getWordOp : Dec Src.WordOp := do
  match wordOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putWordOp : Appends putWordOp := fun op out => putByte_eq (wordOpTag op) out
theorem getWordOp_reads (op : Src.WordOp) : Reads getWordOp op (enc putWordOp op) := by
  have hk : Reads (match wordOpOfTag? (wordOpTag op) with | some x => pure x | none => fail)
      op .empty := by rw [wordOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match wordOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (wordOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def arrayOpTag : Src.ArrayOp → UInt8
  | .mk => 0 | .emptyWithCapacity => 1 | .size => 2 | .getInternal => 3 | .getD => 4
  | .set => 5 | .setIfInBounds => 6 | .push => 7 | .pop => 8 | .extract => 9
  | .copySlice => 10 | .swap => 11 | .toLimbs => 12 | .ofLimbs => 13

def arrayOpOfTag? : UInt8 → Option Src.ArrayOp
  | 0 => some .mk | 1 => some .emptyWithCapacity | 2 => some .size | 3 => some .getInternal
  | 4 => some .getD | 5 => some .set | 6 => some .setIfInBounds | 7 => some .push
  | 8 => some .pop | 9 => some .extract | 10 => some .copySlice | 11 => some .swap
  | 12 => some .toLimbs | 13 => some .ofLimbs | _ => none

theorem arrayOpOfTag?_tag (op : Src.ArrayOp) : arrayOpOfTag? (arrayOpTag op) = some op := by
  cases op <;> rfl

def putArrayOp (op : Src.ArrayOp) : Put := putByte (arrayOpTag op)
def getArrayOp : Dec Src.ArrayOp := do
  match arrayOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putArrayOp : Appends putArrayOp := fun op out => putByte_eq (arrayOpTag op) out
theorem getArrayOp_reads (op : Src.ArrayOp) : Reads getArrayOp op (enc putArrayOp op) := by
  have hk : Reads (match arrayOpOfTag? (arrayOpTag op) with | some x => pure x | none => fail)
      op .empty := by rw [arrayOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match arrayOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (arrayOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def arrOpTag : Src.ArrOp → UInt8
  | .empty => 0 | .replicate => 1 | .size => 2 | .get => 3 | .set => 4 | .push => 5
  | .pop => 6 | .append => 7 | .extract => 8 | .copySlice => 9 | .ofList => 10
  | .toList => 11 | .toLimbs => 12 | .ofLimbs => 13

def arrOpOfTag? : UInt8 → Option Src.ArrOp
  | 0 => some .empty | 1 => some .replicate | 2 => some .size | 3 => some .get | 4 => some .set
  | 5 => some .push | 6 => some .pop | 7 => some .append | 8 => some .extract
  | 9 => some .copySlice | 10 => some .ofList | 11 => some .toList | 12 => some .toLimbs
  | 13 => some .ofLimbs | _ => none

theorem arrOpOfTag?_tag (op : Src.ArrOp) : arrOpOfTag? (arrOpTag op) = some op := by
  cases op <;> rfl

def putArrOp (op : Src.ArrOp) : Put := putByte (arrOpTag op)
def getArrOp : Dec Src.ArrOp := do
  match arrOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putArrOp : Appends putArrOp := fun op out => putByte_eq (arrOpTag op) out
theorem getArrOp_reads (op : Src.ArrOp) : Reads getArrOp op (enc putArrOp op) := by
  have hk : Reads (match arrOpOfTag? (arrOpTag op) with | some x => pure x | none => fail)
      op .empty := by rw [arrOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match arrOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (arrOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def limbOpTag : Src.LimbOp → UInt8
  | .addCarry64 => 0 | .subBorrow64 => 1 | .mulWide64 => 2 | .divWide64 => 3 | .clz64 => 4

def limbOpOfTag? : UInt8 → Option Src.LimbOp
  | 0 => some .addCarry64 | 1 => some .subBorrow64 | 2 => some .mulWide64
  | 3 => some .divWide64 | 4 => some .clz64 | _ => none

theorem limbOpOfTag?_tag (op : Src.LimbOp) : limbOpOfTag? (limbOpTag op) = some op := by
  cases op <;> rfl

def putLimbOp (op : Src.LimbOp) : Put := putByte (limbOpTag op)
def getLimbOp : Dec Src.LimbOp := do
  match limbOpOfTag? (← getByte) with
  | some op => pure op
  | none => fail

theorem appends_putLimbOp : Appends putLimbOp := fun op out => putByte_eq (limbOpTag op) out
theorem getLimbOp_reads (op : Src.LimbOp) : Reads getLimbOp op (enc putLimbOp op) := by
  have hk : Reads (match limbOpOfTag? (limbOpTag op) with | some x => pure x | none => fail)
      op .empty := by rw [limbOpOfTag?_tag]; exact Reads.pure op
  have h := Reads.bind (k := fun b => match limbOpOfTag? b with | some x => pure x | none => fail)
    (getByte_reads (limbOpTag op)) hk
  rw [ByteArray.append_empty] at h; exact h

def putHead : Src.Head → Put
  | .ctor c => fun out => putNat c (putByte 0 out)
  | .quotMk c => fun out => putNat c (putByte 1 out)
  | .quotLift c => fun out => putNat c (putByte 2 out)
  | .recr r => fun out => putNat r (putByte 3 out)
  | .cases c => fun out => putNat c (putByte 4 out)
  | .prim op => fun out => putPrimOp op (putByte 5 out)
  | .word w op => fun out => putWordOp op (putSrcWidth w (putByte 6 out))
  | .array op => fun out => putArrayOp op (putByte 7 out)
  | .limb op => fun out => putLimbOp op (putByte 8 out)

def getHead : Dec Src.Head := do
  match ← getByte with
  | 0 => .ctor <$> getNat
  | 1 => .quotMk <$> getNat
  | 2 => .quotLift <$> getNat
  | 3 => .recr <$> getNat
  | 4 => .cases <$> getNat
  | 5 => .prim <$> getPrimOp
  | 6 => return .word (← getSrcWidth) (← getWordOp)
  | 7 => .array <$> getArrayOp
  | 8 => .limb <$> getLimbOp
  | _ => fail

theorem appends_putHead : Appends putHead := by
  intro h out
  cases h with
  | ctor c | quotMk c | quotLift c | recr c | cases c =>
    show putNat c (putByte _ out) = out ++ putNat c (putByte _ .empty)
    rw [putNat_eq, putNat_eq c _, putByte_eq, putByte_eq _ .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | prim op =>
    show putPrimOp op (putByte 5 out) = out ++ putPrimOp op (putByte 5 .empty)
    rw [appends_putPrimOp, appends_putPrimOp op _, putByte_eq, putByte_eq 5 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | word w op =>
    show putWordOp op (putSrcWidth w (putByte 6 out)) =
      out ++ putWordOp op (putSrcWidth w (putByte 6 .empty))
    rw [appends_putWordOp, appends_putWordOp op _, appends_putSrcWidth, appends_putSrcWidth w _,
        putByte_eq, putByte_eq 6 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | array op =>
    show putArrayOp op (putByte 7 out) = out ++ putArrayOp op (putByte 7 .empty)
    rw [appends_putArrayOp, appends_putArrayOp op _, putByte_eq, putByte_eq 7 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | limb op =>
    show putLimbOp op (putByte 8 out) = out ++ putLimbOp op (putByte 8 .empty)
    rw [appends_putLimbOp, appends_putLimbOp op _, putByte_eq, putByte_eq 8 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

def headFits : Src.Head → Bool
  | .ctor c | .quotMk c | .quotLift c | .recr c | .cases c => natFits c
  | .prim _ | .word _ _ | .array _ | .limb _ => true

theorem getHead_reads (h : Src.Head) (hfit : headFits h = true) : Reads getHead h (enc putHead h) := by
  cases h with
  | ctor c =>
    have he : enc putHead (.ctor c) = enc putByte 0 ++ enc putNat c := by
      show putNat c (putByte 0 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 0 _ _ _ (Reads.map Src.Head.ctor (getNat_reads c hfit))
  | quotMk c =>
    have he : enc putHead (.quotMk c) = enc putByte 1 ++ enc putNat c := by
      show putNat c (putByte 1 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 1 _ _ _ (Reads.map Src.Head.quotMk (getNat_reads c hfit))
  | quotLift c =>
    have he : enc putHead (.quotLift c) = enc putByte 2 ++ enc putNat c := by
      show putNat c (putByte 2 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 2 _ _ _ (Reads.map Src.Head.quotLift (getNat_reads c hfit))
  | recr r =>
    have he : enc putHead (.recr r) = enc putByte 3 ++ enc putNat r := by
      show putNat r (putByte 3 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 3 _ _ _ (Reads.map Src.Head.recr (getNat_reads r hfit))
  | cases c =>
    have he : enc putHead (.cases c) = enc putByte 4 ++ enc putNat c := by
      show putNat c (putByte 4 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 4 _ _ _ (Reads.map Src.Head.cases (getNat_reads c hfit))
  | prim op =>
    have he : enc putHead (.prim op) = enc putByte 5 ++ enc putPrimOp op := by
      show putPrimOp op (putByte 5 .empty) = _; rw [appends_putPrimOp, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 5 _ _ _ (Reads.map Src.Head.prim (getPrimOp_reads op))
  | word w op =>
    have he : enc putHead (.word w op) = enc putByte 6 ++ (enc putSrcWidth w ++ enc putWordOp op) := by
      show putWordOp op (putSrcWidth w (putByte 6 .empty)) = _
      rw [appends_putWordOp, appends_putSrcWidth, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 6 _ _ _ (Reads.bind (getSrcWidth_reads w) ?_)
    have hw := Reads.bind (k := fun o => (Pure.pure (.word w o) : Dec Src.Head))
      (getWordOp_reads op) (Reads.pure _)
    rw [ByteArray.append_empty] at hw; exact hw
  | array op =>
    have he : enc putHead (.array op) = enc putByte 7 ++ enc putArrayOp op := by
      show putArrayOp op (putByte 7 .empty) = _; rw [appends_putArrayOp, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 7 _ _ _ (Reads.map Src.Head.array (getArrayOp_reads op))
  | limb op =>
    have he : enc putHead (.limb op) = enc putByte 8 ++ enc putLimbOp op := by
      show putLimbOp op (putByte 8 .empty) = _; rw [appends_putLimbOp, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 8 _ _ _ (Reads.map Src.Head.limb (getLimbOp_reads op))

def putBinderMode (m : V3.BinderMode) : Put := putByte m.toCode
def getBinderMode : Dec V3.BinderMode := do
  match V3.BinderMode.ofCode? (← getByte) with
  | some m => pure m
  | none => fail

theorem appends_putBinderMode : Appends putBinderMode := fun m out => putByte_eq m.toCode out
theorem size_enc_putBinderMode (m : V3.BinderMode) : (enc putBinderMode m).size = 1 := rfl
theorem getBinderMode_reads (m : V3.BinderMode) :
    Reads getBinderMode m (enc putBinderMode m) := by
  have hk : Reads (match V3.BinderMode.ofCode? m.toCode with | some x => pure x | none => fail)
      m .empty := by rw [V3.BinderMode.ofCode?_toCode]; exact Reads.pure m
  have h := Reads.bind
    (k := fun b => match V3.BinderMode.ofCode? b with | some x => pure x | none => fail)
    (getByte_reads m.toCode) hk
  rw [ByteArray.append_empty] at h; exact h

def putResultMode (r : V3.ResultMode) : Put := putByte r.toCode
def getResultMode : Dec V3.ResultMode := do
  match V3.ResultMode.ofCode? (← getByte) with
  | some r => pure r
  | none => fail

theorem appends_putResultMode : Appends putResultMode := fun r out => putByte_eq r.toCode out
theorem getResultMode_reads (r : V3.ResultMode) :
    Reads getResultMode r (enc putResultMode r) := by
  have hk : Reads (match V3.ResultMode.ofCode? r.toCode with | some x => pure x | none => fail)
      r .empty := by rw [V3.ResultMode.ofCode?_toCode]; exact Reads.pure r
  have h := Reads.bind
    (k := fun b => match V3.ResultMode.ofCode? b with | some x => pure x | none => fail)
    (getByte_reads r.toCode) hk
  rw [ByteArray.append_empty] at h; exact h

def putLetMode : V3.LetMode → Put
  | .borrow => putByte 0
  | .value m => fun out => putBinderMode m (putByte 1 out)

def getLetMode : Dec V3.LetMode := do
  match ← getByte with
  | 0 => pure .borrow
  | 1 => .value <$> getBinderMode
  | _ => fail

theorem appends_putLetMode : Appends putLetMode := by
  intro m out
  cases m with
  | borrow => exact putByte_eq 0 out
  | value bm =>
    show putBinderMode bm (putByte 1 out) = out ++ putBinderMode bm (putByte 1 .empty)
    rw [appends_putBinderMode, appends_putBinderMode bm _, putByte_eq, putByte_eq 1 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

theorem getLetMode_reads (m : V3.LetMode) : Reads getLetMode m (enc putLetMode m) := by
  cases m with
  | borrow => exact reads_tag_pure 0 _ V3.LetMode.borrow rfl
  | value bm =>
    have he : enc putLetMode (.value bm) = enc putByte 1 ++ enc putBinderMode bm := by
      show putBinderMode bm (putByte 1 .empty) = _
      rw [appends_putBinderMode, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 1 _ _ _ (Reads.map V3.LetMode.value (getBinderMode_reads bm))

def litFits : Lam.Lit → Bool
  | .nat n => bigNatFits n
  | .str s => stringFits s

def putLit : Lam.Lit → Put
  | .nat n => fun out => putNat n (putByte 0 out)
  | .str s => fun out => putString s (putByte 1 out)

def getLit : Dec Lam.Lit := do
  match ← getByte with
  | 0 => .nat <$> getNatBig
  | 1 => .str <$> getString
  | _ => fail

theorem appends_putLit : Appends putLit := by
  intro l out
  cases l with
  | nat n =>
    show putNat n (putByte 0 out) = out ++ putNat n (putByte 0 .empty)
    rw [putNat_eq, putNat_eq n _, putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | str s =>
    show putString s (putByte 1 out) = out ++ putString s (putByte 1 .empty)
    rw [appends_putString, appends_putString s _, putByte_eq, putByte_eq 1 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]

theorem getLit_reads (l : Lam.Lit) (hfit : litFits l = true) : Reads getLit l (enc putLit l) := by
  cases l with
  | nat n =>
    have he : enc putLit (.nat n) = enc putByte 0 ++ enc putNat n := by
      show putNat n (putByte 0 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 0 _ _ _ (Reads.map Lam.Lit.nat (getNatBig_reads n hfit))
  | str s =>
    have he : enc putLit (.str s) = enc putByte 1 ++ enc putString s := by
      show putString s (putByte 1 .empty) = _; rw [appends_putString, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 1 _ _ _ (Reads.map Lam.Lit.str (getString_reads s hfit))

def putLamPrim : Lam.Prim → Put
  | .natAdd => putByte 0 | .natSub => putByte 1 | .natMul => putByte 2 | .natDiv => putByte 3
  | .natMod => putByte 4 | .natPow => putByte 5 | .natGcd => putByte 6 | .natBeq => putByte 7
  | .natBle => putByte 8 | .natLand => putByte 9 | .natLor => putByte 10 | .natXor => putByte 11
  | .natShl => putByte 12 | .natShr => putByte 13 | .natPred => putByte 14 | .natBlt => putByte 15
  | .word w op => fun out => putWordOp op (putSrcWidth w (putByte 16 out))
  | .arr op => fun out => putArrOp op (putByte 17 out)

def getLamPrim : Dec Lam.Prim := do
  match ← getByte with
  | 0 => pure .natAdd | 1 => pure .natSub | 2 => pure .natMul | 3 => pure .natDiv
  | 4 => pure .natMod | 5 => pure .natPow | 6 => pure .natGcd | 7 => pure .natBeq
  | 8 => pure .natBle | 9 => pure .natLand | 10 => pure .natLor | 11 => pure .natXor
  | 12 => pure .natShl | 13 => pure .natShr | 14 => pure .natPred | 15 => pure .natBlt
  | 16 => return .word (← getSrcWidth) (← getWordOp)
  | 17 => .arr <$> getArrOp
  | _ => fail

theorem appends_putLamPrim : Appends putLamPrim := by
  intro p out
  cases p with
  | word w op =>
    show putWordOp op (putSrcWidth w (putByte 16 out)) =
      out ++ putWordOp op (putSrcWidth w (putByte 16 .empty))
    rw [appends_putWordOp, appends_putWordOp op _, appends_putSrcWidth, appends_putSrcWidth w _,
        putByte_eq, putByte_eq 16 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | arr op =>
    show putArrOp op (putByte 17 out) = out ++ putArrOp op (putByte 17 .empty)
    rw [appends_putArrOp, appends_putArrOp op _, putByte_eq, putByte_eq 17 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | _ => exact putByte_eq _ out

theorem getLamPrim_reads (p : Lam.Prim) : Reads getLamPrim p (enc putLamPrim p) := by
  cases p with
  | word w op =>
    have he : enc putLamPrim (.word w op) =
        enc putByte 16 ++ (enc putSrcWidth w ++ enc putWordOp op) := by
      show putWordOp op (putSrcWidth w (putByte 16 .empty)) = _
      rw [appends_putWordOp, appends_putSrcWidth, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
    rw [he]
    refine reads_tag 16 _ _ _ (Reads.bind (getSrcWidth_reads w) ?_)
    have hw := Reads.bind (k := fun o => (Pure.pure (.word w o) : Dec Lam.Prim))
      (getWordOp_reads op) (Reads.pure _)
    rw [ByteArray.append_empty] at hw; exact hw
  | arr op =>
    have he : enc putLamPrim (.arr op) = enc putByte 17 ++ enc putArrOp op := by
      show putArrOp op (putByte 17 .empty) = _; rw [appends_putArrOp, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 17 _ _ _ (Reads.map Lam.Prim.arr (getArrOp_reads op))
  | natAdd => exact reads_tag_pure 0 _ Lam.Prim.natAdd rfl
  | natSub => exact reads_tag_pure 1 _ Lam.Prim.natSub rfl
  | natMul => exact reads_tag_pure 2 _ Lam.Prim.natMul rfl
  | natDiv => exact reads_tag_pure 3 _ Lam.Prim.natDiv rfl
  | natMod => exact reads_tag_pure 4 _ Lam.Prim.natMod rfl
  | natPow => exact reads_tag_pure 5 _ Lam.Prim.natPow rfl
  | natGcd => exact reads_tag_pure 6 _ Lam.Prim.natGcd rfl
  | natBeq => exact reads_tag_pure 7 _ Lam.Prim.natBeq rfl
  | natBle => exact reads_tag_pure 8 _ Lam.Prim.natBle rfl
  | natLand => exact reads_tag_pure 9 _ Lam.Prim.natLand rfl
  | natLor => exact reads_tag_pure 10 _ Lam.Prim.natLor rfl
  | natXor => exact reads_tag_pure 11 _ Lam.Prim.natXor rfl
  | natShl => exact reads_tag_pure 12 _ Lam.Prim.natShl rfl
  | natShr => exact reads_tag_pure 13 _ Lam.Prim.natShr rfl
  | natPred => exact reads_tag_pure 14 _ Lam.Prim.natPred rfl
  | natBlt => exact reads_tag_pure 15 _ Lam.Prim.natBlt rfl

/-! ## `Key.{CtorKey, GKey, ArgKey}` Codec & Round Trip -/

mutual
def ctorKeyDepth : Key.CtorKey → Nat
  | .src _ | .arr => 1
  | .clo g _ => gKeyDepth g + 1
  termination_by structural k => k

def gKeyDepth : Key.GKey → Nat
  | .const .. | .byName .. | .recStar .. | .wrapper .. | .dispatch _ => 1
  | .spec g args => max (gKeyDepth g) (argKeyListDepth args) + 1
  | .worker g _ | .lam g _ | .entry g _ => gKeyDepth g + 1
  termination_by structural k => k

def argKeyDepth : Key.ArgKey → Nat
  | .lit _ | .hole _ => 1
  | .glob g => gKeyDepth g + 1
  | .con c args => max (ctorKeyDepth c) (argKeyListDepth args) + 1
  termination_by structural k => k

def argKeyListDepth : List Key.ArgKey → Nat
  | [] => 0
  | k :: ks => max (argKeyDepth k) (argKeyListDepth ks)
  termination_by structural ks => ks
end

mutual
def putCtorKey (k : Key.CtorKey) (out : ByteArray) : ByteArray :=
  match k with
  | .src c => putNat c (putByte 0 out)
  | .clo g n => putNat n (putGKey g (putByte 1 out))
  | .arr => putByte 2 out
  termination_by structural k

def putGKey (k : Key.GKey) (out : ByteArray) : ByteArray :=
  match k with
  | .const c p => putList putBool p (putNat c (putByte 0 out))
  | .byName c p => putList putBool p (putNat c (putByte 1 out))
  | .recStar r p => putList putBool p (putNat r (putByte 2 out))
  | .wrapper h p => putList putBool p (putHead h (putByte 3 out))
  | .spec g args => putArgKeySeq args (putNat args.length (putGKey g (putByte 4 out)))
  | .worker g keep => putList putBool keep (putGKey g (putByte 5 out))
  | .lam g path => putList putNat path (putGKey g (putByte 6 out))
  | .dispatch n => putNat n (putByte 7 out)
  | .entry g n => putNat n (putGKey g (putByte 8 out))
  termination_by structural k

def putArgKey (k : Key.ArgKey) (out : ByteArray) : ByteArray :=
  match k with
  | .glob g => putGKey g (putByte 0 out)
  | .con c args => putArgKeySeq args (putNat args.length (putCtorKey c (putByte 1 out)))
  | .lit n => putNat n (putByte 2 out)
  | .hole i => putNat i (putByte 3 out)
  termination_by structural k

def putArgKeySeq (xs : List Key.ArgKey) (out : ByteArray) : ByteArray :=
  match xs with
  | [] => out
  | k :: ks => putArgKeySeq ks (putArgKey k out)
  termination_by structural xs
end

mutual
def getCtorKeyF : Nat → Dec Key.CtorKey
  | 0 => fail
  | fuel + 1 => do
    match ← getByte with
    | 0 => .src <$> getNat
    | 1 => return .clo (← getGKeyF fuel) (← getNat)
    | 2 => pure .arr
    | _ => fail

def getGKeyF : Nat → Dec Key.GKey
  | 0 => fail
  | fuel + 1 => do
    match ← getByte with
    | 0 => return .const (← getNat) (← getList getBool)
    | 1 => return .byName (← getNat) (← getList getBool)
    | 2 => return .recStar (← getNat) (← getList getBool)
    | 3 => return .wrapper (← getHead) (← getList getBool)
    | 4 => return .spec (← getGKeyF fuel) (← getList (getArgKeyF fuel))
    | 5 => return .worker (← getGKeyF fuel) (← getList getBool)
    | 6 => return .lam (← getGKeyF fuel) (← getList getNat)
    | 7 => .dispatch <$> getNat
    | 8 => return .entry (← getGKeyF fuel) (← getNat)
    | _ => fail

def getArgKeyF : Nat → Dec Key.ArgKey
  | 0 => fail
  | fuel + 1 => do
    match ← getByte with
    | 0 => .glob <$> getGKeyF fuel
    | 1 => return .con (← getCtorKeyF fuel) (← getList (getArgKeyF fuel))
    | 2 => .lit <$> getNat
    | 3 => .hole <$> getNat
    | _ => fail
end

def getCtorKey : Dec Key.CtorKey := getCtorKeyF maxKeyDepth
def getGKey : Dec Key.GKey := getGKeyF maxKeyDepth

private theorem putArgKeySeq_eq_putSeq (xs : List Key.ArgKey) (out : ByteArray) :
    putArgKeySeq xs out = IxCC.Lir.Opt.TraceCodec.putSeq putArgKey xs out := by
  induction xs generalizing out with
  | nil => rfl
  | cons y ys ih => exact ih (putArgKey y out)

mutual
theorem appends_putCtorKey_aux (k : Key.CtorKey) (out : ByteArray) :
    putCtorKey k out = out ++ enc putCtorKey k := by
  cases k with
  | src c =>
    show putNat c (putByte 0 out) = out ++ putNat c (putByte 0 .empty)
    rw [putNat_eq, putNat_eq c _, putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | clo g n =>
    show putNat n (putGKey g (putByte 1 out)) = out ++ putNat n (putGKey g (putByte 1 .empty))
    rw [putNat_eq, putNat_eq n _, appends_putGKey_aux g, appends_putGKey_aux g (putByte 1 .empty),
        putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | arr => exact putByte_eq 2 out
  termination_by structural k

theorem appends_putGKey_aux (k : Key.GKey) (out : ByteArray) :
    putGKey k out = out ++ enc putGKey k := by
  cases k with
  | const c p | byName c p | recStar c p =>
    show putList putBool p (putNat c (putByte _ out)) =
      out ++ putList putBool p (putNat c (putByte _ .empty))
    rw [appends_putList appends_putBool, appends_putList appends_putBool p _,
        putNat_eq, putNat_eq c _, putByte_eq, putByte_eq _ .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | wrapper h p =>
    show putList putBool p (putHead h (putByte 3 out)) =
      out ++ putList putBool p (putHead h (putByte 3 .empty))
    rw [appends_putList appends_putBool, appends_putList appends_putBool p _,
        appends_putHead, appends_putHead h _, putByte_eq, putByte_eq 3 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | spec g args =>
    show putArgKeySeq args (putNat args.length (putGKey g (putByte 4 out))) =
      out ++ putArgKeySeq args (putNat args.length (putGKey g (putByte 4 .empty)))
    rw [appends_putArgKeySeq_aux args, appends_putArgKeySeq_aux args (putNat args.length (putGKey g (putByte 4 .empty))),
        putNat_eq, putNat_eq args.length _,
        appends_putGKey_aux g, appends_putGKey_aux g (putByte 4 .empty),
        putByte_eq, putByte_eq 4 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | worker g keep =>
    show putList putBool keep (putGKey g (putByte 5 out)) =
      out ++ putList putBool keep (putGKey g (putByte 5 .empty))
    rw [appends_putList appends_putBool, appends_putList appends_putBool keep _,
        appends_putGKey_aux g, appends_putGKey_aux g (putByte 5 .empty),
        putByte_eq, putByte_eq 5 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | lam g path =>
    show putList putNat path (putGKey g (putByte 6 out)) =
      out ++ putList putNat path (putGKey g (putByte 6 .empty))
    rw [appends_putList appends_putNat, appends_putList appends_putNat path _,
        appends_putGKey_aux g, appends_putGKey_aux g (putByte 6 .empty),
        putByte_eq, putByte_eq 6 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | dispatch n =>
    show putNat n (putByte 7 out) = out ++ putNat n (putByte 7 .empty)
    rw [putNat_eq, putNat_eq n _, putByte_eq, putByte_eq 7 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | entry g n =>
    show putNat n (putGKey g (putByte 8 out)) = out ++ putNat n (putGKey g (putByte 8 .empty))
    rw [putNat_eq, putNat_eq n _, appends_putGKey_aux g, appends_putGKey_aux g (putByte 8 .empty),
        putByte_eq, putByte_eq 8 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  termination_by structural k

theorem appends_putArgKey_aux (k : Key.ArgKey) (out : ByteArray) :
    putArgKey k out = out ++ enc putArgKey k := by
  cases k with
  | glob g =>
    show putGKey g (putByte 0 out) = out ++ putGKey g (putByte 0 .empty)
    rw [appends_putGKey_aux g, appends_putGKey_aux g (putByte 0 .empty),
        putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  | con c args =>
    show putArgKeySeq args (putNat args.length (putCtorKey c (putByte 1 out))) =
      out ++ putArgKeySeq args (putNat args.length (putCtorKey c (putByte 1 .empty)))
    rw [appends_putArgKeySeq_aux args, appends_putArgKeySeq_aux args (putNat args.length (putCtorKey c (putByte 1 .empty))),
        putNat_eq, putNat_eq args.length _,
        appends_putCtorKey_aux c, appends_putCtorKey_aux c (putByte 1 .empty),
        putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | lit n =>
    show putNat n (putByte 2 out) = out ++ putNat n (putByte 2 .empty)
    rw [putNat_eq, putNat_eq n _, putByte_eq, putByte_eq 2 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | hole i =>
    show putNat i (putByte 3 out) = out ++ putNat i (putByte 3 .empty)
    rw [putNat_eq, putNat_eq i _, putByte_eq, putByte_eq 3 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  termination_by structural k

theorem appends_putArgKeySeq_aux (xs : List Key.ArgKey) (out : ByteArray) :
    putArgKeySeq xs out = out ++ enc putArgKeySeq xs := by
  cases xs with
  | nil => simp [enc, putArgKeySeq, ByteArray.append_empty]
  | cons k ks =>
    show putArgKeySeq ks (putArgKey k out) = out ++ putArgKeySeq ks (putArgKey k .empty)
    rw [appends_putArgKeySeq_aux ks, appends_putArgKeySeq_aux ks (putArgKey k .empty),
        appends_putArgKey_aux k, appends_putArgKey_aux k .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  termination_by structural xs
end

theorem appends_putCtorKey : Appends putCtorKey := appends_putCtorKey_aux
theorem appends_putGKey : Appends putGKey := appends_putGKey_aux
theorem appends_putArgKey : Appends putArgKey := appends_putArgKey_aux

theorem size_enc_putArgKey_pos (k : Key.ArgKey) : 0 < (enc putArgKey k).size := by
  cases k with
  | glob g =>
    show 0 < (putGKey g (putByte 0 .empty)).size
    rw [appends_putGKey, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | con c args =>
    show 0 < (putArgKeySeq args (putNat args.length (putCtorKey c (putByte 1 .empty)))).size
    rw [putArgKeySeq_eq_putSeq]
    change 0 < (putList putArgKey args (putCtorKey c (putByte 1 .empty))).size
    rw [appends_putList appends_putArgKey, appends_putCtorKey,
        putByte_eq, ByteArray.empty_append, ByteArray.size_append, ByteArray.size_append,
        size_enc_putByte]; omega
  | lit n =>
    show 0 < (putNat n (putByte 2 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | hole i =>
    show 0 < (putNat i (putByte 3 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega

mutual
def ctorKeyNatsFit : Key.CtorKey → Bool
  | .src c => natFits c
  | .clo g n => gKeyNatsFit g && natFits n
  | .arr => true
  termination_by structural k => k

def gKeyNatsFit : Key.GKey → Bool
  | .const c p | .byName c p | .recStar c p => natFits c && natFits p.length
  | .wrapper h p => headFits h && natFits p.length
  | .spec g args => gKeyNatsFit g && natFits args.length && argKeyListNatsFit args
  | .worker g keep => gKeyNatsFit g && natFits keep.length
  | .lam g path => gKeyNatsFit g && listFits natFits path
  | .dispatch n => natFits n
  | .entry g n => gKeyNatsFit g && natFits n
  termination_by structural k => k

def argKeyNatsFit : Key.ArgKey → Bool
  | .glob g => gKeyNatsFit g
  | .con c args => ctorKeyNatsFit c && natFits args.length && argKeyListNatsFit args
  | .lit n | .hole n => natFits n
  termination_by structural k => k

def argKeyListNatsFit : List Key.ArgKey → Bool
  | [] => true
  | a :: as => argKeyNatsFit a && argKeyListNatsFit as
  termination_by structural ks => ks
end

private theorem mem_argKeyListNatsFit {k : Key.ArgKey} {ks : List Key.ArgKey} (hm : k ∈ ks)
    (hf : argKeyListNatsFit ks = true) : argKeyNatsFit k = true := by
  induction ks with
  | nil => cases hm
  | cons a rest ih =>
    simp only [argKeyListNatsFit, Bool.and_eq_true] at hf
    simp only [List.mem_cons] at hm
    rcases hm with rfl | h
    · exact hf.1
    · exact ih h hf.2

private theorem getListBool_reads (bs : List Bool) (hlen : natFits bs.length = true) :
    Reads (getList getBool) bs (enc (putList putBool) bs) :=
  getList_reads appends_putBool bs hlen (fun b _ => by cases b <;> exact Nat.zero_lt_one)
    (fun b _ => getBool_reads b)

private theorem getListNat_reads (ns : List Nat) (hfit : listFits natFits ns = true) :
    Reads (getList getNat) ns (enc (putList putNat) ns) := by
  simp only [listFits, Bool.and_eq_true] at hfit
  exact getList_reads appends_putNat ns hfit.1 (fun n _ => size_enc_putNat_pos n)
    (fun n hn => getNat_reads n (List.all_eq_true.1 hfit.2 n hn))

private theorem mem_argKeyListDepth {k : Key.ArgKey} {ks : List Key.ArgKey} (hm : k ∈ ks) :
    argKeyDepth k ≤ argKeyListDepth ks := by
  induction ks with
  | nil => cases hm
  | cons a rest ih =>
    simp only [argKeyListDepth, List.mem_cons] at hm ⊢
    rcases hm with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

mutual
theorem getCtorKeyF_reads (fuel : Nat) (k : Key.CtorKey) (hf : ctorKeyDepth k ≤ fuel)
    (hn : ctorKeyNatsFit k = true) :
    Reads (getCtorKeyF fuel) k (enc putCtorKey k) := by
  cases fuel with
  | zero => cases k <;> (unfold ctorKeyDepth at hf; omega)
  | succ f =>
    cases k with
    | src c =>
      have he : enc putCtorKey (.src c) = enc putByte 0 ++ enc putNat c := by
        show putNat c (putByte 0 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 0 _ _ _ (Reads.map Key.CtorKey.src (getNat_reads c hn))
    | clo g n =>
      simp only [ctorKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putCtorKey (.clo g n) = enc putByte 1 ++ (enc putGKey g ++ enc putNat n) := by
        show putNat n (putGKey g (putByte 1 .empty)) = _
        rw [putNat_eq, appends_putGKey, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [ctorKeyDepth] at hf; omega
      refine reads_tag 1 _ _ _ (Reads.bind (getGKeyF_reads f g hg hn.1) ?_)
      have hnr := Reads.bind (k := fun m => (Pure.pure (.clo g m) : Dec Key.CtorKey))
        (getNat_reads n hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hnr; exact hnr
    | arr => exact reads_tag_pure 2 _ Key.CtorKey.arr rfl

theorem getGKeyF_reads (fuel : Nat) (k : Key.GKey) (hf : gKeyDepth k ≤ fuel)
    (hn : gKeyNatsFit k = true) :
    Reads (getGKeyF fuel) k (enc putGKey k) := by
  cases fuel with
  | zero => cases k <;> (unfold gKeyDepth at hf; omega)
  | succ f =>
    cases k with
    | const c p =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.const c p) =
          enc putByte 0 ++ (enc putNat c ++ enc (putList putBool) p) := by
        show putList putBool p (putNat c (putByte 0 .empty)) = _
        rw [appends_putList appends_putBool, putNat_eq, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      refine reads_tag 0 _ _ _ (Reads.bind (getNat_reads c hn.1) ?_)
      have hp := Reads.bind (k := fun q => (Pure.pure (.const c q) : Dec Key.GKey))
        (getListBool_reads p hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hp; exact hp
    | byName c p =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.byName c p) =
          enc putByte 1 ++ (enc putNat c ++ enc (putList putBool) p) := by
        show putList putBool p (putNat c (putByte 1 .empty)) = _
        rw [appends_putList appends_putBool, putNat_eq, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      refine reads_tag 1 _ _ _ (Reads.bind (getNat_reads c hn.1) ?_)
      have hp := Reads.bind (k := fun q => (Pure.pure (.byName c q) : Dec Key.GKey))
        (getListBool_reads p hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hp; exact hp
    | recStar r p =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.recStar r p) =
          enc putByte 2 ++ (enc putNat r ++ enc (putList putBool) p) := by
        show putList putBool p (putNat r (putByte 2 .empty)) = _
        rw [appends_putList appends_putBool, putNat_eq, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      refine reads_tag 2 _ _ _ (Reads.bind (getNat_reads r hn.1) ?_)
      have hp := Reads.bind (k := fun q => (Pure.pure (.recStar r q) : Dec Key.GKey))
        (getListBool_reads p hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hp; exact hp
    | wrapper h p =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.wrapper h p) =
          enc putByte 3 ++ (enc putHead h ++ enc (putList putBool) p) := by
        show putList putBool p (putHead h (putByte 3 .empty)) = _
        rw [appends_putList appends_putBool, appends_putHead, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      refine reads_tag 3 _ _ _ (Reads.bind (getHead_reads h hn.1) ?_)
      have hp := Reads.bind (k := fun q => (Pure.pure (.wrapper h q) : Dec Key.GKey))
        (getListBool_reads p hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hp; exact hp
    | spec g args =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.spec g args) =
          enc putByte 4 ++ (enc putGKey g ++ enc (putList putArgKey) args) := by
        show putArgKeySeq args (putNat args.length (putGKey g (putByte 4 .empty))) = _
        rw [putArgKeySeq_eq_putSeq]
        change putList putArgKey args (putGKey g (putByte 4 .empty)) = _
        rw [appends_putList appends_putArgKey, appends_putGKey,
            putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [gKeyDepth] at hf; omega
      have ha : argKeyListDepth args ≤ f := by simp [gKeyDepth] at hf; omega
      refine reads_tag 4 _ _ _ (Reads.bind (getGKeyF_reads f g hg hn.1.1) ?_)
      have hlist : Reads (getList (getArgKeyF f)) args (enc (putList putArgKey) args) :=
        getList_reads appends_putArgKey args hn.1.2 (fun x _ => size_enc_putArgKey_pos x) fun x hx =>
          getArgKeyF_reads f x (Nat.le_trans (mem_argKeyListDepth hx) ha)
            (mem_argKeyListNatsFit hx hn.2)
      have hargs := Reads.bind (k := fun as => (Pure.pure (.spec g as) : Dec Key.GKey))
        hlist (Reads.pure _)
      rw [ByteArray.append_empty] at hargs; exact hargs
    | worker g keep =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.worker g keep) =
          enc putByte 5 ++ (enc putGKey g ++ enc (putList putBool) keep) := by
        show putList putBool keep (putGKey g (putByte 5 .empty)) = _
        rw [appends_putList appends_putBool, appends_putGKey, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [gKeyDepth] at hf; omega
      refine reads_tag 5 _ _ _ (Reads.bind (getGKeyF_reads f g hg hn.1) ?_)
      have hk := Reads.bind (k := fun kp => (Pure.pure (.worker g kp) : Dec Key.GKey))
        (getListBool_reads keep hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hk; exact hk
    | lam g path =>
      have hn' := Bool.and_eq_true_iff.mp hn
      have he : enc putGKey (.lam g path) =
          enc putByte 6 ++ (enc putGKey g ++ enc (putList putNat) path) := by
        show putList putNat path (putGKey g (putByte 6 .empty)) = _
        rw [appends_putList appends_putNat, appends_putGKey, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [gKeyDepth] at hf; omega
      refine reads_tag 6 _ _ _ (Reads.bind (getGKeyF_reads f g hg hn'.1) ?_)
      have hp := Reads.bind (k := fun pt => (Pure.pure (.lam g pt) : Dec Key.GKey))
        (getListNat_reads path hn'.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hp; exact hp
    | dispatch n =>
      have he : enc putGKey (.dispatch n) = enc putByte 7 ++ enc putNat n := by
        show putNat n (putByte 7 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 7 _ _ _ (Reads.map Key.GKey.dispatch (getNat_reads n hn))
    | entry g n =>
      simp only [gKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putGKey (.entry g n) = enc putByte 8 ++ (enc putGKey g ++ enc putNat n) := by
        show putNat n (putGKey g (putByte 8 .empty)) = _
        rw [putNat_eq, appends_putGKey, putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [gKeyDepth] at hf; omega
      refine reads_tag 8 _ _ _ (Reads.bind (getGKeyF_reads f g hg hn.1) ?_)
      have hnr := Reads.bind (k := fun m => (Pure.pure (.entry g m) : Dec Key.GKey))
        (getNat_reads n hn.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hnr; exact hnr

theorem getArgKeyF_reads (fuel : Nat) (k : Key.ArgKey) (hf : argKeyDepth k ≤ fuel)
    (hn : argKeyNatsFit k = true) :
    Reads (getArgKeyF fuel) k (enc putArgKey k) := by
  cases fuel with
  | zero => cases k <;> (unfold argKeyDepth at hf; omega)
  | succ f =>
    cases k with
    | glob g =>
      have he : enc putArgKey (.glob g) = enc putByte 0 ++ enc putGKey g := by
        show putGKey g (putByte 0 .empty) = _; rw [appends_putGKey, putByte_eq, ByteArray.empty_append]
      rw [he]
      have hg : gKeyDepth g ≤ f := by simp [argKeyDepth] at hf; omega
      exact reads_tag 0 _ _ _ (Reads.map Key.ArgKey.glob (getGKeyF_reads f g hg hn))
    | con c args =>
      simp only [argKeyNatsFit, Bool.and_eq_true] at hn
      have he : enc putArgKey (.con c args) =
          enc putByte 1 ++ (enc putCtorKey c ++ enc (putList putArgKey) args) := by
        show putArgKeySeq args (putNat args.length (putCtorKey c (putByte 1 .empty))) = _
        rw [putArgKeySeq_eq_putSeq]
        change putList putArgKey args (putCtorKey c (putByte 1 .empty)) = _
        rw [appends_putList appends_putArgKey, appends_putCtorKey,
            putByte_eq, ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hc : ctorKeyDepth c ≤ f := by simp [argKeyDepth] at hf; omega
      have ha : argKeyListDepth args ≤ f := by simp [argKeyDepth] at hf; omega
      refine reads_tag 1 _ _ _ (Reads.bind (getCtorKeyF_reads f c hc hn.1.1) ?_)
      have hlist : Reads (getList (getArgKeyF f)) args (enc (putList putArgKey) args) :=
        getList_reads appends_putArgKey args hn.1.2 (fun x _ => size_enc_putArgKey_pos x) fun x hx =>
          getArgKeyF_reads f x (Nat.le_trans (mem_argKeyListDepth hx) ha)
            (mem_argKeyListNatsFit hx hn.2)
      have hargs := Reads.bind (k := fun as => (Pure.pure (.con c as) : Dec Key.ArgKey))
        hlist (Reads.pure _)
      rw [ByteArray.append_empty] at hargs; exact hargs
    | lit n =>
      have he : enc putArgKey (.lit n) = enc putByte 2 ++ enc putNat n := by
        show putNat n (putByte 2 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 2 _ _ _ (Reads.map Key.ArgKey.lit (getNat_reads n hn))
    | hole i =>
      have he : enc putArgKey (.hole i) = enc putByte 3 ++ enc putNat i := by
        show putNat i (putByte 3 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 3 _ _ _ (Reads.map Key.ArgKey.hole (getNat_reads i hn))
end

/-! ## `Anf.{Atom, Bind, Exp, Alt, GDef}` Codec & Round Trip -/

def atomFits : Anf.Atom → Bool
  | .var i => natFits i
  | .lit l => litFits l
  | .box => true

def putAtom : Anf.Atom → Put
  | .var i => fun out => putNat i (putByte 0 out)
  | .lit l => fun out => putLit l (putByte 1 out)
  | .box => putByte 2

def getAtom : Dec Anf.Atom := do
  match ← getByte with
  | 0 => .var <$> getNat
  | 1 => .lit <$> getLit
  | 2 => pure .box
  | _ => fail

theorem appends_putAtom : Appends putAtom := by
  intro a out
  cases a with
  | var i =>
    show putNat i (putByte 0 out) = out ++ putNat i (putByte 0 .empty)
    rw [putNat_eq, putNat_eq i _, putByte_eq, putByte_eq 0 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | lit l =>
    show putLit l (putByte 1 out) = out ++ putLit l (putByte 1 .empty)
    rw [appends_putLit, appends_putLit l _, putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | box => exact putByte_eq 2 out

theorem size_enc_putAtom_pos (a : Anf.Atom) : 0 < (enc putAtom a).size := by
  cases a with
  | var i =>
    show 0 < (putNat i (putByte 0 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | lit l =>
    show 0 < (putLit l (putByte 1 .empty)).size
    rw [appends_putLit, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | box => exact Nat.zero_lt_one

theorem getAtom_reads (a : Anf.Atom) (hfit : atomFits a = true) : Reads getAtom a (enc putAtom a) := by
  cases a with
  | var i =>
    have he : enc putAtom (.var i) = enc putByte 0 ++ enc putNat i := by
      show putNat i (putByte 0 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 0 _ _ _ (Reads.map Anf.Atom.var (getNat_reads i hfit))
  | lit l =>
    have he : enc putAtom (.lit l) = enc putByte 1 ++ enc putLit l := by
      show putLit l (putByte 1 .empty) = _; rw [appends_putLit, putByte_eq, ByteArray.empty_append]
    rw [he]; exact reads_tag 1 _ _ _ (Reads.map Anf.Atom.lit (getLit_reads l hfit))
  | box => exact reads_tag_pure 2 _ Anf.Atom.box rfl

private theorem getListAtom_reads (as : List Anf.Atom) (hfit : listFits atomFits as = true) :
    Reads (getList getAtom) as (enc (putList putAtom) as) := by
  simp only [listFits, Bool.and_eq_true] at hfit
  exact getList_reads appends_putAtom as hfit.1 (fun a _ => size_enc_putAtom_pos a)
    (fun a ha => getAtom_reads a (List.all_eq_true.1 hfit.2 a ha))

mutual
def bindDepth : Anf.Bind → Nat
  | .fn _ b => expDepth b + 1
  | _ => 1
  termination_by structural b => b

def expDepth : Anf.Exp → Nat
  | .bind _ b e => max (bindDepth b) (expDepth e) + 1
  | .join _ _ b e => max (expDepth b) (expDepth e) + 1
  | .case _ alts dflt =>
      max (altListDepth alts) (match dflt with | some e => expDepth e | none => 0) + 1
  | .tick e => expDepth e + 1
  | .jump .. | .ret _ | .trap => 1
  termination_by structural e => e

def altDepth : Anf.Alt → Nat
  | .mk _ _ b => expDepth b + 1
  termination_by structural a => a

def altListDepth : List Anf.Alt → Nat
  | [] => 0
  | a :: as => max (altDepth a) (altListDepth as)
  termination_by structural as => as
end

mutual
def bindKeysFit : Anf.Bind → Bool
  | .atom a => atomFits a
  | .con c as => decide (ctorKeyDepth c ≤ maxKeyDepth) && ctorKeyNatsFit c && listFits atomFits as
  | .proj c i x => decide (ctorKeyDepth c ≤ maxKeyDepth) && ctorKeyNatsFit c && natFits i && atomFits x
  | .prim _ as => listFits atomFits as
  | .glob g => natFits g
  | .call g as => natFits g && listFits atomFits as
  | .app fn as => atomFits fn && listFits atomFits as
  | .fn ps b => natFits ps.length && expKeysFit b
  termination_by structural b => b

def expKeysFit : Anf.Exp → Bool
  | .bind _ b e => bindKeysFit b && expKeysFit e
  | .join ar _ b e => natFits ar && expKeysFit b && expKeysFit e
  | .jump j as => natFits j && listFits atomFits as
  | .case x alts dflt =>
      atomFits x && natFits alts.length && altListKeysFit alts &&
        (match dflt with | some e => expKeysFit e | none => true)
  | .ret a => atomFits a
  | .tick e => expKeysFit e
  | .trap => true
  termination_by structural e => e

def altKeysFit : Anf.Alt → Bool
  | .mk k ar b => decide (ctorKeyDepth k ≤ maxKeyDepth) && ctorKeyNatsFit k && natFits ar && expKeysFit b
  termination_by structural a => a

def altListKeysFit : List Anf.Alt → Bool
  | [] => true
  | a :: as => altKeysFit a && altListKeysFit as
  termination_by structural as => as
end

/-- Whether an `Anf.GDef` lies within the total decoder's depth and LEB128 bounds. -/
def gdefFits (d : Anf.GDef) : Bool :=
  decide (gKeyDepth d.key ≤ maxKeyDepth) &&
  gKeyNatsFit d.key &&
  natFits d.ps.length &&
  decide (expDepth d.body ≤ maxAnfDepth) &&
  expKeysFit d.body

mutual
def putAnfBind (b : Anf.Bind) (out : ByteArray) : ByteArray :=
  match b with
  | .atom a => putAtom a (putByte 0 out)
  | .con c as => putList putAtom as (putCtorKey c (putByte 1 out))
  | .proj c i x => putAtom x (putNat i (putCtorKey c (putByte 2 out)))
  | .prim p as => putList putAtom as (putLamPrim p (putByte 3 out))
  | .glob g => putNat g (putByte 4 out)
  | .call g as => putList putAtom as (putNat g (putByte 5 out))
  | .app f as => putList putAtom as (putAtom f (putByte 6 out))
  | .fn ps e => putAnfExp e (putList putBinderMode ps (putByte 7 out))
  termination_by structural b

def putAnfExp (e : Anf.Exp) (out : ByteArray) : ByteArray :=
  match e with
  | .bind c b k => putAnfExp k (putAnfBind b (putLetMode c (putByte 0 out)))
  | .join ar rec b k => putAnfExp k (putAnfExp b (putBool rec (putNat ar (putByte 1 out))))
  | .jump j as => putList putAtom as (putNat j (putByte 2 out))
  | .case x alts dflt =>
      putOptionExp dflt (putAltSeq alts (putNat alts.length (putAtom x (putByte 3 out))))
  | .ret a => putAtom a (putByte 4 out)
  | .tick e => putAnfExp e (putByte 5 out)
  | .trap => putByte 6 out
  termination_by structural e

def putAnfAlt (a : Anf.Alt) (out : ByteArray) : ByteArray :=
  match a with
  | .mk k ar b => putAnfExp b (putNat ar (putCtorKey k out))
  termination_by structural a

def putAltSeq (alts : List Anf.Alt) (out : ByteArray) : ByteArray :=
  match alts with
  | [] => out
  | a :: as => putAltSeq as (putAnfAlt a out)
  termination_by structural alts

def putOptionExp (o : Option Anf.Exp) (out : ByteArray) : ByteArray :=
  match o with
  | none => putByte 0 out
  | some e => putAnfExp e (putByte 1 out)
  termination_by structural o
end

mutual
def getAnfBindF : Nat → Dec Anf.Bind
  | 0 => fail
  | fuel + 1 => do
    match ← getByte with
    | 0 => .atom <$> getAtom
    | 1 => return .con (← getCtorKey) (← getList getAtom)
    | 2 => return .proj (← getCtorKey) (← getNat) (← getAtom)
    | 3 => return .prim (← getLamPrim) (← getList getAtom)
    | 4 => .glob <$> getNat
    | 5 => return .call (← getNat) (← getList getAtom)
    | 6 => return .app (← getAtom) (← getList getAtom)
    | 7 => return .fn (← getList getBinderMode) (← getAnfExpF fuel)
    | _ => fail

def getAnfExpF : Nat → Dec Anf.Exp
  | 0 => fail
  | fuel + 1 => do
    match ← getByte with
    | 0 => return .bind (← getLetMode) (← getAnfBindF fuel) (← getAnfExpF fuel)
    | 1 => return .join (← getNat) (← getBool) (← getAnfExpF fuel) (← getAnfExpF fuel)
    | 2 => return .jump (← getNat) (← getList getAtom)
    | 3 => return .case (← getAtom) (← getList (getAnfAltF fuel)) (← getOption (getAnfExpF fuel))
    | 4 => .ret <$> getAtom
    | 5 => .tick <$> getAnfExpF fuel
    | 6 => pure .trap
    | _ => fail

def getAnfAltF : Nat → Dec Anf.Alt
  | 0 => fail
  | fuel + 1 => do
    let k ← getCtorKey
    let ar ← getNat
    let b ← getAnfExpF fuel
    pure (.mk k ar b)
end

private theorem putAltSeq_eq_putSeq (alts : List Anf.Alt) (out : ByteArray) :
    putAltSeq alts out = IxCC.Lir.Opt.TraceCodec.putSeq putAnfAlt alts out := by
  induction alts generalizing out with
  | nil => rfl
  | cons y ys ih => exact ih (putAnfAlt y out)

private theorem putOptionExp_eq_putOption (o : Option Anf.Exp) (out : ByteArray) :
    putOptionExp o out = putOption putAnfExp o out := by
  cases o <;> rfl

mutual
theorem appends_putAnfBind_aux (b : Anf.Bind) (out : ByteArray) :
    putAnfBind b out = out ++ enc putAnfBind b := by
  cases b with
  | atom a =>
    show putAtom a (putByte 0 out) = out ++ putAtom a (putByte 0 .empty)
    rw [appends_putAtom, appends_putAtom a _, putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | con c as =>
    show putList putAtom as (putCtorKey c (putByte 1 out)) =
      out ++ putList putAtom as (putCtorKey c (putByte 1 .empty))
    rw [appends_putList appends_putAtom, appends_putList appends_putAtom as _,
        appends_putCtorKey, appends_putCtorKey c _, putByte_eq, putByte_eq 1 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | proj c i x =>
    show putAtom x (putNat i (putCtorKey c (putByte 2 out))) =
      out ++ putAtom x (putNat i (putCtorKey c (putByte 2 .empty)))
    rw [appends_putAtom, appends_putAtom x _, putNat_eq, putNat_eq i _,
        appends_putCtorKey, appends_putCtorKey c _, putByte_eq, putByte_eq 2 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | prim p as =>
    show putList putAtom as (putLamPrim p (putByte 3 out)) =
      out ++ putList putAtom as (putLamPrim p (putByte 3 .empty))
    rw [appends_putList appends_putAtom, appends_putList appends_putAtom as _,
        appends_putLamPrim, appends_putLamPrim p _, putByte_eq, putByte_eq 3 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | glob g =>
    show putNat g (putByte 4 out) = out ++ putNat g (putByte 4 .empty)
    rw [putNat_eq, putNat_eq g _, putByte_eq, putByte_eq 4 .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  | call g as =>
    show putList putAtom as (putNat g (putByte 5 out)) =
      out ++ putList putAtom as (putNat g (putByte 5 .empty))
    rw [appends_putList appends_putAtom, appends_putList appends_putAtom as _,
        putNat_eq, putNat_eq g _, putByte_eq, putByte_eq 5 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | app f as =>
    show putList putAtom as (putAtom f (putByte 6 out)) =
      out ++ putList putAtom as (putAtom f (putByte 6 .empty))
    rw [appends_putList appends_putAtom, appends_putList appends_putAtom as _,
        appends_putAtom, appends_putAtom f _, putByte_eq, putByte_eq 6 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | fn ps e =>
    show putAnfExp e (putList putBinderMode ps (putByte 7 out)) =
      out ++ putAnfExp e (putList putBinderMode ps (putByte 7 .empty))
    rw [appends_putAnfExp_aux e, appends_putAnfExp_aux e (putList putBinderMode ps (putByte 7 .empty)),
        appends_putList appends_putBinderMode, appends_putList appends_putBinderMode ps _,
        putByte_eq, putByte_eq 7 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  termination_by structural b

theorem appends_putAnfExp_aux (e : Anf.Exp) (out : ByteArray) :
    putAnfExp e out = out ++ enc putAnfExp e := by
  cases e with
  | bind c b k =>
    show putAnfExp k (putAnfBind b (putLetMode c (putByte 0 out))) =
      out ++ putAnfExp k (putAnfBind b (putLetMode c (putByte 0 .empty)))
    rw [appends_putAnfExp_aux k, appends_putAnfExp_aux k (putAnfBind b (putLetMode c (putByte 0 .empty))),
        appends_putAnfBind_aux b, appends_putAnfBind_aux b (putLetMode c (putByte 0 .empty)),
        appends_putLetMode, appends_putLetMode c _, putByte_eq, putByte_eq 0 .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | join ar rec b k =>
    show putAnfExp k (putAnfExp b (putBool rec (putNat ar (putByte 1 out)))) =
      out ++ putAnfExp k (putAnfExp b (putBool rec (putNat ar (putByte 1 .empty))))
    rw [appends_putAnfExp_aux k, appends_putAnfExp_aux k (putAnfExp b (putBool rec (putNat ar (putByte 1 .empty)))),
        appends_putAnfExp_aux b, appends_putAnfExp_aux b (putBool rec (putNat ar (putByte 1 .empty))),
        appends_putBool, appends_putBool rec _, putNat_eq, putNat_eq ar _,
        putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | jump j as =>
    show putList putAtom as (putNat j (putByte 2 out)) =
      out ++ putList putAtom as (putNat j (putByte 2 .empty))
    rw [appends_putList appends_putAtom, appends_putList appends_putAtom as _,
        putNat_eq, putNat_eq j _, putByte_eq, putByte_eq 2 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | case x alts dflt =>
    show putOptionExp dflt (putAltSeq alts (putNat alts.length (putAtom x (putByte 3 out)))) =
      out ++ putOptionExp dflt (putAltSeq alts (putNat alts.length (putAtom x (putByte 3 .empty))))
    rw [appends_putOptionExp_aux dflt,
        appends_putOptionExp_aux dflt (putAltSeq alts (putNat alts.length (putAtom x (putByte 3 .empty)))),
        appends_putAltSeq_aux alts,
        appends_putAltSeq_aux alts (putNat alts.length (putAtom x (putByte 3 .empty))),
        putNat_eq, putNat_eq alts.length _,
        appends_putAtom, appends_putAtom x _, putByte_eq, putByte_eq 3 .empty, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  | ret a =>
    show putAtom a (putByte 4 out) = out ++ putAtom a (putByte 4 .empty)
    rw [appends_putAtom, appends_putAtom a _, putByte_eq, putByte_eq 4 .empty,
        ByteArray.empty_append, ByteArray.append_assoc]
  | tick e =>
    show putAnfExp e (putByte 5 out) = out ++ putAnfExp e (putByte 5 .empty)
    rw [appends_putAnfExp_aux e, appends_putAnfExp_aux e (putByte 5 .empty),
        putByte_eq, putByte_eq 5 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  | trap => exact putByte_eq 6 out
  termination_by structural e

theorem appends_putAnfAlt_aux (a : Anf.Alt) (out : ByteArray) :
    putAnfAlt a out = out ++ enc putAnfAlt a := by
  cases a with
  | mk k ar b =>
    show putAnfExp b (putNat ar (putCtorKey k out)) =
      out ++ putAnfExp b (putNat ar (putCtorKey k .empty))
    rw [appends_putAnfExp_aux b, appends_putAnfExp_aux b (putNat ar (putCtorKey k .empty)),
        putNat_eq, putNat_eq ar _, appends_putCtorKey, appends_putCtorKey k .empty,
        ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  termination_by structural a

theorem appends_putAltSeq_aux (alts : List Anf.Alt) (out : ByteArray) :
    putAltSeq alts out = out ++ enc putAltSeq alts := by
  cases alts with
  | nil => simp [enc, putAltSeq, ByteArray.append_empty]
  | cons a as =>
    show putAltSeq as (putAnfAlt a out) = out ++ putAltSeq as (putAnfAlt a .empty)
    rw [appends_putAltSeq_aux as, appends_putAltSeq_aux as (putAnfAlt a .empty),
        appends_putAnfAlt_aux a, appends_putAnfAlt_aux a .empty, ByteArray.empty_append,
        ByteArray.append_assoc]
  termination_by structural alts

theorem appends_putOptionExp_aux (o : Option Anf.Exp) (out : ByteArray) :
    putOptionExp o out = out ++ enc putOptionExp o := by
  cases o with
  | none => exact putByte_eq 0 out
  | some e =>
    show putAnfExp e (putByte 1 out) = out ++ putAnfExp e (putByte 1 .empty)
    rw [appends_putAnfExp_aux e, appends_putAnfExp_aux e (putByte 1 .empty),
        putByte_eq, putByte_eq 1 .empty, ByteArray.empty_append, ByteArray.append_assoc]
  termination_by structural o
end

theorem appends_putAnfBind : Appends putAnfBind := appends_putAnfBind_aux
theorem appends_putAnfExp : Appends putAnfExp := appends_putAnfExp_aux
theorem appends_putAnfAlt : Appends putAnfAlt := appends_putAnfAlt_aux

theorem size_enc_putCtorKey_pos (k : Key.CtorKey) : 0 < (enc putCtorKey k).size := by
  cases k with
  | src c =>
    show 0 < (putNat c (putByte 0 .empty)).size
    rw [putNat_eq, putByte_eq, ByteArray.empty_append, ByteArray.size_append, size_enc_putByte]; omega
  | clo g n =>
    show 0 < (putNat n (putGKey g (putByte 1 .empty))).size
    rw [putNat_eq, appends_putGKey, putByte_eq, ByteArray.empty_append, ByteArray.size_append,
        ByteArray.size_append, size_enc_putByte]; omega
  | arr => exact Nat.zero_lt_one

theorem size_enc_putAnfAlt_pos (a : Anf.Alt) : 0 < (enc putAnfAlt a).size := by
  cases a with
  | mk k ar b =>
    show 0 < (putAnfExp b (putNat ar (putCtorKey k .empty))).size
    rw [appends_putAnfExp, putNat_eq, ByteArray.size_append, ByteArray.size_append]
    change 0 < (enc putCtorKey k).size + (enc putNat ar).size + (enc putAnfExp b).size
    have := size_enc_putCtorKey_pos k; omega

private theorem mem_altListDepth {a : Anf.Alt} {as : List Anf.Alt} (hm : a ∈ as) :
    altDepth a ≤ altListDepth as := by
  induction as with
  | nil => cases hm
  | cons x rest ih =>
    simp only [altListDepth, List.mem_cons] at hm ⊢
    rcases hm with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private theorem mem_altListKeysFit {a : Anf.Alt} {as : List Anf.Alt} (hm : a ∈ as)
    (hf : altListKeysFit as = true) : altKeysFit a = true := by
  induction as with
  | nil => cases hm
  | cons x rest ih =>
    simp only [altListKeysFit, Bool.and_eq_true] at hf
    simp only [List.mem_cons] at hm
    rcases hm with rfl | h
    · exact hf.1
    · exact ih h hf.2

private theorem getListBinderMode_reads (ps : List V3.BinderMode)
    (hlen : natFits ps.length = true) :
    Reads (getList getBinderMode) ps (enc (putList putBinderMode) ps) :=
  getList_reads appends_putBinderMode ps hlen
    (fun m _ => by rw [size_enc_putBinderMode]; omega) (fun m _ => getBinderMode_reads m)

mutual
theorem getAnfBindF_reads (fuel : Nat) (b : Anf.Bind)
    (hd : bindDepth b ≤ fuel) (hk : bindKeysFit b = true) :
    Reads (getAnfBindF fuel) b (enc putAnfBind b) := by
  cases fuel with
  | zero => cases b <;> (unfold bindDepth at hd; omega)
  | succ f =>
    cases b with
    | atom a =>
      have he : enc putAnfBind (.atom a) = enc putByte 0 ++ enc putAtom a := by
        show putAtom a (putByte 0 .empty) = _; rw [appends_putAtom, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 0 _ _ _ (Reads.map Anf.Bind.atom (getAtom_reads a hk))
    | con c as =>
      have hk1 := Bool.and_eq_true_iff.mp hk
      have hk0 := Bool.and_eq_true_iff.mp hk1.1
      have he : enc putAnfBind (.con c as) =
          enc putByte 1 ++ (enc putCtorKey c ++ enc (putList putAtom) as) := by
        show putList putAtom as (putCtorKey c (putByte 1 .empty)) = _
        rw [appends_putList appends_putAtom, appends_putCtorKey, putByte_eq,
            ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hc : ctorKeyDepth c ≤ maxKeyDepth := of_decide_eq_true hk0.1
      refine reads_tag 1 _ _ _ (Reads.bind (getCtorKeyF_reads maxKeyDepth c hc hk0.2) ?_)
      have ha := Reads.bind (k := fun xs => (Pure.pure (.con c xs) : Dec Anf.Bind))
        (getListAtom_reads as hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at ha; exact ha
    | proj c i x =>
      have hk2 := Bool.and_eq_true_iff.mp hk
      have hk1 := Bool.and_eq_true_iff.mp hk2.1
      have hk0 := Bool.and_eq_true_iff.mp hk1.1
      have he : enc putAnfBind (.proj c i x) =
          enc putByte 2 ++ (enc putCtorKey c ++ (enc putNat i ++ enc putAtom x)) := by
        show putAtom x (putNat i (putCtorKey c (putByte 2 .empty))) = _
        rw [appends_putAtom, putNat_eq, appends_putCtorKey, putByte_eq, ByteArray.empty_append]
        simp only [ByteArray.append_assoc]
      rw [he]
      have hc : ctorKeyDepth c ≤ maxKeyDepth := of_decide_eq_true hk0.1
      refine reads_tag 2 _ _ _ (Reads.bind (getCtorKeyF_reads maxKeyDepth c hc hk0.2)
        (Reads.bind (getNat_reads i hk1.2) ?_))
      have hx := Reads.bind (k := fun a => (Pure.pure (.proj c i a) : Dec Anf.Bind))
        (getAtom_reads x hk2.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hx; exact hx
    | prim p as =>
      have he : enc putAnfBind (.prim p as) =
          enc putByte 3 ++ (enc putLamPrim p ++ enc (putList putAtom) as) := by
        show putList putAtom as (putLamPrim p (putByte 3 .empty)) = _
        rw [appends_putList appends_putAtom, appends_putLamPrim, putByte_eq,
            ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      refine reads_tag 3 _ _ _ (Reads.bind (getLamPrim_reads p) ?_)
      have ha := Reads.bind (k := fun xs => (Pure.pure (.prim p xs) : Dec Anf.Bind))
        (getListAtom_reads as hk) (Reads.pure _)
      rw [ByteArray.append_empty] at ha; exact ha
    | glob g =>
      have he : enc putAnfBind (.glob g) = enc putByte 4 ++ enc putNat g := by
        show putNat g (putByte 4 .empty) = _; rw [putNat_eq, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 4 _ _ _ (Reads.map Anf.Bind.glob (getNat_reads g hk))
    | call g as =>
      have hk1 := Bool.and_eq_true_iff.mp hk
      have he : enc putAnfBind (.call g as) =
          enc putByte 5 ++ (enc putNat g ++ enc (putList putAtom) as) := by
        show putList putAtom as (putNat g (putByte 5 .empty)) = _
        rw [appends_putList appends_putAtom, putNat_eq, putByte_eq,
            ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      refine reads_tag 5 _ _ _ (Reads.bind (getNat_reads g hk1.1) ?_)
      have ha := Reads.bind (k := fun xs => (Pure.pure (.call g xs) : Dec Anf.Bind))
        (getListAtom_reads as hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at ha; exact ha
    | app fn as =>
      have hk1 := Bool.and_eq_true_iff.mp hk
      have he : enc putAnfBind (.app fn as) =
          enc putByte 6 ++ (enc putAtom fn ++ enc (putList putAtom) as) := by
        show putList putAtom as (putAtom fn (putByte 6 .empty)) = _
        rw [appends_putList appends_putAtom, appends_putAtom, putByte_eq,
            ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      refine reads_tag 6 _ _ _ (Reads.bind (getAtom_reads fn hk1.1) ?_)
      have ha := Reads.bind (k := fun xs => (Pure.pure (.app fn xs) : Dec Anf.Bind))
        (getListAtom_reads as hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at ha; exact ha
    | fn ps body =>
      have hk1 := Bool.and_eq_true_iff.mp hk
      have he : enc putAnfBind (.fn ps body) =
          enc putByte 7 ++ (enc (putList putBinderMode) ps ++ enc putAnfExp body) := by
        show putAnfExp body (putList putBinderMode ps (putByte 7 .empty)) = _
        rw [appends_putAnfExp, appends_putList appends_putBinderMode, putByte_eq,
            ByteArray.empty_append, ByteArray.append_assoc]
      rw [he]
      have hbd : expDepth body ≤ f := by simp [bindDepth] at hd; omega
      refine reads_tag 7 _ _ _ (Reads.bind (getListBinderMode_reads ps hk1.1) ?_)
      have hb := Reads.bind (k := fun e => (Pure.pure (.fn ps e) : Dec Anf.Bind))
        (getAnfExpF_reads f body hbd hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hb; exact hb

theorem getAnfExpF_reads (fuel : Nat) (e : Anf.Exp)
    (hd : expDepth e ≤ fuel) (hk : expKeysFit e = true) :
    Reads (getAnfExpF fuel) e (enc putAnfExp e) := by
  cases fuel with
  | zero => cases e <;> (unfold expDepth at hd; omega)
  | succ f =>
    cases e with
    | bind c b k =>
      have he : enc putAnfExp (.bind c b k) =
          enc putByte 0 ++ (enc putLetMode c ++ (enc putAnfBind b ++ enc putAnfExp k)) := by
        show putAnfExp k (putAnfBind b (putLetMode c (putByte 0 .empty))) = _
        rw [appends_putAnfExp, appends_putAnfBind, appends_putLetMode, putByte_eq,
            ByteArray.empty_append]
        simp only [ByteArray.append_assoc]
      rw [he]
      have hk1 := Bool.and_eq_true_iff.mp hk
      have hdb : bindDepth b ≤ f := by simp [expDepth] at hd; omega
      have hdk : expDepth k ≤ f := by simp [expDepth] at hd; omega
      refine reads_tag 0 _ _ _ (Reads.bind (getLetMode_reads c)
        (Reads.bind (getAnfBindF_reads f b hdb hk1.1) ?_))
      have hkn := Reads.bind (k := fun e' => (Pure.pure (.bind c b e') : Dec Anf.Exp))
        (getAnfExpF_reads f k hdk hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hkn; exact hkn
    | join ar rec b k =>
      have he : enc putAnfExp (.join ar rec b k) =
          enc putByte 1 ++ (enc putNat ar ++ (enc putBool rec ++
            (enc putAnfExp b ++ enc putAnfExp k))) := by
        show putAnfExp k (putAnfExp b (putBool rec (putNat ar (putByte 1 .empty)))) = _
        rw [appends_putAnfExp, appends_putAnfExp, appends_putBool, putNat_eq, putByte_eq,
            ByteArray.empty_append]
        simp only [ByteArray.append_assoc]
      rw [he]
      have hk2 := Bool.and_eq_true_iff.mp hk
      have hk1 := Bool.and_eq_true_iff.mp hk2.1
      have hdb : expDepth b ≤ f := by simp [expDepth] at hd; omega
      have hdk : expDepth k ≤ f := by simp [expDepth] at hd; omega
      refine reads_tag 1 _ _ _ (Reads.bind (getNat_reads ar hk1.1) (Reads.bind (getBool_reads rec)
        (Reads.bind (getAnfExpF_reads f b hdb hk1.2) ?_)))
      have hkn := Reads.bind (k := fun e' => (Pure.pure (.join ar rec b e') : Dec Anf.Exp))
        (getAnfExpF_reads f k hdk hk2.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hkn; exact hkn
    | jump j as =>
      have hk1 := Bool.and_eq_true_iff.mp hk
      have he : enc putAnfExp (.jump j as) =
          enc putByte 2 ++ (enc putNat j ++ enc (putList putAtom) as) := by
        show putList putAtom as (putNat j (putByte 2 .empty)) = _
        rw [appends_putList appends_putAtom, putNat_eq, putByte_eq, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      refine reads_tag 2 _ _ _ (Reads.bind (getNat_reads j hk1.1) ?_)
      have ha := Reads.bind (k := fun xs => (Pure.pure (.jump j xs) : Dec Anf.Exp))
        (getListAtom_reads as hk1.2) (Reads.pure _)
      rw [ByteArray.append_empty] at ha; exact ha
    | case x alts dflt =>
      have he : enc putAnfExp (.case x alts dflt) =
          enc putByte 3 ++ (enc putAtom x ++ (enc (putList putAnfAlt) alts ++
            enc (putOption putAnfExp) dflt)) := by
        show putOptionExp dflt (putAltSeq alts (putNat alts.length (putAtom x (putByte 3 .empty)))) = _
        rw [putOptionExp_eq_putOption, putAltSeq_eq_putSeq]
        change putOption putAnfExp dflt (putList putAnfAlt alts (putAtom x (putByte 3 .empty))) = _
        rw [appends_putOption appends_putAnfExp, appends_putList appends_putAnfAlt,
            appends_putAtom, putByte_eq, ByteArray.empty_append]
        simp only [ByteArray.append_assoc]
      rw [he]
      unfold expKeysFit at hk
      have hk3 := Bool.and_eq_true_iff.mp hk
      have hk2 := Bool.and_eq_true_iff.mp hk3.1
      have hk1 := Bool.and_eq_true_iff.mp hk2.1
      have hda : altListDepth alts ≤ f := by unfold expDepth at hd; omega
      have halts : Reads (getList (getAnfAltF f)) alts (enc (putList putAnfAlt) alts) :=
        getList_reads appends_putAnfAlt alts hk1.2 (fun a _ => size_enc_putAnfAlt_pos a) fun a ha =>
          getAnfAltF_reads f a (Nat.le_trans (mem_altListDepth ha) hda) (mem_altListKeysFit ha hk2.2)
      refine reads_tag 3 _ _ _ (Reads.bind (getAtom_reads x hk1.1) (Reads.bind halts ?_))
      have hdflt : Reads (getOption (getAnfExpF f)) dflt (enc (putOption putAnfExp) dflt) :=
        getOption_reads appends_putAnfExp dflt fun d heq => by
          subst heq
          have hdd : expDepth d ≤ f := by unfold expDepth at hd; dsimp only at hd; omega
          exact getAnfExpF_reads f d hdd (by simpa using hk3.2)
      have ho := Reads.bind (k := fun od => (Pure.pure (.case x alts od) : Dec Anf.Exp))
        hdflt (Reads.pure _)
      rw [ByteArray.append_empty] at ho; exact ho
    | ret a =>
      have he : enc putAnfExp (.ret a) = enc putByte 4 ++ enc putAtom a := by
        show putAtom a (putByte 4 .empty) = _; rw [appends_putAtom, putByte_eq, ByteArray.empty_append]
      rw [he]; exact reads_tag 4 _ _ _ (Reads.map Anf.Exp.ret (getAtom_reads a hk))
    | tick e =>
      have he : enc putAnfExp (.tick e) = enc putByte 5 ++ enc putAnfExp e := by
        show putAnfExp e (putByte 5 .empty) = _; rw [appends_putAnfExp, putByte_eq, ByteArray.empty_append]
      rw [he]
      have hde : expDepth e ≤ f := by simp [expDepth] at hd; omega
      exact reads_tag 5 _ _ _ (Reads.map Anf.Exp.tick (getAnfExpF_reads f e hde (by simpa [expKeysFit] using hk)))
    | trap => exact reads_tag_pure 6 _ Anf.Exp.trap rfl

theorem getAnfAltF_reads (fuel : Nat) (a : Anf.Alt)
    (hd : altDepth a ≤ fuel) (hk : altKeysFit a = true) :
    Reads (getAnfAltF fuel) a (enc putAnfAlt a) := by
  cases fuel with
  | zero => cases a; unfold altDepth at hd; omega
  | succ f =>
    cases a with
    | mk k ar b =>
      have he : enc putAnfAlt (.mk k ar b) =
          enc putCtorKey k ++ (enc putNat ar ++ enc putAnfExp b) := by
        show putAnfExp b (putNat ar (putCtorKey k .empty)) = _
        rw [appends_putAnfExp, putNat_eq, appends_putCtorKey, ByteArray.empty_append,
            ByteArray.append_assoc]
      rw [he]
      have hk3 := Bool.and_eq_true_iff.mp hk
      have hk2 := Bool.and_eq_true_iff.mp hk3.1
      have hk1 := Bool.and_eq_true_iff.mp hk2.1
      have hdb : expDepth b ≤ f := by simp [altDepth] at hd; omega
      refine Reads.bind (getCtorKeyF_reads maxKeyDepth k (of_decide_eq_true hk1.1) hk1.2)
        (Reads.bind (getNat_reads ar hk2.2) ?_)
      have hb := Reads.bind (k := fun e => (Pure.pure (.mk k ar e) : Dec Anf.Alt))
        (getAnfExpF_reads f b hdb hk3.2) (Reads.pure _)
      rw [ByteArray.append_empty] at hb; exact hb
end

def putAnfGDef (d : Anf.GDef) : Put := fun out =>
  putAnfExp d.body
    (putResultMode d.result
      (putList putBinderMode d.ps
        (putGKey d.key out)))

def getAnfGDef : Dec Anf.GDef := do
  let key ← getGKey
  let ps ← getList getBinderMode
  let result ← getResultMode
  let body ← getAnfExpF maxAnfDepth
  pure { key, ps, result, body }

theorem getAnfGDef_reads (d : Anf.GDef) (hfit : gdefFits d = true) :
    Reads getAnfGDef d (enc putAnfGDef d) := by
  obtain ⟨key, ps, result, body⟩ := d
  have h4 := Bool.and_eq_true_iff.mp hfit
  have h3 := Bool.and_eq_true_iff.mp h4.1
  have h2 := Bool.and_eq_true_iff.mp h3.1
  have h1 := Bool.and_eq_true_iff.mp h2.1
  have he : enc putAnfGDef { key, ps, result, body } =
      enc putGKey key ++ (enc (putList putBinderMode) ps ++
        (enc putResultMode result ++ enc putAnfExp body)) := by
    show putAnfExp body (putResultMode result (putList putBinderMode ps (putGKey key .empty))) = _
    rw [appends_putAnfExp, appends_putResultMode, appends_putList appends_putBinderMode,
        appends_putGKey, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getGKeyF_reads maxKeyDepth key (of_decide_eq_true h1.1) h1.2) ?_
  refine Reads.bind (getListBinderMode_reads ps h2.2) ?_
  refine Reads.bind (getResultMode_reads result) ?_
  have hb := Reads.bind
    (k := fun b => (Pure.pure { key, ps, result, body := b } : Dec Anf.GDef))
    (getAnfExpF_reads maxAnfDepth body (of_decide_eq_true h3.2) h4.2) (Reads.pure _)
  rw [ByteArray.append_empty] at hb
  exact hb

def encodeAnfGDef (d : Anf.GDef) : ByteArray := enc putAnfGDef d
def decodeAnfGDef (bs : ByteArray) : Option Anf.GDef := decodeExact getAnfGDef bs

/-- **ANF per-constant round-trip theorem**: every `Anf.GDef` within the total decoder's depth
bounds (`gdefFits d = true`) decodes from its canonical encoding as itself. -/
theorem decodeAnfGDef_encodeAnfGDef (d : Anf.GDef) (hfit : gdefFits d = true) :
    decodeAnfGDef (encodeAnfGDef d) = some d :=
  decodeExact_of_reads (getAnfGDef_reads d hfit)

/-! ## Canonical Encoder for `Lam.Global` (for Stage-1 ANF Key Derivation) -/

def putLamMode : Lam.Mode → Put
  | .strict => putByte 0
  | .name => putByte 1

mutual
def putLamTerm (t : Lam.Term) (out : ByteArray) : ByteArray :=
  match t with
  | .var i => putNat i (putByte 0 out)
  | .glob g => putNat g (putByte 1 out)
  | .lam m c b => putLamTerm b (putBinderMode c (putLamMode m (putByte 2 out)))
  | .app f a m => putLamMode m (putLamTerm a (putLamTerm f (putByte 3 out)))
  | .letE c v b => putLamTerm b (putLamTerm v (putLetMode c (putByte 4 out)))
  | .con c fs => putLamTermSeq fs (putNat fs.length (putCtorKey c (putByte 5 out)))
  | .case s alts dflt =>
      putOptionLamTerm dflt (putLamAltSeq alts (putNat alts.length (putLamTerm s (putByte 6 out))))
  | .proj c i s => putLamTerm s (putNat i (putCtorKey c (putByte 7 out)))
  | .lit l => putLit l (putByte 8 out)
  | .prim p as => putLamTermSeq as (putNat as.length (putLamPrim p (putByte 9 out)))
  | .tick t => putLamTerm t (putByte 10 out)
  | .box => putByte 11 out
  | .trap => putByte 12 out
  termination_by structural t

def putLamAlt (a : Lam.Alt) (out : ByteArray) : ByteArray :=
  match a with
  | .mk k ar b => putLamTerm b (putNat ar (putCtorKey k out))
  termination_by structural a

def putLamTermSeq (ts : List Lam.Term) (out : ByteArray) : ByteArray :=
  match ts with
  | [] => out
  | t :: ts => putLamTermSeq ts (putLamTerm t out)
  termination_by structural ts

def putLamAltSeq (alts : List Lam.Alt) (out : ByteArray) : ByteArray :=
  match alts with
  | [] => out
  | a :: as => putLamAltSeq as (putLamAlt a out)
  termination_by structural alts

def putOptionLamTerm (o : Option Lam.Term) (out : ByteArray) : ByteArray :=
  match o with
  | none => putByte 0 out
  | some t => putLamTerm t (putByte 1 out)
  termination_by structural o
end

def putLamGlobal (gl : Lam.Global) : Put := fun out =>
  putResultMode gl.result (putLamTerm gl.body (putGKey gl.key out))

def encodeLamGlobal (gl : Lam.Global) : ByteArray := enc putLamGlobal gl

end IxCC.Incremental.AnfCodec
