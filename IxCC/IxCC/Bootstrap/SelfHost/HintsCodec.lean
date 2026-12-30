import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Bootstrap.SelfHost.V3EnvCodec
import IxCC.Src.Hints
import IxCC.Src.Pinned
import IxCC.Src.ArraySpec

/-!
# Self-Hosted Compiler Wire Codec: Discovered Hints & Role Pins (`HintsOut`)

100% first-order, closure-free binary codec between `StageAutoHints` (`st1`) and
`StageReadConsts` (`st2`). Carries compact delta-encoded `ObjSpan` tables + one bulk
`ByteArray.copySlice` of the authenticated `.ixe` blobs+consts raw slice (zero-copy on decode).
Self-contained (does not import `SrcCodec`) so `StageAutoHints` has zero higher-order codec
combinators during Stage-2 self-compilation.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.HintsCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Bootstrap.SelfHost.V3EnvCodec
open IxCC.Src (Proposal ProposalKind Width WordOp ArrayOp PrimOp Pins)

structure HintsOut where
  cmd        : UInt8
  flags      : UInt8
  packTail   : ByteArray
  pins       : Pins
  names      : List String
  namedRoots : Array (IxAddr × Option String)
  proposals  : Array Proposal
  natCands   : Array (IxAddr × IxAddr)
  natRepEqns : List (ArrayOp × Nat)
  blobs      : Array ObjSpan
  consts     : Array ObjSpan
  rawData    : ByteArray
  rawOff     : Nat
  rawLen     : Nat
  deriving Inhabited

/-! ## Flat First-Order Primitive & Option Encoders/Decoders -/

private def wOptString (w : WBuf) : Option String → WBuf
  | none => w.push 0
  | some s => wString (w.push 1) s

private def rOptString (b : ByteArray) (off : Nat) : RRes (Option String) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match rString b o1 with
    | .err e => .err e | .ok s o2 => .ok (some s) o2
  | .ok _ _ => .err "hints: invalid Option String tag"

private def wOptAddr (w : WBuf) : Option IxAddr → WBuf
  | none => w.push 0
  | some a => V3EnvCodec.wAddr (w.push 1) a

private def rOptAddr (b : ByteArray) (off : Nat) : RRes (Option IxAddr) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match V3EnvCodec.rAddr b o1 with
    | .err e => .err e | .ok a o2 => .ok (some a) o2
  | .ok _ _ => .err "hints: invalid Option Addr tag"

private def wOptNat64 (w : WBuf) : Option Nat → WBuf
  | none => w.push 0
  | some n => wNat64 (w.push 1) n

private def rOptNat64 (b : ByteArray) (off : Nat) : RRes (Option Nat) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match rNat64 b o1 with
    | .err e => .err e | .ok n o2 => .ok (some n) o2
  | .ok _ _ => .err "hints: invalid Option Nat tag"

private def wLimbsLoop : Nat → Nat → List UInt64 → List UInt64
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n == 0 then acc
    else wLimbsLoop fuel (n / 18446744073709551616)
      (UInt64.ofNat (n % 18446744073709551616) :: acc)

private def wU64ListLoop (w : WBuf) : List UInt64 → WBuf
  | [] => w
  | x :: rest => wU64ListLoop (wU64 w x) rest

private def wPinNat (w : WBuf) (n : Nat) : WBuf :=
  let limbs := wLimbsLoop 16 n []
  wU64ListLoop (wNat64 w limbs.length) limbs

private def rPinNatLoop (b : ByteArray) (off : Nat) : Nat → Nat → RRes Nat
  | 0, acc => .ok acc off
  | rem + 1, acc =>
    match rU64 b off with
    | .err e => .err e
    | .ok limb o1 => rPinNatLoop b o1 rem (acc * 18446744073709551616 + limb.toNat)

private def rPinNat (b : ByteArray) (off : Nat) : RRes Nat :=
  match rNat64 b off with
  | .err e => .err e
  | .ok k o1 => rPinNatLoop b o1 k 0

private def wOptPinNat (w : WBuf) : Option Nat → WBuf
  | none => w.push 0
  | some n => wPinNat (w.push 1) n

private def rOptPinNat (b : ByteArray) (off : Nat) : RRes (Option Nat) :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o1 => .ok none o1
  | .ok 1 o1 => match rPinNat b o1 with
    | .err e => .err e | .ok n o2 => .ok (some n) o2
  | .ok _ _ => .err "hints: invalid Option PinNat tag"

private def wPinNatListLoop (w : WBuf) : List Nat → WBuf
  | [] => w
  | n :: rest => wPinNatListLoop (wPinNat w n) rest

private def rPinNatListLoop (b : ByteArray) (off : Nat) : Nat → List Nat → RRes (List Nat)
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rPinNat b off with
    | .err e => .err e | .ok n o1 => rPinNatListLoop b o1 rem (n :: acc)

private def wPinNatList (w : WBuf) (xs : List Nat) : WBuf :=
  wPinNatListLoop (wNat64 w xs.length) xs

private def rPinNatList (b : ByteArray) (off : Nat) : RRes (List Nat) :=
  match rNat64 b off with
  | .err e => .err e | .ok k o1 => rPinNatListLoop b o1 k []

private def primOpCode : PrimOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .pow => 5 | .gcd => 6 | .beq => 7 | .ble => 8 | .land => 9
  | .lor => 10 | .xor => 11 | .shiftLeft => 12 | .shiftRight => 13 | .pred => 14

private def primOpOfCode : UInt8 → Option PrimOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div | 4 => some .mod
  | 5 => some .pow | 6 => some .gcd | 7 => some .beq | 8 => some .ble | 9 => some .land
  | 10 => some .lor | 11 => some .xor | 12 => some .shiftLeft | 13 => some .shiftRight
  | 14 => some .pred | _ => none

private def widthCode : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def widthOfCode : UInt8 → Option Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def wWordOp (w : WBuf) : WordOp → WBuf
  | .add => w.push 0 | .sub => w.push 1 | .mul => w.push 2 | .div => w.push 3
  | .mod => w.push 4 | .land => w.push 5 | .lor => w.push 6 | .xor => w.push 7
  | .shiftLeft => w.push 8 | .shiftRight => w.push 9 | .complement => w.push 10
  | .neg => w.push 11 | .decEq => w.push 12 | .decLt => w.push 13 | .decLe => w.push 14
  | .ofNat => w.push 15 | .toNat => w.push 16
  | .convert wd => (w.push 17).push (widthCode wd)
  | .clz64 => w.push 18 | .mulWideLo => w.push 19 | .mulWideHi => w.push 20
  | .divWideQ => w.push 21 | .divWideR => w.push 22 | .addCarryLo => w.push 23
  | .addCarryOut => w.push 24 | .subBorrowLo => w.push 25 | .subBorrowOut => w.push 26

private def rWordOp (b : ByteArray) (off : Nat) : RRes WordOp :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .add o | .ok 1 o => .ok .sub o | .ok 2 o => .ok .mul o
  | .ok 3 o => .ok .div o | .ok 4 o => .ok .mod o | .ok 5 o => .ok .land o
  | .ok 6 o => .ok .lor o | .ok 7 o => .ok .xor o | .ok 8 o => .ok .shiftLeft o
  | .ok 9 o => .ok .shiftRight o | .ok 10 o => .ok .complement o | .ok 11 o => .ok .neg o
  | .ok 12 o => .ok .decEq o | .ok 13 o => .ok .decLt o | .ok 14 o => .ok .decLe o
  | .ok 15 o => .ok .ofNat o | .ok 16 o => .ok .toNat o
  | .ok 17 o => match rU8 b o with
    | .err e => .err e
    | .ok c o1 => match widthOfCode c with
      | some wd => .ok (.convert wd) o1 | none => .err "hints: bad width"
  | .ok 18 o => .ok .clz64 o | .ok 19 o => .ok .mulWideLo o | .ok 20 o => .ok .mulWideHi o
  | .ok 21 o => .ok .divWideQ o | .ok 22 o => .ok .divWideR o | .ok 23 o => .ok .addCarryLo o
  | .ok 24 o => .ok .addCarryOut o | .ok 25 o => .ok .subBorrowLo o
  | .ok 26 o => .ok .subBorrowOut o
  | .ok t _ => .err s!"hints: bad wordOp {t}"

private def arrayOpCodeFlat : ArrayOp → UInt8
  | .mk => 0 | .emptyWithCapacity => 1 | .size => 2 | .getInternal => 3
  | .getD => 4 | .set => 5 | .setIfInBounds => 6 | .push => 7
  | .pop => 8 | .extract => 9 | .copySlice => 10 | .swap => 11
  | .toLimbs => 12 | .ofLimbs => 13

private def arrayOpOfCodeFlat : UInt8 → Option ArrayOp
  | 0 => some .mk | 1 => some .emptyWithCapacity | 2 => some .size
  | 3 => some .getInternal | 4 => some .getD | 5 => some .set
  | 6 => some .setIfInBounds | 7 => some .push | 8 => some .pop
  | 9 => some .extract | 10 => some .copySlice | 11 => some .swap
  | 12 => some .toLimbs | 13 => some .ofLimbs | _ => none

private def propKindCode : ProposalKind → UInt8
  | .eqn => 0 | .csimp => 1 | .lazy => 2 | .inline => 3 | .case => 4
  | .word => 5 | .array => 6 | .limb => 7 | .guess => 8

private def propKindOfCode : UInt8 → Option ProposalKind
  | 0 => some .eqn | 1 => some .csimp | 2 => some .lazy | 3 => some .inline | 4 => some .case
  | 5 => some .word | 6 => some .array | 7 => some .limb | 8 => some .guess | _ => none

/-! ## Flat First-Order `Pins` and `Proposal` Codecs -/

private def wPrimPinsLoop (w : WBuf) : List (PrimOp × Nat) → WBuf
  | [] => w
  | (op, n) :: rest => wPrimPinsLoop (wPinNat (w.push (primOpCode op)) n) rest

private def rPrimPinsLoop (b : ByteArray) (off : Nat) :
    Nat → List (PrimOp × Nat) → RRes (List (PrimOp × Nat))
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rU8 b off with
    | .err e => .err e | .ok c o1 => match primOpOfCode c with
      | none => .err "hints: bad primOp"
      | some op => match rPinNat b o1 with
        | .err e => .err e | .ok n o2 => rPrimPinsLoop b o2 rem ((op, n) :: acc)

private def wWidthPinsLoop (w : WBuf) : List (Width × Nat) → WBuf
  | [] => w
  | (wd, n) :: rest => wWidthPinsLoop (wPinNat (w.push (widthCode wd)) n) rest

private def rWidthPinsLoop (b : ByteArray) (off : Nat) :
    Nat → List (Width × Nat) → RRes (List (Width × Nat))
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rU8 b off with
    | .err e => .err e | .ok c o1 => match widthOfCode c with
      | none => .err "hints: bad width"
      | some wd => match rPinNat b o1 with
        | .err e => .err e | .ok n o2 => rWidthPinsLoop b o2 rem ((wd, n) :: acc)

private def wWordOpPinsLoop (w : WBuf) : List ((Width × WordOp) × Nat) → WBuf
  | [] => w
  | ((wd, op), n) :: rest =>
    wWordOpPinsLoop (wPinNat (wWordOp (w.push (widthCode wd)) op) n) rest

private def rWordOpPinsLoop (b : ByteArray) (off : Nat) :
    Nat → List ((Width × WordOp) × Nat) → RRes (List ((Width × WordOp) × Nat))
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rU8 b off with
    | .err e => .err e | .ok c o1 => match widthOfCode c with
      | none => .err "hints: bad width"
      | some wd => match rWordOp b o1 with
        | .err e => .err e | .ok op o2 => match rPinNat b o2 with
          | .err e => .err e | .ok n o3 => rWordOpPinsLoop b o3 rem (((wd, op), n) :: acc)

private def wPinsFlat (w : WBuf) (p : Pins) : WBuf :=
  let w := wOptPinNat w p.nat
  let w := wOptPinNat w p.natZero
  let w := wOptPinNat w p.natSucc
  let w := wOptPinNat w p.natRec
  let w := wOptPinNat w p.bool
  let w := wOptPinNat w p.boolTrue
  let w := wOptPinNat w p.boolFalse
  let w := wOptPinNat w p.eq
  let w := wOptPinNat w p.decIsFalse
  let w := wOptPinNat w p.decIsTrue
  let w := wPrimPinsLoop (wNat64 w p.prims.length) p.prims
  let w := wPinNatList w p.stdAxioms
  let w := wPinNatList w p.opaqueByValue
  let w := wOptPinNat w p.natLe
  let w := wWidthPinsLoop (wNat64 w p.wordTypes.length) p.wordTypes
  let w := wWidthPinsLoop (wNat64 w p.wordCtors.length) p.wordCtors
  let w := wOptPinNat w p.bitVecOfFin
  let w := wOptPinNat w p.finMk
  let w := wWordOpPinsLoop (wNat64 w p.wordOps.length) p.wordOps
  let w := wOptPinNat w p.arrayMk
  let w := wOptPinNat w p.listNil
  let w := wOptPinNat w p.listCons
  let w := wOptPinNat w p.prodMk
  let w := wOptPinNat w p.stringOfByteArray
  wOptPinNat w p.byteArrayMk

private def rPinsFlat (b : ByteArray) (off : Nat) : RRes Pins :=
  match rOptPinNat b off with
  | .err e => .err e | .ok nat o1 => match rOptPinNat b o1 with
  | .err e => .err e | .ok natZero o2 => match rOptPinNat b o2 with
  | .err e => .err e | .ok natSucc o3 => match rOptPinNat b o3 with
  | .err e => .err e | .ok natRec o4 => match rOptPinNat b o4 with
  | .err e => .err e | .ok bool o5 => match rOptPinNat b o5 with
  | .err e => .err e | .ok boolTrue o6 => match rOptPinNat b o6 with
  | .err e => .err e | .ok boolFalse o7 => match rOptPinNat b o7 with
  | .err e => .err e | .ok eq o8 => match rOptPinNat b o8 with
  | .err e => .err e | .ok decIsFalse o9 => match rOptPinNat b o9 with
  | .err e => .err e | .ok decIsTrue o10 => match rNat64 b o10 with
  | .err e => .err e | .ok nPrims o10b => match rPrimPinsLoop b o10b nPrims [] with
  | .err e => .err e | .ok prims o11 => match rPinNatList b o11 with
  | .err e => .err e | .ok stdAxioms o12 => match rPinNatList b o12 with
  | .err e => .err e | .ok opaqueByValue o13 => match rOptPinNat b o13 with
  | .err e => .err e | .ok natLe o14 => match rNat64 b o14 with
  | .err e => .err e | .ok nWT o14b => match rWidthPinsLoop b o14b nWT [] with
  | .err e => .err e | .ok wordTypes o15 => match rNat64 b o15 with
  | .err e => .err e | .ok nWC o15b => match rWidthPinsLoop b o15b nWC [] with
  | .err e => .err e | .ok wordCtors o16 => match rOptPinNat b o16 with
  | .err e => .err e | .ok bitVecOfFin o17 => match rOptPinNat b o17 with
  | .err e => .err e | .ok finMk o18 => match rNat64 b o18 with
  | .err e => .err e | .ok nWO o18b => match rWordOpPinsLoop b o18b nWO [] with
  | .err e => .err e | .ok wordOps o19 => match rOptPinNat b o19 with
  | .err e => .err e | .ok arrayMk o20 => match rOptPinNat b o20 with
  | .err e => .err e | .ok listNil o21 => match rOptPinNat b o21 with
  | .err e => .err e | .ok listCons o22 => match rOptPinNat b o22 with
  | .err e => .err e | .ok prodMk o23 => match rOptPinNat b o23 with
  | .err e => .err e | .ok stringOfByteArray o24 => match rOptPinNat b o24 with
  | .err e => .err e | .ok byteArrayMk o25 =>
    .ok { nat, natZero, natSucc, natRec, bool, boolTrue, boolFalse, eq, decIsFalse, decIsTrue,
          prims, stdAxioms, opaqueByValue, natLe, wordTypes, wordCtors, bitVecOfFin, finMk,
          wordOps, arrayMk, listNil, listCons, prodMk, stringOfByteArray, byteArrayMk } o25

private def wProposalFlat (w : WBuf) (pr : Proposal) : WBuf :=
  let w := V3EnvCodec.wAddr (wU8 w (propKindCode pr.kind)) pr.subject
  let w := wOptAddr w pr.theorem?
  let w := wOptAddr w pr.target?
  let w := wOptNat64 w pr.arity?
  let w := wOptAddr w pr.checker?
  let w := wOptAddr w pr.comp?
  wOptString w pr.name?

private def rProposalFlat (b : ByteArray) (off : Nat) : RRes Proposal :=
  match rU8 b off with
  | .err e => .err e
  | .ok kc o1 =>
    match propKindOfCode kc with
    | none => .err "hints: bad propKind"
    | some kind =>
      match V3EnvCodec.rAddr b o1 with
      | .err e => .err e | .ok subject o2 => match rOptAddr b o2 with
      | .err e => .err e | .ok theorem? o3 => match rOptAddr b o3 with
      | .err e => .err e | .ok target? o4 => match rOptNat64 b o4 with
      | .err e => .err e | .ok arity? o5 => match rOptAddr b o5 with
      | .err e => .err e | .ok checker? o6 => match rOptAddr b o6 with
      | .err e => .err e | .ok comp? o7 => match rOptString b o7 with
      | .err e => .err e | .ok name? o8 =>
        .ok { kind, subject, theorem?, target?, arity?, checker?, comp?, name? } o8

/-! ## Flat First-Order Collection Loops -/

private def wStringsLoop (w : WBuf) : List String → WBuf
  | [] => w
  | s :: rest => wStringsLoop (wString w s) rest

private def rStringsLoop (b : ByteArray) (off : Nat) : Nat → List String → RRes (List String)
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rString b off with
    | .err e => .err e | .ok s o1 => rStringsLoop b o1 rem (s :: acc)

private def wNamedRootsLoop (arr : Array (IxAddr × Option String)) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w =>
    let p := arr[i]!
    wNamedRootsLoop arr rem (i + 1) (wOptString (V3EnvCodec.wAddr w p.1) p.2)

private def rNamedRootsLoop (b : ByteArray) (off : Nat) :
    Nat → Array (IxAddr × Option String) → RRes (Array (IxAddr × Option String))
  | 0, acc => .ok acc off
  | rem + 1, acc => match V3EnvCodec.rAddr b off with
    | .err e => .err e | .ok a o1 => match rOptString b o1 with
    | .err e => .err e | .ok s o2 => rNamedRootsLoop b o2 rem (acc.push (a, s))

private def wProposalsLoop (arr : Array Proposal) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w => wProposalsLoop arr rem (i + 1) (wProposalFlat w arr[i]!)

private def rProposalsLoop (b : ByteArray) (off : Nat) :
    Nat → Array Proposal → RRes (Array Proposal)
  | 0, acc => .ok acc off
  | rem + 1, acc => match rProposalFlat b off with
    | .err e => .err e | .ok p o1 => rProposalsLoop b o1 rem (acc.push p)

private def wAddrPairsLoop (arr : Array (IxAddr × IxAddr)) : Nat → Nat → WBuf → WBuf
  | 0, _, w => w
  | rem + 1, i, w =>
    let p := arr[i]!
    wAddrPairsLoop arr rem (i + 1) (V3EnvCodec.wAddr (V3EnvCodec.wAddr w p.1) p.2)

private def rAddrPairsLoop (b : ByteArray) (off : Nat) :
    Nat → Array (IxAddr × IxAddr) → RRes (Array (IxAddr × IxAddr))
  | 0, acc => .ok acc off
  | rem + 1, acc => match V3EnvCodec.rAddr b off with
    | .err e => .err e | .ok a o1 => match V3EnvCodec.rAddr b o1 with
    | .err e => .err e | .ok c o2 => rAddrPairsLoop b o2 rem (acc.push (a, c))

private def wNatRepEqnsLoop (w : WBuf) : List (ArrayOp × Nat) → WBuf
  | [] => w
  | (op, n) :: rest => wNatRepEqnsLoop (wNat64 (wU8 w (arrayOpCodeFlat op)) n) rest

private def rNatRepEqnsLoop (b : ByteArray) (off : Nat) :
    Nat → List (ArrayOp × Nat) → RRes (List (ArrayOp × Nat))
  | 0, acc => .ok acc.reverse off
  | rem + 1, acc => match rU8 b off with
    | .err e => .err e | .ok c o1 => match arrayOpOfCodeFlat c with
      | none => .err "hints: bad arrayOp"
      | some op => match rNat64 b o1 with
        | .err e => .err e | .ok n o2 => rNatRepEqnsLoop b o2 rem ((op, n) :: acc)

def encodeHintsOut (o : HintsOut) : ByteArray :=
  let w := wEmpty (o.rawLen + 262144)
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wPinsFlat w o.pins
  let w := wStringsLoop (wNat64 w o.names.length) o.names
  let w := wNamedRootsLoop o.namedRoots o.namedRoots.size 0 (wNat64 w o.namedRoots.size)
  let w := wProposalsLoop o.proposals o.proposals.size 0 (wNat64 w o.proposals.size)
  let w := wAddrPairsLoop o.natCands o.natCands.size 0 (wNat64 w o.natCands.size)
  let w := wNatRepEqnsLoop (wNat64 w o.natRepEqns.length) o.natRepEqns
  let w := wNat64 w o.rawLen
  let w := wSpans w o.rawOff o.blobs
  let prev1 :=
    if o.blobs.isEmpty then o.rawOff
    else let last := o.blobs.back!; last.dataOff + last.dataLen
  let w := wSpans w prev1 o.consts
  appendRawSlice w o.rawData o.rawOff o.rawLen

def decodeHintsOut (b : ByteArray) : Except String HintsOut :=
  match rU8 b 0 with
  | .err e => .error e | .ok cmd o1 => match rU8 b o1 with
  | .err e => .error e | .ok flags o2 => match rBytes b o2 with
  | .err e => .error e | .ok packTail o3 => match rPinsFlat b o3 with
  | .err e => .error e | .ok pins o4 => match rNat64 b o4 with
  | .err e => .error e | .ok nNames o4b => match rStringsLoop b o4b nNames [] with
  | .err e => .error e | .ok names o5 => match rNat64 b o5 with
  | .err e => .error e | .ok nRoots o5b => match rNamedRootsLoop b o5b nRoots (Array.mkEmpty nRoots) with
  | .err e => .error e | .ok namedRoots o6 => match rNat64 b o6 with
  | .err e => .error e | .ok nProps o6b => match rProposalsLoop b o6b nProps (Array.mkEmpty nProps) with
  | .err e => .error e | .ok proposals o7 => match rNat64 b o7 with
  | .err e => .error e | .ok nCands o7b => match rAddrPairsLoop b o7b nCands (Array.mkEmpty nCands) with
  | .err e => .error e | .ok natCands o8 => match rNat64 b o8 with
  | .err e => .error e | .ok nEqns o8b => match rNatRepEqnsLoop b o8b nEqns [] with
  | .err e => .error e | .ok natRepEqns o9 => match rNat64 b o9 with
  | .err e => .error e | .ok rawLen o10 =>
    if rawLen > b.size then .error "hints: rawLen exceeds buffer"
    else
      let rawBase := b.size - rawLen
      match rSpans b o10 rawBase b.size with
      | .err e => .error e | .ok (blobs, prev1) o11 => match rSpans b o11 prev1 b.size with
      | .err e => .error e | .ok (consts, _) o12 =>
        if o12 != rawBase then
          .error s!"hints: raw payload offset mismatch (expected {rawBase}, got {o12})"
        else
          .ok { cmd, flags, packTail, pins, names, namedRoots, proposals, natCands, natRepEqns,
                blobs, consts, rawData := b, rawOff := rawBase, rawLen }

end IxCC.Bootstrap.SelfHost.HintsCodec
