import IxCC.Bootstrap.SelfHost.WireBuf
import IxCC.Lam.Syntax

/-!
# Clean First-Order `Lam` + Frontend Metadata Codec (`IxCC.Bootstrap.SelfHost.LamCodec`)

Lossless binary encoder/decoder for:
- Shared `Key.CtorKey`, `Key.GKey`, `Key.ArgKey`, `Src.Head`, `Lam.Prim`, `Lam.Lit`,
  `Lam.CtorInfo`, `Lam.Known`, and `Ixon.V3` mode tags (reused by `FirCodec`).
- `FrontOut` (Stage 0 → Stage 1 boundary): `cmd`, `flags`, `packTail`, `rootAddr`,
  `reachedCount`, `names`, `nUser`, `decl`, `natEntries : List Lam.Prim`, `natDiags`,
  and `lam : IxCC.Lam.Program`.

Zero `StateT`, zero `repr`, zero `partial`. Arbitrary-precision `Nat` literals (`≥ 2^63`)
are encoded losslessly via 64-bit little-endian limbs (`Nat.shiftRight 64` / `Nat.shiftLeft 64`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.LamCodec

open IxCC.Bootstrap.SelfHost.WireBuf
open IxCC.Src (PrimOp Width WordOp ArrayOp ArrOp LimbOp Head Profile)
open IxCC.Key (CtorKey GKey ArgKey)
open IxCC.Lam
open IxCC.Ixon.V3 (BinderMode ResultMode LetMode)

structure FrontOut where
  cmd          : UInt8
  flags        : UInt8
  packTail     : ByteArray
  rootAddr     : ByteArray
  reachedCount : Nat
  names        : List String
  nUser        : Nat
  decl         : List Nat
  natEntries   : List Prim
  natDiags     : List (Option Prim × String)
  lam          : IxCC.Lam.Program
  deriving Inhabited

/-! ## Arbitrary-Precision `Nat` Codec -/

private def natLimbsLoop : Nat → Nat → List UInt64 → List UInt64
  | 0, _, acc => acc.reverse
  | fuel + 1, n, acc =>
    if n == 0 then acc.reverse
    else natLimbsLoop fuel (n >>> 64) (UInt64.ofNat n :: acc)

private def two63 : Nat := 1 <<< 63

private def wU64ListElems (w : WBuf) : List UInt64 → WBuf
  | [] => w
  | x :: rest => wU64ListElems (wU64 w x) rest

def wBigNat (w : WBuf) (n : Nat) : WBuf :=
  if n < two63 then
    wVarU64 (w.push 0) (UInt64.ofNat n)
  else
    let limbs := natLimbsLoop 1024 n []
    wU64ListElems (wNat64 (w.push 1) limbs.length) limbs

private def limbsToNatRev : List UInt64 → Nat → Nat
  | [], acc => acc
  | l :: rest, acc => limbsToNatRev rest ((acc <<< 64) + l.toNat)

def rBigNat (b : ByteArray) (off : Nat) : RRes Nat :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 off1 =>
    match rVarU64 b off1 with
    | .err e => .err e
    | .ok v off2 => .ok v.toNat off2
  | .ok 1 off1 =>
    match rList rU64 b off1 with
    | .err e => .err e
    | .ok limbs off2 => .ok (limbsToNatRev limbs.reverse 0) off2
  | .ok t _ => .err s!"lam: bad bignat tag {t}"

/-! ## Enum Encoders & Decoders -/

private def primOpCode : PrimOp → UInt8
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4
  | .pow => 5 | .gcd => 6 | .beq => 7 | .ble => 8 | .land => 9
  | .lor => 10 | .xor => 11 | .shiftLeft => 12 | .shiftRight => 13 | .pred => 14

private def primOpOfCode : UInt8 → Option PrimOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div | 4 => some .mod
  | 5 => some .pow | 6 => some .gcd | 7 => some .beq | 8 => some .ble | 9 => some .land
  | 10 => some .lor | 11 => some .xor | 12 => some .shiftLeft | 13 => some .shiftRight
  | 14 => some .pred | _ => none

private def srcWidthCode : Width → UInt8
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

private def srcWidthOfCode : UInt8 → Option Width
  | 0 => some .w8 | 1 => some .w16 | 2 => some .w32 | 3 => some .w64 | _ => none

private def wWordOp (w : WBuf) : WordOp → WBuf
  | .add => w.push 0 | .sub => w.push 1 | .mul => w.push 2 | .div => w.push 3
  | .mod => w.push 4 | .land => w.push 5 | .lor => w.push 6 | .xor => w.push 7
  | .shiftLeft => w.push 8 | .shiftRight => w.push 9 | .complement => w.push 10
  | .neg => w.push 11 | .decEq => w.push 12 | .decLt => w.push 13 | .decLe => w.push 14
  | .ofNat => w.push 15 | .toNat => w.push 16
  | .convert wd => (w.push 17).push (srcWidthCode wd)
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
  | .ok 17 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok c o1 =>
      match srcWidthOfCode c with
      | some wd => .ok (.convert wd) o1
      | none => .err s!"lam: bad convert width {c}"
  | .ok 18 o => .ok .clz64 o | .ok 19 o => .ok .mulWideLo o | .ok 20 o => .ok .mulWideHi o
  | .ok 21 o => .ok .divWideQ o | .ok 22 o => .ok .divWideR o | .ok 23 o => .ok .addCarryLo o
  | .ok 24 o => .ok .addCarryOut o | .ok 25 o => .ok .subBorrowLo o
  | .ok 26 o => .ok .subBorrowOut o
  | .ok t _ => .err s!"lam: bad wordOp tag {t}"

private def arrayOpCode : ArrayOp → UInt8
  | .mk => 0 | .emptyWithCapacity => 1 | .size => 2 | .getInternal => 3
  | .getD => 4 | .set => 5 | .setIfInBounds => 6 | .push => 7
  | .pop => 8 | .extract => 9 | .copySlice => 10 | .swap => 11
  | .toLimbs => 12 | .ofLimbs => 13

private def arrayOpOfCode : UInt8 → Option ArrayOp
  | 0 => some .mk | 1 => some .emptyWithCapacity | 2 => some .size
  | 3 => some .getInternal | 4 => some .getD | 5 => some .set
  | 6 => some .setIfInBounds | 7 => some .push | 8 => some .pop
  | 9 => some .extract | 10 => some .copySlice | 11 => some .swap
  | 12 => some .toLimbs | 13 => some .ofLimbs | _ => none

private def arrOpCode : ArrOp → UInt8
  | .empty => 0 | .replicate => 1 | .size => 2 | .get => 3 | .set => 4
  | .push => 5 | .pop => 6 | .append => 7 | .extract => 8 | .copySlice => 9
  | .ofList => 10 | .toList => 11 | .toLimbs => 12 | .ofLimbs => 13

private def arrOpOfCode : UInt8 → Option ArrOp
  | 0 => some .empty | 1 => some .replicate | 2 => some .size | 3 => some .get
  | 4 => some .set | 5 => some .push | 6 => some .pop | 7 => some .append
  | 8 => some .extract | 9 => some .copySlice | 10 => some .ofList | 11 => some .toList
  | 12 => some .toLimbs | 13 => some .ofLimbs | _ => none

private def limbOpCode : LimbOp → UInt8
  | .addCarry64 => 0 | .subBorrow64 => 1 | .mulWide64 => 2 | .divWide64 => 3 | .clz64 => 4

private def limbOpOfCode : UInt8 → Option LimbOp
  | 0 => some .addCarry64 | 1 => some .subBorrow64 | 2 => some .mulWide64
  | 3 => some .divWide64 | 4 => some .clz64 | _ => none

def wPrim (w : WBuf) : Prim → WBuf
  | .natAdd => w.push 0 | .natSub => w.push 1 | .natMul => w.push 2 | .natDiv => w.push 3
  | .natMod => w.push 4 | .natPow => w.push 5 | .natGcd => w.push 6 | .natBeq => w.push 7
  | .natBle => w.push 8 | .natLand => w.push 9 | .natLor => w.push 10 | .natXor => w.push 11
  | .natShl => w.push 12 | .natShr => w.push 13 | .natPred => w.push 14 | .natBlt => w.push 15
  | .word wd op => wWordOp ((w.push 16).push (srcWidthCode wd)) op
  | .arr op => (w.push 17).push (arrOpCode op)

def rPrim (b : ByteArray) (off : Nat) : RRes Prim :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => .ok .natAdd o | .ok 1 o => .ok .natSub o | .ok 2 o => .ok .natMul o
  | .ok 3 o => .ok .natDiv o | .ok 4 o => .ok .natMod o | .ok 5 o => .ok .natPow o
  | .ok 6 o => .ok .natGcd o | .ok 7 o => .ok .natBeq o | .ok 8 o => .ok .natBle o
  | .ok 9 o => .ok .natLand o | .ok 10 o => .ok .natLor o | .ok 11 o => .ok .natXor o
  | .ok 12 o => .ok .natShl o | .ok 13 o => .ok .natShr o | .ok 14 o => .ok .natPred o
  | .ok 15 o => .ok .natBlt o
  | .ok 16 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok wc o1 =>
      match srcWidthOfCode wc with
      | none => .err s!"lam: bad prim width {wc}"
      | some wd =>
        match rWordOp b o1 with
        | .err e => .err e
        | .ok op o2 => .ok (.word wd op) o2
  | .ok 17 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok ac o1 =>
      match arrOpOfCode ac with
      | some op => .ok (.arr op) o1
      | none => .err s!"lam: bad arrOp {ac}"
  | .ok t _ => .err s!"lam: bad prim tag {t}"

def wLit (w : WBuf) : Lit → WBuf
  | .nat n => wBigNat (w.push 0) n
  | .str s => wString (w.push 1) s

def rLit (b : ByteArray) (off : Nat) : RRes Lit :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o =>
    match rBigNat b o with
    | .err e => .err e
    | .ok n o1 => .ok (.nat n) o1
  | .ok 1 o =>
    match rString b o with
    | .err e => .err e
    | .ok s o1 => .ok (.str s) o1
  | .ok t _ => .err s!"lam: bad lit tag {t}"

def wBinderMode (w : WBuf) (m : BinderMode) : WBuf := wU8 w m.toCode
def rBinderMode (b : ByteArray) (off : Nat) : RRes BinderMode :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o =>
    match _root_.Ixon.BinderMode.ofCode? c with
    | some m => .ok m o
    | none => .err s!"lam: bad binderMode {c}"

def wResultMode (w : WBuf) (m : ResultMode) : WBuf := wU8 w m.toCode
def rResultMode (b : ByteArray) (off : Nat) : RRes ResultMode :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o =>
    match _root_.Ixon.ResultMode.ofCode? c with
    | some m => .ok m o
    | none => .err s!"lam: bad resultMode {c}"

def wLetMode (w : WBuf) (m : LetMode) : WBuf := wU8 w m.toCode
def rLetMode (b : ByteArray) (off : Nat) : RRes LetMode :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o =>
    match _root_.Ixon.LetMode.ofCode? c with
    | some m => .ok m o
    | none => .err s!"lam: bad letMode {c}"

private def wHead (w : WBuf) : Head → WBuf
  | .ctor c => wNat64 (w.push 0) c
  | .quotMk c => wNat64 (w.push 1) c
  | .quotLift c => wNat64 (w.push 2) c
  | .recr r => wNat64 (w.push 3) r
  | .cases c => wNat64 (w.push 4) c
  | .prim op => (w.push 5).push (primOpCode op)
  | .word wd op => wWordOp ((w.push 6).push (srcWidthCode wd)) op
  | .array op => (w.push 7).push (arrayOpCode op)
  | .limb op => (w.push 8).push (limbOpCode op)

private def rHead (b : ByteArray) (off : Nat) : RRes Head :=
  match rU8 b off with
  | .err e => .err e
  | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.ctor c) o1
  | .ok 1 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.quotMk c) o1
  | .ok 2 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.quotLift c) o1
  | .ok 3 o => match rNat64 b o with | .err e => .err e | .ok r o1 => .ok (.recr r) o1
  | .ok 4 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.cases c) o1
  | .ok 5 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok c o1 =>
      match primOpOfCode c with
      | some op => .ok (.prim op) o1
      | none => .err s!"lam: bad primOp {c}"
  | .ok 6 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok wc o1 =>
      match srcWidthOfCode wc with
      | none => .err s!"lam: bad head width {wc}"
      | some wd =>
        match rWordOp b o1 with
        | .err e => .err e
        | .ok op o2 => .ok (.word wd op) o2
  | .ok 7 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok ac o1 =>
      match arrayOpOfCode ac with
      | some op => .ok (.array op) o1
      | none => .err s!"lam: bad arrayOp {ac}"
  | .ok 8 o =>
    match rU8 b o with
    | .err e => .err e
    | .ok lc o1 =>
      match limbOpOfCode lc with
      | some op => .ok (.limb op) o1
      | none => .err s!"lam: bad limbOp {lc}"
  | .ok t _ => .err s!"lam: bad head tag {t}"

/-! ## Mutually Recursive Keys (`CtorKey`, `GKey`, `ArgKey`) -/

private def ctorKeyIsArr : CtorKey → Bool
  | .arr => true
  | _ => false

mutual

def wCtorKey (w : WBuf) (k : CtorKey) : WBuf :=
  if ctorKeyIsArr k then w.push 2
  else
    match k with
    | .src c => wNat64 (w.push 0) c
    | .clo f n => wNat64 (wGKey (w.push 1) f) n
    | .arr => w

def wGKey (w : WBuf) : GKey → WBuf
  | .const c p => wList wBool (wNat64 (w.push 0) c) p
  | .byName c p => wList wBool (wNat64 (w.push 1) c) p
  | .recStar r p => wList wBool (wNat64 (w.push 2) r) p
  | .wrapper h p => wList wBool (wHead (w.push 3) h) p
  | .spec g args => wArgKeyList (wGKey (w.push 4) g) args
  | .worker g keep => wList wBool (wGKey (w.push 5) g) keep
  | .lam g path => wList wNat64 (wGKey (w.push 6) g) path
  | .dispatch n => wNat64 (w.push 7) n
  | .entry g n => wNat64 (wGKey (w.push 8) g) n

def wArgKey (w : WBuf) : ArgKey → WBuf
  | .glob g => wGKey (w.push 0) g
  | .con c args => wArgKeyList (wCtorKey (w.push 1) c) args
  | .lit n => wBigNat (w.push 2) n
  | .hole i => wNat64 (w.push 3) i

def wArgKeyList (w : WBuf) (xs : List ArgKey) : WBuf :=
  wArgKeyElems (wNat64 w xs.length) xs

def wArgKeyElems (w : WBuf) : List ArgKey → WBuf
  | [] => w
  | a :: rest => wArgKeyElems (wArgKey w a) rest

end

mutual

def rCtorKey (b : ByteArray) : Nat → Nat → RRes CtorKey
  | 0, _ => .err "lam: ctorKey fuel exhausted"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok c o1 => .ok (.src c) o1
    | .ok 1 o =>
      match rGKey b fuel o with
      | .err e => .err e
      | .ok f o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 => .ok (.clo f n) o2
    | .ok 2 o => .ok .arr o
    | .ok t _ => .err s!"lam: bad ctorKey tag {t}"

def rGKey (b : ByteArray) : Nat → Nat → RRes GKey
  | 0, _ => .err "lam: gKey fuel exhausted"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok c o1 =>
        match rList rBool b o1 with
        | .err e => .err e
        | .ok p o2 => .ok (.const c p) o2
    | .ok 1 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok c o1 =>
        match rList rBool b o1 with
        | .err e => .err e
        | .ok p o2 => .ok (.byName c p) o2
    | .ok 2 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok r o1 =>
        match rList rBool b o1 with
        | .err e => .err e
        | .ok p o2 => .ok (.recStar r p) o2
    | .ok 3 o =>
      match rHead b o with
      | .err e => .err e
      | .ok h o1 =>
        match rList rBool b o1 with
        | .err e => .err e
        | .ok p o2 => .ok (.wrapper h p) o2
    | .ok 4 o =>
      match rGKey b fuel o with
      | .err e => .err e
      | .ok g o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 =>
          match rArgKeyElems b fuel n o2 [] with
          | .err e => .err e
          | .ok args o3 => .ok (.spec g args) o3
    | .ok 5 o =>
      match rGKey b fuel o with
      | .err e => .err e
      | .ok g o1 =>
        match rList rBool b o1 with
        | .err e => .err e
        | .ok keep o2 => .ok (.worker g keep) o2
    | .ok 6 o =>
      match rGKey b fuel o with
      | .err e => .err e
      | .ok g o1 =>
        match rList rNat64 b o1 with
        | .err e => .err e
        | .ok path o2 => .ok (.lam g path) o2
    | .ok 7 o =>
      match rNat64 b o with
      | .err e => .err e
      | .ok n o1 => .ok (.dispatch n) o1
    | .ok 8 o =>
      match rGKey b fuel o with
      | .err e => .err e
      | .ok g o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 => .ok (.entry g n) o2
    | .ok t _ => .err s!"lam: bad gKey tag {t}"

def rArgKey (b : ByteArray) : Nat → Nat → RRes ArgKey
  | 0, _ => .err "lam: argKey fuel exhausted"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rGKey b fuel o with | .err e => .err e | .ok g o1 => .ok (.glob g) o1
    | .ok 1 o =>
      match rCtorKey b fuel o with
      | .err e => .err e
      | .ok c o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 =>
          match rArgKeyElems b fuel n o2 [] with
          | .err e => .err e
          | .ok args o3 => .ok (.con c args) o3
    | .ok 2 o => match rBigNat b o with | .err e => .err e | .ok n o1 => .ok (.lit n) o1
    | .ok 3 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.hole i) o1
    | .ok t _ => .err s!"lam: bad argKey tag {t}"

def rArgKeyElems (b : ByteArray) : Nat → Nat → Nat → List ArgKey → RRes (List ArgKey)
  | _, 0, off, acc => .ok acc.reverse off
  | 0, _ + 1, _, _ => .err "lam: argKey list fuel exhausted"
  | fuel + 1, n + 1, off, acc =>
    match rArgKey b fuel off with
    | .err e => .err e
    | .ok a off1 => rArgKeyElems b fuel n off1 (a :: acc)

end

/-! ## `Lam.CtorInfo` & `Lam.Known` (Shared with `FirCodec`) -/

def wLamCtorInfo (w : WBuf) (ci : CtorInfo) : WBuf :=
  wNat64 (wNat64 (wCtorKey w ci.key) ci.tag) ci.arity

def rLamCtorInfo (b : ByteArray) (fuel : Nat) (off : Nat) : RRes CtorInfo :=
  match rCtorKey b fuel off with
  | .err e => .err e
  | .ok key o1 =>
    match rNat64 b o1 with
    | .err e => .err e
    | .ok tag o2 =>
      match rNat64 b o2 with
      | .err e => .err e
      | .ok arity o3 => .ok { key, tag, arity } o3

def wLamKnown (w : WBuf) (k : Known) : WBuf :=
  let w := wOption wCtorKey w k.natZero
  let w := wOption wCtorKey w k.natSucc
  let w := wOption wCtorKey w k.boolFalse
  let w := wOption wCtorKey w k.boolTrue
  let w := wOption wCtorKey w k.listNil
  wOption wCtorKey w k.listCons

def rLamKnown (b : ByteArray) (fuel : Nat) (off : Nat) : RRes Known :=
  let rOptCK := rOption (rCtorKey · fuel ·)
  match rOptCK b off with
  | .err e => .err e
  | .ok natZero o1 =>
    match rOptCK b o1 with
    | .err e => .err e
    | .ok natSucc o2 =>
      match rOptCK b o2 with
      | .err e => .err e
      | .ok boolFalse o3 =>
        match rOptCK b o3 with
        | .err e => .err e
        | .ok boolTrue o4 =>
          match rOptCK b o4 with
          | .err e => .err e
          | .ok listNil o5 =>
            match rOptCK b o5 with
            | .err e => .err e
            | .ok listCons o6 =>
              .ok { natZero, natSucc, boolFalse, boolTrue, listNil, listCons } o6

/-! ## `Lam.Term` & `Lam.Program` Codec -/

private def modeCode : Mode → UInt8
  | .strict => 0 | .name => 1

private def modeOfCode : UInt8 → Option Mode
  | 0 => some .strict | 1 => some .name | _ => none

private def rMode (b : ByteArray) (off : Nat) : RRes Mode :=
  match rU8 b off with
  | .err e => .err e
  | .ok c o =>
    match modeOfCode c with
    | some m => .ok m o
    | none => .err s!"lam: bad mode {c}"

private def termSimpleTag : Term → UInt8
  | .box => 11
  | .trap => 12
  | _ => 0

mutual

private def wTerm (w : WBuf) (t : Term) : WBuf :=
  let st := termSimpleTag t
  if st != 0 then w.push st
  else
    match t with
    | .var i => wNat64 (w.push 0) i
    | .glob g => wNat64 (w.push 1) g
    | .lam m c b => wTerm (wBinderMode ((w.push 2).push (modeCode m)) c) b
    | .app f a m => (wTerm (wTerm (w.push 3) f) a).push (modeCode m)
    | .letE c v b => wTerm (wTerm (wLetMode (w.push 4) c) v) b
    | .con c fs => wTermElems (wNat64 (wCtorKey (w.push 5) c) fs.length) fs
    | .case s alts d =>
      let w := wTerm (w.push 6) s
      let w := wAltElems (wNat64 w alts.length) alts
      match d with
      | none => w.push 0
      | some dt => wTerm (w.push 1) dt
    | .proj c i s => wTerm (wNat64 (wCtorKey (w.push 7) c) i) s
    | .lit l => wLit (w.push 8) l
    | .prim p args => wTermElems (wNat64 (wPrim (w.push 9) p) args.length) args
    | .tick t => wTerm (w.push 10) t
    | .box | .trap => w

private def wTermElems (w : WBuf) : List Term → WBuf
  | [] => w
  | t :: ts => wTermElems (wTerm w t) ts

private def wAltElems (w : WBuf) : List Alt → WBuf
  | [] => w
  | .mk k ar body :: rest => wAltElems (wTerm (wNat64 (wCtorKey w k) ar) body) rest

end

mutual

private def rTerm (b : ByteArray) (keyFuel : Nat) : Nat → Nat → RRes Term
  | 0, _ => .err "lam: term fuel exhausted"
  | fuel + 1, off =>
    match rU8 b off with
    | .err e => .err e
    | .ok 0 o => match rNat64 b o with | .err e => .err e | .ok i o1 => .ok (.var i) o1
    | .ok 1 o => match rNat64 b o with | .err e => .err e | .ok g o1 => .ok (.glob g) o1
    | .ok 2 o =>
      match rMode b o with
      | .err e => .err e
      | .ok m o1 =>
        match rBinderMode b o1 with
        | .err e => .err e
        | .ok c o2 =>
          match rTerm b keyFuel fuel o2 with
          | .err e => .err e
          | .ok body o3 => .ok (.lam m c body) o3
    | .ok 3 o =>
      match rTerm b keyFuel fuel o with
      | .err e => .err e
      | .ok f o1 =>
        match rTerm b keyFuel fuel o1 with
        | .err e => .err e
        | .ok a o2 =>
          match rMode b o2 with
          | .err e => .err e
          | .ok m o3 => .ok (.app f a m) o3
    | .ok 4 o =>
      match rLetMode b o with
      | .err e => .err e
      | .ok c o1 =>
        match rTerm b keyFuel fuel o1 with
        | .err e => .err e
        | .ok v o2 =>
          match rTerm b keyFuel fuel o2 with
          | .err e => .err e
          | .ok body o3 => .ok (.letE c v body) o3
    | .ok 5 o =>
      match rCtorKey b keyFuel o with
      | .err e => .err e
      | .ok ck o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 =>
          match rTermElems b keyFuel fuel n o2 [] with
          | .err e => .err e
          | .ok fs o3 => .ok (.con ck fs) o3
    | .ok 6 o =>
      match rTerm b keyFuel fuel o with
      | .err e => .err e
      | .ok s o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok na o2 =>
          match rAltElems b keyFuel fuel na o2 [] with
          | .err e => .err e
          | .ok alts o3 =>
            match rU8 b o3 with
            | .err e => .err e
            | .ok 0 o4 => .ok (.case s alts none) o4
            | .ok 1 o4 =>
              match rTerm b keyFuel fuel o4 with
              | .err e => .err e
              | .ok dt o5 => .ok (.case s alts (some dt)) o5
            | .ok t _ => .err s!"lam: bad case dflt tag {t}"
    | .ok 7 o =>
      match rCtorKey b keyFuel o with
      | .err e => .err e
      | .ok ck o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok i o2 =>
          match rTerm b keyFuel fuel o2 with
          | .err e => .err e
          | .ok s o3 => .ok (.proj ck i s) o3
    | .ok 8 o => match rLit b o with | .err e => .err e | .ok l o1 => .ok (.lit l) o1
    | .ok 9 o =>
      match rPrim b o with
      | .err e => .err e
      | .ok p o1 =>
        match rNat64 b o1 with
        | .err e => .err e
        | .ok n o2 =>
          match rTermElems b keyFuel fuel n o2 [] with
          | .err e => .err e
          | .ok args o3 => .ok (.prim p args) o3
    | .ok 10 o =>
      match rTerm b keyFuel fuel o with
      | .err e => .err e
      | .ok t o1 => .ok (.tick t) o1
    | .ok 11 o => .ok .box o
    | .ok 12 o => .ok .trap o
    | .ok t _ => .err s!"lam: bad term tag {t}"

private def rTermElems (b : ByteArray) (keyFuel : Nat) :
    Nat → Nat → Nat → List Term → RRes (List Term)
  | _, 0, off, acc => .ok acc.reverse off
  | 0, _ + 1, _, _ => .err "lam: term list fuel exhausted"
  | fuel + 1, n + 1, off, acc =>
    match rTerm b keyFuel fuel off with
    | .err e => .err e
    | .ok t off1 => rTermElems b keyFuel fuel n off1 (t :: acc)

private def rAltElems (b : ByteArray) (keyFuel : Nat) :
    Nat → Nat → Nat → List Alt → RRes (List Alt)
  | _, 0, off, acc => .ok acc.reverse off
  | 0, _ + 1, _, _ => .err "lam: alt list fuel exhausted"
  | fuel + 1, n + 1, off, acc =>
    match rCtorKey b keyFuel off with
    | .err e => .err e
    | .ok ck o1 =>
      match rNat64 b o1 with
      | .err e => .err e
      | .ok ar o2 =>
        match rTerm b keyFuel fuel o2 with
        | .err e => .err e
        | .ok body o3 => rAltElems b keyFuel fuel n o3 (.mk ck ar body :: acc)

end

private def wGlobalPair (w : WBuf) (p : GlobalId × Global) : WBuf :=
  let w := wNat64 w p.1
  let w := wGKey w p.2.key
  let w := wTerm w p.2.body
  wResultMode w p.2.result

private def rGlobalPair (b : ByteArray) (keyFuel termFuel : Nat) (off : Nat) :
    RRes (GlobalId × Global) :=
  match rNat64 b off with
  | .err e => .err e
  | .ok g o1 =>
    match rGKey b keyFuel o1 with
    | .err e => .err e
    | .ok key o2 =>
      match rTerm b keyFuel termFuel o2 with
      | .err e => .err e
      | .ok body o3 =>
        match rResultMode b o3 with
        | .err e => .err e
        | .ok result o4 => .ok (g, { key, body, result }) o4

private def wDiag (w : WBuf) (d : Option Prim × String) : WBuf :=
  wString (wOption wPrim w d.1) d.2

private def rDiag (b : ByteArray) (off : Nat) : RRes (Option Prim × String) :=
  match rOption rPrim b off with
  | .err e => .err e
  | .ok op? o1 =>
    match rString b o1 with
    | .err e => .err e
    | .ok msg o2 => .ok (op?, msg) o2

def encodeFrontOut (o : FrontOut) : ByteArray :=
  let w := wEmpty 65536
  let w := wU8 w o.cmd
  let w := wU8 w o.flags
  let w := wBytes w o.packTail
  let w := wBytes w o.rootAddr
  let w := wNat64 w o.reachedCount
  let w := wList wString w o.names
  let w := wNat64 w o.nUser
  let w := wList wNat64 w o.decl
  let w := wList wPrim w o.natEntries
  let w := wList wDiag w o.natDiags
  let w := wList wGlobalPair w o.lam.globalList
  let w := wNat64 w o.lam.size
  let w := wList wNat64 w o.lam.roots
  let w := wList wLamCtorInfo w o.lam.ctors
  wLamKnown w o.lam.known

def decodeFrontOut (b : ByteArray) : Except String FrontOut :=
  let keyFuel := 256
  let termFuel := b.size + 64
  match rU8 b 0 with
  | .err e => .error e
  | .ok cmd o1 =>
    match rU8 b o1 with
    | .err e => .error e
    | .ok flags o2 =>
      match rBytes b o2 with
      | .err e => .error e
      | .ok packTail o3 =>
        match rBytes b o3 with
        | .err e => .error e
        | .ok rootAddr o4 =>
          match rNat64 b o4 with
          | .err e => .error e
          | .ok reachedCount o5 =>
            match rList rString b o5 with
            | .err e => .error e
            | .ok names o6 =>
              match rNat64 b o6 with
              | .err e => .error e
              | .ok nUser o7 =>
                match rList rNat64 b o7 with
                | .err e => .error e
                | .ok decl o8 =>
                  match rList rPrim b o8 with
                  | .err e => .error e
                  | .ok natEntries o9 =>
                    match rList rDiag b o9 with
                    | .err e => .error e
                    | .ok natDiags o10 =>
                      match rList (rGlobalPair · keyFuel termFuel ·) b o10 with
                      | .err e => .error e
                      | .ok gs o11 =>
                        match rNat64 b o11 with
                        | .err e => .error e
                        | .ok size o12 =>
                          match rList rNat64 b o12 with
                          | .err e => .error e
                          | .ok roots o13 =>
                            match rList (rLamCtorInfo · keyFuel ·) b o13 with
                            | .err e => .error e
                            | .ok ctors o14 =>
                              match rLamKnown b keyFuel o14 with
                              | .err e => .error e
                              | .ok known o15 =>
                                if o15 != b.size then
                                  .error s!"lam: trailing bytes ({b.size - o15})"
                                else
                                  let lam : IxCC.Lam.Program :=
                                    { globals := IxCC.Src.NatMap.ofList gs, size, roots, ctors, known }
                                  .ok { cmd, flags, packTail, rootAddr, reachedCount, names,
                                        nUser, decl, natEntries, natDiags, lam }

end IxCC.Bootstrap.SelfHost.LamCodec
