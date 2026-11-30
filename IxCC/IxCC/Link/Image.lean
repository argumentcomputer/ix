import IxCC.Fir.Syntax
import IxCC.Ixon.Hash

/-! # A unit's `Fir` image and its canonical bytes (`IxCC.Link.Image`)

Design note: `plans/ONE-PIPELINE.md`, section 4.4. A pre-verified unit is a `Fir` program with the
table of its entries (which function implements the slow path of which primitive). Its
**canonical bytes** (`Image.bytes`) are a tagged, length-prefixed, prefix-free encoding of exactly
the data `Fir`'s semantics and the back half read: every function in id order with its key,
parameters, body, modes and name bounds; the size; the exports; Lam's constructor table; the
pinned constructors; the entry table. Naturals are unsigned LEB128 (minimal), so a `Nat` literal of
any size has one spelling. The **digest** is pure BLAKE3 of those bytes (`Ixon.Address.blake3`, which
is `Blake3.Pure.hash`; `IxCC/AGENTS.md`).

The image pins the `Fir` program only. Under decision D5(a) the back half (shape inference and
checking, ownership production and checking) runs over the linked program at every compile, and
what a certificate claims is checked there; the one thing that must be pinned is the program the
hypotheses `NatLib.Spec` and `NatLib.TotalBig` are about. Per-unit shape and ownership certificates
(decision D5(b)) would be appended as further sections under a new format tag.

The decoder, and the round trip that makes the encoding canonical as a theorem
(`de (bytes i) = i` and every accepted byte string is `bytes` of its value), are the next step;
until then `Image.bytes` is used in one direction only: to compute the digest a unit's identity pins.
-/

set_option autoImplicit false

namespace IxCC.Link.Image

open IxCC.Ixon (PutM putU8 putBytes runPut Address)
open IxCC.Key (CtorKey GKey ArgKey)

/-- The format tag the canonical bytes start with. -/
def formatTag : String := "ixcc/nat-unit/1"

/-! ## Primitive encoders -/

/-- Unsigned LEB128, minimal. -/
def putNat (n : Nat) : PutM Unit :=
  if h : n < 128 then putU8 n.toUInt8
  else do
    putU8 (n % 128 + 128).toUInt8
    putNat (n / 128)
termination_by n
decreasing_by omega

def putBool (b : Bool) : PutM Unit := putU8 (if b then 1 else 0)

def putString (s : String) : PutM Unit := do
  let b := s.toUTF8
  putNat b.size
  putBytes b

def putList {α : Type} (f : α → PutM Unit) (xs : List α) : PutM Unit := do
  putNat xs.length
  xs.forM f

def putOption {α : Type} (f : α → PutM Unit) : Option α → PutM Unit
  | none => putU8 0
  | some a => do putU8 1; f a

def putProfile (p : Src.Profile) : PutM Unit := putList putBool p

/-! ## Keys -/

def widthCode : Src.Width → Nat
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3

def wordOpCode : Src.WordOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .land => 5 | .lor => 6
  | .xor => 7 | .shiftLeft => 8 | .shiftRight => 9 | .complement => 10 | .neg => 11
  | .decEq => 12 | .decLt => 13 | .decLe => 14 | .ofNat => 15 | .toNat => 16
  | .convert _ => 17
  | .clz64 => 18 | .mulWideLo => 19 | .mulWideHi => 20 | .divWideQ => 21 | .divWideR => 22
  | .addCarryLo => 23 | .addCarryOut => 24 | .subBorrowLo => 25 | .subBorrowOut => 26

def putWordOp (op : Src.WordOp) : PutM Unit := do
  putNat (wordOpCode op)
  match op with
  | .convert w => putNat (widthCode w)
  | _ => pure ()

def primOpCode : Src.PrimOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .pow => 5 | .gcd => 6
  | .beq => 7 | .ble => 8 | .land => 9 | .lor => 10 | .xor => 11 | .shiftLeft => 12
  | .shiftRight => 13 | .pred => 14

def putHead : Src.Head → PutM Unit
  | .ctor c => do putNat 0; putNat c
  | .quotMk c => do putNat 1; putNat c
  | .quotLift c => do putNat 2; putNat c
  | .recr r => do putNat 3; putNat r
  | .cases c => do putNat 4; putNat c
  | .prim op => do putNat 5; putNat (primOpCode op)
  | .word w op => do putNat 6; putNat (widthCode w); putWordOp op

mutual

def putCtorKey : CtorKey → PutM Unit
  | .src c => do putNat 0; putNat c
  | .clo g n => do putNat 1; putGKey g; putNat n
  | .arr => putNat 2
  termination_by structural k => k

def putGKey : GKey → PutM Unit
  | .const c p => do putNat 0; putNat c; putProfile p
  | .byName c p => do putNat 1; putNat c; putProfile p
  | .recStar r p => do putNat 2; putNat r; putProfile p
  | .wrapper h p => do putNat 3; putHead h; putProfile p
  | .spec g args => do putNat 4; putGKey g; putArgKeys args
  | .worker g keep => do putNat 5; putGKey g; putList putBool keep
  | .lam g path => do putNat 6; putGKey g; putList putNat path
  | .dispatch n => do putNat 7; putNat n
  | .entry g n => do putNat 8; putGKey g; putNat n
  termination_by structural k => k

def putArgKey : ArgKey → PutM Unit
  | .glob g => do putNat 0; putGKey g
  | .con c args => do putNat 1; putCtorKey c; putArgKeys args
  | .lit n => do putNat 2; putNat n
  | .hole i => do putNat 3; putNat i
  termination_by structural k => k

def putArgKeys : List ArgKey → PutM Unit
  | [] => putNat 0
  | a :: as => do putNat 1; putArgKey a; putArgKeys as
  termination_by structural ks => ks

end

/-! ## `Lam` and `Fir` -/

def arrOpCode : Src.ArrOp → Nat
  | .empty => 0 | .replicate => 1 | .size => 2 | .get => 3 | .set => 4 | .push => 5
  | .pop => 6 | .append => 7 | .extract => 8 | .copySlice => 9 | .ofList => 10 | .toList => 11

def putPrim : Lam.Prim → PutM Unit
  | .natAdd => putNat 0 | .natSub => putNat 1 | .natMul => putNat 2 | .natDiv => putNat 3
  | .natMod => putNat 4 | .natPow => putNat 5 | .natGcd => putNat 6 | .natBeq => putNat 7
  | .natBle => putNat 8 | .natLand => putNat 9 | .natLor => putNat 10 | .natXor => putNat 11
  | .natShl => putNat 12 | .natShr => putNat 13 | .natPred => putNat 14 | .natBlt => putNat 15
  | .word w op => do putNat 16; putNat (widthCode w); putWordOp op
  | .arr op => do putNat 17; putNat (arrOpCode op)

def putLit : Lam.Lit → PutM Unit
  | .nat n => do putNat 0; putNat n
  | .str s => do putNat 1; putString s

def putKind : Own.Kind → PutM Unit
  | .shared => putNat 0
  | .unique dup => do putNat 1; putBool dup
  | .region => putNat 2

def putRep : Fir.Rep → PutM Unit
  | .obj => putNat 0 | .tobj => putNat 1 | .word => putNat 2 | .erased => putNat 3

def putCtorInfo (c : Fir.CtorInfo) : PutM Unit := do
  putCtorKey c.key
  putNat c.tag
  putNat c.nobj
  putNat c.nscalar
  putList putKind c.fieldKinds

def putArg : Fir.Arg → PutM Unit
  | .var x => do putNat 0; putNat x
  | .lit l => do putNat 1; putLit l
  | .erased => putNat 2

def putRhs : Fir.Rhs → PutM Unit
  | .arg a => do putNat 0; putArg a
  | .ctor c as => do putNat 1; putCtorInfo c; putList putArg as
  | .proj x c i => do putNat 2; putNat x; putCtorKey c; putNat i
  | .prim op as => do putNat 3; putPrim op; putList putArg as
  | .call f as => do putNat 4; putNat f; putList putArg as

mutual

def putCode : Fir.Code → PutM Unit
  | .bind x r k => do putNat 0; putNat x; putRhs r; putCode k
  | .jp j ps r b k => do putNat 1; putNat j; putList putNat ps; putBool r; putCode b; putCode k
  | .jmp j as => do putNat 2; putNat j; putList putArg as
  | .case x alts d => do putNat 3; putNat x; putAlts alts; putOptCode d
  | .ret a => do putNat 4; putArg a
  | .tcall f as => do putNat 5; putNat f; putList putArg as
  | .trap => putNat 6

def putAlts : List Fir.Alt → PutM Unit
  | [] => putNat 0
  | .mk key b :: rest => do putNat 1; putCtorKey key; putCode b; putAlts rest

def putOptCode : Option Fir.Code → PutM Unit
  | none => putNat 0
  | some c => do putNat 1; putCode c

end

def putFun (fd : Fir.Fun) : PutM Unit := do
  putGKey fd.key
  putList (fun (p : Fir.Var × Fir.Rep) => do putNat p.1; putRep p.2) fd.params
  putCode fd.body
  putNat fd.result.toCode.toNat
  putList (fun (m : Ixon.V3.BinderMode) => putNat m.toCode.toNat) fd.contracts
  putList (fun (p : Fir.Var × Ixon.V3.LetMode) => do putNat p.1; putNat p.2.toCode.toNat) fd.letContracts
  putNat fd.vars
  putNat fd.joins

def putLamCtorInfo (c : Lam.CtorInfo) : PutM Unit := do
  putCtorKey c.key
  putNat c.tag
  putNat c.arity

def putKnown (K : Lam.Known) : PutM Unit := do
  putOption putCtorKey K.natZero
  putOption putCtorKey K.natSucc
  putOption putCtorKey K.boolFalse
  putOption putCtorKey K.boolTrue

/-- A program: its size, then every function in id order (`funList`), the exports, the
constructor table and the pinned constructors. -/
def putProgram (P : Fir.Program) : PutM Unit := do
  putNat P.size
  putList (fun (p : Fir.FunId × Fir.Fun) => do putNat p.1; putFun p.2) P.funList
  putList putNat P.exports
  putList putLamCtorInfo P.ctors
  putKnown P.known

end IxCC.Link.Image

namespace IxCC.Link

open IxCC.Link.Image

/-- **A unit's `Fir` image**: the program and the table of its entries (`(op, f)`: function `f`
of `prog` is the slow path of primitive `op`). -/
structure UnitImage where
  prog : Fir.Program
  entries : List (Lam.Prim × Fir.FunId)

namespace UnitImage

/-- The function implementing primitive `op`, if the image has one. -/
def entry (u : UnitImage) (op : Lam.Prim) : Option Fir.FunId := u.entries.lookup op

/-- **The canonical bytes** of an image. -/
def bytes (u : UnitImage) : ByteArray :=
  Ixon.runPut do
    putString formatTag
    putProgram u.prog
    putList (fun (p : Lam.Prim × Fir.FunId) => do putPrim p.1; putNat p.2) u.entries

/-- **The digest** of an image: pure BLAKE3 of its canonical bytes. -/
def digest (u : UnitImage) : Ixon.Address := Ixon.Address.blake3 u.bytes

end UnitImage

end IxCC.Link
