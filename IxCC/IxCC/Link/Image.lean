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
  | .toLimbs => 12 | .ofLimbs => 13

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

/-! ## Strict decoder

The inverse of the encoders above, used to read an image back (`UnitImage.decode`). Every reader
recursing into a nested value takes a fuel bounded by the input's size (each nested value consumes at
least one byte), so all of them are structurally recursive. `UnitImage.decode` re-encodes what it read
and refuses unless the bytes are identical, so only canonical bytes are accepted. -/

open IxCC.Ixon (GetM getU8 getBytes)

def getNatAux : Nat → Nat → Nat → GetM Nat
  | 0, _, _ => throw "nat-unit: natural too long"
  | fuel + 1, shift, acc => do
    let b ← getU8
    let v := acc + (b.toNat % 128) * 2 ^ shift
    if b.toNat < 128 then
      if b.toNat == 0 && shift > 0 then throw "nat-unit: non-minimal natural" else pure v
    else getNatAux fuel (shift + 7) v

def getNat : GetM Nat := do
  let st ← get
  getNatAux (st.bytes.size - st.idx + 1) 0 0

def getBool : GetM Bool := do
  match (← getU8).toNat with
  | 0 => pure false
  | 1 => pure true
  | t => throw s!"nat-unit: bad Bool {t}"

def getString : GetM String := do
  let n ← getNat
  let b ← getBytes n
  match String.fromUTF8? b with
  | some s => pure s
  | none => throw "nat-unit: bad UTF-8"

def getListN {α : Type} (g : GetM α) : Nat → GetM (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← g
    let xs ← getListN g n
    pure (x :: xs)

def getList {α : Type} (g : GetM α) : GetM (List α) := do
  getListN g (← getNat)

def getOption {α : Type} (g : GetM α) : GetM (Option α) := do
  match (← getU8).toNat with
  | 0 => pure none
  | 1 => some <$> g
  | t => throw s!"nat-unit: bad Option {t}"

def widthOfCode : Nat → GetM Src.Width
  | 0 => pure .w8 | 1 => pure .w16 | 2 => pure .w32 | 3 => pure .w64
  | t => throw s!"nat-unit: bad width {t}"

def getWordOp : GetM Src.WordOp := do
  match ← getNat with
  | 0 => pure .add | 1 => pure .sub | 2 => pure .mul | 3 => pure .div | 4 => pure .mod
  | 5 => pure .land | 6 => pure .lor | 7 => pure .xor | 8 => pure .shiftLeft
  | 9 => pure .shiftRight | 10 => pure .complement | 11 => pure .neg | 12 => pure .decEq
  | 13 => pure .decLt | 14 => pure .decLe | 15 => pure .ofNat | 16 => pure .toNat
  | 17 => return .convert (← widthOfCode (← getNat))
  | 18 => pure .clz64 | 19 => pure .mulWideLo | 20 => pure .mulWideHi | 21 => pure .divWideQ
  | 22 => pure .divWideR | 23 => pure .addCarryLo | 24 => pure .addCarryOut
  | 25 => pure .subBorrowLo | 26 => pure .subBorrowOut
  | t => throw s!"nat-unit: bad word operation {t}"

def primOpOfCode : Nat → GetM Src.PrimOp
  | 0 => pure .add | 1 => pure .sub | 2 => pure .mul | 3 => pure .div | 4 => pure .mod
  | 5 => pure .pow | 6 => pure .gcd | 7 => pure .beq | 8 => pure .ble | 9 => pure .land
  | 10 => pure .lor | 11 => pure .xor | 12 => pure .shiftLeft | 13 => pure .shiftRight
  | 14 => pure .pred
  | t => throw s!"nat-unit: bad primitive operation {t}"

def getHead : GetM Src.Head := do
  match ← getNat with
  | 0 => return .ctor (← getNat)
  | 1 => return .quotMk (← getNat)
  | 2 => return .quotLift (← getNat)
  | 3 => return .recr (← getNat)
  | 4 => return .cases (← getNat)
  | 5 => return .prim (← primOpOfCode (← getNat))
  | 6 => do
    let w ← widthOfCode (← getNat)
    return .word w (← getWordOp)
  | t => throw s!"nat-unit: bad head {t}"

def getProfile : GetM Src.Profile := getList getBool

mutual

def getCtorKey : Nat → GetM CtorKey
  | 0 => throw "nat-unit: key too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => return .src (← getNat)
    | 1 => do
      let g ← getGKey f
      return .clo g (← getNat)
    | 2 => pure .arr
    | t => throw s!"nat-unit: bad constructor key {t}"

def getGKey : Nat → GetM GKey
  | 0 => throw "nat-unit: key too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => do let c ← getNat; return .const c (← getProfile)
    | 1 => do let c ← getNat; return .byName c (← getProfile)
    | 2 => do let c ← getNat; return .recStar c (← getProfile)
    | 3 => do let h ← getHead; return .wrapper h (← getProfile)
    | 4 => do let g ← getGKey f; return .spec g (← getArgKeys f)
    | 5 => do let g ← getGKey f; return .worker g (← getList getBool)
    | 6 => do let g ← getGKey f; return .lam g (← getList getNat)
    | 7 => return .dispatch (← getNat)
    | 8 => do let g ← getGKey f; return .entry g (← getNat)
    | t => throw s!"nat-unit: bad global key {t}"

def getArgKey : Nat → GetM ArgKey
  | 0 => throw "nat-unit: key too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => return .glob (← getGKey f)
    | 1 => do let c ← getCtorKey f; return .con c (← getArgKeys f)
    | 2 => return .lit (← getNat)
    | 3 => return .hole (← getNat)
    | t => throw s!"nat-unit: bad argument key {t}"

def getArgKeys : Nat → GetM (List ArgKey)
  | 0 => throw "nat-unit: key too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => pure []
    | 1 => do let a ← getArgKey f; return a :: (← getArgKeys f)
    | t => throw s!"nat-unit: bad argument key list {t}"

end

def getPrim : GetM Lam.Prim := do
  match ← getNat with
  | 0 => pure .natAdd | 1 => pure .natSub | 2 => pure .natMul | 3 => pure .natDiv
  | 4 => pure .natMod | 5 => pure .natPow | 6 => pure .natGcd | 7 => pure .natBeq
  | 8 => pure .natBle | 9 => pure .natLand | 10 => pure .natLor | 11 => pure .natXor
  | 12 => pure .natShl | 13 => pure .natShr | 14 => pure .natPred | 15 => pure .natBlt
  | 16 => do
    let w ← widthOfCode (← getNat)
    return .word w (← getWordOp)
  | 17 => do
    let arrOps : List Src.ArrOp := [.empty, .replicate, .size, .get, .set, .push, .pop, .append,
      .extract, .copySlice, .ofList, .toList, .toLimbs, .ofLimbs]
    match arrOps[← getNat]? with
    | some op => pure (.arr op)
    | none => throw "nat-unit: bad array operation"
  | t => throw s!"nat-unit: bad primitive {t}"

def getLit : GetM Lam.Lit := do
  match ← getNat with
  | 0 => return .nat (← getNat)
  | 1 => return .str (← getString)
  | t => throw s!"nat-unit: bad literal {t}"

def getKind : GetM Own.Kind := do
  match ← getNat with
  | 0 => pure .shared
  | 1 => return .unique (← getBool)
  | 2 => pure .region
  | t => throw s!"nat-unit: bad kind {t}"

def getRep : GetM Fir.Rep := do
  match ← getNat with
  | 0 => pure .obj | 1 => pure .tobj | 2 => pure .word | 3 => pure .erased
  | t => throw s!"nat-unit: bad representation {t}"

def getCtorInfo (fuel : Nat) : GetM Fir.CtorInfo := do
  let key ← getCtorKey fuel
  let tag ← getNat
  let nobj ← getNat
  let nscalar ← getNat
  let fieldKinds ← getList getKind
  return { key, tag, nobj, nscalar, fieldKinds }

def getArg : GetM Fir.Arg := do
  match ← getNat with
  | 0 => return .var (← getNat)
  | 1 => return .lit (← getLit)
  | 2 => pure .erased
  | t => throw s!"nat-unit: bad argument {t}"

def getRhs (fuel : Nat) : GetM Fir.Rhs := do
  match ← getNat with
  | 0 => return .arg (← getArg)
  | 1 => do let c ← getCtorInfo fuel; return .ctor c (← getList getArg)
  | 2 => do let x ← getNat; let c ← getCtorKey fuel; return .proj x c (← getNat)
  | 3 => do let op ← getPrim; return .prim op (← getList getArg)
  | 4 => do let f ← getNat; return .call f (← getList getArg)
  | t => throw s!"nat-unit: bad right-hand side {t}"

mutual

def getCode : Nat → GetM Fir.Code
  | 0 => throw "nat-unit: code too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => do let x ← getNat; let r ← getRhs f; return .bind x r (← getCode f)
    | 1 => do
      let j ← getNat
      let ps ← getList getNat
      let r ← getBool
      let b ← getCode f
      return .jp j ps r b (← getCode f)
    | 2 => do let j ← getNat; return .jmp j (← getList getArg)
    | 3 => do let x ← getNat; let alts ← getAlts f; return .case x alts (← getOptCode f)
    | 4 => return .ret (← getArg)
    | 5 => do let g ← getNat; return .tcall g (← getList getArg)
    | 6 => pure .trap
    | t => throw s!"nat-unit: bad code {t}"

def getAlts : Nat → GetM (List Fir.Alt)
  | 0 => throw "nat-unit: code too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => pure []
    | 1 => do
      let key ← getCtorKey f
      let b ← getCode f
      return .mk key b :: (← getAlts f)
    | t => throw s!"nat-unit: bad alternatives {t}"

def getOptCode : Nat → GetM (Option Fir.Code)
  | 0 => throw "nat-unit: code too deep"
  | f + 1 => do
    match ← getNat with
    | 0 => pure none
    | 1 => return some (← getCode f)
    | t => throw s!"nat-unit: bad default {t}"

end

def getMode {α : Type} (ofCode? : UInt8 → Option α) (what : String) : GetM α := do
  let n ← getNat
  match (if n < 256 then ofCode? n.toUInt8 else none) with
  | some m => pure m
  | none => throw s!"nat-unit: bad {what} {n}"

def getFun (fuel : Nat) : GetM Fir.Fun := do
  let key ← getGKey fuel
  let params ← getList do let x ← getNat; return (x, ← getRep)
  let body ← getCode fuel
  let result ← getMode _root_.Ixon.ResultMode.ofCode? "result mode"
  let contracts ← getList (getMode _root_.Ixon.BinderMode.ofCode? "binder mode")
  let letContracts ← getList do
    let x ← getNat
    return (x, ← getMode _root_.Ixon.LetMode.ofCode? "let mode")
  let vars ← getNat
  let joins ← getNat
  return { key, params, body, result, contracts, letContracts, vars, joins }

def getLamCtorInfo (fuel : Nat) : GetM Lam.CtorInfo := do
  let key ← getCtorKey fuel
  let tag ← getNat
  return { key, tag, arity := ← getNat }

def getKnown (fuel : Nat) : GetM Lam.Known := do
  let natZero ← getOption (getCtorKey fuel)
  let natSucc ← getOption (getCtorKey fuel)
  let boolFalse ← getOption (getCtorKey fuel)
  let boolTrue ← getOption (getCtorKey fuel)
  return { natZero, natSucc, boolFalse, boolTrue }

def getProgram (fuel : Nat) : GetM Fir.Program := do
  let size ← getNat
  let funs ← getList do let f ← getNat; return (f, ← getFun fuel)
  let exports ← getList getNat
  let ctors ← getList (getLamCtorInfo fuel)
  let known ← getKnown fuel
  return { funs := Src.NatMap.ofList funs, size, exports, ctors, known }

/-- An image's parts, read back from `fuel`-bounded input. -/
def getImageParts (fuel : Nat) : GetM (Fir.Program × List (Lam.Prim × Fir.FunId)) := do
  let tag ← getString
  unless tag == formatTag do throw s!"nat-unit: format {tag}, expected {formatTag}"
  let prog ← getProgram fuel
  let entries ← getList do let op ← getPrim; return (op, ← getNat)
  return (prog, entries)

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

/-- **Strict decoding**: the bytes are read back (`Image.getImage`, full consumption) and must be
exactly the canonical bytes of what they decode to; anything else is refused. -/
def decode (b : ByteArray) : Except String UnitImage := do
  let (prog, entries) ← Ixon.runGet (Image.getImageParts b.size) b
  let u : UnitImage := { prog, entries }
  unless u.bytes.data == b.data do throw "nat-unit: the bytes are not the canonical bytes of their image"
  return u

end UnitImage

end IxCC.Link
