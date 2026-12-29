import IxCC.Lir.Opt.Trace

/-!
# Binary codec of optimisation traces (`Lir.Opt.TraceCodec`)

The bytes of a `Lir.Opt.Trace`. The checker decodes them and replays the decoded trace with
`replayTrace`, so soundness never depends on the encoder: bytes that decode to some other trace are
checked as that trace.

Layout: the format tag `formatTag` (its length, then its bytes), then the steps. A natural is
unsigned LEB128 in its shortest form; an integer is a zigzag natural; a machine word is a natural
below `2^64`; a list is its length, then its elements; an `Array Bool` is its length, then its bits
packed eight per byte (least significant first, unused high bits zero); a constructor is a tag byte,
then its fields in declaration order.

The decoder is total and does no search. It reads through a byte array and a position, every read
is bounds-checked, and it refuses: a natural with a redundant trailing zero byte, an unknown tag, a
list whose length exceeds the bytes left (every element takes at least one byte), nonzero padding
bits, a `SymExpr` nested deeper than `maxSymExprDepth`, and trailing bytes. Recursion is structural
on the list length, on the depth bound, or on a fuel equal to the bytes left.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt.TraceCodec

open IxCC.Lir (VReg Label Word Width Ext Base Addr Arg Cond BinOp Ovf LimbOp Rhs Stmt Edge Term
  Block)

/-- The format tag that opens every encoded trace. -/
def formatTag : String := "ixcc/lir-opt-trace/bin/2"

/-- Maximum nesting depth of a decoded `SymExpr`. -/
def maxSymExprDepth : Nat := 256

/-- Maximum LEB128 byte length accepted by `getNat` (`10` bytes = `70` bits, covering every
`UInt64`, index, size, and zigzag `Int32` while preventing `128^N` bignum OOM on crafted
`0x80` byte streams). -/
def maxNatBytes : Nat := 10

/-- Exclusive upper bound on naturals accepted by `getNat` (`128 ^ 10 = 2 ^ 70`). -/
def natBound : Nat := 128 ^ maxNatBytes

/-- Maximum LEB128 byte length accepted by `getNatBig` / `getNatF` (`512` bytes = `3584` bits),
supporting large arbitrary-precision `Nat` literals (e.g., `Anf.Lit.nat`) while preventing
unbounded `128^N` bignum OOM on hostile inputs. -/
def maxBigNatBytes : Nat := 512

/-- Exclusive upper bound on big naturals accepted by `getNatBig` (`128 ^ 512`). -/
def bigNatBound : Nat := 128 ^ maxBigNatBytes

/-- Whether `n` fits within `getNat`'s LEB128 byte cap (`< 128 ^ maxNatBytes`). -/
def natFits (n : Nat) : Bool := decide (n < natBound)

/-- Whether `n` fits within `getNatBig`'s LEB128 byte cap (`< 128 ^ maxBigNatBytes`). -/
def bigNatFits (n : Nat) : Bool := decide (n < bigNatBound)

/-- Whether zigzag-encoded `i` fits within `getNat`'s LEB128 byte cap. -/
def intFits (i : Int) : Bool :=
  natFits (if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1)

def optFits {α : Type} (p : α → Bool) : Option α → Bool
  | none => true
  | some a => p a

def listFits {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  natFits xs.length && xs.all p

def baseFits : Base → Bool
  | .v x => natFits x
  | .ctx => true

def addrFits (m : Addr) : Bool :=
  optFits baseFits m.base && optFits (fun p => natFits p.1) m.index && intFits m.disp

def argFits : Arg → Bool
  | .v x => natFits x
  | .imm _ => true

def limbOpFits : LimbOp → Bool
  | .mulWide64 a b => argFits a && argFits b
  | .divWide64 hi lo d => argFits hi && argFits lo && argFits d
  | .addCarry64 a b c => argFits a && argFits b && argFits c
  | .subBorrow64 a b c => argFits a && argFits b && argFits c
  | .mulAddCarry64 a b acc carry => argFits a && argFits b && argFits acc && argFits carry

def rhsFits : Rhs → Bool
  | .arg a => argFits a
  | .bin _ _ a b => argFits a && argFits b
  | .load _ _ m => addrFits m
  | .addr m => addrFits m
  | .select _ _ a b t f => argFits a && argFits b && argFits t && argFits f
  | .test _ _ a b => argFits a && argFits b
  | .bsr64 a => argFits a

def stmtFits : Stmt → Bool
  | .assign x r => natFits x && rhsFits r
  | .limb r1 r2 op => natFits r1 && natFits r2 && limbOpFits op
  | .store _ m a => addrFits m && argFits a
  | .call rs f as => listFits natFits rs && natFits f && listFits argFits as

def edgeFits (e : Edge) : Bool :=
  natFits e.target && listFits argFits e.args

def termFits : Term → Bool
  | .jump e => edgeFits e
  | .br _ _ a b t f => argFits a && argFits b && edgeFits t && edgeFits f
  | .brOvf _ x a b ok ovf => natFits x && argFits a && argFits b && edgeFits ok && edgeFits ovf
  | .ret as => listFits argFits as
  | .tail f as => natFits f && listFits argFits as
  | .fail _ | .trap => true

def blockFits (b : Block) : Bool :=
  listFits natFits b.params && listFits stmtFits b.body.toList && termFits b.term

/-! ## Encoding -/

/-- An encoder appends to the output. -/
abbrev Put := ByteArray → ByteArray

def putByte (b : UInt8) : Put := fun out => out.push b

def putNat (n : Nat) : Put := fun out =>
  if h : n < 128 then out.push n.toUInt8 else putNat (n / 128) (out.push (n % 128 + 128).toUInt8)
termination_by n
decreasing_by omega

def putInt (i : Int) : Put :=
  putNat (if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1)

def putWord (w : Word) : Put := putNat w.toNat

def putBool (b : Bool) : Put := putByte (if b then 1 else 0)

def putSeq {α : Type} (f : α → Put) : List α → Put
  | [], out => out
  | a :: as, out => putSeq f as (f a out)

def putList {α : Type} (f : α → Put) (xs : List α) : Put := fun out =>
  putSeq f xs (putNat xs.length out)

def putOption {α : Type} (f : α → Put) : Option α → Put
  | none => putByte 0
  | some a => fun out => f a (putByte 1 out)

def putPair {α β : Type} (f : α → Put) (g : β → Put) (p : α × β) : Put := fun out =>
  g p.2 (f p.1 out)

/-- Eight bits per byte, least significant first, from position `i` on. -/
def putBitsFrom (bs : Array Bool) : Nat → Nat → Put
  | 0, _, out => out
  | n + 1, i, out =>
    let byte := (List.range 8).foldl
      (fun acc k => if bs.getD (i + k) false then acc ||| ((1 : UInt8) <<< k.toUInt8) else acc)
      (0 : UInt8)
    putBitsFrom bs n (i + 8) (out.push byte)

def putBits (bs : Array Bool) : Put := fun out =>
  putBitsFrom bs ((bs.size + 7) / 8) 0 (putNat bs.size out)

def putWidth : Width → Put
  | .w8 => putByte 0 | .w16 => putByte 1 | .w32 => putByte 2 | .w64 => putByte 3

def putExt : Ext → Put
  | .zero => putByte 0 | .sign => putByte 1

def putScale : X86.Scale → Put
  | .one => putByte 0 | .two => putByte 1 | .four => putByte 2 | .eight => putByte 3

def putBase : Base → Put
  | .v x => fun out => putNat x (putByte 0 out)
  | .ctx => putByte 1

def putAddr (m : Addr) : Put := fun out =>
  putInt m.disp (putOption (putPair putNat putScale) m.index (putOption putBase m.base out))

def putArg : Arg → Put
  | .v x => fun out => putNat x (putByte 0 out)
  | .imm w => fun out => putWord w (putByte 1 out)

def condTag : Cond → UInt8
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4 | .uge => 5
  | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9 | .tz => 10 | .tnz => 11

def putCond (c : Cond) : Put := putByte (condTag c)

def binOpTag : BinOp → UInt8
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .mul => 5 | .shl => 6
  | .shr => 7 | .sar => 8 | .rol => 9 | .ror => 10 | .udiv => 11 | .urem => 12

def putBinOp (o : BinOp) : Put := putByte (binOpTag o)

def putOvf : Ovf → Put
  | .addC => putByte 0 | .subB => putByte 1 | .mulOvf => putByte 2

def putArgs (as : List Arg) : Put := putSeq putArg as

def putLimbOp : LimbOp → Put
  | .mulWide64 a b => fun out => putArgs [a, b] (putByte 0 out)
  | .divWide64 hi lo d => fun out => putArgs [hi, lo, d] (putByte 1 out)
  | .addCarry64 a b c => fun out => putArgs [a, b, c] (putByte 2 out)
  | .subBorrow64 a b c => fun out => putArgs [a, b, c] (putByte 3 out)
  | .mulAddCarry64 a b acc carry => fun out => putArgs [a, b, acc, carry] (putByte 4 out)

def putRhs : Rhs → Put
  | .arg a => fun out => putArg a (putByte 0 out)
  | .bin o w a b => fun out => putArgs [a, b] (putWidth w (putBinOp o (putByte 1 out)))
  | .load w e m => fun out => putAddr m (putExt e (putWidth w (putByte 2 out)))
  | .addr m => fun out => putAddr m (putByte 3 out)
  | .select c w a b t f => fun out => putArgs [a, b, t, f] (putWidth w (putCond c (putByte 4 out)))
  | .test c w a b => fun out => putArgs [a, b] (putWidth w (putCond c (putByte 5 out)))
  | .bsr64 a => fun out => putArg a (putByte 6 out)

def putStmt : Stmt → Put
  | .assign x r => fun out => putRhs r (putNat x (putByte 0 out))
  | .limb r1 r2 op => fun out => putLimbOp op (putNat r2 (putNat r1 (putByte 1 out)))
  | .store w m a => fun out => putArg a (putAddr m (putWidth w (putByte 2 out)))
  | .call rs f as => fun out => putList putArg as (putNat f (putList putNat rs (putByte 3 out)))

def putEdge (e : Edge) : Put := fun out => putList putArg e.args (putNat e.target out)

def putResource : Sem.Resource → Put
  | .heap => putByte 0 | .stack => putByte 1 | .natOverflow => putByte 2

def putTerm : Term → Put
  | .jump e => fun out => putEdge e (putByte 0 out)
  | .br c w a b t f => fun out =>
    putEdge f (putEdge t (putArgs [a, b] (putWidth w (putCond c (putByte 1 out)))))
  | .brOvf o x a b ok ovf => fun out =>
    putEdge ovf (putEdge ok (putArgs [a, b] (putNat x (putOvf o (putByte 2 out)))))
  | .ret as => fun out => putList putArg as (putByte 3 out)
  | .tail f as => fun out => putList putArg as (putNat f (putByte 4 out))
  | .fail r => fun out => putResource r (putByte 5 out)
  | .trap => putByte 6

def putBlock (b : Block) : Put := fun out =>
  putBool b.cold (putTerm b.term (putList putStmt b.body.toList (putList putNat b.params out)))

def putSymExpr : SymExpr → Put
  | .reg x => fun out => putNat x (putByte 0 out)
  | .imm w => fun out => putWord w (putByte 1 out)
  | .ctx => putByte 2
  | .bin o w a b => fun out => putSymExpr b (putSymExpr a (putWidth w (putBinOp o (putByte 3 out))))
  | .select c w a b t f => fun out =>
    putSymExpr f (putSymExpr t (putSymExpr b (putSymExpr a (putWidth w (putCond c (putByte 4 out))))))
  | .test c w a b => fun out => putSymExpr b (putSymExpr a (putWidth w (putCond c (putByte 5 out))))
  | .bsr64 a => fun out => putSymExpr a (putByte 6 out)
  | .mulHi a b => fun out => putSymExpr b (putSymExpr a (putByte 7 out))
  | .divQ hi lo d => fun out => putSymExpr d (putSymExpr lo (putSymExpr hi (putByte 8 out)))
  | .divR hi lo d => fun out => putSymExpr d (putSymExpr lo (putSymExpr hi (putByte 9 out)))
  | .addCLo a b c => fun out => putSymExpr c (putSymExpr b (putSymExpr a (putByte 10 out)))
  | .addCHi a b c => fun out => putSymExpr c (putSymExpr b (putSymExpr a (putByte 11 out)))
  | .subBLo a b c => fun out => putSymExpr c (putSymExpr b (putSymExpr a (putByte 12 out)))
  | .subBHi a b c => fun out => putSymExpr c (putSymExpr b (putSymExpr a (putByte 13 out)))
  | .load snap w e addr => fun out =>
    putSymExpr addr (putExt e (putWidth w (putNat snap (putByte 14 out))))

def putPFact (f : PFact) : Put := fun out =>
  putBool f.result (putSymExpr f.rhs (putSymExpr f.lhs (putWidth f.width (putCond f.cond out))))

def putMemFact (m : MemFact) : Put := fun out =>
  putSymExpr m.val (putSymExpr m.addr (putWidth m.width out))

def putRun {α : Type} (f : α → Put) : Run α → Put
  | .copy s n => fun out => putNat n (putNat s (putByte 0 out))
  | .lit a => fun out => f a (putByte 1 out)

/-- A binding run; an identity binding `(y, reg y)` is tag 2 and `y`. -/
def putBindRun : Run (VReg × SymExpr) → Put
  | .copy s n => fun out => putNat n (putNat s (putByte 0 out))
  | .lit (y, e) => fun out =>
    if e = .reg y then putNat y (putByte 2 out) else putSymExpr e (putNat y (putByte 1 out))

def putInvCode (c : InvCode) : Put := fun out =>
  let out := putOption putNat c.parent out
  let out := putList (putRun putNat) c.srcDef out
  let out := putList putBindRun c.tgtOf out
  let out := putList putBindRun c.srcEq out
  let out := putList (putRun putPFact) c.facts out
  putList (putRun putMemFact) c.memEq out

def putAvailRow (r : AvailRow) : Put := fun out =>
  putList (putRun putNat) r.runs (putOption putNat r.parent out)

def putBlockCode (bc : BlockCode) : Put := fun out =>
  putList putInvCode bc.invs (putNat bc.target out)

def putPlanCode (pc : PlanCode) : Put := fun out =>
  putList (putPair putNat putBlockCode) pc.extra
    (putList (putOption putBlockCode) pc.blocks.toList out)

def putFuncPatch (pt : FuncPatch) : Put := fun out =>
  putList (putPair putNat putBlock) pt.blocks (putNat pt.size out)

def putStep : Step → Put
  | .inlineCall fi blk pos => fun out => putSeq putNat [fi, blk, pos] (putByte 0 out)
  | .inlineTail fi blk => fun out => putSeq putNat [fi, blk] (putByte 1 out)
  | .versionOddFunc fi odd => fun out => putList putNat odd (putNat fi (putByte 2 out))
  | .versionOddLoop fi h idxs outers => fun out =>
    putList putNat outers (putList putNat idxs (putSeq putNat [fi, h] (putByte 3 out)))
  | .ifConv fi b avail => fun out =>
    putList putAvailRow avail (putSeq putNat [fi, b] (putByte 4 out))
  | .unroll fi h U => fun out => putSeq putNat [fi, h, U] (putByte 5 out)
  | .stripMine fi ph h b iv st => fun out => putSeq putNat [fi, ph, h, b, iv, st] (putByte 6 out)
  | .mergeJump fi a b => fun out => putSeq putNat [fi, a, b] (putByte 7 out)
  | .splitEdges fi => fun out => putNat fi (putByte 8 out)
  | .sinkLoad fi b pos x w ext addr t1 in1 t2? in2 => fun out =>
    let out := putSeq putNat [fi, b, pos, x] (putByte 9 out)
    let out := putAddr addr (putExt ext (putWidth w out))
    let out := putBits in1 (putNat t1 out)
    putBits in2 (putOption (putPair putNat putNat) t2? out)
  | .check fi pt pl => fun out => putPlanCode pl (putFuncPatch pt (putNat fi (putByte 10 out)))

/-- Encode a trace, format tag first. -/
def encode (t : Trace) : ByteArray :=
  let tag := formatTag.toUTF8
  let out := putNat tag.size (ByteArray.emptyWithCapacity 4096)
  putList putStep t (out ++ tag)

/-! ## Decoding -/

/-- A decoder reads the input from a position and returns the value and the next position. -/
abbrev Dec (α : Type) := ReaderT ByteArray (StateT Nat Option) α

def fail {α : Type} : Dec α := fun _ _ => none

/-- The number of bytes left. -/
def remaining : Dec Nat := fun bs pos => some (bs.size - pos, pos)

def getByte : Dec UInt8 := fun bs pos =>
  if h : pos < bs.size then some (bs[pos], pos + 1) else none

/-- Core structural LEB128 decoder loop (bounded by `fuel`). A last byte `0` after the first is
refused (shortest canonical form). -/
def getNatLoop : Nat → Nat → Nat → Dec Nat
  | 0, _, _ => fail
  | fuel + 1, mul, acc => do
    let b ← getByte
    if b < 128 then
      if b = 0 ∧ mul ≠ 1 then fail else pure (acc + b.toNat * mul)
    else getNatLoop fuel (mul * 128) (acc + (b.toNat - 128) * mul)

/-- LEB128 digits from weight `mul` on, added to `acc`; a last byte `0` after the first is
refused. Hard-capped at `maxBigNatBytes` continuation bytes to prevent `128^N` bignum OOM
even if called directly with an unbounded fuel. -/
def getNatF (fuel mul acc : Nat) : Dec Nat :=
  getNatLoop (min fuel maxBigNatBytes) mul acc

/-- Decode a canonical LEB128 natural bounded to at most `min maxBytes maxBigNatBytes` bytes. -/
def getNatBounded (maxBytes : Nat) : Dec Nat := do
  getNatLoop (min (← remaining) (min maxBytes maxBigNatBytes)) 1 0

/-- Decode a canonical LEB128 natural bounded to `maxNatBytes` (`10` bytes, `< 2^70`). -/
def getNat : Dec Nat := getNatBounded maxNatBytes

/-- Decode a canonical LEB128 big natural bounded to `maxBigNatBytes` (`512` bytes). -/
def getNatBig : Dec Nat := getNatBounded maxBigNatBytes

/-- Unbounded specification-only LEB128 decoder (NEVER called on untrusted disk inputs; used
exclusively as a pure left-inverse proof witness for key-preimage injectivity). -/
def getNatSpec : Dec Nat := do
  getNatLoop (← remaining) 1 0

def getInt : Dec Int := do
  let n ← getNat
  pure (if n % 2 = 0 then Int.ofNat (n / 2) else -Int.ofNat ((n + 1) / 2))

def getWord : Dec Word := do
  let n ← getNat
  if n < 2 ^ 64 then pure n.toUInt64 else fail

def getBool : Dec Bool := do
  match ← getByte with
  | 0 => pure false
  | 1 => pure true
  | _ => fail

def getListN {α : Type} (f : Dec α) : Nat → List α → Dec (List α)
  | 0, acc => pure acc.reverse
  | n + 1, acc => do getListN f n ((← f) :: acc)

/-- A list; its length may not exceed the bytes left, since every element takes one or more. -/
def getList {α : Type} (f : Dec α) : Dec (List α) := do
  let n ← getNat
  if n ≤ (← remaining) then getListN f n [] else fail

def getOption {α : Type} (f : Dec α) : Dec (Option α) := do
  match ← getByte with
  | 0 => pure none
  | 1 => some <$> f
  | _ => fail

def getPair {α β : Type} (f : Dec α) (g : Dec β) : Dec (α × β) := do
  let a ← f
  let b ← g
  pure (a, b)

/-- `n` bits from the byte at `pos` on, appended to `acc`; unused high bits of the last byte must
be zero. -/
def getBitsN (bs : ByteArray) (pos : Nat) : Nat → Nat → Array Bool → Option (Array Bool)
  | 0, _, acc => some acc
  | n + 1, i, acc =>
    let byte := bs[pos + i / 8]?.getD 0
    let bit := (byte >>> (i % 8).toUInt8) &&& 1
    if n = 0 ∧ i % 8 < 7 ∧ byte >>> ((i % 8) + 1).toUInt8 ≠ 0 then none
    else getBitsN bs pos n (i + 1) (acc.push (bit = 1))

def getBits : Dec (Array Bool) := do
  let n ← getNat
  let len := (n + 7) / 8
  let rem ← remaining
  if len ≤ rem then
    fun bs pos => (getBitsN bs pos n 0 (Array.emptyWithCapacity n)).map fun a => (a, pos + len)
  else fail

def getWidth : Dec Width := do
  match ← getByte with
  | 0 => pure .w8 | 1 => pure .w16 | 2 => pure .w32 | 3 => pure .w64
  | _ => fail

def getExt : Dec Ext := do
  match ← getByte with
  | 0 => pure .zero | 1 => pure .sign
  | _ => fail

def getScale : Dec X86.Scale := do
  match ← getByte with
  | 0 => pure .one | 1 => pure .two | 2 => pure .four | 3 => pure .eight
  | _ => fail

def getBase : Dec Base := do
  match ← getByte with
  | 0 => .v <$> getNat
  | 1 => pure .ctx
  | _ => fail

def getAddr : Dec Addr := do
  let base ← getOption getBase
  let index ← getOption (getPair getNat getScale)
  let disp ← getInt
  pure { base, index, disp }

def getArg : Dec Arg := do
  match ← getByte with
  | 0 => .v <$> getNat
  | 1 => .imm <$> getWord
  | _ => fail

def getCond : Dec Cond := do
  match ← getByte with
  | 0 => pure .eq | 1 => pure .ne | 2 => pure .ult | 3 => pure .ule | 4 => pure .ugt
  | 5 => pure .uge | 6 => pure .slt | 7 => pure .sle | 8 => pure .sgt | 9 => pure .sge
  | 10 => pure .tz | 11 => pure .tnz
  | _ => fail

def getBinOp : Dec BinOp := do
  match ← getByte with
  | 0 => pure .add | 1 => pure .sub | 2 => pure .and | 3 => pure .or | 4 => pure .xor
  | 5 => pure .mul | 6 => pure .shl | 7 => pure .shr | 8 => pure .sar | 9 => pure .rol
  | 10 => pure .ror | 11 => pure .udiv | 12 => pure .urem
  | _ => fail

def getOvf : Dec Ovf := do
  match ← getByte with
  | 0 => pure .addC | 1 => pure .subB | 2 => pure .mulOvf
  | _ => fail

def getLimbOp : Dec LimbOp := do
  match ← getByte with
  | 0 => return .mulWide64 (← getArg) (← getArg)
  | 1 => return .divWide64 (← getArg) (← getArg) (← getArg)
  | 2 => return .addCarry64 (← getArg) (← getArg) (← getArg)
  | 3 => return .subBorrow64 (← getArg) (← getArg) (← getArg)
  | 4 => return .mulAddCarry64 (← getArg) (← getArg) (← getArg) (← getArg)
  | _ => fail

def getRhs : Dec Rhs := do
  match ← getByte with
  | 0 => .arg <$> getArg
  | 1 => return .bin (← getBinOp) (← getWidth) (← getArg) (← getArg)
  | 2 => return .load (← getWidth) (← getExt) (← getAddr)
  | 3 => .addr <$> getAddr
  | 4 => return .select (← getCond) (← getWidth) (← getArg) (← getArg) (← getArg) (← getArg)
  | 5 => return .test (← getCond) (← getWidth) (← getArg) (← getArg)
  | 6 => .bsr64 <$> getArg
  | _ => fail

def getStmt : Dec Stmt := do
  match ← getByte with
  | 0 => return .assign (← getNat) (← getRhs)
  | 1 => return .limb (← getNat) (← getNat) (← getLimbOp)
  | 2 => return .store (← getWidth) (← getAddr) (← getArg)
  | 3 => return .call (← getList getNat) (← getNat) (← getList getArg)
  | _ => fail

def getEdge : Dec Edge := do
  let target ← getNat
  let args ← getList getArg
  pure { target, args }

def getResource : Dec Sem.Resource := do
  match ← getByte with
  | 0 => pure .heap | 1 => pure .stack | 2 => pure .natOverflow
  | _ => fail

def getTerm : Dec Term := do
  match ← getByte with
  | 0 => .jump <$> getEdge
  | 1 => return .br (← getCond) (← getWidth) (← getArg) (← getArg) (← getEdge) (← getEdge)
  | 2 => return .brOvf (← getOvf) (← getNat) (← getArg) (← getArg) (← getEdge) (← getEdge)
  | 3 => .ret <$> getList getArg
  | 4 => return .tail (← getNat) (← getList getArg)
  | 5 => .fail <$> getResource
  | 6 => pure .trap
  | _ => fail

def getBlock : Dec Block := do
  let params ← getList getNat
  let body ← getList getStmt
  let term ← getTerm
  let cold ← getBool
  pure { params, body := body.toArray, term, cold }

/-- A `SymExpr` nested at most `fuel` deep. -/
def getSymExprF : Nat → Dec SymExpr
  | 0 => fail
  | fuel + 1 => do
    let e := getSymExprF fuel
    match ← getByte with
    | 0 => .reg <$> getNat
    | 1 => .imm <$> getWord
    | 2 => pure .ctx
    | 3 => return .bin (← getBinOp) (← getWidth) (← e) (← e)
    | 4 => return .select (← getCond) (← getWidth) (← e) (← e) (← e) (← e)
    | 5 => return .test (← getCond) (← getWidth) (← e) (← e)
    | 6 => .bsr64 <$> e
    | 7 => return .mulHi (← e) (← e)
    | 8 => return .divQ (← e) (← e) (← e)
    | 9 => return .divR (← e) (← e) (← e)
    | 10 => return .addCLo (← e) (← e) (← e)
    | 11 => return .addCHi (← e) (← e) (← e)
    | 12 => return .subBLo (← e) (← e) (← e)
    | 13 => return .subBHi (← e) (← e) (← e)
    | 14 => return .load (← getNat) (← getWidth) (← getExt) (← e)
    | _ => fail

def getSymExpr : Dec SymExpr := getSymExprF maxSymExprDepth

def getPFact : Dec PFact := do
  let cond ← getCond
  let width ← getWidth
  let lhs ← getSymExpr
  let rhs ← getSymExpr
  let result ← getBool
  pure { cond, width, lhs, rhs, result }

def getMemFact : Dec MemFact := do
  let width ← getWidth
  let addr ← getSymExpr
  let val ← getSymExpr
  pure { width, addr, val }

def getRun {α : Type} (f : Dec α) : Dec (Run α) := do
  match ← getByte with
  | 0 => return .copy (← getNat) (← getNat)
  | 1 => .lit <$> f
  | _ => fail

def getBindRun : Dec (Run (VReg × SymExpr)) := do
  match ← getByte with
  | 0 => return .copy (← getNat) (← getNat)
  | 1 => return .lit ((← getNat), (← getSymExpr))
  | 2 => do let y ← getNat; pure (.lit (y, .reg y))
  | _ => fail

def getInvCode : Dec InvCode := do
  let parent ← getOption getNat
  let srcDef ← getList (getRun getNat)
  let tgtOf ← getList getBindRun
  let srcEq ← getList getBindRun
  let facts ← getList (getRun getPFact)
  let memEq ← getList (getRun getMemFact)
  pure { parent, srcDef, tgtOf, srcEq, facts, memEq }

def getAvailRow : Dec AvailRow := do
  let parent ← getOption getNat
  let runs ← getList (getRun getNat)
  pure { parent, runs }

def getBlockCode : Dec BlockCode := do
  let target ← getNat
  let invs ← getList getInvCode
  pure { target, invs }

def getPlanCode : Dec PlanCode := do
  let blocks ← getList (getOption getBlockCode)
  let extra ← getList (getPair getNat getBlockCode)
  pure { blocks := blocks.toArray, extra }

def getFuncPatch : Dec FuncPatch := do
  let size ← getNat
  let blocks ← getList (getPair getNat getBlock)
  pure { size, blocks }

def getStep : Dec Step := do
  match ← getByte with
  | 0 => return .inlineCall (← getNat) (← getNat) (← getNat)
  | 1 => return .inlineTail (← getNat) (← getNat)
  | 2 => return .versionOddFunc (← getNat) (← getList getNat)
  | 3 => return .versionOddLoop (← getNat) (← getNat) (← getList getNat) (← getList getNat)
  | 4 => return .ifConv (← getNat) (← getNat) (← getList getAvailRow)
  | 5 => return .unroll (← getNat) (← getNat) (← getNat)
  | 6 => return .stripMine (← getNat) (← getNat) (← getNat) (← getNat) (← getNat) (← getNat)
  | 7 => return .mergeJump (← getNat) (← getNat) (← getNat)
  | 8 => .splitEdges <$> getNat
  | 9 => do
    let (fi, b, pos, x) := ((← getNat), (← getNat), (← getNat), (← getNat))
    let (w, ext, addr, t1) := ((← getWidth), (← getExt), (← getAddr), (← getNat))
    let (in1, t2?, in2) := ((← getBits), (← getOption (getPair getNat getNat)), (← getBits))
    pure (.sinkLoad fi b pos x w ext addr t1 in1 t2? in2)
  | 10 => return .check (← getNat) (← getFuncPatch) (← getPlanCode)
  | _ => fail

/-- The format tag's bytes, compared one by one. -/
def expectBytesN (tag : ByteArray) : Nat → Nat → Dec Unit
  | 0, _ => pure ()
  | n + 1, i => do
    if some (← getByte) = tag[i]? then expectBytesN tag n (i + 1) else fail

def getTrace : Dec Trace := do
  let tag := formatTag.toUTF8
  unless (← getNat) = tag.size do fail
  expectBytesN tag tag.size 0
  getList getStep

/-- Decode an encoded trace; `none` on a wrong format tag, malformed input or trailing bytes. -/
def decode (bs : ByteArray) : Option Trace :=
  match getTrace bs 0 with
  | some (t, pos) => if pos = bs.size then some t else none
  | none => none

end IxCC.Lir.Opt.TraceCodec
