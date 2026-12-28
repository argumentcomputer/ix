import IxCC.X86.Spec.Syntax

/-!
# Independent `Choice`-Free Architectural `x86-64` Spec (`IxCC.X86.Spec.Deterministic`)

A **standalone, zero-delegation** `BitVec` architectural evaluator for all `345`
`x86-64` rows emitted by `IxCC` (`MOV`/`MOVZX`/`MOVSX`/`MOVSXD`/`LEA`/`PUSH`/`POP`/
`BSWAP`/`CDQ`/`CQO`, `ADD`/`ADC`/`SUB`/`SBB`/`CMP`/`NEG`/`DEC`/`NOT`/`AND`/`OR`/
`XOR`/`TEST`, `SHL`/`SHR`/`SAR`/`ROL`/`ROR`, `IMUL`/`MUL`/`DIV`/`IDIV`, `BSR`/
`LZCNT`/`TZCNT`/`POPCNT`, `CMOVcc`/`SETcc`, `CALL`/`JMP`/`Jcc`/`RET`/multi-byte
`NOP`, BMI2 `RORX`/`SHLX`/`SHRX`/`SARX`/`MULX`, ADX `ADCX`/`ADOX`, and 128-bit
SSE2/SSSE3/AES-NI/`PCLMULQDQ` instructions).

Design properties:
- **Zero `Op.exec` / `Op.run` / `desc` / `Table.*` / `ByteEval.*Flags` delegation:**
  every register write, effective-address calculation, memory access, flag formula,
  shift/rotate mask, divide trap, `bsr` zero trap, FIPS-197 AES round, and
  `GF(2)[t]` carryless multiply is specified directly from `BitVec` / `Nat` / `Int`.
- **Zero `Choice.free` nondeterminism:** defined flags are `some b`, undefined
  flags are `none`, and reading an undefined flag deterministically faults with
  `.undefinedFlag`.
- **`specStepCanonical`:** enforces canonical 48-bit sign-extended RIP on both
  pre- and post-step (`nonCanonicalRip` fault), while `specStep` matches the flat
  RIP convention of `ByteEval` for exact two-sided bisimulation (`Spec.Bisim`).
-/

set_option autoImplicit false

namespace IxCC.X86.Spec

open IxCC.X86

/-! ## Standalone Architectural Primitives -/

/-- Bit width mask for `Width`. -/
def archMask : Width → Word
  | .w8 => 0xff
  | .w16 => 0xffff
  | .w32 => 0xffffffff
  | .w64 => 0xffffffffffffffff

/-- Truncate a 64-bit word to `w` (zero-extended back to `Word`). -/
def archTrunc (w : Width) (v : Word) : Word := v &&& archMask w

/-- Truncate a 64-bit word directly to `BitVec w.bits`. -/
def archBv (w : Width) (v : Word) : BitVec w.bits := v.toBitVec.setWidth w.bits

/-- Sign-extend the low `w` bits of `v` to a 64-bit `Word`. -/
def archSignExt (w : Width) (v : Word) : Word :=
  let t := archTrunc w v
  match w with
  | .w8 =>
      let b := t.toUInt8.toUInt64
      if t.toUInt8 < 0x80 then b else b ||| 0xffffffffffffff00
  | .w16 =>
      let h := t.toUInt16.toUInt64
      if t.toUInt16 < 0x8000 then h else h ||| 0xffffffffffff0000
  | .w32 =>
      let d := t.toUInt32.toUInt64
      if t.toUInt32 < 0x80000000 then d else d ||| 0xffffffff00000000
  | .w64 => t

/-- Reverse the bytes of the low `w` bits (`BSWAP`). -/
def archBswap (w : Width) (v : Word) : Word :=
  let x := archTrunc w v
  let b0 := x &&& 0xff
  let b1 := (x >>> 8) &&& 0xff
  let b2 := (x >>> 16) &&& 0xff
  let b3 := (x >>> 24) &&& 0xff
  let b4 := (x >>> 32) &&& 0xff
  let b5 := (x >>> 40) &&& 0xff
  let b6 := (x >>> 48) &&& 0xff
  let b7 := (x >>> 56) &&& 0xff
  match w with
  | .w8 => b0
  | .w16 => (b0 <<< 8) ||| b1
  | .w32 => (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
  | .w64 =>
      (b0 <<< 56) ||| (b1 <<< 48) ||| (b2 <<< 40) ||| (b3 <<< 32) |||
        (b4 <<< 24) ||| (b5 <<< 16) ||| (b6 <<< 8) ||| b7

/-- Architectural `x86-64` partial-register write:
- `w64` writes all 64 bits;
- `w32` zero-extends into the upper 32 bits;
- `w8`/`w16` preserve the upper bits. -/
def archWriteReg (st : SpecState) (w : Width) (r : GPR) (v : Word) : SpecState :=
  let nv : Word :=
    match w with
    | .w64 => v
    | .w32 => archTrunc .w32 v
    | .w8 | .w16 =>
        let old := st.gprs r
        let hiMask := 0xffffffffffffffff ^^^ archMask w
        (old &&& hiMask) ||| archTrunc w v
  { st with gprs := fun c => if c == r then nv else st.gprs c }

/-- Update one XMM register. -/
def archWriteXmm (st : SpecState) (r : XMM) (v : Vec128) : SpecState :=
  { st with xmms := fun c => if c == r then v else st.xmms c }

/-- Evaluate an effective address from the pre-instruction state `pre`. -/
def archMemAddr (addr : MemAddr) (pre : SpecState) : Word :=
  let base := match addr.base with | none => 0 | some r => pre.gprs r
  let idx := match addr.index with | none => 0 | some i => pre.gprs i.gpr * addr.scale.word
  base + idx + archSignExt .w32 addr.displacement.toUInt64

/-- Effective address of an operand (`LEA`). -/
def archArgAddr (pre : SpecState) : Arg → Word
  | .mem a => archMemAddr a pre
  | .reg r => pre.gprs r
  | .xmm _ => 0
  | .imm v => v

/-- Read a scalar operand from `pre`. -/
def archReadWord (pre : SpecState) (w : Width) : Arg → Except SpecFault Word
  | .reg r => .ok (pre.gprs r)
  | .xmm _ => .ok 0
  | .mem a => (pre.mem.read? w (archMemAddr a pre)).mapError SpecFault.memory
  | .imm v => .ok v

/-- Write a scalar operand using pre-instruction address registers `pre`. -/
def archWriteWord (pre cur : SpecState) (w : Width) (arg : Arg) (v : Word) :
    Except SpecFault SpecState :=
  match arg with
  | .reg r => .ok (archWriteReg cur w r v)
  | .xmm _ => .ok cur
  | .mem a => do
      let m' ← (cur.mem.write? w (archMemAddr a pre) v).mapError SpecFault.memory
      pure { cur with mem := m' }
  | .imm _ => .ok cur

/-- Read a 128-bit vector operand from `pre`. -/
def archReadVec (pre : SpecState) : Arg → Except SpecFault Vec128
  | .xmm r => .ok (pre.xmms r)
  | .mem a => (pre.mem.read128? (archMemAddr a pre)).mapError SpecFault.memory
  | _ => .ok 0

/-- Write a 128-bit vector operand using pre-instruction address registers `pre`. -/
def archWriteVec (pre cur : SpecState) (arg : Arg) (v : Vec128) :
    Except SpecFault SpecState :=
  match arg with
  | .xmm r => .ok (archWriteXmm cur r v)
  | .mem a => do
      let m' ← (cur.mem.write128? (archMemAddr a pre) v).mapError SpecFault.memory
      pure { cur with mem := m' }
  | _ => .ok cur

/-! ## Standalone `BitVec` Flag & Condition Semantics -/

/-- Evaluate a branch/conditional-move/setcc condition over the four flags.
Returns `none` if any required flag is undefined. -/
def archCondEval (fl : ByteEval.Flags) : Condition → Option Bool
  | .eq => fl.zero
  | .ne => fl.zero.map not
  | .unsignedLt => fl.carry
  | .unsignedLe => do return (← fl.carry) || (← fl.zero)
  | .unsignedGt => do return !((← fl.carry) || (← fl.zero))
  | .unsignedGe => fl.carry.map not
  | .signedLt => do return (← fl.sign) ^^ (← fl.overflow)
  | .signedLe => do return ((← fl.sign) ^^ (← fl.overflow)) || (← fl.zero)
  | .signedGt => do return !(((← fl.sign) ^^ (← fl.overflow)) || (← fl.zero))
  | .signedGe => do return !((← fl.sign) ^^ (← fl.overflow))

/-- Pack CF, ZF, SF, OF from a `BitVec n` result and explicit carry/overflow bits. -/
def archPackFlags {n : Nat} (res : BitVec n) (cf of : Bool) : ByteEval.Flags :=
  { carry := some cf, zero := some (res == 0), sign := some res.msb, overflow := some of }

/-- Architectural `ADD` flags from `BitVec` arithmetic (carry = unsigned wrap, OF = signed wrap). -/
def archAddFlags (w : Width) (l r : Word) : ByteEval.Flags :=
  let lb := archBv w l
  let rb := archBv w r
  let res := lb + rb
  let cf := decide (2 ^ w.bits ≤ lb.toNat + rb.toNat)
  let of := decide (res.toInt ≠ lb.toInt + rb.toInt)
  archPackFlags res cf of

/-- Architectural `SUB`/`CMP`/`NEG` flags from `BitVec` arithmetic. -/
def archSubFlags (w : Width) (l r : Word) : ByteEval.Flags :=
  let lb := archBv w l
  let rb := archBv w r
  let res := lb - rb
  let cf := decide (lb.toNat < rb.toNat)
  let of := decide (res.toInt ≠ lb.toInt - rb.toInt)
  archPackFlags res cf of

/-- Architectural `AND`/`OR`/`XOR`/`TEST` flags: `CF = 0`, `OF = 0`, `ZF`/`SF` from result. -/
def archLogicFlags (w : Width) (res : Word) : ByteEval.Flags :=
  archPackFlags (archBv w res) false false

/-- Architectural ALU flags for `ADD`/`SUB`/`AND`/`OR`/`XOR`. -/
def archAluFlags (mn : Mnemonic) (w : Width) (l r : Word) : ByteEval.Flags :=
  match mn with
  | .add => archAddFlags w l r
  | .sub => archSubFlags w l r
  | .and => archLogicFlags w (l &&& r)
  | .or => archLogicFlags w (l ||| r)
  | .xor => archLogicFlags w (l ^^^ r)
  | _ => {}

/-- Architectural `ADC`/`ADCX`/`ADOX` carry/flag semantics with input carry bit `cf`. -/
def archAdcFlags (w : Width) (l r : Word) (cf : Bool) : ByteEval.Flags :=
  let lb := archBv w l
  let rb := archBv w r
  let cNat : Nat := if cf then 1 else 0
  let cInt : Int := if cf then 1 else 0
  let res := lb + rb + BitVec.ofNat w.bits cNat
  let cout := decide (2 ^ w.bits ≤ lb.toNat + rb.toNat + cNat)
  let ov := decide (res.toInt ≠ lb.toInt + rb.toInt + cInt)
  archPackFlags res cout ov

/-- Architectural `SBB` flags with input borrow bit `cf`. -/
def archSbbFlags (w : Width) (l r : Word) (cf : Bool) : ByteEval.Flags :=
  let lb := archBv w l
  let rb := archBv w r
  let cNat : Nat := if cf then 1 else 0
  let cInt : Int := if cf then 1 else 0
  let res := lb - rb - BitVec.ofNat w.bits cNat
  let bout := decide (lb.toNat < rb.toNat + cNat)
  let ov := decide (res.toInt ≠ lb.toInt - rb.toInt - cInt)
  archPackFlags res bout ov

/-- Architectural `IMUL` flags: `CF = OF = signed product overflow`; `ZF`/`SF` undefined. -/
def archMulFlags (w : Width) (l r : Word) : ByteEval.Flags :=
  let lb := archBv w l
  let rb := archBv w r
  let ov := decide ((lb * rb).toInt ≠ lb.toInt * rb.toInt)
  { carry := some ov, overflow := some ov }

/-- Architectural 1-op unsigned `MUL` flags: `CF = OF = (hi ≠ 0)`; `ZF`/`SF` undefined. -/
def archUmulFlags (hi : Nat) : ByteEval.Flags :=
  let ov := decide (hi != 0)
  { carry := some ov, overflow := some ov }

/-! ## Standalone Shift, Rotate, Multiply, Divide & Bit-Scan Semantics -/

/-- Intel `x86-64` shift/rotate count mask: 6 bits at `w64`, 5 bits otherwise. -/
def archShiftCount (w : Width) (cnt : Word) : Nat :=
  (cnt &&& (if w == .w64 then 63 else 31)).toNat

/-- Shift value at width `w` (`SHL`/`SHR`/`SAR`, `SHLX`/`SHRX`/`SARX`). -/
def archShiftVal (op : ShiftOp) (w : Width) (val : Word) (cnt : Nat) : BitVec w.bits :=
  let b := archBv w val
  match op with
  | .shl => b <<< cnt
  | .shr => b >>> cnt
  | .sar => b.sshiftRight cnt

/-- Rotate value at width `w` (`ROL`/`ROR`, `RORX`). -/
def archRotateVal (op : RotateOp) (w : Width) (val : Word) (cnt : Nat) : BitVec w.bits :=
  let b := archBv w val
  let r := cnt % w.bits
  if r == 0 then b
  else
    match op with
    | .rol => (b <<< r) ||| (b >>> (w.bits - r))
    | .ror => (b >>> r) ||| (b <<< (w.bits - r))

/-- Flag-free shift flag specification (`before := {}` leaves `count = 0` flags undefined,
soundly refining hardware unchanged flags). -/
def archShiftFlags (op : ShiftOp) (w : Width) (val : Word) (cnt : Nat) : ByteEval.Flags :=
  if cnt == 0 then {}
  else
    let b := archBv w val
    let res := archShiftVal op w val cnt
    let cf : Option Bool :=
      if cnt < w.bits then
        some (match op with
          | .shl => b.getLsbD (w.bits - cnt)
          | .shr | .sar => b.getLsbD (cnt - 1))
      else none
    let of : Option Bool :=
      if cnt == 1 then
        match op with
        | .shl => cf.map (res.msb ^^ ·)
        | .shr => some b.msb
        | .sar => some false
      else none
    { carry := cf, zero := some (res == 0), sign := some res.msb, overflow := of }

/-- Rotate flag specification (`count % width = 0` leaves `CF`/`OF` undefined,
soundly refining hardware unchanged flags; `ZF`/`SF` always unchanged from `before`). -/
def archRotateFlags (op : RotateOp) (w : Width) (val : Word) (cnt : Nat)
    (before : ByteEval.Flags) : ByteEval.Flags :=
  if cnt % w.bits == 0 then
    { carry := none, zero := before.zero, sign := before.sign, overflow := none }
  else
    let res := archRotateVal op w val cnt
    let cf : Bool := match op with | .rol => res.getLsbD 0 | .ror => res.msb
    let of : Option Bool :=
      if cnt == 1 then
        some (match op with
          | .rol => res.msb ^^ cf
          | .ror => res.msb ^^ res.getLsbD (w.bits - 2))
      else none
    { carry := some cf, zero := before.zero, sign := before.sign, overflow := of }

/-- Unsigned widening multiply `hi:lo := factor * low` at width `w`. -/
def archUmul (w : Width) (factor low : Word) : Word × Word :=
  let prod := (archTrunc w factor).toNat * (archTrunc w low).toNat
  (UInt64.ofNat (prod % 2 ^ w.bits), UInt64.ofNat (prod / 2 ^ w.bits))

/-- Unsigned `DIV`: `#DE` when `divisor = 0` or `high ≥ divisor`. -/
def archDiv (w : Width) (divisor low high : Word) : Except SpecFault (Word × Word) :=
  let d := (archTrunc w divisor).toNat
  let hi := (archTrunc w high).toNat
  if d == 0 || d ≤ hi then .error .divideError
  else
    let dvd := hi * 2 ^ w.bits + (archTrunc w low).toNat
    .ok (UInt64.ofNat (dvd / d), UInt64.ofNat (dvd % d))

/-- Signed `IDIV` (T-rounding toward zero via `Int.tdiv`/`Int.tmod`). -/
def archIdiv (w : Width) (divisor low high : Word) : Except SpecFault (Word × Word) :=
  let d : Int := (archBv w divisor).toInt
  if d == 0 then .error .divideError
  else
    let hiInt : Int := (archBv w high).toInt
    let loNat : Nat := (archTrunc w low).toNat
    let dvd : Int := hiInt * ((2 ^ w.bits : Nat) : Int) + (loNat : Int)
    let q : Int := Int.tdiv dvd d
    let r : Int := Int.tmod dvd d
    let half : Int := (2 ^ (w.bits - 1) : Nat)
    if -half ≤ q && q < half then
      .ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
    else .error .divideError

/-- Bit-scan reverse (`BSR`): intentionally traps with `.undefinedFlag .eq` on `src = 0`
(strict SDM Vol. 2A UB refinement, matching `Lir.Rhs.eval`). -/
def archBsr (w : Width) (src : Word) : Except SpecFault (Word × ByteEval.Flags) :=
  let v := (archTrunc w src).toNat
  if v == 0 then .error (.undefinedFlag .eq)
  else .ok (UInt64.ofNat v.log2, { carry := none, zero := some false, sign := none, overflow := none })

/-- Population count (`POPCNT`). -/
def archPopcnt (v : Word) : Word :=
  let rec go : Nat → Word → Nat → Nat
    | 0, _, acc => acc
    | n + 1, x, acc => go n (x >>> 1) (acc + (x &&& 1).toNat)
  UInt64.ofNat (go 64 v 0)

/-- Leading zero count (`LZCNT`). -/
def archLzcnt (w : Width) (src : Word) : Word :=
  let v := archTrunc w src
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
        if ((v >>> UInt64.ofNat k) &&& 1) != 0 then acc
        else go k (acc + 1)
  UInt64.ofNat (go w.bits 0)

/-- Trailing zero count (`TZCNT`). -/
def archTzcnt (w : Width) (src : Word) : Word :=
  let v := archTrunc w src
  let rec go : Nat → Word → Nat → Nat
    | 0, _, acc => acc
    | n + 1, x, acc =>
        if (x &&& 1) != 0 then acc
        else go n (x >>> 1) (acc + 1)
  UInt64.ofNat (go w.bits v 0)

/-! ## Standalone 128-bit Vector, FIPS-197 AES-NI & `GF(2)[t]` `PCLMULQDQ` Spec -/

def archVecByte (v : Vec128) (i : Nat) : UInt8 :=
  UInt8.ofNat ((v >>> (8 * i)).toNat)

def archVecLane32 (v : Vec128) (i : Nat) : UInt32 :=
  UInt32.ofNat ((v >>> (32 * i)).toNat)

def archPack4U32 (l0 l1 l2 l3 : UInt32) : Vec128 :=
  BitVec.ofNat 128 (l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96)

def archPack4Bytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

def archPack16Bytes (f : Nat → UInt8) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (f k).toNat)
  BitVec.ofNat 128 (go 16 0)

def archVecAdd8 (a b : Vec128) : Vec128 :=
  archPack16Bytes fun k => archVecByte a k + archVecByte b k

def archVecSub8 (a b : Vec128) : Vec128 :=
  archPack16Bytes fun k => archVecByte a k - archVecByte b k

def archVecAdd32 (a b : Vec128) : Vec128 :=
  archPack4U32 (archVecLane32 a 0 + archVecLane32 b 0) (archVecLane32 a 1 + archVecLane32 b 1)
    (archVecLane32 a 2 + archVecLane32 b 2) (archVecLane32 a 3 + archVecLane32 b 3)

def archVecSub32 (a b : Vec128) : Vec128 :=
  archPack4U32 (archVecLane32 a 0 - archVecLane32 b 0) (archVecLane32 a 1 - archVecLane32 b 1)
    (archVecLane32 a 2 - archVecLane32 b 2) (archVecLane32 a 3 - archVecLane32 b 3)

def archVecAdd64 (a b : Vec128) : Vec128 :=
  Vec128.ofWords (a.lo + b.lo) (a.hi + b.hi)

def archVecShl32 (a : Vec128) (imm : Word) : Vec128 :=
  let c := imm.toUInt8.toNat
  if 32 ≤ c then 0
  else
    let s := UInt32.ofNat c
    archPack4U32 (archVecLane32 a 0 <<< s) (archVecLane32 a 1 <<< s)
      (archVecLane32 a 2 <<< s) (archVecLane32 a 3 <<< s)

def archVecShr32 (a : Vec128) (imm : Word) : Vec128 :=
  let c := imm.toUInt8.toNat
  if 32 ≤ c then 0
  else
    let s := UInt32.ofNat c
    archPack4U32 (archVecLane32 a 0 >>> s) (archVecLane32 a 1 >>> s)
      (archVecLane32 a 2 >>> s) (archVecLane32 a 3 >>> s)

def archVecUnpackLo32 (a b : Vec128) : Vec128 :=
  archPack4U32 (archVecLane32 a 0) (archVecLane32 b 0) (archVecLane32 a 1) (archVecLane32 b 1)

def archVecUnpackHi32 (a b : Vec128) : Vec128 :=
  archPack4U32 (archVecLane32 a 2) (archVecLane32 b 2) (archVecLane32 a 3) (archVecLane32 b 3)

def archVecShuf32 (a : Vec128) (imm : Word) : Vec128 :=
  let m := imm.toUInt8.toNat
  archPack4U32 (archVecLane32 a (m % 4)) (archVecLane32 a ((m / 4) % 4))
    (archVecLane32 a ((m / 16) % 4)) (archVecLane32 a ((m / 64) % 4))

def archVecShufB (a b : Vec128) : Vec128 :=
  archPack16Bytes fun k =>
    let ctrl := archVecByte b k
    if (ctrl &&& 0x80) != 0 then 0 else archVecByte a (ctrl &&& 0x0f).toNat

def archVecEq8 (a b : Vec128) : Vec128 :=
  archPack16Bytes fun k => if archVecByte a k == archVecByte b k then 0xff else 0

def archVecEq32 (a b : Vec128) : Vec128 :=
  archPack4U32
    (if archVecLane32 a 0 == archVecLane32 b 0 then 0xffffffff else 0)
    (if archVecLane32 a 1 == archVecLane32 b 1 then 0xffffffff else 0)
    (if archVecLane32 a 2 == archVecLane32 b 2 then 0xffffffff else 0)
    (if archVecLane32 a 3 == archVecLane32 b 3 then 0xffffffff else 0)

def archVecMovMask8 (v : Vec128) : Word :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
        let bit := if (archVecByte v k &&& 0x80) != 0 then 1 else 0
        go k (acc * 2 + bit)
  UInt64.ofNat (go 16 0)

def archXtime (b : UInt8) : UInt8 :=
  let s := b <<< 1
  if (b &&& 0x80) != 0 then s ^^^ 0x1b else s

def archGfMul (a b : UInt8) : UInt8 :=
  let rec go : Nat → UInt8 → UInt8 → UInt8 → UInt8
    | 0, _, _, acc => acc
    | n + 1, x, y, acc =>
        let acc' := if (y &&& 1) != 0 then acc ^^^ x else acc
        go n (archXtime x) (y >>> 1) acc'
  go 8 a b 0

def archGfInv (a : UInt8) : UInt8 :=
  let a2 := archGfMul a a
  let a3 := archGfMul a2 a
  let a6 := archGfMul a3 a3
  let a12 := archGfMul a6 a6
  let a14 := archGfMul a12 a2
  let a15 := archGfMul a14 a
  let a30 := archGfMul a15 a15
  let a60 := archGfMul a30 a30
  let a120 := archGfMul a60 a60
  let a240 := archGfMul a120 a120
  archGfMul a240 a14

def archRotl8 (b : UInt8) (n : UInt8) : UInt8 := (b <<< n) ||| (b >>> (8 - n))

def archAesSbox (b : UInt8) : UInt8 :=
  let x := archGfInv b
  x ^^^ archRotl8 x 1 ^^^ archRotl8 x 2 ^^^ archRotl8 x 3 ^^^ archRotl8 x 4 ^^^ 0x63

def archAesInvSbox (b : UInt8) : UInt8 :=
  archGfInv (archRotl8 b 1 ^^^ archRotl8 b 3 ^^^ archRotl8 b 6 ^^^ 0x05)

def archAesShiftRows (v : Vec128) : Vec128 :=
  archPack16Bytes fun i => archVecByte v (4 * (((i / 4) + (i % 4)) % 4) + (i % 4))

def archAesInvShiftRows (v : Vec128) : Vec128 :=
  archPack16Bytes fun i => archVecByte v (4 * (((i / 4) + 4 - (i % 4)) % 4) + (i % 4))

def archAesSubBytes (v : Vec128) : Vec128 :=
  archPack16Bytes fun i => archAesSbox (archVecByte v i)

def archAesInvSubBytes (v : Vec128) : Vec128 :=
  archPack16Bytes fun i => archAesInvSbox (archVecByte v i)

def archAesMixCol (a0 a1 a2 a3 : UInt8) : UInt32 :=
  let m2 := archXtime
  let m3 (x : UInt8) := archXtime x ^^^ x
  archPack4Bytes (m2 a0 ^^^ m3 a1 ^^^ a2 ^^^ a3) (a0 ^^^ m2 a1 ^^^ m3 a2 ^^^ a3)
    (a0 ^^^ a1 ^^^ m2 a2 ^^^ m3 a3) (m3 a0 ^^^ a1 ^^^ a2 ^^^ m2 a3)

def archAesInvMixCol (a0 a1 a2 a3 : UInt8) : UInt32 :=
  let m9 (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ x
  let mB (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime x ^^^ x
  let mD (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime (archXtime x) ^^^ x
  let mE (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime (archXtime x) ^^^ archXtime x
  archPack4Bytes (mE a0 ^^^ mB a1 ^^^ mD a2 ^^^ m9 a3) (m9 a0 ^^^ mE a1 ^^^ mB a2 ^^^ mD a3)
    (mD a0 ^^^ m9 a1 ^^^ mE a2 ^^^ mB a3) (mB a0 ^^^ mD a1 ^^^ m9 a2 ^^^ mE a3)

def archAesMixColumns (v : Vec128) : Vec128 :=
  archPack4U32
    (archAesMixCol (archVecByte v 0) (archVecByte v 1) (archVecByte v 2) (archVecByte v 3))
    (archAesMixCol (archVecByte v 4) (archVecByte v 5) (archVecByte v 6) (archVecByte v 7))
    (archAesMixCol (archVecByte v 8) (archVecByte v 9) (archVecByte v 10) (archVecByte v 11))
    (archAesMixCol (archVecByte v 12) (archVecByte v 13) (archVecByte v 14) (archVecByte v 15))

def archAesInvMixColumns (v : Vec128) : Vec128 :=
  archPack4U32
    (archAesInvMixCol (archVecByte v 0) (archVecByte v 1) (archVecByte v 2) (archVecByte v 3))
    (archAesInvMixCol (archVecByte v 4) (archVecByte v 5) (archVecByte v 6) (archVecByte v 7))
    (archAesInvMixCol (archVecByte v 8) (archVecByte v 9) (archVecByte v 10) (archVecByte v 11))
    (archAesInvMixCol (archVecByte v 12) (archVecByte v 13) (archVecByte v 14) (archVecByte v 15))

def archAesEnc (state rk : Vec128) : Vec128 :=
  archAesMixColumns (archAesSubBytes (archAesShiftRows state)) ^^^ rk

def archAesEncLast (state rk : Vec128) : Vec128 :=
  archAesSubBytes (archAesShiftRows state) ^^^ rk

def archAesDec (state rk : Vec128) : Vec128 :=
  archAesInvMixColumns (archAesInvSubBytes (archAesInvShiftRows state)) ^^^ rk

def archAesDecLast (state rk : Vec128) : Vec128 :=
  archAesInvSubBytes (archAesInvShiftRows state) ^^^ rk

def archAesSubWord (w : UInt32) : UInt32 :=
  archPack4Bytes (archAesSbox (UInt8.ofNat w.toNat)) (archAesSbox (UInt8.ofNat (w >>> 8).toNat))
    (archAesSbox (UInt8.ofNat (w >>> 16).toNat)) (archAesSbox (UInt8.ofNat (w >>> 24).toNat))

def archAesRotWord (w : UInt32) : UInt32 := (w >>> 8) ||| (w <<< 24)

def archAesKeygenAssist (src : Vec128) (imm : Word) : Vec128 :=
  let rcon := UInt32.ofNat imm.toUInt8.toNat
  let x1 := archAesSubWord (archVecLane32 src 1)
  let x3 := archAesSubWord (archVecLane32 src 3)
  archPack4U32 x1 (archAesRotWord x1 ^^^ rcon) x3 (archAesRotWord x3 ^^^ rcon)

def archClmul64 (x y : Word) : Vec128 :=
  let rec go : Nat → Word → Vec128 → Vec128 → Vec128
    | 0, _, _, acc => acc
    | n + 1, curY, shiftedX, acc =>
        let acc' := if (curY &&& 1) != 0 then acc ^^^ shiftedX else acc
        go n (curY >>> 1) (shiftedX <<< 1) acc'
  go 64 y (BitVec.ofNat 128 x.toNat) 0

def archPclmulqdq (a b : Vec128) (imm : Word) : Vec128 :=
  let x := if (imm.toUInt8 &&& 0x01) == 0 then a.lo else a.hi
  let y := if (imm.toUInt8 &&& 0x10) == 0 then b.lo else b.hi
  archClmul64 x y

/-! ## Independent Single-Instruction Architectural Evaluator (`specExec`) -/

/-- Execute a binary read-write vector register instruction and advance RIP. -/
def execVecBin (st : SpecState) (next : Word) (args : List Arg)
    (f : Vec128 → Vec128 → Vec128) : Except SpecFault SpecState :=
  match args with
  | [.xmm d, .xmm s] =>
      .ok { archWriteXmm st d (f (st.xmms d) (st.xmms s)) with rip := next }
  | _ => .error (.decode st.rip)

/-- Execute a shift/rotate instruction with masked count and SDM flags. -/
def execShift (st : SpecState) (next : Word) (op : ShiftOp) (w : Width)
    (form : OpEn) (args : List Arg) : Except SpecFault SpecState :=
  match form, args with
  | .MC, [dst] => do
      let v ← archReadWord st w dst
      let cnt := archShiftCount w (st.gprs .rcx)
      let st' ← archWriteWord st st w dst ⟨(archShiftVal op w v cnt).setWidth 64⟩
      .ok { st' with rip := next, flags := archShiftFlags op w v cnt }
  | .MI, [dst, .imm imm] => do
      let v ← archReadWord st w dst
      let cnt := archShiftCount w imm
      let st' ← archWriteWord st st w dst ⟨(archShiftVal op w v cnt).setWidth 64⟩
      .ok { st' with rip := next, flags := archShiftFlags op w v cnt }
  | _, _ => .error (.decode st.rip)

/-- Execute a rotate instruction (`ROL`/`ROR`) preserving `ZF`/`SF`. -/
def execRotate (st : SpecState) (next : Word) (op : RotateOp) (w : Width)
    (form : OpEn) (args : List Arg) : Except SpecFault SpecState :=
  match form, args with
  | .MC, [dst] => do
      let v ← archReadWord st w dst
      let cnt := archShiftCount w (st.gprs .rcx)
      let st' ← archWriteWord st st w dst ⟨(archRotateVal op w v cnt).setWidth 64⟩
      .ok { st' with rip := next, flags := archRotateFlags op w v cnt st.flags }
  | .MI, [dst, .imm imm] => do
      let v ← archReadWord st w dst
      let cnt := archShiftCount w imm
      let st' ← archWriteWord st st w dst ⟨(archRotateVal op w v cnt).setWidth 64⟩
      .ok { st' with rip := next, flags := archRotateFlags op w v cnt st.flags }
  | _, _ => .error (.decode st.rip)

/-- Execute one `x86-64` instruction using **purely standalone `BitVec` architectural
semantics** (zero `Op.exec`, `Op.run`, `desc`, `Table.*`, or `ByteEval.*Flags` calls). -/
def archExec (insn : SpecInsn) (st : SpecState) : Except SpecFault SpecState :=
  let next := st.rip + UInt64.ofNat insn.length
  let w := insn.op.w
  match insn.op.mn with
  | .call =>
      match insn.args with
      | [.imm disp] => do
          let sp := st.gprs .rsp - 8
          let m' ← (st.mem.write64? sp next).mapError SpecFault.memory
          let st' := archWriteReg { st with mem := m' } .w64 .rsp sp
          .ok { st' with rip := next + disp }
      | _ => .error (.decode st.rip)
  | .jmp =>
      match insn.op.form, insn.args with
      | _, [.imm disp] => .ok { st with rip := next + disp }
      | .D32, [] => .ok { st with rip := next }
      | .D32, [.mem _] => .ok { st with rip := next }
      | .D32, [.reg _] => .ok { st with rip := next }
      | _, _ => .error (.decode st.rip)
  | .jcc c =>
      match insn.args with
      | [.imm disp] =>
          match archCondEval st.flags c with
          | none => .error (.undefinedFlag c)
          | some taken => .ok { st with rip := if taken then next + disp else next }
      | _ => .error (.decode st.rip)
  | .ret =>
      match insn.args with
      | [] => do
          let sp := st.gprs .rsp
          let target ← (st.mem.read64? sp).mapError SpecFault.memory
          let st' := archWriteReg st .w64 .rsp (sp + 8)
          .ok { st' with rip := target }
      | _ => .error (.decode st.rip)
  | .add =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l + r)
          .ok { st' with rip := next, flags := archAddFlags w l r }
      | _ => .error (.decode st.rip)
  | .sub =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l - r)
          .ok { st' with rip := next, flags := archSubFlags w l r }
      | _ => .error (.decode st.rip)
  | .and =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l &&& r)
          .ok { st' with rip := next, flags := archLogicFlags w (l &&& r) }
      | _ => .error (.decode st.rip)
  | .or =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l ||| r)
          .ok { st' with rip := next, flags := archLogicFlags w (l ||| r) }
      | _ => .error (.decode st.rip)
  | .xor =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l ^^^ r)
          .ok { st' with rip := next, flags := archLogicFlags w (l ^^^ r) }
      | _ => .error (.decode st.rip)
  | .cmp =>
      match insn.args with
      | [lhs, rhs] => do
          let l ← archReadWord st w lhs
          let r ← archReadWord st w rhs
          .ok { st with rip := next, flags := archSubFlags w l r }
      | _ => .error (.decode st.rip)
  | .test =>
      match insn.args with
      | [lhs, rhs] => do
          let l ← archReadWord st w lhs
          let r ← archReadWord st w rhs
          .ok { st with rip := next, flags := archLogicFlags w (l &&& r) }
      | _ => .error (.decode st.rip)
  | .adc =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          match st.flags.carry with
          | none => .error (.undefinedFlag .unsignedLt)
          | some cf =>
              let c : Word := if cf then 1 else 0
              let st' ← archWriteWord st st w dst (l + r + c)
              .ok { st' with rip := next, flags := archAdcFlags w l r cf }
      | _ => .error (.decode st.rip)
  | .sbb =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          match st.flags.carry with
          | none => .error (.undefinedFlag .unsignedLt)
          | some cf =>
              let c : Word := if cf then 1 else 0
              let st' ← archWriteWord st st w dst (l - r - c)
              .ok { st' with rip := next, flags := archSbbFlags w l r cf }
      | _ => .error (.decode st.rip)
  | .adcx =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          match st.flags.carry with
          | none => .error (.undefinedFlag .unsignedLt)
          | some cf =>
              let c : Word := if cf then 1 else 0
              let st' ← archWriteWord st st w dst (l + r + c)
              .ok { st' with rip := next
                             flags := { st.flags with carry := (archAdcFlags w l r cf).carry } }
      | _ => .error (.decode st.rip)
  | .adox =>
      match insn.args with
      | [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          match st.flags.overflow with
          | none => .error (.undefinedFlag .signedLt)
          | some ov =>
              let c : Word := if ov then 1 else 0
              let st' ← archWriteWord st st w dst (l + r + c)
              .ok { st' with rip := next
                             flags := { st.flags with overflow := (archAdcFlags w l r ov).carry } }
      | _ => .error (.decode st.rip)
  | .not =>
      match insn.args with
      | [dst] => do
          let v ← archReadWord st w dst
          let st' ← archWriteWord st st w dst (~~~v)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .neg =>
      match insn.args with
      | [dst] => do
          let v ← archReadWord st w dst
          let st' ← archWriteWord st st w dst (0 - v)
          .ok { st' with rip := next, flags := archSubFlags w 0 v }
      | _ => .error (.decode st.rip)
  | .dec =>
      match insn.args with
      | [dst] => do
          let v ← archReadWord st w dst
          let sf := archSubFlags w v 1
          let st' ← archWriteWord st st w dst (v - 1)
          .ok { st' with rip := next
                         flags := { carry := st.flags.carry, zero := sf.zero,
                                    sign := sf.sign, overflow := sf.overflow } }
      | _ => .error (.decode st.rip)
  | .mov =>
      match insn.args with
      | [dst, src] => do
          let v ← archReadWord st w src
          let st' ← archWriteWord st st w dst v
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .movzx =>
      match insn.args with
      | [dst, src] => do
          let v ← archReadWord st insn.op.src src
          let st' ← archWriteWord st st w dst (archTrunc insn.op.src v)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .movsx =>
      match insn.args with
      | [dst, src] => do
          let v ← archReadWord st insn.op.src src
          let st' ← archWriteWord st st w dst (archSignExt insn.op.src v)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .movsxd =>
      match insn.args with
      | [dst, src] => do
          let v ← archReadWord st .w32 src
          let st' ← archWriteWord st st w dst (archSignExt .w32 v)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .lea =>
      match insn.args with
      | [dst, src] => do
          let st' ← archWriteWord st st w dst (archArgAddr st src)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .bswap =>
      match insn.args with
      | [dst] => do
          let v ← archReadWord st w dst
          let st' ← archWriteWord st st w dst (archBswap w v)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .cdq =>
      match insn.args with
      | [] =>
          let hi : Word := if (archBv .w32 (st.gprs .rax)).msb then 0xffffffffffffffff else 0
          .ok { archWriteReg st .w32 .rdx hi with rip := next }
      | _ => .error (.decode st.rip)
  | .cqo =>
      match insn.args with
      | [] =>
          let hi : Word := if (archBv .w64 (st.gprs .rax)).msb then 0xffffffffffffffff else 0
          .ok { archWriteReg st .w64 .rdx hi with rip := next }
      | _ => .error (.decode st.rip)
  | .push =>
      match insn.args with
      | [src] => do
          let v ← archReadWord st .w64 src
          let sp := st.gprs .rsp - 8
          let m' ← (st.mem.write64? sp v).mapError SpecFault.memory
          let st' := archWriteReg { st with mem := m' } .w64 .rsp sp
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .pop =>
      match insn.args with
      | [dst] => do
          let sp := st.gprs .rsp
          let v ← (st.mem.read64? sp).mapError SpecFault.memory
          let st1 := archWriteReg st .w64 .rsp (sp + 8)
          let st2 ← archWriteWord st st1 .w64 dst v
          .ok { st2 with rip := next }
      | _ => .error (.decode st.rip)
  | .shl => execShift st next .shl w insn.op.form insn.args
  | .shr => execShift st next .shr w insn.op.form insn.args
  | .sar => execShift st next .sar w insn.op.form insn.args
  | .rol => execRotate st next .rol w insn.op.form insn.args
  | .ror => execRotate st next .ror w insn.op.form insn.args
  | .imul =>
      match insn.op.form, insn.args with
      | .RM, [dst, src] => do
          let l ← archReadWord st w dst
          let r ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l * r)
          .ok { st' with rip := next, flags := archMulFlags w l r }
      | .RMI, [dst, src, .imm imm] | .RMI8, [dst, src, .imm imm] => do
          let l ← archReadWord st w src
          let st' ← archWriteWord st st w dst (l * imm)
          .ok { st' with rip := next, flags := archMulFlags w l imm }
      | _, _ => .error (.decode st.rip)
  | .mul =>
      match insn.args with
      | [src] => do
          let f ← archReadWord st w src
          let (lo, hi) := archUmul w f (st.gprs .rax)
          let st1 := archWriteReg st w .rax lo
          let st2 := archWriteReg st1 w .rdx hi
          .ok { st2 with rip := next, flags := archUmulFlags hi.toNat }
      | _ => .error (.decode st.rip)
  | .div =>
      match insn.args with
      | [src] => do
          let d ← archReadWord st w src
          let (q, r) ← archDiv w d (st.gprs .rax) (st.gprs .rdx)
          let st1 := archWriteReg st w .rax q
          let st2 := archWriteReg st1 w .rdx r
          .ok { st2 with rip := next, flags := {} }
      | _ => .error (.decode st.rip)
  | .idiv =>
      match insn.args with
      | [src] => do
          let d ← archReadWord st w src
          let (q, r) ← archIdiv w d (st.gprs .rax) (st.gprs .rdx)
          let st1 := archWriteReg st w .rax q
          let st2 := archWriteReg st1 w .rdx r
          .ok { st2 with rip := next, flags := {} }
      | _ => .error (.decode st.rip)
  | .bsr =>
      match insn.args with
      | [dst, src] => do
          let v ← archReadWord st w src
          let (idx, fl) ← archBsr w v
          let st' ← archWriteWord st st w dst idx
          .ok { st' with rip := next, flags := fl }
      | _ => .error (.decode st.rip)
  | .lzcnt =>
      match insn.args with
      | [dst, src] => do
          let s ← archReadWord st w src
          let v := archTrunc w s
          let cnt := archLzcnt w v
          let st' ← archWriteWord st st w dst cnt
          .ok { st' with rip := next
                         flags := { carry := some (v == 0), zero := some (cnt == 0),
                                    sign := none, overflow := none } }
      | _ => .error (.decode st.rip)
  | .tzcnt =>
      match insn.args with
      | [dst, src] => do
          let s ← archReadWord st w src
          let v := archTrunc w s
          let cnt := archTzcnt w v
          let st' ← archWriteWord st st w dst cnt
          .ok { st' with rip := next
                         flags := { carry := some (v == 0), zero := some (cnt == 0),
                                    sign := none, overflow := none } }
      | _ => .error (.decode st.rip)
  | .popcnt =>
      match insn.args with
      | [dst, src] => do
          let s ← archReadWord st w src
          let v := archTrunc w s
          let st' ← archWriteWord st st w dst (archPopcnt v)
          .ok { st' with rip := next
                         flags := { carry := some false, zero := some (v == 0),
                                    sign := some false, overflow := some false } }
      | _ => .error (.decode st.rip)
  | .setcc c =>
      match insn.args with
      | [dst] =>
          match archCondEval st.flags c with
          | none => .error (.undefinedFlag c)
          | some holds => do
              let st' ← archWriteWord st st .w8 dst (if holds then 1 else 0)
              .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .cmovcc c =>
      match insn.args with
      | [dst, src] => do
          let d ← archReadWord st w dst
          let s ← archReadWord st w src
          match archCondEval st.flags c with
          | none => .error (.undefinedFlag c)
          | some holds => do
              let st' ← archWriteWord st st w dst (if holds then s else d)
              .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .rorx =>
      match insn.args with
      | [dst, src, .imm imm] => do
          let v ← archReadWord st w src
          let cnt := archShiftCount w imm
          let st' ← archWriteWord st st w dst (UInt64.ofNat (archRotateVal .ror w v cnt).toNat)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .shlx =>
      match insn.args with
      | [dst, src, cntArg] => do
          let v ← archReadWord st w src
          let c ← archReadWord st w cntArg
          let st' ← archWriteWord st st w dst (UInt64.ofNat (archShiftVal .shl w v (archShiftCount w c)).toNat)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .shrx =>
      match insn.args with
      | [dst, src, cntArg] => do
          let v ← archReadWord st w src
          let c ← archReadWord st w cntArg
          let st' ← archWriteWord st st w dst (UInt64.ofNat (archShiftVal .shr w v (archShiftCount w c)).toNat)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .sarx =>
      match insn.args with
      | [dst, src, cntArg] => do
          let v ← archReadWord st w src
          let c ← archReadWord st w cntArg
          let st' ← archWriteWord st st w dst (UInt64.ofNat (archShiftVal .sar w v (archShiftCount w c)).toNat)
          .ok { st' with rip := next }
      | _ => .error (.decode st.rip)
  | .mulx =>
      match insn.args with
      | [dstLo, dstHi, src] => do
          let f ← archReadWord st w src
          let (lo, hi) := archUmul w f (st.gprs .rdx)
          let st1 ← archWriteWord st st w dstLo lo
          let st2 ← archWriteWord st st1 w dstHi hi
          .ok { st2 with rip := next }
      | _ => .error (.decode st.rip)
  | .movdqu =>
      match insn.op.form, insn.args with
      | .RM, [.xmm d, src] => do
          let v ← archReadVec st src
          .ok { archWriteXmm st d v with rip := next }
      | .MR, [dst, .xmm s] => do
          let st' ← archWriteVec st st dst (st.xmms s)
          .ok { st' with rip := next }
      | _, _ => .error (.decode st.rip)
  | .movdqa =>
      match insn.args with
      | [.xmm d, .xmm s] => .ok { archWriteXmm st d (st.xmms s) with rip := next }
      | _ => .error (.decode st.rip)
  | .pxor => execVecBin st next insn.args (· ^^^ ·)
  | .por => execVecBin st next insn.args (· ||| ·)
  | .pand => execVecBin st next insn.args (· &&& ·)
  | .paddb => execVecBin st next insn.args archVecAdd8
  | .paddd => execVecBin st next insn.args archVecAdd32
  | .paddq => execVecBin st next insn.args archVecAdd64
  | .psubb => execVecBin st next insn.args archVecSub8
  | .psubd => execVecBin st next insn.args archVecSub32
  | .punpckldq => execVecBin st next insn.args archVecUnpackLo32
  | .punpckhdq => execVecBin st next insn.args archVecUnpackHi32
  | .pcmpeqb => execVecBin st next insn.args archVecEq8
  | .pcmpeqd => execVecBin st next insn.args archVecEq32
  | .pshufb => execVecBin st next insn.args archVecShufB
  | .aesenc => execVecBin st next insn.args archAesEnc
  | .aesenclast => execVecBin st next insn.args archAesEncLast
  | .aesdec => execVecBin st next insn.args archAesDec
  | .aesdeclast => execVecBin st next insn.args archAesDecLast
  | .aesimc =>
      match insn.args with
      | [.xmm d, .xmm s] => .ok { archWriteXmm st d (archAesInvMixColumns (st.xmms s)) with rip := next }
      | _ => .error (.decode st.rip)
  | .pslld =>
      match insn.args with
      | [.xmm d, .imm imm] => .ok { archWriteXmm st d (archVecShl32 (st.xmms d) imm) with rip := next }
      | _ => .error (.decode st.rip)
  | .psrld =>
      match insn.args with
      | [.xmm d, .imm imm] => .ok { archWriteXmm st d (archVecShr32 (st.xmms d) imm) with rip := next }
      | _ => .error (.decode st.rip)
  | .pshufd =>
      match insn.args with
      | [.xmm d, .xmm s, .imm imm] => .ok { archWriteXmm st d (archVecShuf32 (st.xmms s) imm) with rip := next }
      | _ => .error (.decode st.rip)
  | .aeskeygenassist =>
      match insn.args with
      | [.xmm d, .xmm s, .imm imm] => .ok { archWriteXmm st d (archAesKeygenAssist (st.xmms s) imm) with rip := next }
      | _ => .error (.decode st.rip)
  | .pclmulqdq =>
      match insn.args with
      | [.xmm d, .xmm s, .imm imm] => .ok { archWriteXmm st d (archPclmulqdq (st.xmms d) (st.xmms s) imm) with rip := next }
      | _ => .error (.decode st.rip)
  | .pmovmskb =>
      match insn.args with
      | [.reg d, .xmm s] => .ok { archWriteReg st .w32 d (archVecMovMask8 (st.xmms s)) with rip := next }
      | _ => .error (.decode st.rip)
  | .movd =>
      match insn.op.form, insn.args with
      | .RM, [.xmm d, src] => do
          let v ← archReadWord st .w32 src
          .ok { archWriteXmm st d (BitVec.ofNat 128 (v &&& 0xffffffff).toNat) with rip := next }
      | .MR, [dst, .xmm s] => do
          let st' ← archWriteWord st st .w32 dst (UInt64.ofNat (archVecLane32 (st.xmms s) 0).toNat)
          .ok { st' with rip := next }
      | _, _ => .error (.decode st.rip)
  | .movq =>
      match insn.op.form, insn.args with
      | .RM, [.xmm d, src] => do
          let v ← archReadWord st .w64 src
          .ok { archWriteXmm st d (Vec128.ofWords v 0) with rip := next }
      | .MR, [dst, .xmm s] => do
          let st' ← archWriteWord st st .w64 dst (st.xmms s).lo
          .ok { st' with rip := next }
      | _, _ => .error (.decode st.rip)

/-- `specExec` is the independent standalone `BitVec` architectural evaluator `archExec`. -/
abbrev specExec (insn : SpecInsn) (st : SpecState) : Except SpecFault SpecState :=
  archExec insn st

/-- Flat-RIP deterministic single-step transition (matches `ByteEval.step`). -/
def specStep (text : ByteArray) (textBase : Word) (st : SpecState) :
    Except SpecFault SpecState :=
  let off := (st.rip - textBase).toNat
  match Decode.decodeAt text off with
  | some dec => archExec (SpecInsn.ofDecoded dec) st
  | none =>
      match ByteEval.decodeAvx512At text off with
      | some dec512 =>
          match ByteEval.executeAvx512 dec512 st.toByte with
          | .ok bs' => .ok (SpecState.ofByte bs')
          | .error bf => .error (SpecFault.ofByte bf)
      | none => .error (.decode st.rip)

/-- Canonical-RIP deterministic single-step transition enforcing 48-bit
sign-extended addresses on both instruction fetch and post-step RIP
(closing the `ROW [116] ret w64 ZO` canonical-RIP gap noted in `README.md`). -/
def specStepCanonical (text : ByteArray) (textBase : Word) (st : SpecState) :
    Except SpecFault SpecState :=
  if !isCanonicalAddr st.rip then
    .error (.nonCanonicalRip st.rip)
  else
    match specStep text textBase st with
    | .error f => .error f
    | .ok st' =>
        if isCanonicalAddr st'.rip then .ok st'
        else .error (.nonCanonicalRip st'.rip)

/-- Multi-step deterministic execution (flat RIP). -/
def specRun (text : ByteArray) (textBase : Word) : Nat → SpecState →
    Except SpecFault SpecState
  | 0, st => .ok st
  | fuel + 1, st =>
      match specStep text textBase st with
      | .error f => .error f
      | .ok st' => specRun text textBase fuel st'

/-- Multi-step deterministic execution (canonical 48-bit RIP enforced every step). -/
def specRunCanonical (text : ByteArray) (textBase : Word) : Nat → SpecState →
    Except SpecFault SpecState
  | 0, st =>
      if isCanonicalAddr st.rip then .ok st else .error (.nonCanonicalRip st.rip)
  | fuel + 1, st =>
      match specStepCanonical text textBase st with
      | .error f => .error f
      | .ok st' => specRunCanonical text textBase fuel st'

/-! ## Determinism & Composition -/

theorem specExec_det {insn : SpecInsn} {st : SpecState}
    {r₁ r₂ : Except SpecFault SpecState}
    (h₁ : specExec insn st = r₁) (h₂ : specExec insn st = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

theorem specStep_det {text : ByteArray} {textBase : Word} {st : SpecState}
    {r₁ r₂ : Except SpecFault SpecState}
    (h₁ : specStep text textBase st = r₁) (h₂ : specStep text textBase st = r₂) :
    r₁ = r₂ :=
  h₁.symm.trans h₂

theorem specRun_det {text : ByteArray} {textBase : Word} {fuel : Nat} {st : SpecState}
    {r₁ r₂ : Except SpecFault SpecState}
    (h₁ : specRun text textBase fuel st = r₁)
    (h₂ : specRun text textBase fuel st = r₂) : r₁ = r₂ :=
  h₁.symm.trans h₂

@[simp] theorem specRun_zero (text : ByteArray) (textBase : Word) (st : SpecState) :
    specRun text textBase 0 st = .ok st := rfl

theorem specRun_succ (text : ByteArray) (textBase : Word) (fuel : Nat) (st : SpecState) :
    specRun text textBase (fuel + 1) st =
      match specStep text textBase st with
      | .error f => .error f
      | .ok st' => specRun text textBase fuel st' := rfl

theorem specRun_add (text : ByteArray) (textBase : Word) (m n : Nat) (st : SpecState) :
    specRun text textBase (m + n) st =
      match specRun text textBase m st with
      | .error f => .error f
      | .ok mid => specRun text textBase n mid := by
  induction m generalizing st with
  | zero => simp [specRun]
  | succ m ih =>
      rw [Nat.succ_add, specRun_succ, specRun_succ]
      cases specStep text textBase st with
      | error f => rfl
      | ok mid => exact ih mid

/-! ## Canonical-RIP Agreement -/

theorem specStepCanonical_eq_of_canonical {text : ByteArray} {textBase : Word}
    {st st' : SpecState}
    (hPre : isCanonicalAddr st.rip = true)
    (hStep : specStep text textBase st = .ok st')
    (hPost : isCanonicalAddr st'.rip = true) :
    specStepCanonical text textBase st = .ok st' := by
  simp [specStepCanonical, hPre, hStep, hPost]

theorem specStepCanonical_err_of_canonical {text : ByteArray} {textBase : Word}
    {st : SpecState} {f : SpecFault}
    (hPre : isCanonicalAddr st.rip = true)
    (hStep : specStep text textBase st = .error f) :
    specStepCanonical text textBase st = .error f := by
  simp [specStepCanonical, hPre, hStep]

/-! ## Refinement Facts (40 Shift/Rotate Rows + `ROW [273] bsr`) -/

theorem shift_zero_flags_refines (op : ShiftOp) (w : Width) (val : Word)
    (hwFlags : ByteEval.Flags) :
    SpecFlagsRefines (archShiftFlags op w val 0) hwFlags := by
  intro f b h
  cases f <;> simp [archShiftFlags, ByteEval.Flags.get] at h

theorem rotate_mod_zero_flags_refines (op : RotateOp) (w : Width) (val : Word)
    (count : Nat) (hmod : count % w.bits = 0) (before hwFlags : ByteEval.Flags)
    (hkeep : ∀ f b, (f = .zf ∨ f = .sf) → before.get f = some b → hwFlags.get f = some b) :
    SpecFlagsRefines (archRotateFlags op w val count before) hwFlags := by
  intro f b h
  cases f <;> simp [archRotateFlags, hmod, ByteEval.Flags.get] at h
  · exact hkeep .zf b (Or.inl rfl) h
  · exact hkeep .sf b (Or.inr rfl) h

theorem bsr_zero_faults (w : Width) (src : Word) (hzero : archTrunc w src = 0) :
    archBsr w src = .error (.undefinedFlag .eq) := by
  simp [archBsr, hzero]

theorem bsr_nonzero_ok (w : Width) (src : Word) (hnz : (archTrunc w src).toNat ≠ 0) :
    archBsr w src =
      .ok (UInt64.ofNat (archTrunc w src).toNat.log2,
           { carry := none, zero := some false, sign := none, overflow := none }) := by
  have hbeq : ((archTrunc w src).toNat == 0) = false := beq_false_of_ne hnz
  simp [archBsr, hbeq]

/-! ## Direct Standalone Memory Framing -/

/-- Memory permission and non-writable byte preservation predicate. -/
def MemFrame (m m' : Memory) : Prop :=
  m'.readable = m.readable ∧
    m'.writable = m.writable ∧
    ∀ a, m.writable a = false → m'.bytes a = m.bytes a

theorem MemFrame.refl (m : Memory) : MemFrame m m := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem MemFrame.trans {m₁ m₂ m₃ : Memory} (h₁ : MemFrame m₁ m₂) (h₂ : MemFrame m₂ m₃) :
    MemFrame m₁ m₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun a ha =>
    (h₂.2.2 a (by rw [h₁.2.1]; exact ha)).trans (h₁.2.2 a ha)⟩

private theorem rangeAllowed_get {perm : Word → Bool} {a : Word} :
    ∀ {n i : Nat}, Memory.rangeAllowed perm a n = true → i < n →
      perm (a + UInt64.ofNat i) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, h, hi => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      by_cases heq : i = n
      · subst heq; exact h.2
      · exact rangeAllowed_get h.1 (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) heq)

private theorem writeLittle_perms (m : Memory) (a v : Word) :
    ∀ n, (m.writeLittle a v n).readable = m.readable ∧
      (m.writeLittle a v n).writable = m.writable
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
      have ih := writeLittle_perms m a v n
      exact ⟨ih.1, ih.2⟩

private theorem writeLittle_out (m : Memory) (a v : Word) {x : Word} (hx : m.writable x = false) :
    ∀ n, Memory.rangeAllowed m.writable a n = true →
      (m.writeLittle a v n).bytes x = m.bytes x
  | 0, _ => rfl
  | n + 1, h => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      have hne : x ≠ a + UInt64.ofNat n := by
        intro heq; subst heq; rw [h.2] at hx; cases hx
      simp only [Memory.writeLittle, Memory.writeByte, beq_iff_eq, hne, ↓reduceIte]
      exact writeLittle_out m a v hx n h.1

private theorem mem_write?_frame {m m' : Memory} {w : Width} {a v : Word}
    (h : m.write? w a v = .ok m') : MemFrame m m' := by
  unfold Memory.write? at h
  split at h
  · rename_i hw
    cases h
    exact ⟨(writeLittle_perms m a v _).1, (writeLittle_perms m a v _).2,
      fun _ hx => writeLittle_out m a v hx _ hw⟩
  · cases h

private theorem mem_write128?_frame {m m' : Memory} {a : Word} {v : Vec128}
    (h : m.write128? a v = .ok m') : MemFrame m m' := by
  unfold Memory.write128? at h
  split at h
  · rename_i hw
    cases h
    have hlo : Memory.rangeAllowed m.writable a 8 = true := by
      have go : ∀ n, n ≤ 8 → (∀ i, i < n → m.writable (a + UInt64.ofNat i) = true) →
          Memory.rangeAllowed m.writable a n = true := by
        intro n; induction n with
        | zero => intro _ _; rfl
        | succ k ih =>
            intro hk hall
            simp only [Memory.rangeAllowed, Bool.and_eq_true]
            exact ⟨ih (Nat.le_of_succ_le hk) (fun i hi => hall i (Nat.lt_succ_of_lt hi)),
              hall k (Nat.lt_succ_self k)⟩
      exact go 8 (Nat.le_refl _) (fun i hi => rangeAllowed_get hw (by omega))
    have hhi : Memory.rangeAllowed (m.write64 a v.lo).writable (a + 8) 8 = true := by
      have hwp := (writeLittle_perms m a v.lo 8).2
      have go : ∀ n, n ≤ 8 → (∀ i, i < n → m.writable (a + 8 + UInt64.ofNat i) = true) →
          Memory.rangeAllowed m.writable (a + 8) n = true := by
        intro n; induction n with
        | zero => intro _ _; rfl
        | succ k ih =>
            intro hk hall
            simp only [Memory.rangeAllowed, Bool.and_eq_true]
            exact ⟨ih (Nat.le_of_succ_le hk) (fun i hi => hall i (Nat.lt_succ_of_lt hi)),
              hall k (Nat.lt_succ_self k)⟩
      change Memory.rangeAllowed (m.writeLittle a v.lo 8).writable (a + 8) 8 = true
      rw [hwp]
      exact go 8 (Nat.le_refl _) (fun i hi => by
        have h1 := rangeAllowed_get hw (i := 8 + i) (by omega)
        have hadd : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [UInt64.add_assoc]; congr 1
          apply UInt64.eq_of_toBitVec_eq; simp
        rwa [hadd])
    have f1 : MemFrame m (m.write64 a v.lo) :=
      ⟨(writeLittle_perms m a v.lo 8).1, (writeLittle_perms m a v.lo 8).2,
        fun _ hx => writeLittle_out m a v.lo hx 8 hlo⟩
    have f2 : MemFrame (m.write64 a v.lo) ((m.write64 a v.lo).write64 (a + 8) v.hi) :=
      ⟨(writeLittle_perms _ (a + 8) v.hi 8).1, (writeLittle_perms _ (a + 8) v.hi 8).2,
        fun _ hx => writeLittle_out _ (a + 8) v.hi hx 8 hhi⟩
    exact f1.trans f2
  · cases h

theorem archWriteWord_frame {pre cur nxt : SpecState} {w : Width} {arg : Arg} {v : Word}
    (h : archWriteWord pre cur w arg v = .ok nxt) : MemFrame cur.mem nxt.mem := by
  cases arg with
  | reg _ | xmm _ | imm _ => cases h; exact MemFrame.refl _
  | mem a =>
      unfold archWriteWord at h
      cases hw : cur.mem.write? w (archMemAddr a pre) v with
      | error e => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok m' =>
          simp [hw, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h
          exact mem_write?_frame hw

theorem archWriteVec_frame {pre cur nxt : SpecState} {arg : Arg} {v : Vec128}
    (h : archWriteVec pre cur arg v = .ok nxt) : MemFrame cur.mem nxt.mem := by
  cases arg with
  | reg _ | xmm _ | imm _ => cases h; exact MemFrame.refl _
  | mem a =>
      unfold archWriteVec at h
      cases hw : cur.mem.write128? (archMemAddr a pre) v with
      | error e => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok m' =>
          simp [hw, Except.mapError, bind, Except.bind, pure, Except.pure] at h
          cases h
          exact mem_write128?_frame hw

private theorem bind_except_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [bind, Except.bind] using h⟩

private theorem mapError_write64?_frame {m : Memory} {a v : Word} {m' : Memory}
    (h : (m.write64? a v).mapError SpecFault.memory = .ok m') : MemFrame m m' := by
  cases hw : m.write64? a v with
  | error _ => simp [hw, Except.mapError] at h
  | ok x => simp [hw, Except.mapError] at h; subst h; exact mem_write?_frame hw

private theorem execVecBin_frame {st st' : SpecState} {next : Word} {args : List Arg}
    {f : Vec128 → Vec128 → Vec128}
    (h : execVecBin st next args f = .ok st') : MemFrame st.mem st'.mem := by
  unfold execVecBin at h
  split at h
  · cases h; exact MemFrame.refl _
  · cases h

private theorem execShift_frame {st st' : SpecState} {next : Word} {op : ShiftOp}
    {w : Width} {form : OpEn} {args : List Arg}
    (h : execShift st next op w form args = .ok st') : MemFrame st.mem st'.mem := by
  unfold execShift at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_except_ok h
    obtain ⟨s1, hs1, h⟩ := bind_except_ok h
    cases h; dsimp only; exact archWriteWord_frame hs1
  · obtain ⟨_, _, h⟩ := bind_except_ok h
    obtain ⟨s1, hs1, h⟩ := bind_except_ok h
    cases h; dsimp only; exact archWriteWord_frame hs1
  · cases h

private theorem execRotate_frame {st st' : SpecState} {next : Word} {op : RotateOp}
    {w : Width} {form : OpEn} {args : List Arg}
    (h : execRotate st next op w form args = .ok st') : MemFrame st.mem st'.mem := by
  unfold execRotate at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_except_ok h
    obtain ⟨s1, hs1, h⟩ := bind_except_ok h
    cases h; dsimp only; exact archWriteWord_frame hs1
  · obtain ⟨_, _, h⟩ := bind_except_ok h
    obtain ⟨s1, hs1, h⟩ := bind_except_ok h
    cases h; dsimp only; exact archWriteWord_frame hs1
  · cases h

/-- Any succeeding `specExec` (`archExec`) preserves memory permissions and leaves
every non-writable byte untouched. -/
theorem specExec_frame {insn : SpecInsn} {st st' : SpecState}
    (h : specExec insn st = .ok st') : MemFrame st.mem st'.mem := by
  unfold specExec archExec at h
  dsimp only at h
  cases insn with
  | mk op args len =>
    cases op with
    | mk mn w form src =>
      cases mn <;> dsimp only at h
      · -- add
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- adc
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- or
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- and
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- sub
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- sbb
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- xor
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- cmp
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          cases h; exact MemFrame.refl _
        · cases h
      · -- test
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          cases h; exact MemFrame.refl _
        · cases h
      · -- not
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- neg
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- dec
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · exact execShift_frame h -- shl
      · exact execShift_frame h -- shr
      · exact execShift_frame h -- sar
      · exact execRotate_frame h -- rol
      · exact execRotate_frame h -- ror
      · -- bswap
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- bsr
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- lzcnt
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- tzcnt
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- mov
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- movzx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- movsx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- movsxd
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- lea
        split at h
        · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- imul
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- mul
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; cases h; exact MemFrame.refl _
        · cases h
      · -- div
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          cases h; exact MemFrame.refl _
        · cases h
      · -- idiv
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          cases h; exact MemFrame.refl _
        · cases h
      · -- cdq
        split at h <;> cases h; exact MemFrame.refl _
      · -- cqo
        split at h <;> cases h; exact MemFrame.refl _
      · -- setcc
        split at h
        · split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- cmovcc
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- push
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨m', hm', h⟩ := bind_except_ok h; cases h; dsimp only; exact mapError_write64?_frame hm'
        · cases h
      · -- pop
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only
          exact archWriteWord_frame (cur := archWriteReg st .w64 .rsp (st.gprs .rsp + 8)) hs1
        · cases h
      · -- call
        split at h
        · obtain ⟨m', hm', h⟩ := bind_except_ok h; cases h; dsimp only; exact mapError_write64?_frame hm'
        · cases h
      · -- jmp
        split at h <;> cases h <;> exact MemFrame.refl _
      · -- jcc
        split at h
        · split at h
          · cases h
          · cases h; exact MemFrame.refl _
        · cases h
      · -- ret
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; cases h; exact MemFrame.refl _
        · cases h
      · -- movdqu
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; cases h; exact MemFrame.refl _
        · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteVec_frame hs1
        · cases h
      · -- movdqa
        split at h <;> cases h; exact MemFrame.refl _
      · exact execVecBin_frame h -- pxor
      · exact execVecBin_frame h -- por
      · exact execVecBin_frame h -- pand
      · exact execVecBin_frame h -- paddb
      · exact execVecBin_frame h -- paddd
      · exact execVecBin_frame h -- paddq
      · exact execVecBin_frame h -- psubb
      · exact execVecBin_frame h -- psubd
      · -- pslld
        split at h <;> cases h; exact MemFrame.refl _
      · -- psrld
        split at h <;> cases h; exact MemFrame.refl _
      · exact execVecBin_frame h -- punpckldq
      · exact execVecBin_frame h -- punpckhdq
      · -- pshufd
        split at h <;> cases h; exact MemFrame.refl _
      · exact execVecBin_frame h -- pcmpeqb
      · exact execVecBin_frame h -- pcmpeqd
      · -- pmovmskb
        split at h <;> cases h; exact MemFrame.refl _
      · -- movd
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; cases h; exact MemFrame.refl _
        · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- movq
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; cases h; exact MemFrame.refl _
        · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · exact execVecBin_frame h -- pshufb
      · -- popcnt
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · exact execVecBin_frame h -- aesenc
      · exact execVecBin_frame h -- aesenclast
      · exact execVecBin_frame h -- aesdec
      · exact execVecBin_frame h -- aesdeclast
      · -- aesimc
        split at h <;> cases h; exact MemFrame.refl _
      · -- aeskeygenassist
        split at h <;> cases h; exact MemFrame.refl _
      · -- pclmulqdq
        split at h <;> cases h; exact MemFrame.refl _
      · -- rorx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- shlx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- shrx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- sarx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- mulx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h
          obtain ⟨s1, hs1, h⟩ := bind_except_ok h
          obtain ⟨s2, hs2, h⟩ := bind_except_ok h
          cases h
          dsimp only; exact (archWriteWord_frame hs1).trans (archWriteWord_frame hs2)
        · cases h
      · -- adcx
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h
      · -- adox
        split at h
        · obtain ⟨_, _, h⟩ := bind_except_ok h; obtain ⟨_, _, h⟩ := bind_except_ok h
          split at h
          · cases h
          · obtain ⟨s1, hs1, h⟩ := bind_except_ok h; cases h; dsimp only; exact archWriteWord_frame hs1
        · cases h

end IxCC.X86.Spec
