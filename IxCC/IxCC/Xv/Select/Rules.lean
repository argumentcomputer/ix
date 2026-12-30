import IxCC.Xv.Select.Producer
import IxCC.Xv.Select.IsaTarget
import IxCC.Xv.Select.Narrow

/-!
# Statement rules

The rules for Lir statements, each named for the firing counts:

| Lir | Xv | Rule |
| --- | --- | --- |
| `x := k` | `xor x32, x32`; `mov r32, imm32`; `mov r/m64, imm32`; `movabs` | 5 (`imm.*`) |
| `x := a` | `move` | `move` |
| `x := a op b` (add, sub, and, or, xor) | `op r/m, r`, tied to `a` | `alu.rr` |
| `x := a op k` | `op r/m, imm8` (83 /d) or `imm32` (81 /d), tied | 6 (`alu.imm8`, `alu.imm32`) |
| `x := a op (load m)` | `op r, m` (RM), tied | 9 (`alu.load`) |
| `x := a + b`, `a ± k` at w64, `a` live on | `lea x, [a + b·s + k]`, untied, with folding | 7 (`lea.add`) |
| `x := addr m` | `lea` | 8 (`lea.addr`) |
| `x := a * b`, `a * k` | `imul r, r/m` (tied), `imul r, r/m, imm8/imm32` | 12 (`imul.*`) |
| `x := a * (load m)` | `imul r, m` | 9 (`imul.load`) |
| `x := a shift k`, `a shift c` | `shl/shr/sar r/m, imm8` (C1), `r/m, cl` (D3, `c` fixed `rcx`), tied; `lea [a·2^k]` for a live-on `a`, `k ≤ 3` | 12 (`shift.imm`, `shift.cl`, `shl.lea`) |
| `x := a udiv b`, `a urem b` | `xor hi32, hi32; div r/m` with `a`, `hi` fixed `rax`, `rdx` | 12 (`div.quot`, `div.rem`, `div.load`) |
| `x := select c w a b t f` | `fused cmp/test (cmovcc)` with `x` tied to `f` | 10 (`select.cmov`) |
| `x := test c w a b` | `fused cmp/test (setcc)` with `x` zeroed first (an early definition) | 11 (`test.setcc`) |
| narrow (w8, w16) arithmetic | the w32 row (shifts: the w8/w16 row), then `movzx` unless the result is already zero-extended (`argFits`) | `alu.narrow` |
| `x := load w zero m` | `mov r64/r32, m`, `movzx r32, m8/m16` | `load.*` |
| `x := load w sign m` | zero-extending load, `xor 2^(w−1)`, `add −2^(w−1)` | `load.sext` |
| `store w m a` | `mov m, r` or `mov m, imm` | `store.*` |
| `call` | `call`, immediates materialized | `call` |

Lir results are zero-extended at every width; 32-bit machine writes
zero-extend too, and narrower ones do not, so narrow arithmetic runs at
width 32 (its low bits depend only on its operands' low bits), narrow
shifts run at their own width (a right shift reads only the low `w` bits),
and both are zero-extended with `movzx`, except where
the operands already fit the width (`Select.Narrow`: `and` with one fitting
operand, `or`/`xor` with two, a shift of a fitting operand), so the extension
is the identity; narrow division zero-extends its
operands to 32 bits first. Shift counts are masked alike by Lir and the
machine (63 at width 64, else 31). A sign-extending load uses `movzx`, `xor`
and `add` until `movsx` joins the table. -/

namespace IxCC.Xv.Select

open IxCC.Lir (VReg Word)

def aluMnemonic : Lir.BinOp → X86.Mnemonic
  | .add => .add
  | .sub => .sub
  | .and => .and
  | .or => .or
  | _ => .xor

def shiftMnemonic : Lir.BinOp → X86.Mnemonic
  | .shl => .shl
  | .shr => .shr
  | _ => .sar

def rotateMnemonic : Lir.BinOp → X86.Mnemonic
  | .rol => .rol
  | _ => .ror

def narrowWidth (w : X86.Width) : Bool := w == .w8 || w == .w16

/-- The width a Lir operation at `w` runs at: 32 for narrow widths. -/
def opWidth (w : X86.Width) : X86.Width := if narrowWidth w then .w32 else w

/-- The width a narrow result is re-extended at: `w`, or 32 (no extension) when the
result is already zero-extended (`fits`). -/
def extWidth (fits : Bool) (w : X86.Width) : X86.Width := if narrowWidth w && fits then .w32 else w

/-- Zero-extend a narrow result computed in `dst` into `x`. -/
def narrowed (w : X86.Width) (x dst : VReg) (body : List (Inst VReg)) : SelM (List (Inst VReg)) := do
  if narrowWidth w then
    fire "alu.narrow"
    return body ++ [.op (row .movzx .w32 .RM w) [x] [.r dst]]
  return body

/-- `dst := a op k` at width `wo`, tied to `a` (rule 6).
Identity immediates (`wo.truncate k == 0`) fold to an untied copy/truncation
(`add`/`sub`/`or`/`xor`) or zeroing (`and`). -/
def aluImm (mn : X86.Mnemonic) (wo : X86.Width) (dst a : VReg) (k : Word) : SelM (List (Inst VReg)) := do
  if wo.truncate k == 0 then
    if mn == .and then
      fire "imm.xorZero"
      return [.zero dst]
    else
      fire "move"
      return truncTo wo dst a
  match imm8? wo k with
  | some c =>
      fire "alu.imm8"
      return [.op (row mn wo .MI8) [dst] [.r a, .i c]]
  | none =>
  match immFull? wo k with
  | some c =>
      fire "alu.imm32"
      return [.op (row mn wo .MI) [dst] [.r a, .i c]]
  | none =>
      let (t, pre) ← materialize k
      fire "alu.rr"
      return pre ++ [.op (row mn wo .MR) [dst] [.r a, .r t]]

/-- The operand order for a tied commutative row: tie the operand that dies
here when the other lives on, so the allocator needs no copy. -/
def tieOrder (a b : VReg) : SelM (VReg × VReg) := do
  if (← useCount a) > 1 && (← useCount b) == 1 then
    fire "tie.swap"
    return (b, a)
  return (a, b)

/-- Rule 7: `x := a + b` or `a ± k` at width 64 as an untied `lea`, when an
operand lives on (so a tie would cost a copy) or address arithmetic folds
into it. -/
def leaAdd? (x : VReg) (o : Lir.BinOp) (a b : Lir.Arg) : SelM (Option (List (Inst VReg))) := do
  let (lin, regs) : Lin × List VReg := match o, a, b with
    | .add, .v a, .v b => ((Lin.ofArg (.v a)).add (Lin.ofArg (.v b)), [a, b])
    | .add, .v a, .imm k | .add, .imm k, .v a => ((Lin.ofArg (.v a)).add (Lin.ofArg (.imm k)), [a])
    | .sub, .v a, .imm k => ((Lin.ofArg (.v a)).add { disp := -(k.toNat : Int) }, [a])
    | _, _, _ => ({}, [])
  if regs.isEmpty then return none
  let (folded, used) ← foldLin lin
  let liveOn ← regs.allM fun r => return (← useCount r) > 1
  unless !used.isEmpty || liveOn do return none
  match folded.encode with
  | some am =>
      commitFold used
      fire "lea.add"
      return some [.op leaRow [x] [.m am]]
  | none => return none

/-- `x := a op b` for add, sub, and, or, xor, at statement `i`. -/
def selectAlu (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelM (List (Inst VReg)) := do
  if w == .w64 && (o == .add || o == .sub) then
    if let some out ← leaAdd? x o a b then return out
  let narrow := narrowWidth w
  let wo := opWidth w
  let ext := extWidth (aluFits (← read) o w a b) w
  let dst ← if narrowWidth ext then fresh else pure x
  let mn := aluMnemonic o
  let trunc (k : Word) : Word := if narrow then w.truncate k else k
  let body ← match a, b with
    | .v a, .v b => do
        -- Rule 9: a single-use load operand folds into `op r, m`.
        if let some m ← sinkLoad? b i wo.bytes then
          fire "alu.load"
          return ← narrowed ext x dst [.op (row mn wo .RM) [dst] [.r a, .m m]]
        if o != .sub then
          if let some m ← sinkLoad? a i wo.bytes then
            fire "alu.load"
            return ← narrowed ext x dst [.op (row mn wo .RM) [dst] [.r b, .m m]]
        let (a, b) ← if o == .sub then pure (a, b) else tieOrder a b
        fire "alu.rr"
        pure [.op (row mn wo .MR) [dst] [.r a, .r b]]
    | .v a, .imm k => aluImm mn wo dst a (trunc k)
    | .imm k, .v b =>
        if o == .sub then do
          let (t, pre) ← materialize k
          fire "alu.rr"
          pure (pre ++ [.op (row mn wo .MR) [dst] [.r t, .r b]])
        else do
          fire "alu.swap"
          aluImm mn wo dst b (trunc k)
    | .imm ka, .imm kb => do
        let (t, pre) ← materialize ka
        pure (pre ++ (← aluImm mn wo dst t (trunc kb)))
  narrowed ext x dst body

/-- `dst := a * k` at width `wo` (untied three-operand `imul`). -/
def mulImm (wo : X86.Width) (dst a : VReg) (k : Word) : SelM (List (Inst VReg)) := do
  match imm8? wo k with
  | some c =>
      fire "imul.imm8"
      return [.op (row .imul wo .RMI8) [dst] [.r a, .i c]]
  | none =>
  match immFull? wo k with
  | some c =>
      fire "imul.imm32"
      return [.op (row .imul wo .RMI) [dst] [.r a, .i c]]
  | none =>
      let (t, pre) ← materialize k
      fire "imul.rr"
      return pre ++ [.op (row .imul wo .RM) [dst] [.r a, .r t]]

/-- `x := a * b` (rule 12's `imul`, and rule 9 for a folded load). -/
def selectMul (i : Nat) (x : VReg) (w : X86.Width) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  let narrow := narrowWidth w
  let wo := opWidth w
  let dst ← if narrow then fresh else pure x
  let trunc (k : Word) : Word := if narrow then w.truncate k else k
  let rm := row .imul wo .RM
  let body ← match a, b with
    | .v a, .v b => do
        match ← sinkLoad? b i wo.bytes with
        | some m =>
            fire "imul.load"
            pure [.op rm [dst] [.r a, .m m]]
        | none =>
        match ← sinkLoad? a i wo.bytes with
        | some m =>
            fire "imul.load"
            pure [.op rm [dst] [.r b, .m m]]
        | none =>
            let (a, b) ← tieOrder a b
            fire "imul.rr"
            pure [.op rm [dst] [.r a, .r b]]
    | .v a, .imm k | .imm k, .v a => mulImm wo dst a (trunc k)
    | .imm ka, .imm kb => do
        let (t, pre) ← materialize ka
        pure (pre ++ (← mulImm wo dst t (trunc kb)))
  narrowed w x dst body

/-- `x := a shift b` (rule 12): by a constant count (already masked as Lir
and the machine mask it) or by a register in `cl`. -/
def selectShift (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  let liveOn ← match a with
    | .v y => do pure (decide ((← useCount y) > 1))
    | .imm _ => pure false
  let ext := extWidth (argFits (← read) w.bits narrowFuel a) w
  let (a, pre) ← argReg a
  let mn := shiftMnemonic o
  match b with
  | .imm k =>
      let s := (k &&& Lir.shiftMask w).toNat
      if s == 0 then
        fire "shift.zero"
        return pre ++ truncTo w x a
      if o == .shl && w == .w64 && s ≤ 3 && liveOn then
        if let some am := encodeTerms [(.r a, 2 ^ s)] 0 then
          fire "shl.lea"
          return pre ++ [.op leaRow [x] [.m am]]
      let dst ← if narrowWidth ext then fresh else pure x
      fire "shift.imm"
      return pre ++ (← narrowed ext x dst [.op (row mn w .MI) [dst] [.r a, .i (UInt64.ofNat s)]])
  | .v c =>
      let dst ← if narrowWidth ext then fresh else pure x
      fire "shift.cl"
      return pre ++ (← narrowed ext x dst [.op (row mn w .MC) [dst] [.r a, .r c]])

/-- `x := a rotate b` (rule 12): by a constant count (masked modulo `w.bits`)
or by a register in `cl`. -/
def selectRotate (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  let (a, pre) ← argReg a
  let mn := rotateMnemonic o
  match b with
  | .imm k =>
      let r := (k &&& Lir.shiftMask w).toNat % w.bits
      if r == 0 then
        fire "rotate.zero"
        return pre ++ truncTo w x a
      let dst ← if narrowWidth w then fresh else pure x
      fire "rotate.imm"
      return pre ++ (← narrowed w x dst [.op (row mn w .MI) [dst] [.r a, .i (UInt64.ofNat r)]])
  | .v c =>
      let dst ← if narrowWidth w then fresh else pure x
      fire "rotate.cl"
      return pre ++ (← narrowed w x dst [.op (row mn w .MC) [dst] [.r a, .r c]])

/-- `x := a udiv b` (`rem`: `urem`) at statement `i` (rule 12): `div` on
`rdx:rax` with the high half zeroed, so it never overflows; a zero divisor
is Lir's `stuck` and the row's `#DE` alike. Narrow widths divide the
zero-extended operands at width 32. A single-use load divisor folds. -/
def selectDiv (i : Nat) (x : VReg) (rem : Bool) (w : X86.Width) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  let narrow := narrowWidth w
  let wo := opWidth w
  let (lo, preA) ← if narrow then argTrunc w a else argReg a
  let (divisor, preB) ← match b with
    | .v y =>
        if narrow then do
          let (t, pre) ← argTrunc w (.v y)
          pure (XArg.r t, pre)
        else do
          match ← sinkLoad? y i wo.bytes with
          | some m =>
              fire "div.load"
              pure (XArg.m m, [])
          | none => pure (XArg.r y, [])
    | .imm k => do
        let (t, pre) ← materialize (w.truncate k)
        pure (XArg.r t, pre)
  let hi ← fresh
  let q ← if rem then fresh else pure x
  let r ← if rem then pure x else fresh
  fire (if rem then "div.rem" else "div.quot")
  return preA ++ preB ++ [.zero hi, .op (X86.Op.divM wo) [q, r] [divisor, .r lo, .r hi]]

/-- `x := a op b`. -/
def selectBin (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width) (a b : Lir.Arg) :
    SelM (List (Inst VReg)) :=
  match o with
  | .add | .sub | .and | .or | .xor => selectAlu i x o w a b
  | .mul => selectMul i x w a b
  | .shl | .shr | .sar => selectShift x o w a b
  | .rol | .ror => selectRotate x o w a b
  | .udiv => selectDiv i x false w a b
  | .urem => selectDiv i x true w a b

/-- Rule 10: `x := if c w a b then t else f` as a fused compare and `cmovcc`
(64-bit: `t` and `f` are whole words), `x` tied to `f`; a single-use
64-bit load `t` folds into the `cmovcc` source. -/
def selectSelect (i : Nat) (x : VReg) (c : Lir.Cond) (w : X86.Width) (a b t f : Lir.Arg) :
    SelM (List (Inst VReg)) := do
  let pr ← compareProducer c w a b
  let (f, preF) ← argReg f
  let (t, preT) ← match t with
    | .v y => do
        match ← sinkLoad? y i 8 with
        | some m =>
            fire "select.load"
            pure (XArg.m m, [])
        | none => pure (XArg.r y, [])
    | .imm k => do
        let (y, pre) ← materialize k
        pure (XArg.r y, pre)
  fire "select.cmov"
  return pr.pre ++ preF ++ preT ++ [.fused pr.op pr.args (X86.Op.cmovRM pr.cond .w64) [x] [.r f, t]]

/-- Rule 11: `x := if c w a b then 1 else 0` as a fused compare and
`setcc`, whose expansion zeroes `x` first. -/
def selectTest (x : VReg) (c : Lir.Cond) (w : X86.Width) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  let pr ← compareProducer c w a b
  fire "test.setcc"
  return pr.pre ++ [.fused pr.op pr.args (X86.Op.setccM pr.cond) [x] []]

/-- A load, zero- or sign-extended. -/
def selectLoad (x : VReg) (w : X86.Width) (e : Lir.Ext) (m : Lir.Addr) : SelM (List (Inst VReg)) := do
  let am ← buildAmode m
  let zeroRow := match w with
    | .w64 => row .mov .w64 .RM
    | .w32 => row .mov .w32 .RM
    | w => row .movzx .w32 .RM w
  match w, e with
  | .w64, _ =>
      fire "load.mov64"
      return [.op zeroRow [x] [.m am]]
  | .w32, .zero =>
      fire "load.mov32"
      return [.op zeroRow [x] [.m am]]
  | _, .zero =>
      fire "load.movzx"
      return [.op zeroRow [x] [.m am]]
  | _, .sign =>
      -- sext z = (z ^ 2^(w−1)) − 2^(w−1), for z the zero-extended low w bits.
      let t ← fresh
      let t' ← fresh
      let bit : Word := UInt64.ofNat (2 ^ (w.bits - 1))
      let add ← aluImm .add .w64 x t' (0 - bit)
      fire "load.sext"
      return [.op zeroRow [t] [.m am], .op (row .xor .w32 .MI) [t'] [.r t, .i (X86.ImmKind.imm32.norm bit)]] ++ add

/-- A store; the address folds unless the fold would reach a protected
context cell. -/
def selectStore (w : X86.Width) (m : Lir.Addr) (a : Lir.Arg) : SelM (List (Inst VReg)) := do
  let (l, used) ← foldLin (Lin.ofAddr m)
  let am ← match l.encode with
    | some am =>
        if am.hitsProtectedCtx w.bytes then pure none
        else do
          commitFold used
          pure (some am)
    | none => pure none
  let am ← match am with
    | some am => pure am
    | none => match (Lin.ofAddr m).encode with
      | some am => pure am
      | none => unsupported "address" s!"displacement {m.disp} does not fit a signed 32-bit field"
  match a with
  | .v y =>
      fire "store.reg"
      return [.op (row .mov w .MR) [] [.m am, .r y]]
  | .imm k =>
      match immFull? w k with
      | some c =>
          fire "store.imm"
          return [.op (row .mov w .MI) [] [.m am, .i c]]
      | none =>
          let (t, pre) ← materialize k
          fire "store.reg"
          return pre ++ [.op (row .mov w .MR) [] [.m am, .r t]]

/-- `x := bsr64 a`: index of the highest set bit via `bsr r64, r/m64`. -/
def selectBsr64 (x : VReg) (a : Lir.Arg) : SelM (List (Inst VReg)) := do
  let (a', pre) ← argReg a
  fire "bsr64"
  return pre ++ [.op (row .bsr .w64 .RM) [x] [.r a', .r a']]

/-- ISA-gated `bsr64`: constant-time `lzcnt r64, r/m64` + `xor 63` on `.modern`/`.avx512`
(where `allowsTier .abm = true`), portable `bsr r64, r/m64` fallback on `.base`. -/
def selectBsr64With (isa : IsaTarget) (x : VReg) (a : Lir.Arg) : SelM (List (Inst VReg)) := do
  if isa.allowsTier .abm then
    let (a', pre) ← argReg a
    let c ← fresh
    fire "bsr64.lzcnt"
    return pre ++ [
      .op (X86.Op.lzcntRM .w64) [c] [.r a'],
      .op (row .xor .w64 .MI8) [x] [.r c, .i 63]]
  else
    selectBsr64 x a

/-- ISA-gated `lzcnt64` helper (for future `Lir.Rhs.lzcnt64` / `Lir.LimbOp.lzcnt64` wiring):
emits `X86.Op.lzcntRM .w64` directly on `.modern`/`.avx512` (total: returns `64` on `0` and
`63 - log2(src)` on `src ≠ 0`), and a portable `bsr r64, r/m64` + `xor 63` fallback on `.base`
(guarded by `src ≠ 0`). -/
def selectLzcnt64With (isa : IsaTarget) (x : VReg) (a : Lir.Arg) : SelM (List (Inst VReg)) := do
  if isa.allowsTier .abm then
    let (a', pre) ← argReg a
    fire "lzcnt64"
    return pre ++ [.op (X86.Op.lzcntRM .w64) [x] [.r a']]
  else
    let (a', pre) ← argReg a
    let b ← fresh
    fire "lzcnt64.bsr"
    return pre ++ [
      .op (row .bsr .w64 .RM) [b] [.r a', .r a'],
      .op (row .xor .w64 .MI8) [x] [.r b, .i 63]]

/-- ISA-gated widening 64×64→128 unsigned multiply (`mulxVRM .w64` on `.v3`,
portable x86-64-v1 `mulM .w64` on `.base` for `Ring0` admission). -/
def selectMulWideWith (isa : IsaTarget) (i : Nat) (lo hi : VReg) (a b : Lir.Arg) :
    SelM (List (Inst VReg)) := do
  if let (.v a', .v b') := (a, b) then
    if let some m ← sinkLoad? b' i 8 then
      fire "limb.mulWide.load"
      return [.op isa.mulWideOp [lo, hi] [.m m, .r a']]
    if let some m ← sinkLoad? a' i 8 then
      fire "limb.mulWide.load"
      return [.op isa.mulWideOp [lo, hi] [.m m, .r b']]
  let (a', preA) ← argReg a
  let (b', preB) ← argReg b
  fire "limb.mulWide"
  return preA ++ preB ++ [.op isa.mulWideOp [lo, hi] [.r b', .r a']]

/-- Multi-result 64-bit limb primitives (`mulWide64`, `divWide64`,
`addCarry64`, `subBorrow64`, `mulAddCarry64`) — zero heap allocation. -/
def selectMulWide (i : Nat) (lo hi : VReg) (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  if let (.v a', .v b') := (a, b) then
    if let some m ← sinkLoad? b' i 8 then
      fire "limb.mulWide.load"
      return [.op (X86.Op.mulxVRM .w64) [lo, hi] [.m m, .r a']]
    if let some m ← sinkLoad? a' i 8 then
      fire "limb.mulWide.load"
      return [.op (X86.Op.mulxVRM .w64) [lo, hi] [.m m, .r b']]
  let (a', preA) ← argReg a
  let (b', preB) ← argReg b
  fire "limb.mulWide"
  return preA ++ preB ++ [.op (X86.Op.mulxVRM .w64) [lo, hi] [.r b', .r a']]

def addCarryImm? : Lir.Arg → Option (X86.OpEn × Word)
  | .imm kb =>
      match imm8? .w64 kb with
      | some c => some (.MI8, c)
      | none => (immFull? .w64 kb).map fun c => (.MI, c)
  | .v _ => none

def selectLimb (i : Nat) (r1 r2 : VReg) : Lir.LimbOp → SelM (List (Inst VReg))
  | .mulWide64 a b => selectMulWide i r1 r2 a b
  | .divWide64 hi lo d => do
      let (hi', preHi) ← argReg hi
      let (lo', preLo) ← argReg lo
      let (divisor, preD) ← match d with
        | .v y =>
            match ← sinkLoad? y i 8 with
            | some m =>
                fire "limb.divWide.load"
                pure (XArg.m m, [])
            | none => pure (XArg.r y, [])
        | .imm k =>
            let (t, pre) ← materialize k
            pure (XArg.r t, pre)
      fire "limb.divWide"
      return preHi ++ preLo ++ preD ++ [.op (X86.Op.divM .w64) [r1, r2] [divisor, .r lo', .r hi']]
  | .addCarry64 a b c => do
      match c with
      | .imm k =>
          let (a', preA) ← argReg a
          if k == 0 then
            match addCarryImm? b with
            | some (form, imm) =>
                fire "limb.addCarry"
                return preA ++ [
                  .chain [(row .add .w64 form, [r1], [.r a', .i imm]),
                    (X86.Op.setccM .unsignedLt, [r2], [])]]
            | none =>
                let (b', preB) ← argReg b
                fire "limb.addCarry"
                return preA ++ preB ++ [
                  .chain [(row .add .w64 .MR, [r1], [.r a', .r b']),
                    (X86.Op.setccM .unsignedLt, [r2], [])]]
          else
            let (b', preB) ← argReg b
            if a' != r1 then
              fire "limb.addCarry"
              return preA ++ preB ++ [
                .op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
                .fused (row .cmp .w64 .MR) [.r r1, .r a'] (X86.Op.setccM .unsignedLe) [r2] []]
            else
              let s1 ← fresh
              let c1 ← fresh
              fire "limb.addCarry"
              return preA ++ preB ++ [
                .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
                .fused (row .cmp .w64 .MR) [.r s1, .r a'] (X86.Op.setccM .unsignedLe) [c1] [],
                .move r1 s1,
                .move r2 c1]
      | .v c' =>
          if b == .imm 0 then
            let (a', preA) ← argReg a
            let z0 ← fresh
            fire "limb.addCarry"
            return preA ++ [
              .zero z0,
              .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                (row .adc .w64 .MI8, [r1], [.r a', .i 0]),
                (X86.Op.setccM .unsignedLt, [r2], [])]]
          else
            let (a', preA) ← argReg a
            let (b', preB) ← argReg b
            let z0 ← fresh
            fire "limb.addCarry"
            return preA ++ preB ++ [
              .zero z0,
              .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                (row .adc .w64 .MR, [r1], [.r a', .r b']),
                (X86.Op.setccM .unsignedLt, [r2], [])]]
  | .subBorrow64 a b c => do
      match c with
      | .imm k =>
          let (a', preA) ← argReg a
          let (b', preB) ← argReg b
          if k == 0 then
            fire "limb.subBorrow"
            return preA ++ preB ++ [
              .chain [(row .sub .w64 .MR, [r1], [.r a', .r b']),
                (X86.Op.setccM .unsignedLt, [r2], [])]]
          else
            let s1 ← fresh
            if a' != r2 && b' != r2 && r1 != r2 then
              fire "limb.subBorrow"
              return preA ++ preB ++ [
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [r2] [],
                .op (row .sub .w64 .MR) [s1] [.r a', .r b'],
                .op (row .sub .w64 .MI8) [r1] [.r s1, .i 1]]
            else
              let d1 ← fresh
              let b1 ← fresh
              fire "limb.subBorrow"
              return preA ++ preB ++ [
                .op (row .sub .w64 .MR) [s1] [.r a', .r b'],
                .op (row .sub .w64 .MI8) [d1] [.r s1, .i 1],
                .fused (row .cmp .w64 .MR) [.r a', .r b'] (X86.Op.setccM .unsignedLe) [b1] [],
                .move r1 d1,
                .move r2 b1]
      | .v c' =>
          if b == .imm 0 then
            let (a', preA) ← argReg a
            let z0 ← fresh
            fire "limb.subBorrow"
            return preA ++ [
              .zero z0,
              .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                (row .sbb .w64 .MI8, [r1], [.r a', .i 0]),
                (X86.Op.setccM .unsignedLt, [r2], [])]]
          else
            let (a', preA) ← argReg a
            let (b', preB) ← argReg b
            let z0 ← fresh
            fire "limb.subBorrow"
            return preA ++ preB ++ [
              .zero z0,
              .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                (row .sbb .w64 .MR, [r1], [.r a', .r b']),
                (X86.Op.setccM .unsignedLt, [r2], [])]]
  | .mulAddCarry64 a b acc carry => do
      if acc == .imm 0 && carry == .imm 0 then
        fire "limb.mulAddCarry.zero"
        selectMulWide i r1 r2 a b
      else if acc == .imm 0 || carry == .imm 0 then
        let addend := if carry == .imm 0 then acc else carry
        let (x', preX) ← argReg addend
        let pLo ← fresh
        let pHi ← fresh
        let mulIs ← selectMulWide i pLo pHi a b
        fire "limb.mulAddCarry.one"
        return preX ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [r1], [.r pLo, .r x']),
            (row .adc .w64 .MI8, [r2], [.r pHi, .i 0])]]
      else
        let (acc', preAcc) ← argReg acc
        let (c', preC) ← argReg carry
        let pLo ← fresh
        let pHi ← fresh
        let s1 ← fresh
        let h1 ← fresh
        let mulIs ← selectMulWide i pLo pHi a b
        fire "limb.mulAddCarry"
        return preAcc ++ preC ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [s1], [.r pLo, .r acc']),
            (row .adc .w64 .MI8, [h1], [.r pHi, .i 0])],
          .chain [(row .add .w64 .MR, [r1], [.r s1, .r c']),
            (row .adc .w64 .MI8, [r2], [.r h1, .i 0])]]

def selectAssign (i : Nat) (x : VReg) : Lir.Rhs → SelM (List (Inst VReg))
  | .arg (.v a) => do
      fire "move"
      return [.move x a]
  | .arg (.imm k) => movImm x k
  | .bin o w a b => selectBin i x o w a b
  | .load w e m => selectLoad x w e m
  | .addr m => do
      let am ← buildAmode m
      fire "lea.addr"
      return [.op leaRow [x] [.m am]]
  | .select c w a b t f => selectSelect i x c w a b t f
  | .test c w a b => selectTest x c w a b
  | .bsr64 a => selectBsr64 x a

/-- The Xv instructions for statement `i`. -/
def selectStmt (i : Nat) : Lir.Stmt → SelM (List (Inst VReg))
  | .assign x r => selectAssign i x r
  | .limb r1 r2 op => selectLimb i r1 r2 op
  | .store w m a => selectStore w m a
  | .call rs f as => do
      let (vs, pre) ← argRegs as
      fire "call"
      return pre ++ [.call f vs rs]

/-- BMI2 flag-free non-destructive variable-shift row (`shlx`/`shrx`/`sarx`) for `w ∈ {.w32, .w64}`. -/
def bmi2ShiftOp (o : Lir.BinOp) (w : X86.Width) : X86.Op :=
  match o with
  | .shl => X86.Op.shlxRMV w
  | .shr => X86.Op.shrxRMV w
  | _ => X86.Op.sarxRMV w

/-- ISA-gated shift selection: on `IsaTarget.v3` at 32/64-bit width, variable shifts select
BMI2 `shlx`/`shrx`/`sarx` (non-destructive, zero `rcx` bottleneck, zero flag clobber);
constant shifts, narrow widths, and `IsaTarget.base` use portable x86-64-v1 rows. -/
def selectShiftWith (isa : IsaTarget) (x : VReg) (o : Lir.BinOp) (w : X86.Width)
    (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  if isa.allowsBmi2 && (w == .w32 || w == .w64) then
    match b with
    | .v c =>
        let (a', pre) ← argReg a
        fire "shift.bmi2"
        return pre ++ [.op (bmi2ShiftOp o w) [x] [.r a', .r c]]
    | .imm _ => selectShift x o w a b
  else
    selectShift x o w a b

/-- ISA-gated rotate selection: on `IsaTarget.v3` at 32/64-bit width, non-zero constant rotates
select BMI2 `rorx` (non-destructive, zero flag clobber; left rotates fold to right rotate by
`w.bits - r`). Variable rotates, narrow widths, and `IsaTarget.base` use portable x86-64-v1 rows. -/
def selectRotateWith (isa : IsaTarget) (x : VReg) (o : Lir.BinOp) (w : X86.Width)
    (a b : Lir.Arg) : SelM (List (Inst VReg)) := do
  if isa.allowsBmi2 && (w == .w32 || w == .w64) then
    match b with
    | .imm k =>
        let (a', pre) ← argReg a
        let r := (k &&& Lir.shiftMask w).toNat % w.bits
        if r == 0 then
          fire "rotate.zero"
          return pre ++ truncTo w x a'
        let rorCount := if o == .rol then w.bits - r else r
        fire "rotate.rorx"
        return pre ++ [.op (X86.Op.rorxRMI8 w) [x] [.r a', .i (UInt64.ofNat rorCount)]]
    | .v _ => selectRotate x o w a b
  else
    selectRotate x o w a b

/-- ISA-gated binary operation selection. -/
def selectBinWith (isa : IsaTarget) (i : Nat) (x : VReg) (o : Lir.BinOp) (w : X86.Width)
    (a b : Lir.Arg) : SelM (List (Inst VReg)) :=
  match o with
  | .shl | .shr | .sar => selectShiftWith isa x o w a b
  | .rol | .ror => selectRotateWith isa x o w a b
  | _ => selectBin i x o w a b

/-- ISA-gated assignment selection. -/
def selectAssignWith (isa : IsaTarget) (i : Nat) (x : VReg) : Lir.Rhs → SelM (List (Inst VReg))
  | .bin o w a b => selectBinWith isa i x o w a b
  | .bsr64 a => selectBsr64With isa x a
  | r => selectAssign i x r

/-- ISA-gated multi-result 64-bit limb selection (`selectMulWideWith isa` for
`.mulWide64` and `.mulAddCarry64`, identical portable baseline rows otherwise). -/
def selectLimbWith (isa : IsaTarget) (i : Nat) (r1 r2 : VReg) : Lir.LimbOp → SelM (List (Inst VReg))
  | .mulWide64 a b => selectMulWideWith isa i r1 r2 a b
  | .mulAddCarry64 a b acc carry => do
      if acc == .imm 0 && carry == .imm 0 then
        fire "limb.mulAddCarry.zero"
        selectMulWideWith isa i r1 r2 a b
      else if acc == .imm 0 || carry == .imm 0 then
        let addend := if carry == .imm 0 then acc else carry
        let (x', preX) ← argReg addend
        let pLo ← fresh
        let pHi ← fresh
        let mulIs ← selectMulWideWith isa i pLo pHi a b
        fire "limb.mulAddCarry.one"
        return preX ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [r1], [.r pLo, .r x']),
            (row .adc .w64 .MI8, [r2], [.r pHi, .i 0])]]
      else
        let (acc', preAcc) ← argReg acc
        let (c', preC) ← argReg carry
        let pLo ← fresh
        let pHi ← fresh
        let s1 ← fresh
        let h1 ← fresh
        let mulIs ← selectMulWideWith isa i pLo pHi a b
        fire "limb.mulAddCarry"
        return preAcc ++ preC ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [s1], [.r pLo, .r acc']),
            (row .adc .w64 .MI8, [h1], [.r pHi, .i 0])],
          .chain [(row .add .w64 .MR, [r1], [.r s1, .r c']),
            (row .adc .w64 .MI8, [r2], [.r h1, .i 0])]]
  | op => selectLimb i r1 r2 op

/-- ISA-gated statement selection (`selectAssignWith isa` on `.assign`, `selectLimbWith isa` on `.limb`). -/
def selectStmtWith (isa : IsaTarget) (i : Nat) : Lir.Stmt → SelM (List (Inst VReg))
  | .assign x r => selectAssignWith isa i x r
  | .limb r1 r2 op => selectLimbWith isa i r1 r2 op
  | s => selectStmt i s

/-- Upgrade a portable 32/64-bit shift-by-`cl` (`shl`/`shr`/`sar .MC`) or constant rotate
(`rol`/`ror .MI` with `0 < count < w.bits`) into non-destructive flag-free BMI2
`shlx`/`shrx`/`sarx` or `rorx`. -/
def upgradeBmi2Inst : Inst VReg → Inst VReg
  | .op o [dst] [.r a, .r c] =>
      if o.w == .w32 || o.w == .w64 then
        if o == row .shl o.w .MC then .op (X86.Op.shlxRMV o.w) [dst] [.r a, .r c]
        else if o == row .shr o.w .MC then .op (X86.Op.shrxRMV o.w) [dst] [.r a, .r c]
        else if o == row .sar o.w .MC then .op (X86.Op.sarxRMV o.w) [dst] [.r a, .r c]
        else .op o [dst] [.r a, .r c]
      else .op o [dst] [.r a, .r c]
  | .op o [dst] [.r a, .i s] =>
      if o.w == .w32 || o.w == .w64 then
        let r := X86.shiftCount o.w s
        if 0 < r && r < o.w.bits then
          if o == row .ror o.w .MI then
            .op (X86.Op.rorxRMI8 o.w) [dst] [.r a, .i (UInt64.ofNat r)]
          else if o == row .rol o.w .MI then
            .op (X86.Op.rorxRMI8 o.w) [dst] [.r a, .i (UInt64.ofNat (o.w.bits - r))]
          else .op o [dst] [.r a, .i s]
        else .op o [dst] [.r a, .i s]
      else .op o [dst] [.r a, .i s]
  | i => i

def upgradeBmi2Block (b : Block VReg) : Block VReg :=
  { b with body := b.body.map upgradeBmi2Inst }

def upgradeBmi2Func (f : Func VReg) : Func VReg :=
  { f with blocks := f.blocks.map upgradeBmi2Block }

def upgradeBmi2Program (p : VProgram) : VProgram :=
  { p with funcs := p.funcs.map upgradeBmi2Func }

end IxCC.Xv.Select
