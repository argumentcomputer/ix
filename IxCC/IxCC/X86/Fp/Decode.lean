import IxCC.X86.Fp.Semantics
import IxCC.X86.Decode

/-!
# Independent Decoder & Shared FP/Control Classification (`IxCC.X86.Fp.Decode`)

Independently parses legacy/SSE2, 2- or 3-byte VEX (`0xC5`/`0xC4`), 4-byte EVEX
(`0x62`), and `ldmxcsr`/`stmxcsr` (`0F AE /2`, `0F AE /3`) encodings without
importing `X86.Fp.Encode` or `X86.Encode`.

Also exports the single shared source of truth for:
- `DeniedControlKind` & `isDeniedControlAt` (used by `ELFValidate`)
- `isHwFpOpcodeBytes` & `isDeniedFpOrControlOp` (used by `Ct.Check`)
- `decodeLdmxcsrAt` (used by `ByteEval` MXCSR execution).
-/

set_option autoImplicit false

namespace IxCC.X86.Fp

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512

/-! ## Independent VEX / EVEX / SSE Parsers -/

structure DecodedFpVex where
  map : Nat
  pp : Nat
  l : Bool
  w : Bool
  r : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  deriving BEq, DecidableEq, Repr

def parseFpVex : Decode.Parser DecodedFpVex := do
  let b0 ← Decode.byte
  if b0 == 0xC4 then
    let b1 ← Decode.byte
    let b2 ← Decode.byte
    let n1 := b1.toNat
    let n2 := b2.toNat
    let map := n1 % 32
    if map == 1 || map == 2 || map == 3 then
      pure {
        map
        pp := n2 % 4
        l := (n2 / 4) % 2 == 1
        w := n2 / 128 == 1
        r := n1 / 128 == 0
        x := (n1 / 64) % 2 == 0
        b := (n1 / 32) % 2 == 0
        vvvv := 15 - (n2 / 8) % 16
      }
    else
      Decode.fail
  else if b0 == 0xC5 then
    let b1 ← Decode.byte
    let n := b1.toNat
    pure {
      map := 1
      pp := n % 4
      l := (n / 4) % 2 == 1
      w := false
      r := n / 128 == 0
      x := false
      b := false
      vvvv := 15 - (n / 8) % 16
    }
  else
    Decode.fail

structure DecodedFpEvex where
  map : Nat
  pp : Nat
  w : Bool
  ll : Nat
  z : Bool
  bcast : Bool
  r : Bool
  rp : Bool
  x : Bool
  b : Bool
  vvvv : Nat
  vp : Bool
  aaa : Nat
  deriving BEq, DecidableEq, Repr

def parseFpEvex : Decode.Parser DecodedFpEvex := do
  let b0 ← Decode.byte
  if b0 != 0x62 then Decode.fail
  let p0 ← Decode.byte
  let p1 ← Decode.byte
  let p2 ← Decode.byte
  let n0 := p0.toNat
  let n1 := p1.toNat
  let n2 := p2.toNat
  let map := n0 % 8
  let bit3 := (n0 / 8) % 2
  let p1bit2 := (n1 / 4) % 2
  if bit3 == 0 && (map == 1 || map == 2 || map == 3) && p1bit2 == 1 then
    pure {
      map
      pp := n1 % 4
      w := n1 / 128 == 1
      ll := (n2 / 32) % 4
      z := n2 / 128 == 1
      bcast := (n2 / 16) % 2 == 1
      r := n0 / 128 == 0
      rp := (n0 / 16) % 2 == 0
      x := (n0 / 64) % 2 == 0
      b := (n0 / 32) % 2 == 0
      vvvv := 15 - (n1 / 8) % 16
      vp := (n2 / 8) % 2 == 0
      aaa := n2 % 8
    }
  else
    Decode.fail

def fpEvexDisp8Val (b : UInt8) : Imm32 :=
  let n := b.toNat
  UInt32.ofNat ((if n < 128 then n * 64 else 2 ^ 32 - (256 - n) * 64) % 2 ^ 32)

def fpEvexDisplacement (mode : Nat) : Decode.Parser Imm32 :=
  if mode == 0 then pure 0
  else if mode == 1 then do
    let b ← Decode.byte
    pure (fpEvexDisp8Val b)
  else if mode == 2 then do
    let v ← Decode.readLE 4
    pure (UInt32.ofNat v)
  else
    Decode.fail

def decodeFpEvexMem (rexX rexB : Bool) (modrm : UInt8) : Decode.Parser MemAddr := do
  let mode := Decode.modMode modrm
  if mode == 3 then Decode.fail
  else if Decode.modRM modrm == 4 then
    let sib ← Decode.byte
    let index ← Decode.lift (Decode.index rexX (Decode.modReg sib))
    let scale ← Decode.lift (Decode.scale (Decode.modMode sib))
    if index.isNone && scale != .one then Decode.fail
    else if mode == 0 && Decode.modRM sib == 5 then
      if rexB then Decode.fail
      else do
        let v ← Decode.readLE 4
        pure { base := none, index, scale, displacement := UInt32.ofNat v }
    else do
      let base ← Decode.lift (Decode.register rexB (Decode.modRM sib))
      let displacement ← fpEvexDisplacement mode
      pure { base := some base, index, scale, displacement }
  else if rexX then Decode.fail
  else if mode == 0 && Decode.modRM modrm == 5 then Decode.fail
  else do
    let base ← Decode.lift (Decode.register rexB (Decode.modRM modrm))
    let displacement ← fpEvexDisplacement mode
    pure { base := some base, displacement }

def xmmOfCode? : Nat → Option XMM
  | 0  => some .xmm0  | 1  => some .xmm1  | 2  => some .xmm2  | 3  => some .xmm3
  | 4  => some .xmm4  | 5  => some .xmm5  | 6  => some .xmm6  | 7  => some .xmm7
  | 8  => some .xmm8  | 9  => some .xmm9  | 10 => some .xmm10 | 11 => some .xmm11
  | 12 => some .xmm12 | 13 => some .xmm13 | 14 => some .xmm14 | 15 => some .xmm15
  | _  => none

def decodeVexFp : Decode.Parser FpInstr := do
  let v ← parseFpVex
  let op ← Decode.byte
  let modrm ← Decode.byte
  let mode := Decode.modMode modrm
  let regLow := Decode.modReg modrm
  let rmLow := Decode.modRM modrm
  if mode == 3 then
    if v.x then Decode.fail
    else match v.map, v.pp, v.l, v.w, op.toNat with
    | 2, 1, false, false, 0xA9 =>
        let dst ← Decode.lift (Decode.xmmRegister v.r regLow)
        let s1 ← Decode.lift (xmmOfCode? v.vvvv)
        let s2 ← Decode.lift (Decode.xmmRegister v.b rmLow)
        pure (.vfmadd213ss dst s1 s2)
    | 2, 1, false, true, 0xA9 =>
        let dst ← Decode.lift (Decode.xmmRegister v.r regLow)
        let s1 ← Decode.lift (xmmOfCode? v.vvvv)
        let s2 ← Decode.lift (Decode.xmmRegister v.b rmLow)
        pure (.vfmadd213sd dst s1 s2)
    | 2, 1, true, false, 0xA8 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vfmadd213ps dst s1 s2)
    | 2, 1, true, true, 0xA8 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vfmadd213pd dst s1 s2)
    | 1, 0, true, false, 0x58 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vaddps dst s1 s2)
    | 1, 1, true, false, 0x58 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vaddpd dst s1 s2)
    | 1, 0, true, false, 0x59 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vmulps dst s1 s2)
    | 1, 1, true, false, 0x59 =>
        let dst ← Decode.lift (Ymm.ofBits v.r regLow)
        let s1 ← Decode.lift (Ymm.ofCode? v.vvvv)
        let s2 ← Decode.lift (Ymm.ofBits v.b rmLow)
        pure (.vmulpd dst s1 s2)
    | 1, 0, true, false, 0x10 =>
        if v.vvvv == 0 then
          let dst ← Decode.lift (Ymm.ofBits v.r regLow)
          let src ← Decode.lift (Ymm.ofBits v.b rmLow)
          pure (.vmovupsRR dst src)
        else Decode.fail
    | _, _, _, _, _ => Decode.fail
  else
    if !v.l || v.w || v.vvvv != 0 then Decode.fail
    else
      let reg ← Decode.lift (Ymm.ofBits v.r regLow)
      let rex : Decode.Rex := ⟨false, v.r, v.x, v.b⟩
      match v.map, v.pp, op.toNat with
      | 1, 0, 0x10 =>
          let addr ← Decode.memory rex modrm
          pure (.vmovupsLoad reg addr)
      | 1, 0, 0x11 =>
          let addr ← Decode.memory rex modrm
          pure (.vmovupsStore addr reg)
      | _, _, _ => Decode.fail

def decodeEvexFp : Decode.Parser FpInstr := do
  let e ← parseFpEvex
  if e.z || e.ll != 2 || e.bcast || e.aaa != 0 then Decode.fail
  let op ← Decode.byte
  let modrm ← Decode.byte
  let mode := Decode.modMode modrm
  let regLow := Decode.modReg modrm
  let rmLow := Decode.modRM modrm
  if mode == 3 then
    let dst ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
    let s1 ← Decode.lift (Zmm.ofVvvv e.vp e.vvvv)
    let s2 ← Decode.lift (Zmm.ofBits e.x e.b rmLow)
    match e.map, e.pp, e.w, op.toNat with
    | 1, 0, false, 0x58 => pure (.vaddps512 dst s1 s2)
    | 1, 1, true,  0x58 => pure (.vaddpd512 dst s1 s2)
    | 1, 0, false, 0x59 => pure (.vmulps512 dst s1 s2)
    | 1, 1, true,  0x59 => pure (.vmulpd512 dst s1 s2)
    | 2, 1, false, 0xA8 => pure (.vfmadd213ps512 dst s1 s2)
    | 2, 1, true,  0xA8 => pure (.vfmadd213pd512 dst s1 s2)
    | _, _, _, _ => Decode.fail
  else
    if e.vp || e.vvvv != 0 then Decode.fail
    let reg ← Decode.lift (Zmm.ofBits e.rp e.r regLow)
    match e.map, e.pp, e.w, op.toNat with
    | 1, 0, false, 0x10 =>
        let addr ← decodeFpEvexMem e.x e.b modrm
        pure (.vmovups512Load reg addr)
    | 1, 0, false, 0x11 =>
        let addr ← decodeFpEvexMem e.x e.b modrm
        pure (.vmovups512Store addr reg)
    | _, _, _, _ => Decode.fail

def decodeLegacyFp : Decode.Parser FpInstr := do
  let b0 ← Decode.byte
  let (pp, b1) ←
    if b0 == 0x66 then do let n ← Decode.byte; pure (1, n)
    else if b0 == 0xF3 then do let n ← Decode.byte; pure (2, n)
    else if b0 == 0xF2 then do let n ← Decode.byte; pure (3, n)
    else pure (0, b0)
  let (rex, esc) ←
    match Decode.rex? b1 with
    | some r => do let n ← Decode.byte; pure (some r, n)
    | none => pure (none, b1)
  if esc != 0x0F then Decode.fail
  let rbits := Decode.Rex.bits rex
  if rbits.w then Decode.fail
  let op ← Decode.byte
  let modrm ← Decode.byte
  let mode := Decode.modMode modrm
  let regLow := Decode.modReg modrm
  let rmLow := Decode.modRM modrm
  if pp == 0 && op == 0xAE then
    if rbits.r || mode == 3 then Decode.fail
    else
      let addr ← Decode.memory rbits modrm
      match regLow with
      | 2 => pure (.ldmxcsr addr)
      | 3 => pure (.stmxcsr addr)
      | _ => Decode.fail
  else if mode == 3 then
    if rbits.x then Decode.fail
    let dst ← Decode.lift (Decode.xmmRegister rbits.r regLow)
    let src ← Decode.lift (Decode.xmmRegister rbits.b rmLow)
    match pp, op.toNat with
    | 2, 0x58 => pure (.addss dst src)
    | 3, 0x58 => pure (.addsd dst src)
    | 2, 0x5C => pure (.subss dst src)
    | 3, 0x5C => pure (.subsd dst src)
    | 2, 0x59 => pure (.mulss dst src)
    | 3, 0x59 => pure (.mulsd dst src)
    | 2, 0x5E => pure (.divss dst src)
    | 3, 0x5E => pure (.divsd dst src)
    | 2, 0x51 => pure (.sqrtss dst src)
    | 3, 0x51 => pure (.sqrtsd dst src)
    | 2, 0x10 => pure (.movssRR dst src)
    | 3, 0x10 => pure (.movsdRR dst src)
    | 0, 0x10 => pure (.movupsRR dst src)
    | 1, 0x10 => pure (.movupdRR dst src)
    | _, _ => Decode.fail
  else
    let reg ← Decode.lift (Decode.xmmRegister rbits.r regLow)
    let addr ← Decode.memory rbits modrm
    match pp, op.toNat with
    | 2, 0x10 => pure (.movssLoad reg addr)
    | 2, 0x11 => pure (.movssStore addr reg)
    | 3, 0x10 => pure (.movsdLoad reg addr)
    | 3, 0x11 => pure (.movsdStore addr reg)
    | 0, 0x10 => pure (.movupsLoad reg addr)
    | 0, 0x11 => pure (.movupsStore addr reg)
    | 1, 0x10 => pure (.movupdLoad reg addr)
    | 1, 0x11 => pure (.movupdStore addr reg)
    | _, _ => Decode.fail

/-- Independent parser for any `FpInstr` (dispatches strictly on the first byte). -/
def decode : Decode.Parser FpInstr := fun bytes =>
  match bytes with
  | 0xC4 :: _ | 0xC5 :: _ => decodeVexFp bytes
  | 0x62 :: _ => decodeEvexFp bytes
  | _ => decodeLegacyFp bytes

structure DecodedFp where
  instr : FpInstr
  length : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Decode one `FpInstr` starting at byte offset `offset` of `text`. -/
def decodeAt (text : ByteArray) (offset : Nat) : Option DecodedFp :=
  let bytes := text.toList.drop offset
  match decode bytes with
  | some (instr, rest) =>
      let len := bytes.length - rest.length
      if 0 < len && len ≤ 15 then some ⟨instr, len⟩ else none
  | none => none

/-- Decode `ldmxcsr [mem]` (`0F AE /2`, with optional REX) at `offset`. -/
def decodeLdmxcsrAt (text : ByteArray) (offset : Nat) : Option (MemAddr × Nat) :=
  match decodeAt text offset with
  | some ⟨.ldmxcsr addr, len⟩ => some (addr, len)
  | _ => none

/-! ## Shared `.text` Control Denylist & Hardware FP Classification -/

/-- Unauthorized FP-control, x87, or AMX/TILE opcode class rejected in user `.text`. -/
inductive DeniedControlKind where
  | ldmxcsr
  | stmxcsr
  | vldmxcsr
  | vstmxcsr
  | fldcw
  | fxrstor
  | xrstor
  | x87
  | amxTile
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def isLegacyPrefix (b : UInt8) : Bool :=
  b == 0x66 || b == 0xF2 || b == 0xF3 ||
  b == 0x26 || b == 0x2E || b == 0x36 || b == 0x3E ||
  b == 0x64 || b == 0x65 || b == 0xF0

/-- Skip up to `fuel` legacy prefix bytes and an optional REX prefix byte. -/
def skipLegacyAndRex : Nat → List UInt8 → Nat × List UInt8
  | 0, bs => (0, bs)
  | fuel + 1, b :: rest =>
      if isLegacyPrefix b then
        let (n, tail) := skipLegacyAndRex fuel rest
        (n + 1, tail)
      else if (Decode.rex? b).isSome then
        (1, rest)
      else
        (0, b :: rest)
  | _, [] => (0, [])

private def isAmxVex0F38Op (op : UInt8) : Bool :=
  op == 0x49 || op == 0x4B || op == 0x4C || op == 0x5C || op == 0x5E ||
  (0xDC ≤ op.toNat && op.toNat ≤ 0xDF)

/-- Classify an unauthorized FP-control, x87, or AMX/TILE instruction starting at
the head of `bytes`, returning `(kind, minPrefixLen)`.
Never falsely flags `lfence`/`mfence`/`sfence` (`0F AE` with `ModRM.mod = 3`). -/
def isDeniedControlAt (bytes : List UInt8) : Option (DeniedControlKind × Nat) :=
  match bytes with
  -- 3-byte VEX `0xC4`
  | 0xC4 :: b1 :: _ :: op :: rest =>
      let map := b1.toNat % 32
      if map == 1 && op == 0xAE then
        match rest with
        | modrm :: _ =>
            if Decode.modMode modrm != 3 then
              match Decode.modReg modrm with
              | 2 => some (.vldmxcsr, 5)
              | 3 => some (.vstmxcsr, 5)
              | _ => none
            else none
        | [] => none
      else if map == 2 && isAmxVex0F38Op op then
        some (.amxTile, 4)
      else none
  -- 2-byte VEX `0xC5` (`map = 0F`)
  | 0xC5 :: _ :: 0xAE :: modrm :: _ =>
      if Decode.modMode modrm != 3 then
        match Decode.modReg modrm with
        | 2 => some (.vldmxcsr, 4)
        | 3 => some (.vstmxcsr, 4)
        | _ => none
      else none
  | _ =>
      let (pfxLen, tail) := skipLegacyAndRex 4 bytes
      match tail with
      | 0x0F :: 0xAE :: modrm :: _ =>
          if Decode.modMode modrm != 3 then
            match Decode.modReg modrm with
            | 1 => some (.fxrstor, pfxLen + 3)
            | 2 => some (.ldmxcsr, pfxLen + 3)
            | 3 => some (.stmxcsr, pfxLen + 3)
            | 5 => some (.xrstor, pfxLen + 3)
            | _ => none
          else none
      | 0xD9 :: modrm :: _ =>
          if Decode.modMode modrm != 3 && Decode.modReg modrm == 5 then
            some (.fldcw, pfxLen + 2)
          else
            some (.x87, pfxLen + 2)
      | op :: _ =>
          if 0xD8 ≤ op.toNat && op.toNat ≤ 0xDF then
            some (.x87, pfxLen + 1)
          else
            none
      | [] => none

def isSseFpOpcode (op : UInt8) : Bool :=
  let n := op.toNat
  (0x10 ≤ n && n ≤ 0x17) ||
  (0x28 ≤ n && n ≤ 0x2F) ||
  (0x50 ≤ n && n ≤ 0x5F) ||
  n == 0xC2 || n == 0xC6 || n == 0xAE

def isVexFpOpcode (map : Nat) (op : UInt8) : Bool :=
  let n := op.toNat
  (map == 1 && isSseFpOpcode op) ||
  (map == 2 && ((0x96 ≤ n && n ≤ 0xBF) || isAmxVex0F38Op op))

/-- Shared predicate recognizing raw hardware FP / FMA / MXCSR / x87 / AMX opcode
bytes (SSE/SSE2 FP, FMA3, AVX2 FP, AVX-512 FP, `ldmxcsr`/`stmxcsr`, x87 `D8..DF`,
and AMX/TILE). -/
def isHwFpOpcodeBytes (bytes : List UInt8) : Bool :=
  if (isDeniedControlAt bytes).isSome then true
  else match bytes with
  | 0xC4 :: b1 :: _ :: op :: _ =>
      isVexFpOpcode (b1.toNat % 32) op
  | 0xC5 :: _ :: op :: _ =>
      isVexFpOpcode 1 op
  | 0x62 :: p0 :: _ :: _ :: op :: _ =>
      let map := p0.toNat % 8
      (map == 1 && isSseFpOpcode op) || (map == 2 && 0x96 ≤ op.toNat && op.toNat ≤ 0xBF)
  | _ =>
      let (_, tail) := skipLegacyAndRex 4 bytes
      match tail with
      | 0x0F :: op :: _ => isSseFpOpcode op
      | op :: _ => 0xD8 ≤ op.toNat && op.toNat ≤ 0xDF
      | [] => false

/-- Shared predicate checking whether an `X86.Op` table row is hardware FP or
FP-control. (All rows currently in `X86.Mnemonic` are strictly integer/SSE-integer/
AES/PCLMULQDQ/control, so every current constructor returns `false`.) -/
def isDeniedFpOrControlOp (o : Op) : Bool :=
  match o.mn with
  | .add | .adc | .or | .and | .sub | .sbb | .xor | .cmp | .test
  | .not | .neg | .dec
  | .shl | .shr | .sar | .rol | .ror
  | .bswap | .bsr | .lzcnt | .tzcnt
  | .mov | .movzx | .movsx | .movsxd | .lea | .imul | .mul | .div | .idiv | .cdq | .cqo
  | .setcc _ | .cmovcc _
  | .push | .pop
  | .call | .jmp | .jcc _ | .ret
  | .movdqu | .movdqa | .pxor | .por | .pand | .paddb | .paddd | .paddq | .psubb | .psubd
  | .pslld | .psrld | .punpckldq | .punpckhdq | .pshufd | .pcmpeqb | .pcmpeqd | .pmovmskb
  | .movd | .movq | .pshufb | .popcnt
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc | .aeskeygenassist | .pclmulqdq
  | .rorx | .shlx | .shrx | .sarx | .mulx
  | .adcx | .adox => false

@[simp] theorem isDeniedFpOrControlOp_eq_false (o : Op) :
    isDeniedFpOrControlOp o = false := by
  unfold isDeniedFpOrControlOp
  cases o.mn <;> rfl

end IxCC.X86.Fp
