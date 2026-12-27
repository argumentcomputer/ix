import IxCC.X86.Ct.Leakage
import IxCC.X86.Encode
import IxCC.X86.Avx2.Semantics
import IxCC.X86.Avx2.Avx512.Semantics
import IxCC.X86.Fp.Decode

/-!
# Executable Constant-Time Taint & Information-Flow Checker for x86-64 Machine Code

Implements a sound abstract-interpretation / taint checker operating directly on
compiled x86-64 machine code bytes (`ByteArray`, decoded via `Decode.decodeAt`)
as well as `X86.Program`s compiled via `Encode.encode`.

## Architecture (Certified Fixpoint)

1. **Abstract Domain (`AbsState`)**:
   - Fast flat O(1) maps for all 16 GPRs (`RegMap Sec`), all 16 XMMs (`RegMap Sec`),
     all 4 flags (`FlagMap Sec`), and exact relative stack-pointer offsets
     (`spOff : RegMap (Option Word)` tracking `r = rsp₀ + off (mod 2^64)`).
   - Precise tracked public stack byte offsets (`pubStack : List Word`), tracked
     public memory regions (`pubRegions : List (Word × Nat)`), read-only / writable
     memory labels (`roMem`, `rwMem`), return-address slot tracking
     (`retSlots : List (Word × Option Nat)`), and explicit stack-disjoint buffer
     provenance (`bufOff`, `stackReserve`).
2. **Transfer Function (`checkInstr`)**:
   - Rejects with exact structured witness (`CtViolation`):
     - secret-dependent conditional branches (`jcc`),
     - secret-dependent memory addresses (e.g., S-box table lookups indexed by secrets),
     - variable-time instructions (`div`, `bsr`) with secret operands,
     - variable shift/rotate instructions (`shl`/`shr`/`sar`/`rol`/`ror`/`shlx`/`shrx`/`sarx`)
       with secret shift counts,
     - secret/unverified return addresses or secret stack pointers.
   - Accepts constant-time ALU, immediate and public-count shifts/rotates,
     `cmovcc`/`setcc` on secret flags/values, `lea` on secret registers, stack spills
     and reloads of secrets, internal `call`/`ret`, self-zeroing idioms (`xor r, r`,
     `sub r, r`, `pxor xmm, xmm`), and all SSE2/SSSE3/AES-NI vector instructions.
3. **Fixpoint Solver (`solveInvariants`) + Local Certificate Verifier (`checkInvariants`)**:
   - `solveInvariants` computes a sound post-fixpoint invariant map `InvMap` over all
     reachable instruction offsets in the compiled byte stream (handling arbitrary
     CFGs, branches, joins, loops, and internal calls).
   - `checkInvariants` validates the invariant map locally in a single linear pass.
   - Soundness (`Proof.lean`) depends ONLY on `checkInvariants`, keeping the proof
     modular, fast, and independent of worklist heuristics.
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Fast Flat Register & Flag Maps -/

/-- Flat 16-entry register map (indexed by 0..15 for both `GPR` and `XMM`). -/
structure RegMap (α : Type) where
  r0 : α
  r1 : α
  r2 : α
  r3 : α
  r4 : α
  r5 : α
  r6 : α
  r7 : α
  r8 : α
  r9 : α
  r10 : α
  r11 : α
  r12 : α
  r13 : α
  r14 : α
  r15 : α
  deriving BEq, Repr, Inhabited

namespace RegMap

def const (v : α) : RegMap α :=
  ⟨v, v, v, v, v, v, v, v, v, v, v, v, v, v, v, v⟩

def getGpr (m : RegMap α) : GPR → α
  | .rax => m.r0  | .rcx => m.r1  | .rdx => m.r2  | .rbx => m.r3
  | .rsp => m.r4  | .rbp => m.r5  | .rsi => m.r6  | .rdi => m.r7
  | .r8  => m.r8  | .r9  => m.r9  | .r10 => m.r10 | .r11 => m.r11
  | .r12 => m.r12 | .r13 => m.r13 | .r14 => m.r14 | .r15 => m.r15

def setGpr (m : RegMap α) (r : GPR) (v : α) : RegMap α :=
  match r with
  | .rax => { m with r0 := v }  | .rcx => { m with r1 := v }
  | .rdx => { m with r2 := v }  | .rbx => { m with r3 := v }
  | .rsp => { m with r4 := v }  | .rbp => { m with r5 := v }
  | .rsi => { m with r6 := v }  | .rdi => { m with r7 := v }
  | .r8  => { m with r8 := v }  | .r9  => { m with r9 := v }
  | .r10 => { m with r10 := v } | .r11 => { m with r11 := v }
  | .r12 => { m with r12 := v } | .r13 => { m with r13 := v }
  | .r14 => { m with r14 := v } | .r15 => { m with r15 := v }

def ofGpr (f : GPR → α) : RegMap α :=
  ⟨f .rax, f .rcx, f .rdx, f .rbx, f .rsp, f .rbp, f .rsi, f .rdi,
   f .r8,  f .r9,  f .r10, f .r11, f .r12, f .r13, f .r14, f .r15⟩

def getXmm (m : RegMap α) : XMM → α
  | .xmm0  => m.r0  | .xmm1  => m.r1  | .xmm2  => m.r2  | .xmm3  => m.r3
  | .xmm4  => m.r4  | .xmm5  => m.r5  | .xmm6  => m.r6  | .xmm7  => m.r7
  | .xmm8  => m.r8  | .xmm9  => m.r9  | .xmm10 => m.r10 | .xmm11 => m.r11
  | .xmm12 => m.r12 | .xmm13 => m.r13 | .xmm14 => m.r14 | .xmm15 => m.r15

def setXmm (m : RegMap α) (x : XMM) (v : α) : RegMap α :=
  match x with
  | .xmm0  => { m with r0 := v }  | .xmm1  => { m with r1 := v }
  | .xmm2  => { m with r2 := v }  | .xmm3  => { m with r3 := v }
  | .xmm4  => { m with r4 := v }  | .xmm5  => { m with r5 := v }
  | .xmm6  => { m with r6 := v }  | .xmm7  => { m with r7 := v }
  | .xmm8  => { m with r8 := v }  | .xmm9  => { m with r9 := v }
  | .xmm10 => { m with r10 := v } | .xmm11 => { m with r11 := v }
  | .xmm12 => { m with r12 := v } | .xmm13 => { m with r13 := v }
  | .xmm14 => { m with r14 := v } | .xmm15 => { m with r15 := v }

def ofXmm (f : XMM → α) : RegMap α :=
  ⟨f .xmm0,  f .xmm1,  f .xmm2,  f .xmm3,  f .xmm4,  f .xmm5,  f .xmm6,  f .xmm7,
   f .xmm8,  f .xmm9,  f .xmm10, f .xmm11, f .xmm12, f .xmm13, f .xmm14, f .xmm15⟩

def zipWith (f : α → α → α) (a b : RegMap α) : RegMap α :=
  ⟨f a.r0 b.r0,   f a.r1 b.r1,   f a.r2 b.r2,   f a.r3 b.r3,
   f a.r4 b.r4,   f a.r5 b.r5,   f a.r6 b.r6,   f a.r7 b.r7,
   f a.r8 b.r8,   f a.r9 b.r9,   f a.r10 b.r10, f a.r11 b.r11,
   f a.r12 b.r12, f a.r13 b.r13, f a.r14 b.r14, f a.r15 b.r15⟩

def all2 (p : α → α → Bool) (a b : RegMap α) : Bool :=
  p a.r0 b.r0   && p a.r1 b.r1   && p a.r2 b.r2   && p a.r3 b.r3   &&
  p a.r4 b.r4   && p a.r5 b.r5   && p a.r6 b.r6   && p a.r7 b.r7   &&
  p a.r8 b.r8   && p a.r9 b.r9   && p a.r10 b.r10 && p a.r11 b.r11 &&
  p a.r12 b.r12 && p a.r13 b.r13 && p a.r14 b.r14 && p a.r15 b.r15

end RegMap

/-- Flat 4-entry condition flag map (`cf`, `zf`, `sf`, `of`). -/
structure FlagMap (α : Type) where
  cf : α
  zf : α
  sf : α
  of : α
  deriving BEq, Repr, Inhabited

namespace FlagMap

def get (m : FlagMap α) : Flag → α
  | .cf => m.cf
  | .zf => m.zf
  | .sf => m.sf
  | .of => m.of

def set (m : FlagMap α) (fl : Flag) (v : α) : FlagMap α :=
  match fl with
  | .cf => { m with cf := v }
  | .zf => { m with zf := v }
  | .sf => { m with sf := v }
  | .of => { m with of := v }

def ofFlag (f : Flag → α) : FlagMap α :=
  ⟨f .cf, f .zf, f .sf, f .of⟩

def zipWith (f : α → α → α) (a b : FlagMap α) : FlagMap α :=
  ⟨f a.cf b.cf, f a.zf b.zf, f a.sf b.sf, f a.of b.of⟩

def all2 (p : α → α → Bool) (a b : FlagMap α) : Bool :=
  p a.cf b.cf && p a.zf b.zf && p a.sf b.sf && p a.of b.of

end FlagMap

/-! ## Abstract Taint Domain (`AbsState`) -/

/-- Partial order on optional known stack-pointer offsets: `some k ≤ none` and
`some k ≤ some k`. -/
def optWordLe : Option Word → Option Word → Bool
  | _, none => true
  | some a, some b => a == b
  | none, some _ => false

/-- Join of two optional stack-pointer offsets: keeps `some k` only when both agree. -/
def optWordJoin : Option Word → Option Word → Option Word
  | some a, some b => if a == b then some a else none
  | _, _ => none

/-- Partial order on optional stack-disjoint buffer provenance `(off, size)`:
`some p ≤ none` and `some p ≤ some p`. -/
def optBufLe : Option (Word × Nat) → Option (Word × Nat) → Bool
  | _, none => true
  | some a, some b => a == b
  | none, some _ => false

/-- Join of two optional buffer provenances: keeps `some p` only when both agree. -/
def optBufJoin : Option (Word × Nat) → Option (Word × Nat) → Option (Word × Nat)
  | some a, some b => if a == b then some a else none
  | _, _ => none

/-- Abstract constant-time state at a compiled x86-64 program point. -/
structure AbsState where
  gpr : RegMap Sec
  xmm : RegMap Sec
  flag : FlagMap Sec
  /-- If `spOff.getGpr r = some off`, then in both concrete runs `r = rsp₀ + off`. -/
  spOff : RegMap (Option Word)
  /-- If `bufOff.getGpr r = some (off, sz)`, then in both concrete runs there exists
  a base `b` with `r = b + off`, `sz < UInt64.size`, and `[b, b + sz)` disjoint from
  `[rsp₀ - stackReserve, rsp₀ + 8)`. -/
  bufOff : RegMap (Option (Word × Nat))
  /-- Stack byte offsets `off` (relative to `rsp₀`) whose bytes are guaranteed `.pub`. -/
  pubStack : List Word
  /-- Explicit address ranges `(base, size)` whose bytes are guaranteed `.pub`. -/
  pubRegions : List (Word × Nat)
  /-- Security level of read-only memory (`memory.writable a = false`). -/
  roMem : Sec
  /-- Security level of writable memory outside tracked public stack/regions. -/
  rwMem : Sec
  /-- Tracked 8-byte return address slots `(slotOffFromRsp0, target)`:
  `none` denotes the caller's `returnRip`, `some off` denotes internal `textBase + off`. -/
  retSlots : List (Word × Option Nat)
  /-- Protected stack bytes below `rsp₀` disjoint from tracked buffers in `bufOff`. -/
  stackReserve : Nat
  deriving BEq, Repr, Inhabited

/-- Whether two modular byte ranges `[a, a + na)` and `[b, b + nb)` are disjoint. -/
def rangesDisjoint (a : Word) (na : Nat) (b : Word) (nb : Nat) : Bool :=
  (List.range na).all fun i => !inByteRange b nb (a + UInt64.ofNat i)

/-- Whether stack byte offset `off` (relative to `rsp₀`) lies in the protected
return/reserve window `[-stackReserve, 8)` (modular `2^64`). -/
def inStackReserve (stackReserve : Nat) (off : Word) : Bool :=
  inByteRange (0 - UInt64.ofNat stackReserve) (stackReserve + 8) off

/-- Whether all 8 bytes of a return-address slot `[slotOff, slotOff + 8)` lie inside
the protected stack reserve window `[-stackReserve, 8)`. -/
def slotInStackReserve (stackReserve : Nat) (slotOff : Word) : Bool :=
  (List.range 8).all fun k => inStackReserve stackReserve (slotOff + UInt64.ofNat k)

/-- Insert an element into a list without duplicates. -/
def insertDedup [BEq α] (x : α) (xs : List α) : List α :=
  if xs.contains x then xs else x :: xs

/-- Byte offsets `[base, base + len)` as a list of `Word`s. -/
def byteOffsets (base : Word) (len : Nat) : List Word :=
  (List.range len).map fun i => base + UInt64.ofNat i

/-- Initial list of public stack byte offsets from `policy` (always includes `[0..7]`). -/
def initPubStack (policy : CtPolicy) : List Word :=
  let base := byteOffsets 0 8
  policy.stackSlots.foldl (init := base) fun acc slot =>
    if slot.2.2 == .pub then
      (byteOffsets slot.1 slot.2.1).foldl (fun s off => insertDedup off s) acc
    else acc

/-- Initial list of public address regions from `policy`. -/
def initPubRegions (policy : CtPolicy) : List (Word × Nat) :=
  policy.regions.filterMap fun r => if r.sec == .pub then some (r.base, r.size) else none

/-- Initial buffer-provenance map from `policy.disjointBuffers` (only for public non-`rsp`
registers with `size < UInt64.size`). -/
def initBufOff (policy : CtPolicy) : RegMap (Option (Word × Nat)) :=
  policy.disjointBuffers.foldl (init := RegMap.const none) fun acc buf =>
    if buf.reg != .rsp && policy.gpr buf.reg == .pub && decide (buf.size < UInt64.size) then
      acc.setGpr buf.reg (some (0, buf.size))
    else acc

namespace AbsState

/-- Construct the entry abstract state from a `CtPolicy`. -/
def ofPolicy (policy : CtPolicy) : AbsState :=
  { gpr := (RegMap.ofGpr policy.gpr).setGpr .rsp .pub
    xmm := RegMap.ofXmm policy.xmm
    flag := FlagMap.ofFlag policy.flag
    spOff := (RegMap.const none).setGpr .rsp (some 0)
    bufOff := initBufOff policy
    pubStack := initPubStack policy
    pubRegions := initPubRegions policy
    roMem := policy.roMem
    rwMem := policy.memDefault
    retSlots := [(0, none)]
    stackReserve := policy.stackReserve }

/-- Lattice ordering `a ≤ b` (`a` is at least as precise as `b`). -/
def le (a b : AbsState) : Bool :=
  RegMap.all2 Sec.le a.gpr b.gpr &&
  RegMap.all2 Sec.le a.xmm b.xmm &&
  FlagMap.all2 Sec.le a.flag b.flag &&
  RegMap.all2 optWordLe a.spOff b.spOff &&
  RegMap.all2 optBufLe a.bufOff b.bufOff &&
  b.pubStack.all a.pubStack.contains &&
  b.pubRegions.all a.pubRegions.contains &&
  Sec.le a.roMem b.roMem &&
  Sec.le a.rwMem b.rwMem &&
  b.retSlots.all a.retSlots.contains &&
  (a.stackReserve == b.stackReserve)

/-- Lattice join (least upper bound) of two abstract states at a CFG merge point. -/
def join (a b : AbsState) : AbsState :=
  { gpr := RegMap.zipWith Sec.join a.gpr b.gpr
    xmm := RegMap.zipWith Sec.join a.xmm b.xmm
    flag := FlagMap.zipWith Sec.join a.flag b.flag
    spOff := RegMap.zipWith optWordJoin a.spOff b.spOff
    bufOff := RegMap.zipWith optBufJoin a.bufOff b.bufOff
    pubStack := a.pubStack.filter b.pubStack.contains
    pubRegions := a.pubRegions.filter b.pubRegions.contains
    roMem := a.roMem.join b.roMem
    rwMem := a.rwMem.join b.rwMem
    retSlots := a.retSlots.filter b.retSlots.contains
    stackReserve := if a.stackReserve == b.stackReserve then a.stackReserve else 0 }

/-- Security level of reading `len` bytes from an unknown (non-stack) public pointer. -/
def anyMemSec (abs : AbsState) : Sec :=
  abs.roMem.join abs.rwMem

/-- Security level of reading `len` bytes from a known stack offset `off` relative to `rsp₀`. -/
def readStackSec (abs : AbsState) (off : Word) (len : Nat) : Sec :=
  if abs.roMem == .pub && abs.rwMem == .pub then .pub
  else if (List.range len).all (fun i => abs.pubStack.contains (off + UInt64.ofNat i)) then .pub
  else .secret

/-- Security level of reading `len` bytes from a known constant absolute address `addr`. -/
def readConstAddrSec (abs : AbsState) (addr : Word) (len : Nat) : Sec :=
  if abs.roMem == .pub && abs.rwMem == .pub then .pub
  else if abs.pubRegions.any (fun r => (List.range len).all (fun i => inByteRange r.1 r.2 (addr + UInt64.ofNat i))) then
    .pub
  else .secret

/-- Security level of all registers contributing to a `MemAddr` effective address. -/
def memAddrSec (abs : AbsState) (addr : MemAddr) : Sec :=
  let baseSec : Sec := match addr.base with
    | none => .pub
    | some r => abs.gpr.getGpr r
  let idxSec : Sec := match addr.index with
    | none => .pub
    | some r => abs.gpr.getGpr r.gpr
  baseSec.join idxSec

/-- If `addr` is statically known to equal `rsp₀ + off`, return `some off`. -/
def memAddrStackOff (abs : AbsState) (addr : MemAddr) : Option Word :=
  match addr.base, addr.index with
  | some b, none => (abs.spOff.getGpr b).map (· + signExtend32 addr.displacement)
  | _, _ => none

/-- If `addr` is a constant absolute address `[disp32]` (no base, no index), return `some addr`. -/
def memAddrConst (addr : MemAddr) : Option Word :=
  match addr.base, addr.index with
  | none, none => some (signExtend32 addr.displacement)
  | _, _ => none

/-- Security level of reading `len` bytes from memory operand `addr`. -/
def readMemSec (abs : AbsState) (addr : MemAddr) (len : Nat) : Sec :=
  match abs.memAddrStackOff addr with
  | some off => abs.readStackSec off len
  | none =>
      match memAddrConst addr with
      | some c => abs.readConstAddrSec c len
      | none => abs.anyMemSec

/-- Update abstract memory state after storing `len` bytes of security level `valSec`
at known stack offset `off` relative to `rsp₀`. -/
def writeStackMem (abs : AbsState) (off : Word) (len : Nat) (valSec : Sec) : AbsState :=
  let pubStack' :=
    match valSec with
    | .pub => (byteOffsets off len).foldl (fun s o => insertDedup o s) abs.pubStack
    | .secret => abs.pubStack.filter fun o => !inByteRange off len o
  let retSlots' := abs.retSlots.filter fun entry => rangesDisjoint entry.1 8 off len
  let pubRegions' := match valSec with | .pub => abs.pubRegions | .secret => []
  let rwMem' := abs.rwMem.join valSec
  { abs with pubStack := pubStack', retSlots := retSlots', pubRegions := pubRegions', rwMem := rwMem' }

/-- Whether every byte of `[addr, addr + len)` is statically proven to lie inside a
declared stack-disjoint buffer tracked in `bufOff` (so it cannot alias
`[rsp₀ - stackReserve, rsp₀ + 8)`). -/
def memAddrInDisjointBuf (abs : AbsState) (addr : MemAddr) (len : Nat) : Bool :=
  match addr.base, addr.index with
  | some baseReg, none =>
      match abs.bufOff.getGpr baseReg with
      | some (off, sz) =>
          let startOff := off + signExtend32 addr.displacement
          decide (startOff.toNat + len ≤ sz)
      | none => false
  | _, _ => false

/-- Update abstract memory state after storing `len` bytes of security level `valSec`
at a store address proven inside a declared stack-disjoint buffer. Preserves tracked
return slots and public stack bytes that lie within the protected stack reserve
window `[-stackReserve, 8)`. -/
def writeDisjointBufMem (abs : AbsState) (valSec : Sec) : AbsState :=
  let keptRetSlots :=
    abs.retSlots.filter fun entry => slotInStackReserve abs.stackReserve entry.1
  match valSec with
  | .pub =>
      { abs with retSlots := keptRetSlots }
  | .secret =>
      let keptStack :=
        abs.pubStack.filter fun o => inStackReserve abs.stackReserve o
      { abs with
        pubStack := keptStack
        pubRegions := []
        rwMem := .secret
        retSlots := keptRetSlots }

/-- Update abstract memory state after storing `len` bytes of security level `valSec`
at a general (non-stack-offset, non-disjoint-buffer) public address. Fail-closed:
always invalidates all tracked return slots because the pointer may alias `rsp₀`. -/
def writeGeneralMem (abs : AbsState) (valSec : Sec) : AbsState :=
  match valSec with
  | .pub =>
      { abs with retSlots := [] }
  | .secret =>
      { abs with
        pubStack := []
        pubRegions := []
        rwMem := .secret
        retSlots := [] }

/-- Update abstract memory state after storing `len` bytes of `valSec` at `addr`
(using `before` for stack-offset and disjoint-buffer resolution, matching `ByteEval`
effective addresses). -/
def writeMem (before : AbsState) (abs : AbsState) (addr : MemAddr) (len : Nat) (valSec : Sec) : AbsState :=
  match before.memAddrStackOff addr with
  | some off => abs.writeStackMem off len valSec
  | none =>
      if before.memAddrInDisjointBuf addr len && (before.stackReserve == abs.stackReserve) then
        abs.writeDisjointBufMem valSec
      else
        abs.writeGeneralMem valSec

/-- Update a GPR with `valSec` under x86-64's architectural partial-register rule:
32-bit and 64-bit writes overwrite the full 64-bit register, whereas 8-bit and 16-bit
writes preserve upper bits (so they join with the old taint). Always clears `spOff`
and `bufOff`. -/
def writeGpr (abs : AbsState) (width : Width) (r : GPR) (valSec : Sec) : AbsState :=
  let newSec := match width with
    | .w64 | .w32 => valSec
    | .w16 | .w8 => (abs.gpr.getGpr r).join valSec
  { abs with
    gpr := abs.gpr.setGpr r newSec
    spOff := abs.spOff.setGpr r none
    bufOff := abs.bufOff.setGpr r none }

/-- Update an XMM register with `valSec`. -/
def writeXmm (abs : AbsState) (x : XMM) (valSec : Sec) : AbsState :=
  { abs with xmm := abs.xmm.setXmm x valSec }

/-- Whether `mn` is a legacy x86-64 shift or rotate whose flag behavior depends on
whether the masked count is `0` (all flags unchanged) or `≠ 1` (`OF` undefined). -/
def isShiftOrRotate : Mnemonic → Bool
  | .shl | .shr | .sar | .rol | .ror => true
  | _ => false

/-- Statically known masked shift/rotate count for an immediate shift/rotate,
or `none` for variable (`MC` / `cl`) counts. -/
def staticShiftCount? (o : Op) (args : List Arg) : Option Nat :=
  if o.form == .MC then none
  else match args with
  | [_, .imm count] => some (X86.shiftCount o.w count)
  | _ => none

/-- Update flags according to `(desc o).flagsOut`, setting `.set` flags to `flagSec`
and `.undefined` flags to `.secret` (on real x86-64 hardware, undefined flags can
retain stale secret values or leak operand data). -/
def updateFlags (abs : AbsState) (effect : Flag → FlagEffect) (flagSec : Sec) : AbsState :=
  let upd (fl : Flag) : Sec :=
    match effect fl with
    | .set => flagSec
    | .unchanged => abs.flag.get fl
    | .undefined => .secret
  { abs with flag := FlagMap.ofFlag upd }

/-- Update flags for instruction `(o, args)` under real x86-64 hardware semantics:
- `.undefined` flags always become `.secret` (never sanitized to `.pub`).
- For `shl`/`shr`/`sar`/`rol`/`ror`:
  - if the count is variable (`MC`/`cl`) or statically `0 (mod width)`, hardware may
    leave flags unchanged, so `.set` flags join with their pre-state taint;
  - `OF` is only defined for a statically known 1-bit shift/rotate (`count == 1`)
    and is otherwise marked `.secret`;
  - for narrow shifts (`shl`/`shr`/`sar` at `w8`/`w16`), `CF` is undefined when
    the masked count is `≥ o.w.bits` (or variable `MC`/`cl`), so `CF` is marked
    `.secret`. -/
def updateFlagsForOp (abs : AbsState) (o : Op) (args : List Arg)
    (effect : Flag → FlagEffect) (flagSec : Sec) : AbsState :=
  let isNarrowShift :=
    (o.mn == .shl || o.mn == .shr || o.mn == .sar) && (o.w == .w8 || o.w == .w16)
  let upd (fl : Flag) : Sec :=
    match effect fl with
    | .unchanged => abs.flag.get fl
    | .undefined => .secret
    | .set =>
        if isShiftOrRotate o.mn then
          match staticShiftCount? o args with
          | some c =>
              if c == 0 then
                (abs.flag.get fl).join flagSec
              else if fl == .of && c != 1 then
                .secret
              else if fl == .cf && isNarrowShift && decide (o.w.bits ≤ c) then
                .secret
              else if c % o.w.bits == 0 then
                (abs.flag.get fl).join flagSec
              else
                flagSec
          | none =>
              if fl == .of || (fl == .cf && isNarrowShift) then .secret
              else (abs.flag.get fl).join flagSec
        else
          flagSec
  { abs with flag := FlagMap.ofFlag upd }

end AbsState

/-! ## Violation Witnesses -/

/-- Exact category of a constant-time policy violation detected on compiled x86-64 code. -/
inductive ViolationKind where
  /-- Conditional branch (`jcc`) depends on a secret condition flag. -/
  | secretBranch (condition : Condition)
  /-- Memory load or store effective address depends on a secret register (e.g., S-box lookup). -/
  | secretMemAddress (address : MemAddr)
  /-- Variable-time `div` has a secret divisor or dividend (`rax`/`rdx`). -/
  | secretDivOperand
  /-- Variable-time / fault-oracle `bsr` has a secret source operand. -/
  | secretBsrOperand
  /-- Variable shift or rotate count (`cl` or BMI2 count register) is secret. -/
  | secretShiftCount
  /-- Stack pointer (`rsp`) is secret at a stack-accessing instruction (`push`/`pop`/`call`/`ret`). -/
  | secretStackPointer
  /-- `ret` target is secret, overwritten, or outside tracked return slots. -/
  | secretReturnAddress
  /-- Byte offset failed to decode as a valid IxCC x86-64 instruction. -/
  | decodeFailure
  /-- Branch or call target fell outside the compiled code buffer `text`. -/
  | targetOutOfBounds (targetOff : Nat)
  /-- Hardware floating-point / MXCSR / x87 / AMX instruction rejected under secret `@[ct]` context. -/
  | secretHwFpOp
  /-- Abstract fixpoint did not converge within the iteration budget. -/
  | nonConvergent
  deriving BEq, Repr, Inhabited

/-- Structured diagnostic witness pinpointing the exact failing x86-64 instruction. -/
structure CtViolation where
  offset : Nat
  rip : Word
  operation : Option Decode.Operation := none
  kind : ViolationKind
  deriving BEq, Repr, Inhabited

/-! ## Single-Instruction Abstract Transfer (`checkInstr`) -/

/-- Check that every `.mem` slot that reads or writes memory has a `.pub` address. -/
def checkSlotAddresses (abs : AbsState) : List Slot → List Arg → Option MemAddr
  | slot :: slots, arg :: args =>
      match slot.role, arg with
      | .read, .mem addr | .write, .mem addr | .readWrite, .mem addr =>
          if abs.memAddrSec addr == .pub then checkSlotAddresses abs slots args
          else some addr
      | _, _ => checkSlotAddresses abs slots args
  | _, _ => none

/-- Join the security levels of all read/readWrite/address input slots of a row. -/
def readSlotsSec (abs : AbsState) : List Slot → List Arg → Sec
  | slot :: slots, arg :: args =>
      let here := match slot.role with
        | .read | .readWrite =>
            match arg with
            | .reg r => abs.gpr.getGpr r
            | .xmm x => abs.xmm.getXmm x
            | .mem addr => abs.readMemSec addr slot.bytes
            | .imm _ => .pub
        | .address =>
            match arg with
            | .mem addr => abs.memAddrSec addr
            | .reg r => abs.gpr.getGpr r
            | .xmm _ | .imm _ => .pub
        | .write => .pub
      here.join (readSlotsSec abs slots args)
  | _, _ => .pub

/-- Join the security levels of all read implicit registers of a row. -/
def readImplicitsSec (abs : AbsState) : List Implicit → Sec
  | [] => .pub
  | imp :: imps =>
      let here := if imp.role.reads then abs.gpr.getGpr imp.reg else .pub
      here.join (readImplicitsSec abs imps)

/-- Join the security levels of all input condition flags of a row. -/
def readFlagsSec (abs : AbsState) : List Flag → Sec
  | [] => .pub
  | fl :: fls => (abs.flag.get fl).join (readFlagsSec abs fls)

/-- Apply abstract writes for all output slots (`.write` / `.readWrite`) of a scalar row
(matches `Arg.store`: GPR writes follow `slot.width`, memory writes touch `slot.width.bytes`,
and `.xmm`/`.imm` are no-ops). -/
def writeScalarSlotsAbs (before : AbsState) (outSec : Sec) :
    AbsState → List Slot → List Arg → AbsState
  | abs, slot :: slots, arg :: args =>
      let abs' := match slot.role with
        | .write | .readWrite =>
            match arg with
            | .reg r => abs.writeGpr slot.width r outSec
            | .mem addr => before.writeMem abs addr slot.width.bytes outSec
            | .xmm _ | .imm _ => abs
        | .read | .address => abs
      writeScalarSlotsAbs before outSec abs' slots args
  | abs, _, _ => abs

/-- Apply abstract writes for all output slots (`.write` / `.readWrite`) of a vector row
(matches `Arg.storeVec`: XMM/GPR writes and `slot.bytes` = 16 or `slot.width.bytes` memory writes). -/
def writeVecSlotsAbs (before : AbsState) (outSec : Sec) :
    AbsState → List Slot → List Arg → AbsState
  | abs, slot :: slots, arg :: args =>
      let abs' := match slot.role with
        | .write | .readWrite =>
            match arg with
            | .reg r => abs.writeGpr slot.width r outSec
            | .xmm x => abs.writeXmm x outSec
            | .mem addr => before.writeMem abs addr slot.bytes outSec
            | .imm _ => abs
        | .read | .address => abs
      writeVecSlotsAbs before outSec abs' slots args
  | abs, _, _ => abs

/-- Apply abstract writes for all written implicit registers of a row. -/
def writeImplicitsAbs (outSec : Sec) : AbsState → List Implicit → AbsState
  | abs, [] => abs
  | abs, imp :: imps =>
      let abs' := if imp.role.writes then abs.writeGpr imp.width imp.reg outSec else abs
      writeImplicitsAbs outSec abs' imps

/-- Check whether `(o, args)` is a full-register self-zeroing scalar idiom
(`xor r32/64, r32/64` or `sub r32/64, r32/64` with identical registers). -/
def isScalarSelfZero (o : Op) (args : List Arg) : Bool :=
  (o.mn == .xor || o.mn == .sub) &&
  (o.w == .w32 || o.w == .w64) &&
  (o.form == .MR || o.form == .RM) &&
  match args with
  | [.reg r₁, .reg r₂] => r₁ == r₂
  | _ => false

/-- Check whether `(o, args)` is a vector self-zeroing idiom (`pxor xmm, xmm`). -/
def isVecSelfZero (o : Op) (args : List Arg) : Bool :=
  o.mn == .pxor &&
  match args with
  | [.xmm x₁, .xmm x₂] => x₁ == x₂
  | _ => false

/-- Restore exact `spOff` and `bufOff` tracking for 64-bit pointer arithmetic idioms
(`mov r64, r64`, `add/sub r64, imm`, `lea r64, [base + disp]`). -/
def applySpOffTracking (before after : AbsState) (o : Op) (args : List Arg) : AbsState :=
  if o.w != .w64 then after
  else match args with
  | [.reg dst, .reg src] =>
      if o.mn == .mov && (o.form == .MR || o.form == .RM) then
        { after with
          spOff := after.spOff.setGpr dst (before.spOff.getGpr src)
          bufOff := after.bufOff.setGpr dst (before.bufOff.getGpr src) }
      else after
  | [.reg dst, .imm imm] =>
      if o.form == .MI || o.form == .MI8 then
        if o.mn == .add then
          { after with
            spOff := after.spOff.setGpr dst ((before.spOff.getGpr dst).map (· + imm))
            bufOff := after.bufOff.setGpr dst
              ((before.bufOff.getGpr dst).map fun (o, sz) => (o + imm, sz)) }
        else if o.mn == .sub then
          { after with
            spOff := after.spOff.setGpr dst ((before.spOff.getGpr dst).map (· - imm))
            bufOff := after.bufOff.setGpr dst
              ((before.bufOff.getGpr dst).map fun (o, sz) => (o - imm, sz)) }
        else after
      else after
  | [.reg dst, .mem addr] =>
      if o.mn == .lea && o.form == .RM then
        match addr.base, addr.index with
        | some b, none =>
            let disp := signExtend32 addr.displacement
            { after with
              spOff := after.spOff.setGpr dst ((before.spOff.getGpr b).map (· + disp))
              bufOff := after.bufOff.setGpr dst
                ((before.bufOff.getGpr b).map fun (o, sz) => (o + disp, sz)) }
        | _, _ => after
      else after
  | _ => after

/-- Mnemonic-specific variable-time and shift-count checks for scalar rows. -/
def checkScalarMnem (off : Nat) (rip : Word) (abs : AbsState) (o : Op) (args : List Arg)
    (inSec : Sec) : Except CtViolation Unit :=
  let mkErr (k : ViolationKind) : CtViolation :=
    { offset := off, rip, operation := some (.op o args), kind := k }
  match o.mn with
  | .div | .idiv =>
      if inSec != .pub then throw (mkErr .secretDivOperand) else pure ()
  | .bsr =>
      let srcSec := match (desc o).slots, args with
        | [_, srcSlot], [_, srcArg] => readSlotsSec abs [srcSlot] [srcArg]
        | _, _ => inSec
      if srcSec != .pub then throw (mkErr .secretBsrOperand) else pure ()
  | .shl | .shr | .sar | .rol | .ror =>
      if o.form == .MC then
        if abs.gpr.getGpr .rcx != .pub then throw (mkErr .secretShiftCount) else pure ()
      else
        match args with
        | [_, .imm _] => pure ()
        | _ => if inSec != .pub then throw (mkErr .secretShiftCount) else pure ()
  | .shlx | .shrx | .sarx =>
      match args with
      | [_, _, .reg cnt] =>
          if abs.gpr.getGpr cnt != .pub then throw (mkErr .secretShiftCount) else pure ()
      | _ => if inSec != .pub then throw (mkErr .secretShiftCount) else pure ()
  | _ => pure ()

/-- Whether an `X86.Op` table row is a hardware floating-point or FP-control op. -/
def isHwFpOp (o : Op) : Bool := Fp.isDeniedFpOrControlOp o

@[simp] theorem isHwFpOp_eq_false (o : Op) : isHwFpOp o = false :=
  Fp.isDeniedFpOrControlOp_eq_false o

/-- Whether an abstract constant-time state carries any secret register, flag, or memory. -/
def absHasSecret (abs : AbsState) : Bool :=
  let secEq (s : Sec) : Bool := s == .secret
  !RegMap.all2 (fun a _ => !secEq a) abs.gpr abs.gpr ||
  !RegMap.all2 (fun a _ => !secEq a) abs.xmm abs.xmm ||
  secEq abs.flag.cf || secEq abs.flag.zf || secEq abs.flag.sf || secEq abs.flag.of ||
  secEq abs.roMem || secEq abs.rwMem

/-- Check a hardware FP instruction (`X86.Fp.FpInstr`) under abstract CT state `abs`:
rejects any hardware FP or MXCSR instruction when `abs` carries secret context or
references a secret operand register; accepts only fully public contexts. -/
def checkCtHwFpInstr (off : Nat) (rip : Word) (abs : AbsState) (instr : Fp.FpInstr) :
    Except CtViolation Unit :=
  let xmmSec := instr.readXmms.any fun x => abs.xmm.getXmm x == .secret
  let ymmSec := instr.readYmms.any fun y => abs.xmm.getXmm y.toXmm == .secret
  let zmmSec := instr.readZmms.any fun z =>
    match z.toXmm? with
    | some x => abs.xmm.getXmm x == .secret
    | none => false
  if instr.isHwFp && (absHasSecret abs || xmmSec || ymmSec || zmmSec) then
    .error { offset := off, rip, operation := none, kind := .secretHwFpOp }
  else
    .ok ()

/-- Soundness lemma: any hardware FP instruction executed under a secret CT
state is rejected with `.secretHwFpOp`. -/
theorem checkCtHwFpInstr_rejects_secret {off : Nat} {rip : Word} {abs : AbsState}
    {instr : Fp.FpInstr} (hsec : absHasSecret abs = true) :
    checkCtHwFpInstr off rip abs instr =
      .error { offset := off, rip, operation := none, kind := .secretHwFpOp } := by
  have hfp : instr.isHwFp = true := by cases instr <;> rfl
  simp [checkCtHwFpInstr, hfp, hsec]

private def checkRawFpBytesAux (abs : AbsState) (text : ByteArray) (off : Nat) :
    Nat → Except CtViolation Unit
  | 0 => .ok ()
  | fuel + 1 =>
      if off < text.size then
        let tail := text.toList.drop off
        if absHasSecret abs && Fp.isHwFpOpcodeBytes tail then
          .error { offset := off, rip := UInt64.ofNat off, operation := none, kind := .secretHwFpOp }
        else
          let stepLen :=
            match Decode.decodeAt text off with
            | some d => if d.length > 0 then d.length else 1
            | none =>
                match Fp.decodeAt text off with
                | some d => if d.length > 0 then d.length else 1
                | none => 1
          checkRawFpBytesAux abs text (off + stepLen) fuel
      else
        .ok ()

/-- Byte-level `@[ct]` guard scanning untrusted machine-code bytes for raw
SSE2/FMA3/AVX2/AVX-512 FP, MXCSR, x87, or AMX/TILE opcodes whenever `abs`
contains secret state. -/
def checkRawFpBytesInCt (abs : AbsState) (text : ByteArray) : Except CtViolation Unit :=
  checkRawFpBytesAux abs text 0 text.size

/-- Soundness lemma: if `text` carries a hardware FP opcode byte sequence at `off`
with `off < text.size` and `absHasSecret abs = true`, `checkRawFpBytesAux` rejects it
with `.secretHwFpOp`. -/
theorem checkRawFpBytesAux_rejects_head {abs : AbsState} {text : ByteArray}
    {off fuel : Nat} (hlt : off < text.size) (hsec : absHasSecret abs = true)
    (hfp : Fp.isHwFpOpcodeBytes (text.toList.drop off) = true) :
    checkRawFpBytesAux abs text off (fuel + 1) =
      .error { offset := off, rip := UInt64.ofNat off, operation := none, kind := .secretHwFpOp } := by
  simp [checkRawFpBytesAux, hlt, hsec, hfp]

/-- Abstract transfer for a non-control row `o` applied to `args`. -/
def checkLinearOp (off : Nat) (rip : Word) (abs : AbsState) (o : Op) (args : List Arg) :
    Except CtViolation AbsState := do
  let d := desc o
  let mkErr (k : ViolationKind) : CtViolation :=
    { offset := off, rip, operation := some (.op o args), kind := k }
  -- 0. Ban hardware floating-point / FP-control instructions under secret CT context.
  if isHwFpOp o && (absHasSecret abs || readSlotsSec abs d.slots args != .pub) then
    throw (mkErr .secretHwFpOp)
  -- 1. All memory read/write addresses must be public.
  if let some badAddr := checkSlotAddresses abs d.slots args then
    throw (mkErr (.secretMemAddress badAddr))
  -- 2. Stack-accessing instructions (`push`/`pop`) require a public `rsp`.
  if d.stack != .none && abs.gpr.getGpr .rsp != .pub then
    throw (mkErr .secretStackPointer)
  -- 3. Vector vs scalar row.
  match d.vecSem with
  | some _ =>
      let outSec :=
        if isVecSelfZero o args then .pub
        else readSlotsSec abs d.slots args
      pure (writeVecSlotsAbs abs outSec abs d.slots args)
  | none =>
      let slotSec := readSlotsSec abs d.slots args
      let impSec := readImplicitsSec abs d.implicit
      let flagInSec := readFlagsSec abs d.flagsIn
      let popSec :=
        match d.stack with
        | .pop =>
            match abs.spOff.getGpr .rsp with
            | some curSp => abs.readStackSec curSp 8
            | none => abs.anyMemSec
        | .push | .none => .pub
      let inSec := slotSec.join (impSec.join (flagInSec.join popSec))
      -- 3a. Variable-time & secret-shift-count checks.
      checkScalarMnem off rip abs o args inSec
      -- 3b. Self-zeroing (`xor r, r` / `sub r, r`) output taint.
      -- Note: `bsr` is NOT exempted because on real x86-64 hardware `bsr dst, 0`
      -- leaves `dst` unchanged (and `CF/SF/OF` undefined), so `dst`'s pre-state
      -- taint must be preserved via `inSec`.
      let (outSec, flagSec) :=
        if isScalarSelfZero o args then (.pub, .pub)
        else (inSec, inSec)
      -- 3c. Stage stack effect (`push` / `pop`).
      let staged :=
        match d.stack with
        | .push =>
            let afterWrite :=
              match abs.spOff.getGpr .rsp with
              | some curSp => abs.writeStackMem (curSp - 8) 8 outSec
              | none => abs.writeGeneralMem outSec
            { afterWrite with
              gpr := afterWrite.gpr.setGpr .rsp .pub
              spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
              bufOff := afterWrite.bufOff.setGpr .rsp none }
        | .pop =>
            { abs with
              gpr := abs.gpr.setGpr .rsp .pub
              spOff := abs.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· + 8))
              bufOff := abs.bufOff.setGpr .rsp none }
        | .none => abs
      -- 3d. Write output slots and implicit registers.
      let afterSlots := writeScalarSlotsAbs abs outSec staged d.slots args
      let afterImps := writeImplicitsAbs outSec afterSlots d.implicit
      -- 3e. Preserve exact `spOff` / `bufOff` for pointer arithmetic (`mov`, `add`/`sub imm`, `lea`).
      let afterSp := applySpOffTracking abs afterImps o args
      -- 3f. Merge flag taint (hardware-sound for `.undefined` flags and shifts/rotates).
      pure (afterSp.updateFlagsForOp o args d.flagsOut flagSec)

/-- Compute a relative jump/branch/call target byte offset inside `text`. -/
def relTargetOff (off length : Nat) (displacement : Word) : Nat :=
  (UInt64.ofNat (off + length) + displacement).toNat

/-- Post-state successors emitted by checking one decoded instruction at byte offset `off`.
An empty list corresponds to a validated top-level `ret` returning to `returnRip`. -/
abbrev StepSuccs := List (Nat × AbsState)

/-- Check one decoded x86-64 instruction at `(off, rip)` under abstract state `abs`,
returning the list of `(nextByteOff, postAbsState)` CFG edges to validate. -/
def checkInstr (textSize : Nat) (off : Nat) (rip : Word) (abs : AbsState)
    (decoded : Decode.Decoded) : Except CtViolation StepSuccs := do
  let nextOff := off + decoded.length
  let mkErr (k : ViolationKind) : CtViolation :=
    { offset := off, rip, operation := some decoded.operation, kind := k }
  match decoded.operation with
  | .op o args =>
      match o.mn, args with
      | .call, [.imm displacement] =>
          if abs.gpr.getGpr .rsp != .pub then
            throw (mkErr .secretStackPointer)
          let targetOff := relTargetOff off decoded.length displacement
          if !(targetOff < textSize) then
            throw (mkErr (.targetOutOfBounds targetOff))
          let afterWrite :=
            match abs.spOff.getGpr .rsp with
            | some curSp =>
                let w := abs.writeStackMem (curSp - 8) 8 .pub
                { w with retSlots := (curSp - 8, some nextOff) :: w.retSlots }
            | none => abs.writeGeneralMem .pub
          let post :=
            { afterWrite with
              gpr := afterWrite.gpr.setGpr .rsp .pub
              spOff := afterWrite.spOff.setGpr .rsp ((abs.spOff.getGpr .rsp).map (· - 8))
              bufOff := afterWrite.bufOff.setGpr .rsp none }
          pure [(targetOff, post)]
      | .jmp, [.imm displacement] =>
          let targetOff := relTargetOff off decoded.length displacement
          if !(targetOff < textSize) then
            throw (mkErr (.targetOutOfBounds targetOff))
          pure [(targetOff, abs)]
      | .jcc condition, [.imm displacement] =>
          if readFlagsSec abs condition.reads != .pub then
            throw (mkErr (.secretBranch condition))
          let takenOff := relTargetOff off decoded.length displacement
          if !(takenOff < textSize) then
            throw (mkErr (.targetOutOfBounds takenOff))
          if !(nextOff < textSize) then
            throw (mkErr (.targetOutOfBounds nextOff))
          pure [(takenOff, abs), (nextOff, abs)]
      | .ret, [] =>
          if abs.gpr.getGpr .rsp != .pub then
            throw (mkErr .secretStackPointer)
          match abs.spOff.getGpr .rsp with
          | none => throw (mkErr .secretReturnAddress)
          | some curSp =>
              match abs.retSlots.find? (fun entry => entry.1 == curSp) with
              | none => throw (mkErr .secretReturnAddress)
              | some (_, none) =>
                  -- Validated return to caller `returnRip` (function exit).
                  pure []
              | some (_, some retOff) =>
                  if !(retOff < textSize) then
                    throw (mkErr (.targetOutOfBounds retOff))
                  let post :=
                    { abs with
                      gpr := abs.gpr.setGpr .rsp .pub
                      spOff := abs.spOff.setGpr .rsp (some (curSp + 8))
                      bufOff := abs.bufOff.setGpr .rsp none }
                  pure [(retOff, post)]
      | _, _ =>
          let post ← checkLinearOp off rip abs o args
          if !(nextOff < textSize) then
            throw (mkErr (.targetOutOfBounds nextOff))
          pure [(nextOff, post)]

/-! ## Invariant Map & Local Certificate Verifier -/

/-- Map from reachable instruction byte offsets to their abstract constant-time invariants. -/
abbrev InvMap := List (Nat × AbsState)

def InvMap.lookup (inv : InvMap) (off : Nat) : Option AbsState :=
  (inv.find? (fun entry => entry.1 == off)).map (·.2)

def InvMap.insert (inv : InvMap) (off : Nat) (abs : AbsState) : InvMap :=
  match inv with
  | [] => [(off, abs)]
  | (k, v) :: rest =>
      if k == off then (k, abs) :: rest
      else (k, v) :: InvMap.insert rest off abs

/-- Decidable local certificate checker: verifies that `inv` is a sound inductive
constant-time invariant map for `(text, textBase, entryOff, policy)`.

Checks:
1. `text.size < UInt64.size` and `entryOff < text.size`;
2. `inv.lookup entryOff = some entryAbs` with `AbsState.ofPolicy policy ≤ entryAbs`;
3. For every `(off, abs) ∈ inv`:
   - `off < text.size`,
   - `Decode.decodeAt text off = some decoded`,
   - `checkInstr text.size off (textBase + off) abs decoded = .ok succs`,
   - for every `(succOff, succAbs) ∈ succs`: `inv.lookup succOff = some targetAbs`
     and `succAbs ≤ targetAbs`. -/
def checkInvariants (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) (inv : InvMap) : Bool :=
  decide (text.size < UInt64.size) &&
  decide (entryOff < text.size) &&
  match inv.lookup entryOff with
  | none => false
  | some entryAbs =>
      AbsState.le (AbsState.ofPolicy policy) entryAbs &&
      inv.all fun (off, abs) =>
        decide (off < text.size) &&
        match Decode.decodeAt text off with
        | none => false
        | some decoded =>
            match checkInstr text.size off (textBase + UInt64.ofNat off) abs decoded with
            | .error _ => false
            | .ok succs =>
                succs.all fun (succOff, succAbs) =>
                  match inv.lookup succOff with
                  | none => false
                  | some targetAbs => AbsState.le succAbs targetAbs

/-- Error-reporting wrapper around `checkInvariants`, failing closed with a
concise diagnostic naming the entry offset and failing condition. -/
def checkInvariantsE (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) (inv : InvMap) : Except String Unit :=
  if checkInvariants text textBase entryOff policy inv then
    .ok ()
  else
    .error s!"x86.ct: constant-time invariant check failed at entry offset {entryOff}"

theorem checkInvariantsE_ok_iff (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) (inv : InvMap) :
    checkInvariantsE text textBase entryOff policy inv = .ok () ↔
      checkInvariants text textBase entryOff policy inv = true := by
  unfold checkInvariantsE
  by_cases h : checkInvariants text textBase entryOff policy inv = true
  · simp [h]
  · simp [h]

/-! ## Worklist Fixpoint Solver -/

/-- Bounded monotone worklist abstract interpreter computing a post-fixpoint `InvMap`
or returning the first concrete constant-time violation `CtViolation`. -/
def solveLoop (text : ByteArray) (textBase : Word) :
    Nat → List Nat → InvMap → Except CtViolation InvMap
  | 0, [], inv => .ok inv
  | 0, off :: _, _ =>
      .error { offset := off, rip := textBase + UInt64.ofNat off, kind := .nonConvergent }
  | _ + 1, [], inv => .ok inv
  | fuel + 1, off :: worklist, inv => do
      let rip := textBase + UInt64.ofNat off
      let abs := (inv.lookup off).getD (AbsState.ofPolicy {})
      let decoded ← match Decode.decodeAt text off with
        | some d => pure d
        | none => throw { offset := off, rip, kind := .decodeFailure }
      let succs ← checkInstr text.size off rip abs decoded
      let (inv', worklist') := succs.foldl (init := (inv, worklist)) fun (m, wl) (sOff, sAbs) =>
        match m.lookup sOff with
        | none => (m.insert sOff sAbs, sOff :: wl)
        | some oldAbs =>
            if AbsState.le sAbs oldAbs then (m, wl)
            else (m.insert sOff (oldAbs.join sAbs), sOff :: wl)
      solveLoop text textBase fuel worklist' inv'

/-- Certified constant-time result carrying the verified invariant map. -/
structure CtCert where
  invariants : InvMap
  deriving Repr

/-- Verify compiled x86-64 machine code bytes `(text, textBase, entryOff)` against
`policy`, returning either a verified `CtCert` or an exact `CtViolation` witness. -/
def ctVerifyBytes (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) (maxSteps : Nat := 16384) : Except CtViolation CtCert := do
  if !(entryOff < text.size) then
    throw { offset := entryOff, rip := textBase + UInt64.ofNat entryOff,
            kind := .targetOutOfBounds entryOff }
  let initAbs := AbsState.ofPolicy policy
  let initInv : InvMap := [(entryOff, initAbs)]
  let inv ← solveLoop text textBase maxSteps [entryOff] initInv
  if checkInvariants text textBase entryOff policy inv then
    pure { invariants := inv }
  else
    throw { offset := entryOff, rip := textBase + UInt64.ofNat entryOff,
            kind := .nonConvergent }

/-- Boolean constant-time checker directly on compiled x86-64 machine code bytes. -/
def ctCheckBytes (text : ByteArray) (textBase : Word) (entryOff : Nat)
    (policy : CtPolicy) : Bool :=
  (ctVerifyBytes text textBase entryOff policy).isOk

/-- Top-level constant-time checker alias on compiled x86-64 machine code bytes. -/
abbrev ctCheck := ctCheckBytes

/-- Convenience wrapper: encode a validated `X86.Checked` program to final x86-64
bytes via `Encode.encode`, then run `ctVerifyBytes` on the emitted machine code. -/
def ctVerifyProgram (checked : Checked) (textBase : Word) (policy : CtPolicy) :
    Except (Encode.Error ⊕ CtViolation) (Encode.Output × CtCert) := do
  let output ← (Encode.encode checked).mapError Sum.inl
  let entryOff := output.blockOffsets[checked.program.entry.toNat]?.getD 0
  let cert ← (ctVerifyBytes output.text textBase entryOff policy).mapError Sum.inr
  pure (output, cert)

/-- Boolean constant-time checker for a validated `X86.Checked` program via its
compiled x86-64 bytes. -/
def ctCheckProgram (checked : Checked) (textBase : Word) (policy : CtPolicy) : Bool :=
  (ctVerifyProgram checked textBase policy).isOk


/-! ## AVX2 (`Ymm`) & AVX-512 (`Zmm`) Constant-Time & `DOIT` Checker -/

/-- Hardware `DOIT` whitelist for 256-bit AVX2 instructions.
All 30 `Avx2Instr` forms use immediate shift counts only and exclude variable-time
operations (`div`/`idiv`/`bsr`/variable-count shifts), so every form is data-operand
independent on value operands; memory address secrecy is enforced by `checkAvx2Ct`. -/
def isAvx2DoitOk : Avx2.Avx2Instr → Bool
  | .vmovdquRR _ _ | .vmovdquLoad _ _ | .vmovdquStore _ _
  | .vmovdqaRR _ _ | .vmovdqaLoad _ _ | .vmovdqaStore _ _
  | .vpaddd _ _ _ | .vpaddq _ _ _ | .vpsubd _ _ _
  | .vpxor _ _ _ | .vpand _ _ _ | .vpor _ _ _
  | .vpslldImm _ _ _ | .vpsrldImm _ _ _ | .vpsllqImm _ _ _ | .vpsrlqImm _ _ _
  | .vpshufd _ _ _ | .vpshufb _ _ _ | .vperm2i128 _ _ _ _ | .vzeroupper
  | .vpbroadcastdRR _ _ | .vpbroadcastdMem _ _
  | .vpaddb _ _ _ | .vpsubb _ _ _ | .vpcmpeqb _ _ _ | .vpcmpgtb _ _ _
  | .vpbroadcastbRR _ _ | .vpbroadcastbMem _ _
  | .vpaddw _ _ _ | .vpmullw _ _ _ => true

/-- Hardware `DOIT` whitelist for 512-bit AVX-512 instructions (including single-instruction
immediate 64-bit lane rotate `vprorqImm`, immediate shifts, `vpshufb`, `vpbroadcast*`, and
`vzeroupper`). Memory address secrecy is enforced by `checkAvx512Ct`. -/
def isAvx512DoitOk : Avx2.Avx512.Avx512Instr → Bool
  | .vmovdqu64RR _ _ | .vmovdqu64Load _ _ | .vmovdqu64Store _ _
  | .vmovdqa64RR _ _ | .vmovdqa64Load _ _ | .vmovdqa64Store _ _
  | .vpaddq _ _ _ | .vpsubq _ _ _ | .vpaddd _ _ _ | .vpsubd _ _ _
  | .vpaddb _ _ _ | .vpsubb _ _ _
  | .vpxorq _ _ _ | .vpandq _ _ _ | .vporq _ _ _
  | .vpsllqImm _ _ _ | .vpsrlqImm _ _ _ | .vprorqImm _ _ _
  | .vpslldImm _ _ _ | .vpsrldImm _ _ _
  | .vpshufb _ _ _
  | .vpbroadcastqRR _ _ | .vpbroadcastqMem _ _
  | .vpbroadcastdRR _ _ | .vpbroadcastdMem _ _
  | .vpbroadcastbRR _ _ | .vpbroadcastbMem _ _
  | .vaesenc _ _ _ | .vpclmulqdq _ _ _ _ | .vpmullq _ _ _ | .vpermb _ _ _
  | .vzeroupper => true

/-! ### Flat Maps for `Ymm` (`ymm0..ymm15`) and `Zmm` (`zmm0..zmm31`) -/

def RegMap.getYmm {α : Type} (m : RegMap α) (y : Avx2.Ymm) : α :=
  m.getXmm y.toXmm

def RegMap.setYmm {α : Type} (m : RegMap α) (y : Avx2.Ymm) (v : α) : RegMap α :=
  m.setXmm y.toXmm v

def RegMap.ofYmm {α : Type} (f : Avx2.Ymm → α) : RegMap α :=
  RegMap.ofXmm (fun x => f (Avx2.Ymm.ofXmm x))

private theorem getYmm_setYmm_eq {α : Type} (m : RegMap α) (y : Avx2.Ymm) (v : α) :
    (m.setYmm y v).getYmm y = v := by
  cases y <;> rfl

private theorem getYmm_setYmm_ne {α : Type} (m : RegMap α) {y₁ y₂ : Avx2.Ymm}
    (hne : y₂ ≠ y₁) (v : α) :
    (m.setYmm y₁ v).getYmm y₂ = m.getYmm y₂ := by
  cases y₁ <;> cases y₂ <;> first | exact absurd rfl hne | rfl

private theorem getYmm_ofYmm {α : Type} (f : Avx2.Ymm → α) (y : Avx2.Ymm) :
    (RegMap.ofYmm f).getYmm y = f y := by
  cases y <;> rfl

/-- Flat O(1) 32-entry register map for `zmm0..zmm31` (`lo`: `0..15`, `hi`: `16..31`). -/
structure ZmmMap (α : Type) where
  lo : RegMap α
  hi : RegMap α
  deriving BEq, Repr, Inhabited

namespace ZmmMap

def getZmm {α : Type} (m : ZmmMap α) : Avx2.Avx512.Zmm → α
  | .zmm0  => m.lo.r0  | .zmm1  => m.lo.r1  | .zmm2  => m.lo.r2  | .zmm3  => m.lo.r3
  | .zmm4  => m.lo.r4  | .zmm5  => m.lo.r5  | .zmm6  => m.lo.r6  | .zmm7  => m.lo.r7
  | .zmm8  => m.lo.r8  | .zmm9  => m.lo.r9  | .zmm10 => m.lo.r10 | .zmm11 => m.lo.r11
  | .zmm12 => m.lo.r12 | .zmm13 => m.lo.r13 | .zmm14 => m.lo.r14 | .zmm15 => m.lo.r15
  | .zmm16 => m.hi.r0  | .zmm17 => m.hi.r1  | .zmm18 => m.hi.r2  | .zmm19 => m.hi.r3
  | .zmm20 => m.hi.r4  | .zmm21 => m.hi.r5  | .zmm22 => m.hi.r6  | .zmm23 => m.hi.r7
  | .zmm24 => m.hi.r8  | .zmm25 => m.hi.r9  | .zmm26 => m.hi.r10 | .zmm27 => m.hi.r11
  | .zmm28 => m.hi.r12 | .zmm29 => m.hi.r13 | .zmm30 => m.hi.r14 | .zmm31 => m.hi.r15

def setZmm {α : Type} (m : ZmmMap α) (z : Avx2.Avx512.Zmm) (v : α) : ZmmMap α :=
  match z with
  | .zmm0  => { m with lo := { m.lo with r0  := v } }
  | .zmm1  => { m with lo := { m.lo with r1  := v } }
  | .zmm2  => { m with lo := { m.lo with r2  := v } }
  | .zmm3  => { m with lo := { m.lo with r3  := v } }
  | .zmm4  => { m with lo := { m.lo with r4  := v } }
  | .zmm5  => { m with lo := { m.lo with r5  := v } }
  | .zmm6  => { m with lo := { m.lo with r6  := v } }
  | .zmm7  => { m with lo := { m.lo with r7  := v } }
  | .zmm8  => { m with lo := { m.lo with r8  := v } }
  | .zmm9  => { m with lo := { m.lo with r9  := v } }
  | .zmm10 => { m with lo := { m.lo with r10 := v } }
  | .zmm11 => { m with lo := { m.lo with r11 := v } }
  | .zmm12 => { m with lo := { m.lo with r12 := v } }
  | .zmm13 => { m with lo := { m.lo with r13 := v } }
  | .zmm14 => { m with lo := { m.lo with r14 := v } }
  | .zmm15 => { m with lo := { m.lo with r15 := v } }
  | .zmm16 => { m with hi := { m.hi with r0  := v } }
  | .zmm17 => { m with hi := { m.hi with r1  := v } }
  | .zmm18 => { m with hi := { m.hi with r2  := v } }
  | .zmm19 => { m with hi := { m.hi with r3  := v } }
  | .zmm20 => { m with hi := { m.hi with r4  := v } }
  | .zmm21 => { m with hi := { m.hi with r5  := v } }
  | .zmm22 => { m with hi := { m.hi with r6  := v } }
  | .zmm23 => { m with hi := { m.hi with r7  := v } }
  | .zmm24 => { m with hi := { m.hi with r8  := v } }
  | .zmm25 => { m with hi := { m.hi with r9  := v } }
  | .zmm26 => { m with hi := { m.hi with r10 := v } }
  | .zmm27 => { m with hi := { m.hi with r11 := v } }
  | .zmm28 => { m with hi := { m.hi with r12 := v } }
  | .zmm29 => { m with hi := { m.hi with r13 := v } }
  | .zmm30 => { m with hi := { m.hi with r14 := v } }
  | .zmm31 => { m with hi := { m.hi with r15 := v } }

def ofZmm {α : Type} (f : Avx2.Avx512.Zmm → α) : ZmmMap α :=
  { lo := ⟨f .zmm0,  f .zmm1,  f .zmm2,  f .zmm3,  f .zmm4,  f .zmm5,  f .zmm6,  f .zmm7,
           f .zmm8,  f .zmm9,  f .zmm10, f .zmm11, f .zmm12, f .zmm13, f .zmm14, f .zmm15⟩
    hi := ⟨f .zmm16, f .zmm17, f .zmm18, f .zmm19, f .zmm20, f .zmm21, f .zmm22, f .zmm23,
           f .zmm24, f .zmm25, f .zmm26, f .zmm27, f .zmm28, f .zmm29, f .zmm30, f .zmm31⟩ }

private theorem getZmm_setZmm_eq {α : Type} (m : ZmmMap α) (z : Avx2.Avx512.Zmm) (v : α) :
    (m.setZmm z v).getZmm z = v := by
  cases z <;> rfl

private theorem getZmm_setZmm_ne {α : Type} (m : ZmmMap α) {z₁ z₂ : Avx2.Avx512.Zmm}
    (hne : z₂ ≠ z₁) (v : α) :
    (m.setZmm z₁ v).getZmm z₂ = m.getZmm z₂ := by
  cases z₁ <;> cases z₂ <;> first | exact absurd rfl hne | rfl

private theorem getZmm_ofZmm {α : Type} (f : Avx2.Avx512.Zmm → α) (z : Avx2.Avx512.Zmm) :
    (ofZmm f).getZmm z = f z := by
  cases z <;> rfl

end ZmmMap

/-! ### SIMD Constant-Time Policies, Violations & Leakage Traces -/

/-- Exact category of a SIMD (`Ymm`/`Zmm`) constant-time / `DOIT` violation. -/
inductive SimdViolationKind where
  | secretMemAddress (address : MemAddr)
  | secretShiftCount
  | nonDoitInstr
  | unzeroedSecretYmm (reg : Avx2.Ymm)
  | unzeroedSecretZmm (reg : Avx2.Avx512.Zmm)
  deriving BEq, Repr, Inhabited

/-- Structured diagnostic witness pinpointing the failing instruction index. -/
structure SimdViolation where
  index : Nat
  kind : SimdViolationKind
  deriving BEq, Repr, Inhabited

/-- Fault observation category emitted on a SIMD step. -/
inductive SimdFaultObs where
  | memory (fault : MemoryFault)
  | unaligned (addr : Word)
  | decode
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Microarchitectural observation emitted by one AVX2/AVX-512 step. -/
structure SimdObs where
  pc : Nat
  memRead : Option (Word × Nat) := none
  memWrite : Option (Word × Nat) := none
  fault : Option SimdFaultObs := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Security policy for a 256-bit AVX2 micro-kernel. -/
structure Avx2CtPolicy where
  gpr : GPR → Sec := fun _ => .pub
  ymm : Avx2.Ymm → Sec := fun _ => .pub
  roMem : Sec := .pub
  rwMem : Sec := .secret
  requireExitZero : Bool := false
  exemptYmms : List Avx2.Ymm := []

/-- Security policy for a 512-bit AVX-512 micro-kernel. -/
structure Avx512CtPolicy where
  gpr : GPR → Sec := fun _ => .pub
  zmm : Avx2.Avx512.Zmm → Sec := fun _ => .pub
  roMem : Sec := .pub
  rwMem : Sec := .secret
  requireExitZero : Bool := false
  exemptZmms : List Avx2.Avx512.Zmm := []

/-- Abstract taint state for AVX2 (`Ymm`) constant-time checking. -/
structure Avx2AbsState where
  gpr : RegMap Sec
  ymm : RegMap Sec
  roMem : Sec
  rwMem : Sec
  deriving BEq, Repr, Inhabited

/-- Abstract taint state for AVX-512 (`Zmm`) constant-time checking. -/
structure Avx512AbsState where
  gpr : RegMap Sec
  zmm : ZmmMap Sec
  roMem : Sec
  rwMem : Sec
  deriving BEq, Repr, Inhabited

def Avx2AbsState.ofPolicy (pol : Avx2CtPolicy) : Avx2AbsState :=
  { gpr := RegMap.ofGpr pol.gpr
    ymm := RegMap.ofYmm pol.ymm
    roMem := pol.roMem
    rwMem := pol.rwMem }

def Avx512AbsState.ofPolicy (pol : Avx512CtPolicy) : Avx512AbsState :=
  { gpr := RegMap.ofGpr pol.gpr
    zmm := ZmmMap.ofZmm pol.zmm
    roMem := pol.roMem
    rwMem := pol.rwMem }

def gprMemAddrSec (gprs : RegMap Sec) (addr : MemAddr) : Sec :=
  let baseSec : Sec := match addr.base with
    | none => Sec.pub
    | some r => gprs.getGpr r
  let idxSec : Sec := match addr.index with
    | none => Sec.pub
    | some r => gprs.getGpr r.gpr
  baseSec.join idxSec

/-! ### Executable AVX2 (`Ymm`) Constant-Time Checker & Leakage Trace -/

def checkAvx2Instr (idx : Nat) (abs : Avx2AbsState) (i : Avx2.Avx2Instr) :
    Except SimdViolation Avx2AbsState :=
  if !isAvx2DoitOk i then
    .error { index := idx, kind := .nonDoitInstr }
  else
    let chkAddr (addr : MemAddr) : Except SimdViolation Unit :=
      if gprMemAddrSec abs.gpr addr == .pub then .ok ()
      else .error { index := idx, kind := .secretMemAddress addr }
    let memReadSec := abs.roMem.join abs.rwMem
    match i with
    | .vmovdquRR dst src | .vmovdqaRR dst src
    | .vpslldImm dst src _ | .vpsrldImm dst src _
    | .vpsllqImm dst src _ | .vpsrlqImm dst src _
    | .vpshufd dst src _ | .vpbroadcastdRR dst src | .vpbroadcastbRR dst src =>
        .ok { abs with ymm := abs.ymm.setYmm dst (abs.ymm.getYmm src) }
    | .vmovdquLoad dst addr | .vmovdqaLoad dst addr
    | .vpbroadcastdMem dst addr | .vpbroadcastbMem dst addr => do
        chkAddr addr
        .ok { abs with ymm := abs.ymm.setYmm dst memReadSec }
    | .vmovdquStore addr src | .vmovdqaStore addr src => do
        chkAddr addr
        .ok { abs with rwMem := abs.rwMem.join (abs.ymm.getYmm src) }
    | .vpxor dst s1 s2 =>
        let sec := if s1 == s2 then .pub else (abs.ymm.getYmm s1).join (abs.ymm.getYmm s2)
        .ok { abs with ymm := abs.ymm.setYmm dst sec }
    | .vpaddd dst s1 s2 | .vpaddq dst s1 s2 | .vpsubd dst s1 s2
    | .vpand dst s1 s2 | .vpor dst s1 s2 | .vpshufb dst s1 s2
    | .vperm2i128 dst s1 s2 _
    | .vpaddb dst s1 s2 | .vpsubb dst s1 s2
    | .vpcmpeqb dst s1 s2 | .vpcmpgtb dst s1 s2
    | .vpaddw dst s1 s2 | .vpmullw dst s1 s2 =>
        .ok { abs with ymm := abs.ymm.setYmm dst ((abs.ymm.getYmm s1).join (abs.ymm.getYmm s2)) }
    | .vzeroupper => .ok abs

def checkAvx2Seq : Nat → Avx2AbsState → List Avx2.Avx2Instr → Except SimdViolation Avx2AbsState
  | _, abs, [] => .ok abs
  | idx, abs, i :: rest => do
      let abs' ← checkAvx2Instr idx abs i
      checkAvx2Seq (idx + 1) abs' rest

def checkAvx2ExitZero (exitIdx : Nat) (abs : Avx2AbsState) (exempt : List Avx2.Ymm) :
    List Avx2.Ymm → Except SimdViolation Unit
  | [] => .ok ()
  | r :: rs =>
      if exempt.contains r || abs.ymm.getYmm r == .pub then
        checkAvx2ExitZero exitIdx abs exempt rs
      else
        .error { index := exitIdx, kind := .unzeroedSecretYmm r }

/-- Check a 256-bit AVX2 micro-kernel for constant-time memory addressing, `DOIT`
compliance, taint propagation (with `vpxor` self-zeroing clearing taint), and optional
exit zeroization of all non-exempt `ymm` registers. -/
def checkAvx2Ct (policy : Avx2CtPolicy) (ins : List Avx2.Avx2Instr) :
    Except SimdViolation Avx2AbsState := do
  let post ← checkAvx2Seq 0 (Avx2AbsState.ofPolicy policy) ins
  if policy.requireExitZero then
    checkAvx2ExitZero ins.length post policy.exemptYmms Avx2.Ymm.all
  pure post

/-- Single-step microarchitectural observation & transition for `Avx2Instr`. -/
def avx2StepTrace (pc : Nat) (i : Avx2.Avx2Instr) (st : Avx2.Avx2State) :
    SimdObs × Option Avx2.Avx2State :=
  let (mr, mw) : Option (Word × Nat) × Option (Word × Nat) :=
    match i with
    | .vmovdquLoad _ a | .vmovdqaLoad _ a => (some (a.eval st.core, 32), none)
    | .vmovdquStore a _ | .vmovdqaStore a _ => (none, some (a.eval st.core, 32))
    | .vpbroadcastdMem _ a => (some (a.eval st.core, 4), none)
    | .vpbroadcastbMem _ a => (some (a.eval st.core, 1), none)
    | _ => (none, none)
  match Avx2.Avx2State.execInstr i st with
  | .ok st' => ({ pc, memRead := mr, memWrite := mw, fault := none }, some st')
  | .error (.memory f) => ({ pc, memRead := mr, memWrite := mw, fault := some (.memory f) }, none)
  | .error (.unaligned32 a) => ({ pc, memRead := mr, memWrite := mw, fault := some (.unaligned a) }, none)
  | .error (.decode _) => ({ pc, memRead := mr, memWrite := mw, fault := some .decode }, none)

/-- Full microarchitectural leakage trace for an `Avx2Instr` sequence. -/
def avx2RunTrace : Nat → List Avx2.Avx2Instr → Avx2.Avx2State → List SimdObs
  | _, [], _ => []
  | pc, i :: rest, st =>
      let (obs, next?) := avx2StepTrace pc i st
      match next? with
      | none => [obs]
      | some st' => obs :: avx2RunTrace (pc + 1) rest st'

/-! ### Executable AVX-512 (`Zmm`) Constant-Time Checker & Leakage Trace -/

def checkAvx512Instr (idx : Nat) (abs : Avx512AbsState) (i : Avx2.Avx512.Avx512Instr) :
    Except SimdViolation Avx512AbsState :=
  if !isAvx512DoitOk i then
    .error { index := idx, kind := .nonDoitInstr }
  else
    let chkAddr (addr : MemAddr) : Except SimdViolation Unit :=
      if gprMemAddrSec abs.gpr addr == .pub then .ok ()
      else .error { index := idx, kind := .secretMemAddress addr }
    let memReadSec := abs.roMem.join abs.rwMem
    match i with
    | .vmovdqu64RR dst src | .vmovdqa64RR dst src
    | .vpsllqImm dst src _ | .vpsrlqImm dst src _ | .vprorqImm dst src _
    | .vpslldImm dst src _ | .vpsrldImm dst src _
    | .vpbroadcastqRR dst src | .vpbroadcastdRR dst src | .vpbroadcastbRR dst src =>
        .ok { abs with zmm := abs.zmm.setZmm dst (abs.zmm.getZmm src) }
    | .vmovdqu64Load dst addr | .vmovdqa64Load dst addr
    | .vpbroadcastqMem dst addr | .vpbroadcastdMem dst addr | .vpbroadcastbMem dst addr => do
        chkAddr addr
        .ok { abs with zmm := abs.zmm.setZmm dst memReadSec }
    | .vmovdqu64Store addr src | .vmovdqa64Store addr src => do
        chkAddr addr
        .ok { abs with rwMem := abs.rwMem.join (abs.zmm.getZmm src) }
    | .vpxorq dst s1 s2 =>
        let sec := if s1 == s2 then .pub else (abs.zmm.getZmm s1).join (abs.zmm.getZmm s2)
        .ok { abs with zmm := abs.zmm.setZmm dst sec }
    | .vpaddq dst s1 s2 | .vpsubq dst s1 s2 | .vpaddd dst s1 s2 | .vpsubd dst s1 s2
    | .vpaddb dst s1 s2 | .vpsubb dst s1 s2
    | .vpandq dst s1 s2 | .vporq dst s1 s2 | .vpshufb dst s1 s2
    | .vaesenc dst s1 s2 | .vpclmulqdq dst s1 s2 _ | .vpmullq dst s1 s2 | .vpermb dst s1 s2 =>
        .ok { abs with zmm := abs.zmm.setZmm dst ((abs.zmm.getZmm s1).join (abs.zmm.getZmm s2)) }
    | .vzeroupper => .ok abs

def checkAvx512Seq : Nat → Avx512AbsState → List Avx2.Avx512.Avx512Instr →
    Except SimdViolation Avx512AbsState
  | _, abs, [] => .ok abs
  | idx, abs, i :: rest => do
      let abs' ← checkAvx512Instr idx abs i
      checkAvx512Seq (idx + 1) abs' rest

def checkAvx512ExitZero (exitIdx : Nat) (abs : Avx512AbsState) (exempt : List Avx2.Avx512.Zmm) :
    List Avx2.Avx512.Zmm → Except SimdViolation Unit
  | [] => .ok ()
  | r :: rs =>
      if exempt.contains r || abs.zmm.getZmm r == .pub then
        checkAvx512ExitZero exitIdx abs exempt rs
      else
        .error { index := exitIdx, kind := .unzeroedSecretZmm r }

/-- Check a 512-bit AVX-512 micro-kernel for constant-time memory addressing, `DOIT`
compliance (all immediate shifts & `vprorqImm` are constant-time), taint propagation
(with `vpxorq` self-zeroing clearing taint), and optional exit zeroization of all
non-exempt `zmm` registers. -/
def checkAvx512Ct (policy : Avx512CtPolicy) (ins : List Avx2.Avx512.Avx512Instr) :
    Except SimdViolation Avx512AbsState := do
  let post ← checkAvx512Seq 0 (Avx512AbsState.ofPolicy policy) ins
  if policy.requireExitZero then
    checkAvx512ExitZero ins.length post policy.exemptZmms Avx2.Avx512.Zmm.all
  pure post

/-- Single-step microarchitectural observation & transition for `Avx512Instr`. -/
def avx512StepTrace (pc : Nat) (i : Avx2.Avx512.Avx512Instr) (st : Avx2.Avx512.Avx512State) :
    SimdObs × Option Avx2.Avx512.Avx512State :=
  let (mr, mw) : Option (Word × Nat) × Option (Word × Nat) :=
    match i with
    | .vmovdqu64Load _ a | .vmovdqa64Load _ a => (some (a.eval st.core, 64), none)
    | .vmovdqu64Store a _ | .vmovdqa64Store a _ => (none, some (a.eval st.core, 64))
    | .vpbroadcastqMem _ a => (some (a.eval st.core, 8), none)
    | .vpbroadcastdMem _ a => (some (a.eval st.core, 4), none)
    | .vpbroadcastbMem _ a => (some (a.eval st.core, 1), none)
    | _ => (none, none)
  match Avx2.Avx512.Avx512State.execInstr i st with
  | .ok st' => ({ pc, memRead := mr, memWrite := mw, fault := none }, some st')
  | .error (.memory f) => ({ pc, memRead := mr, memWrite := mw, fault := some (.memory f) }, none)
  | .error (.unaligned64 a) => ({ pc, memRead := mr, memWrite := mw, fault := some (.unaligned a) }, none)
  | .error (.decode _) => ({ pc, memRead := mr, memWrite := mw, fault := some .decode }, none)

/-- Full microarchitectural leakage trace for an `Avx512Instr` sequence. -/
def avx512RunTrace : Nat → List Avx2.Avx512.Avx512Instr → Avx2.Avx512.Avx512State → List SimdObs
  | _, [], _ => []
  | pc, i :: rest, st =>
      let (obs, next?) := avx512StepTrace pc i st
      match next? with
      | none => [obs]
      | some st' => obs :: avx512RunTrace (pc + 1) rest st'

/-! ### Low-Equivalence & Non-Interference Soundness Proofs -/

/-- Two `Avx2State`s agree on all public architectural inputs under `abs`. -/
structure Avx2LowEq (abs : Avx2AbsState) (s₁ s₂ : Avx2.Avx2State) : Prop where
  readable_eq : s₁.core.memory.readable = s₂.core.memory.readable
  writable_eq : s₁.core.memory.writable = s₂.core.memory.writable
  gpr_eq : ∀ r : GPR, abs.gpr.getGpr r = .pub → s₁.core.readReg r = s₂.core.readReg r
  ymm_eq : ∀ y : Avx2.Ymm, abs.ymm.getYmm y = .pub → s₁.readYmm y = s₂.readYmm y
  mem_eq : abs.roMem.join abs.rwMem = .pub →
    ∀ a : Word, s₁.core.memory.bytes a = s₂.core.memory.bytes a

/-- Two `Avx512State`s agree on all public architectural inputs under `abs`. -/
structure Avx512LowEq (abs : Avx512AbsState) (s₁ s₂ : Avx2.Avx512.Avx512State) : Prop where
  readable_eq : s₁.core.memory.readable = s₂.core.memory.readable
  writable_eq : s₁.core.memory.writable = s₂.core.memory.writable
  gpr_eq : ∀ r : GPR, abs.gpr.getGpr r = .pub → s₁.core.readReg r = s₂.core.readReg r
  zmm_eq : ∀ z : Avx2.Avx512.Zmm, abs.zmm.getZmm z = .pub → s₁.readZmm z = s₂.readZmm z
  mem_eq : abs.roMem.join abs.rwMem = .pub →
    ∀ a : Word, s₁.core.memory.bytes a = s₂.core.memory.bytes a

private theorem memAddr_eval_eq_of_pub (gprs : RegMap Sec) (c₁ c₂ : Core) (addr : MemAddr)
    (hgpr : ∀ r : GPR, gprs.getGpr r = .pub → c₁.readReg r = c₂.readReg r)
    (hpub : gprMemAddrSec gprs addr = .pub) :
    addr.eval c₁ = addr.eval c₂ := by
  unfold gprMemAddrSec at hpub
  obtain ⟨hbase, hidx⟩ := Sec.join_eq_pub hpub
  have hb : (match addr.base with | none => (0 : Word) | some r => c₁.readReg r) =
      (match addr.base with | none => (0 : Word) | some r => c₂.readReg r) := by
    cases h : addr.base with
    | none => rfl
    | some r => simp [h] at hbase; exact hgpr r hbase
  have hi : (match addr.index with | none => (0 : Word) | some r => c₁.readReg r.gpr) =
      (match addr.index with | none => (0 : Word) | some r => c₂.readReg r.gpr) := by
    cases h : addr.index with
    | none => rfl
    | some r => simp [h] at hidx; exact hgpr r.gpr hidx
  cases h1 : addr.base <;> cases h2 : addr.index <;>
    simp_all [MemAddr.eval]

private theorem avx2_writeByte_preserves_perms (m : Memory) (a : Word) (b : UInt8) :
    (m.writeByte a b).readable = m.readable ∧ (m.writeByte a b).writable = m.writable := by
  simp [Memory.writeByte]

private theorem avx2_fold_writeByte_perms (xs : List α) (f : α → Word × UInt8) (m : Memory) :
    (xs.foldl (fun acc x => acc.writeByte (f x).1 (f x).2) m).readable = m.readable ∧
    (xs.foldl (fun acc x => acc.writeByte (f x).1 (f x).2) m).writable = m.writable := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
      simp only [List.foldl_cons]
      have h1 := ih (m.writeByte (f x).1 (f x).2)
      have h2 := avx2_writeByte_preserves_perms m (f x).1 (f x).2
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem avx2_fold_writeByte_eq (xs : List α) (f : α → Word × UInt8)
    {m₁ m₂ : Memory} (hbytes : ∀ a, m₁.bytes a = m₂.bytes a) :
    ∀ a, (xs.foldl (fun acc x => acc.writeByte (f x).1 (f x).2) m₁).bytes a =
      (xs.foldl (fun acc x => acc.writeByte (f x).1 (f x).2) m₂).bytes a := by
  induction xs generalizing m₁ m₂ with
  | nil => exact hbytes
  | cons x rest ih =>
      simp only [List.foldl_cons]
      apply ih
      intro a
      simp only [Memory.writeByte]
      split
      · rfl
      · exact hbytes a

private theorem avx2_setYmm_lowEq {abs : Avx2AbsState} {s₁ s₂ : Avx2.Avx2State}
    (heq : Avx2LowEq abs s₁ s₂) (dst : Avx2.Ymm) (sec : Sec) (v₁ v₂ : Avx2.Vec256)
    (hv : sec = .pub → v₁ = v₂) :
    Avx2LowEq { abs with ymm := abs.ymm.setYmm dst sec } (s₁.setYmm dst v₁) (s₂.setYmm dst v₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Avx2.Avx2State.setYmm, Core.setXmm] using heq.readable_eq
  · simpa [Avx2.Avx2State.setYmm, Core.setXmm] using heq.writable_eq
  · intro r hr; simpa [Avx2.Avx2State.setYmm, Core.setXmm, Core.readReg] using heq.gpr_eq r hr
  · intro y hy
    by_cases hdy : y = dst
    · subst hdy
      rw [getYmm_setYmm_eq] at hy
      simp [Avx2.Avx2State.readYmm, Avx2.Avx2State.setYmm, hv hy, Avx2.YmmRegisters.read_set_eq]
    · rw [getYmm_setYmm_ne _ hdy] at hy
      simp only [Avx2.Avx2State.readYmm, Avx2.Avx2State.setYmm, Avx2.YmmRegisters.read_set_ne _ hdy]
      exact heq.ymm_eq y hy
  · intro hmem a
    simpa [Avx2.Avx2State.setYmm, Core.setXmm] using heq.mem_eq hmem a

private theorem avx512_setZmm_lowEq {abs : Avx512AbsState} {s₁ s₂ : Avx2.Avx512.Avx512State}
    (heq : Avx512LowEq abs s₁ s₂) (dst : Avx2.Avx512.Zmm) (sec : Sec) (v₁ v₂ : Avx2.Avx512.Vec512)
    (hv : sec = .pub → v₁ = v₂) :
    Avx512LowEq { abs with zmm := abs.zmm.setZmm dst sec } (s₁.setZmm dst v₁) (s₂.setZmm dst v₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Avx2.Avx512.Avx512State.setZmm; cases dst.toXmm? <;> simpa [Core.setXmm] using heq.readable_eq
  · unfold Avx2.Avx512.Avx512State.setZmm; cases dst.toXmm? <;> simpa [Core.setXmm] using heq.writable_eq
  · intro r hr; unfold Avx2.Avx512.Avx512State.setZmm; cases dst.toXmm? <;> simpa [Core.setXmm, Core.readReg] using heq.gpr_eq r hr
  · intro z hz
    by_cases hdz : z = dst
    · subst hdz
      rw [ZmmMap.getZmm_setZmm_eq] at hz
      simp [Avx2.Avx512.Avx512State.readZmm, Avx2.Avx512.Avx512State.setZmm, hv hz, Avx2.Avx512.ZmmRegisters.read_set_eq]
    · rw [ZmmMap.getZmm_setZmm_ne _ hdz] at hz
      simp only [Avx2.Avx512.Avx512State.readZmm, Avx2.Avx512.Avx512State.setZmm, Avx2.Avx512.ZmmRegisters.read_set_ne _ hdz]
      exact heq.zmm_eq z hz
  · intro hmem a
    unfold Avx2.Avx512.Avx512State.setZmm; cases dst.toXmm? <;> simpa [Core.setXmm] using heq.mem_eq hmem a

private theorem avx2_store_lowEq {abs : Avx2AbsState} {s₁ s₂ : Avx2.Avx2State}
    (heq : Avx2LowEq abs s₁ s₂) (addr : MemAddr) (src : Avx2.Ymm)
    (hpub : gprMemAddrSec abs.gpr addr = .pub)
    (m₁' m₂' : Memory)
    (hm1 : Avx2.write256? s₁.core.memory (addr.eval s₁.core) (s₁.readYmm src) = .ok m₁')
    (hm2 : Avx2.write256? s₂.core.memory (addr.eval s₂.core) (s₂.readYmm src) = .ok m₂') :
    Avx2LowEq { abs with rwMem := abs.rwMem.join (abs.ymm.getYmm src) }
      { s₁ with core := { s₁.core with memory := m₁' } }
      { s₂ with core := { s₂.core with memory := m₂' } } := by
  have hea : addr.eval s₁.core = addr.eval s₂.core :=
    memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpub
  unfold Avx2.write256? at hm1 hm2
  split at hm1 <;> cases hm1
  split at hm2 <;> cases hm2
  have hp1 := avx2_fold_writeByte_perms (List.finRange 32)
    (fun i => (addr.eval s₁.core + UInt64.ofNat i.val, Avx2.lane8 (s₁.readYmm src) i)) s₁.core.memory
  have hp2 := avx2_fold_writeByte_perms (List.finRange 32)
    (fun i => (addr.eval s₂.core + UInt64.ofNat i.val, Avx2.lane8 (s₂.readYmm src) i)) s₂.core.memory
  refine ⟨hp1.1.trans (heq.readable_eq.trans hp2.1.symm),
          hp1.2.trans (heq.writable_eq.trans hp2.2.symm),
          heq.gpr_eq, heq.ymm_eq, ?_⟩
  intro hmem a
  obtain ⟨hro, hrwsrc⟩ := Sec.join_eq_pub hmem
  obtain ⟨hrw, hsrc⟩ := Sec.join_eq_pub hrwsrc
  have hmem0 : abs.roMem.join abs.rwMem = .pub := by rw [hro, hrw]; rfl
  have hsrcEq : s₁.readYmm src = s₂.readYmm src := heq.ymm_eq src hsrc
  rw [hea, hsrcEq]
  exact avx2_fold_writeByte_eq (List.finRange 32)
    (fun i => (addr.eval s₂.core + UInt64.ofNat i.val, Avx2.lane8 (s₂.readYmm src) i))
    (heq.mem_eq hmem0) a

private theorem avx512_store_lowEq {abs : Avx512AbsState} {s₁ s₂ : Avx2.Avx512.Avx512State}
    (heq : Avx512LowEq abs s₁ s₂) (addr : MemAddr) (src : Avx2.Avx512.Zmm)
    (hpub : gprMemAddrSec abs.gpr addr = .pub)
    (m₁' m₂' : Memory)
    (hm1 : Avx2.Avx512.write512? s₁.core.memory (addr.eval s₁.core) (s₁.readZmm src) = .ok m₁')
    (hm2 : Avx2.Avx512.write512? s₂.core.memory (addr.eval s₂.core) (s₂.readZmm src) = .ok m₂') :
    Avx512LowEq { abs with rwMem := abs.rwMem.join (abs.zmm.getZmm src) }
      { s₁ with core := { s₁.core with memory := m₁' } }
      { s₂ with core := { s₂.core with memory := m₂' } } := by
  have hea : addr.eval s₁.core = addr.eval s₂.core :=
    memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpub
  unfold Avx2.Avx512.write512? at hm1 hm2
  split at hm1 <;> cases hm1
  split at hm2 <;> cases hm2
  have hp1 := avx2_fold_writeByte_perms (List.finRange 64)
    (fun i => (addr.eval s₁.core + UInt64.ofNat i.val, Avx2.Avx512.lane8_512 (s₁.readZmm src) i)) s₁.core.memory
  have hp2 := avx2_fold_writeByte_perms (List.finRange 64)
    (fun i => (addr.eval s₂.core + UInt64.ofNat i.val, Avx2.Avx512.lane8_512 (s₂.readZmm src) i)) s₂.core.memory
  refine ⟨hp1.1.trans (heq.readable_eq.trans hp2.1.symm),
          hp1.2.trans (heq.writable_eq.trans hp2.2.symm),
          heq.gpr_eq, heq.zmm_eq, ?_⟩
  intro hmem a
  obtain ⟨hro, hrwsrc⟩ := Sec.join_eq_pub hmem
  obtain ⟨hrw, hsrc⟩ := Sec.join_eq_pub hrwsrc
  have hmem0 : abs.roMem.join abs.rwMem = .pub := by rw [hro, hrw]; rfl
  have hsrcEq : s₁.readZmm src = s₂.readZmm src := heq.zmm_eq src hsrc
  rw [hea, hsrcEq]
  exact avx2_fold_writeByte_eq (List.finRange 64)
    (fun i => (addr.eval s₂.core + UInt64.ofNat i.val, Avx2.Avx512.lane8_512 (s₂.readZmm src) i))
    (heq.mem_eq hmem0) a

private theorem readLittle_congr {m₁ m₂ : Memory} (addr : Word) (n : Nat)
    (hbytes : ∀ a : Word, m₁.bytes a = m₂.bytes a) :
    m₁.readLittle addr n = m₂.readLittle addr n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Memory.readLittle, ih, hbytes]

/-- Single-step constant-time soundness for `checkAvx2Instr`. -/
theorem checkAvx2Instr_sound {idx pc : Nat} {abs abs' : Avx2AbsState}
    {i : Avx2.Avx2Instr} {s₁ s₂ : Avx2.Avx2State}
    (hchk : checkAvx2Instr idx abs i = .ok abs')
    (heq : Avx2LowEq abs s₁ s₂) :
    isAvx2DoitOk i = true ∧
    (avx2StepTrace pc i s₁).1 = (avx2StepTrace pc i s₂).1 ∧
    match (avx2StepTrace pc i s₁).2, (avx2StepTrace pc i s₂).2 with
    | none, none => True
    | some s₁', some s₂' => Avx2LowEq abs' s₁' s₂'
    | _, _ => False := by
  have hdoit : isAvx2DoitOk i = true := by cases i <;> rfl
  refine ⟨hdoit, ?_⟩
  unfold checkAvx2Instr at hchk
  simp only [hdoit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases i with
  | vmovdquRR dst src | vmovdqaRR dst src =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        exact ⟨rfl, avx2_setYmm_lowEq heq dst _ _ _ (fun h => heq.ymm_eq src h)⟩
  | vpslldImm dst src imm | vpsrldImm dst src imm | vpsllqImm dst src imm | vpsrlqImm dst src imm
  | vpshufd dst src imm | vpbroadcastdRR dst src | vpbroadcastbRR dst src =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        exact ⟨rfl, avx2_setYmm_lowEq heq dst _ _ _ (fun h => by rw [heq.ymm_eq src h])⟩
  | vpxor dst s1 s2 =>
      simp only [Except.ok.injEq] at hchk; subst hchk
      refine ⟨rfl, avx2_setYmm_lowEq heq dst _ _ _ (fun h => ?_)⟩
      by_cases hs : s1 = s2
      · subst hs
        show Avx2.vec256Xor _ _ = Avx2.vec256Xor _ _
        simp [Avx2.vec256Xor, BitVec.xor_self]
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := Sec.join_eq_pub h
        rw [heq.ymm_eq s1 h1, heq.ymm_eq s2 h2]
  | vpaddd dst s1 s2 | vpaddq dst s1 s2 | vpsubd dst s1 s2
  | vpand dst s1 s2 | vpor dst s1 s2 | vpshufb dst s1 s2
  | vperm2i128 dst s1 s2 _
  | vpaddb dst s1 s2 | vpsubb dst s1 s2
  | vpcmpeqb dst s1 s2 | vpcmpgtb dst s1 s2
  | vpaddw dst s1 s2 | vpmullw dst s1 s2 =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        refine ⟨rfl, avx2_setYmm_lowEq heq dst _ _ _ (fun h => ?_)⟩
        obtain ⟨h1, h2⟩ := Sec.join_eq_pub h
        rw [heq.ymm_eq s1 h1, heq.ymm_eq s2 h2]
  | vzeroupper =>
      simp only [Except.ok.injEq] at hchk; subst hchk
      refine ⟨rfl, ⟨heq.readable_eq, heq.writable_eq, heq.gpr_eq, ?_, heq.mem_eq⟩⟩
      intro y hy
      exact congrArg Avx2.zeroUpper (heq.ymm_eq y hy)
  | vmovdquLoad dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.read256?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) 32
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx2_setYmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; funext j; exact heq.mem_eq hmem _
      · cases hchk
  | vmovdqaLoad dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.read256?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hal : ((addr.eval s₂.core).toNat % 32 != 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) 32
            · exact ⟨rfl, trivial⟩
            · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
              refine ⟨trivial, avx2_setYmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
              congr 1; funext j; exact heq.mem_eq hmem _
          · exact ⟨rfl, trivial⟩
      · cases hchk
  | vmovdquStore addr src =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hpb := beq_iff_eq.mp hpub
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpb
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.write256?
          dsimp only
          rw [hea, heq.writable_eq]
          cases hw : Memory.rangeAllowed s₂.core.memory.writable (addr.eval s₂.core) 32
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx2_store_lowEq heq addr src hpb _ _ ?_ ?_⟩
            · unfold Avx2.write256?; rw [hea, heq.writable_eq, hw]; rfl
            · unfold Avx2.write256?; rw [hw]; rfl
      · cases hchk
  | vmovdqaStore addr src =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hpb := beq_iff_eq.mp hpub
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpb
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.write256?
          dsimp only
          rw [hea, heq.writable_eq]
          cases hal : ((addr.eval s₂.core).toNat % 32 != 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hw : Memory.rangeAllowed s₂.core.memory.writable (addr.eval s₂.core) 32
            · exact ⟨rfl, trivial⟩
            · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
              refine ⟨trivial, avx2_store_lowEq heq addr src hpb _ _ ?_ ?_⟩
              · unfold Avx2.write256?; rw [hea, heq.writable_eq, hw]; rfl
              · unfold Avx2.write256?; rw [hw]; rfl
          · exact ⟨rfl, trivial⟩
      · cases hchk
  | vpbroadcastdMem dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.read32U? Memory.read?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) (Width.bytes .w32)
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx2_setYmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; congr 1; rw [Memory.read]
            exact readLittle_congr _ _ (heq.mem_eq hmem)
      · cases hchk
  | vpbroadcastbMem dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx2StepTrace Avx2.Avx2State.execInstr Avx2.read8U? Memory.read?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) (Width.bytes .w8)
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx2_setYmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; congr 1; rw [Memory.read]
            exact readLittle_congr _ _ (heq.mem_eq hmem)
      · cases hchk

/-- Single-step constant-time soundness for `checkAvx512Instr`. -/
theorem checkAvx512Instr_sound {idx pc : Nat} {abs abs' : Avx512AbsState}
    {i : Avx2.Avx512.Avx512Instr} {s₁ s₂ : Avx2.Avx512.Avx512State}
    (hchk : checkAvx512Instr idx abs i = .ok abs')
    (heq : Avx512LowEq abs s₁ s₂) :
    isAvx512DoitOk i = true ∧
    (avx512StepTrace pc i s₁).1 = (avx512StepTrace pc i s₂).1 ∧
    match (avx512StepTrace pc i s₁).2, (avx512StepTrace pc i s₂).2 with
    | none, none => True
    | some s₁', some s₂' => Avx512LowEq abs' s₁' s₂'
    | _, _ => False := by
  have hdoit : isAvx512DoitOk i = true := by cases i <;> rfl
  refine ⟨hdoit, ?_⟩
  unfold checkAvx512Instr at hchk
  simp only [hdoit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  cases i with
  | vmovdqu64RR dst src | vmovdqa64RR dst src =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        exact ⟨rfl, avx512_setZmm_lowEq heq dst _ _ _ (fun h => heq.zmm_eq src h)⟩
  | vpsllqImm dst src imm | vpsrlqImm dst src imm | vprorqImm dst src imm
  | vpslldImm dst src imm | vpsrldImm dst src imm
  | vpbroadcastqRR dst src | vpbroadcastdRR dst src | vpbroadcastbRR dst src =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        exact ⟨rfl, avx512_setZmm_lowEq heq dst _ _ _ (fun h => by rw [heq.zmm_eq src h])⟩
  | vpxorq dst s1 s2 =>
      simp only [Except.ok.injEq] at hchk; subst hchk
      refine ⟨rfl, avx512_setZmm_lowEq heq dst _ _ _ (fun h => ?_)⟩
      by_cases hs : s1 = s2
      · subst hs
        show Avx2.Avx512.vec512Xor _ _ = Avx2.Avx512.vec512Xor _ _
        simp [Avx2.Avx512.vec512Xor, BitVec.xor_self]
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := Sec.join_eq_pub h
        rw [heq.zmm_eq s1 h1, heq.zmm_eq s2 h2]
  | vpaddq dst s1 s2 | vpsubq dst s1 s2 | vpaddd dst s1 s2 | vpsubd dst s1 s2
  | vpaddb dst s1 s2 | vpsubb dst s1 s2
  | vpandq dst s1 s2 | vporq dst s1 s2 | vpshufb dst s1 s2
  | vaesenc dst s1 s2 | vpclmulqdq dst s1 s2 _ | vpmullq dst s1 s2 | vpermb dst s1 s2 =>
      all_goals
        simp only [Except.ok.injEq] at hchk; subst hchk
        refine ⟨rfl, avx512_setZmm_lowEq heq dst _ _ _ (fun h => ?_)⟩
        obtain ⟨h1, h2⟩ := Sec.join_eq_pub h
        rw [heq.zmm_eq s1 h1, heq.zmm_eq s2 h2]
  | vzeroupper =>
      simp only [Except.ok.injEq] at hchk; subst hchk
      refine ⟨rfl, ⟨heq.readable_eq, heq.writable_eq, heq.gpr_eq, ?_, heq.mem_eq⟩⟩
      intro z hz
      exact congrArg (fun v => if z.code < 16 then Avx2.Avx512.zeroUpper128 v else v) (heq.zmm_eq z hz)
  | vmovdqu64Load dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read512?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) 64
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx512_setZmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; funext j; exact heq.mem_eq hmem _
      · cases hchk
  | vmovdqa64Load dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read512?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hal : ((addr.eval s₂.core).toNat % 64 != 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) 64
            · exact ⟨rfl, trivial⟩
            · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
              refine ⟨trivial, avx512_setZmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
              congr 1; funext j; exact heq.mem_eq hmem _
          · exact ⟨rfl, trivial⟩
      · cases hchk
  | vmovdqu64Store addr src =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hpb := beq_iff_eq.mp hpub
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpb
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.write512?
          dsimp only
          rw [hea, heq.writable_eq]
          cases hw : Memory.rangeAllowed s₂.core.memory.writable (addr.eval s₂.core) 64
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx512_store_lowEq heq addr src hpb _ _ ?_ ?_⟩
            · unfold Avx2.Avx512.write512?; rw [hea, heq.writable_eq, hw]; rfl
            · unfold Avx2.Avx512.write512?; rw [hw]; rfl
      · cases hchk
  | vmovdqa64Store addr src =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hpb := beq_iff_eq.mp hpub
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq hpb
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.write512?
          dsimp only
          rw [hea, heq.writable_eq]
          cases hal : ((addr.eval s₂.core).toNat % 64 != 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hw : Memory.rangeAllowed s₂.core.memory.writable (addr.eval s₂.core) 64
            · exact ⟨rfl, trivial⟩
            · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
              refine ⟨trivial, avx512_store_lowEq heq addr src hpb _ _ ?_ ?_⟩
              · unfold Avx2.Avx512.write512?; rw [hea, heq.writable_eq, hw]; rfl
              · unfold Avx2.Avx512.write512?; rw [hw]; rfl
          · exact ⟨rfl, trivial⟩
      · cases hchk
  | vpbroadcastqMem dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U? Memory.read?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) (Width.bytes .w64)
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx512_setZmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; rw [Memory.read]
            exact readLittle_congr _ _ (heq.mem_eq hmem)
      · cases hchk
  | vpbroadcastdMem dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.read32U? Memory.read?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) (Width.bytes .w32)
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx512_setZmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; congr 1; rw [Memory.read]
            exact readLittle_congr _ _ (heq.mem_eq hmem)
      · cases hchk
  | vpbroadcastbMem dst addr =>
      dsimp only at hchk
      split at hchk
      · next hpub =>
          simp only [bind, Except.bind, Except.ok.injEq] at hchk; subst hchk
          have hea := memAddr_eval_eq_of_pub abs.gpr s₁.core s₂.core addr heq.gpr_eq (beq_iff_eq.mp hpub)
          unfold avx512StepTrace Avx2.Avx512.Avx512State.execInstr Avx2.read8U? Memory.read?
          dsimp only
          rw [hea, heq.readable_eq]
          cases hr : Memory.rangeAllowed s₂.core.memory.readable (addr.eval s₂.core) (Width.bytes .w8)
          · exact ⟨rfl, trivial⟩
          · simp only [↓reduceIte, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
            refine ⟨trivial, avx512_setZmm_lowEq heq dst _ _ _ (fun hmem => ?_)⟩
            congr 1; congr 1; rw [Memory.read]
            exact readLittle_congr _ _ (heq.mem_eq hmem)
      · cases hchk

private theorem checkAvx2Seq_sound :
    ∀ (ins : List Avx2.Avx2Instr) (idx : Nat) (abs post : Avx2AbsState)
      (s₁ s₂ : Avx2.Avx2State),
      checkAvx2Seq idx abs ins = .ok post →
      Avx2LowEq abs s₁ s₂ →
      (∀ i ∈ ins, isAvx2DoitOk i = true) ∧
      avx2RunTrace idx ins s₁ = avx2RunTrace idx ins s₂
  | [], _, _, _, _, _, _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | i :: rest, idx, abs, post, s₁, s₂, hchk, heq => by
      simp only [checkAvx2Seq, bind, Except.bind] at hchk
      cases hi : checkAvx2Instr idx abs i with
      | error e => simp [hi] at hchk
      | ok mid =>
          simp only [hi] at hchk
          obtain ⟨hdoit, hobs, hnext⟩ := checkAvx2Instr_sound (pc := idx) hi heq
          simp only [avx2RunTrace]
          cases hs1 : (avx2StepTrace idx i s₁).2 with
          | none =>
              cases hs2 : (avx2StepTrace idx i s₂).2 with
              | none =>
                  refine ⟨fun x _ => by cases x <;> rfl, ?_⟩
                  simp [hobs]
              | some _ => simp [hs1, hs2] at hnext
          | some s₁' =>
              cases hs2 : (avx2StepTrace idx i s₂).2 with
              | none => simp [hs1, hs2] at hnext
              | some s₂' =>
                  simp only [hs1, hs2] at hnext
                  obtain ⟨hrestD, hrestT⟩ := checkAvx2Seq_sound rest (idx + 1) mid post s₁' s₂' hchk hnext
                  constructor
                  · intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
                    · exact hdoit
                    · exact hrestD x hmem
                  · simp [hobs, hrestT]

private theorem checkAvx2ExitZero_sound (exitIdx : Nat) (abs : Avx2AbsState)
    (exempt rs : List Avx2.Ymm)
    (h : checkAvx2ExitZero exitIdx abs exempt rs = .ok ()) :
    ∀ r ∈ rs, r ∉ exempt → abs.ymm.getYmm r = .pub := by
  induction rs with
  | nil => intro _ hm; nomatch hm
  | cons x xs ih =>
      unfold checkAvx2ExitZero at h
      split at h
      · next hc =>
          intro r hr hne
          rcases List.mem_cons.mp hr with rfl | hmem
          · simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hc
            rcases hc with hin | hpub
            · exact absurd hin hne
            · exact hpub
          · exact ih h r hmem hne
      · cases h

/-- **End-to-End AVX2 Constant-Time & `DOIT` Soundness Theorem**:
If `checkAvx2Ct policy ins = .ok post`, then every pair of low-equivalent `Avx2State`s
emits a **bit-identical** microarchitectural leakage trace `avx2RunTrace`, every instruction
satisfies `isAvx2DoitOk`, and when `policy.requireExitZero = true` every non-exempt `ymm`
register is `.pub` on exit. -/
theorem checkAvx2Ct_sound {policy : Avx2CtPolicy} {ins : List Avx2.Avx2Instr}
    {post : Avx2AbsState} {s₁ s₂ : Avx2.Avx2State}
    (hchk : checkAvx2Ct policy ins = .ok post)
    (heq : Avx2LowEq (Avx2AbsState.ofPolicy policy) s₁ s₂) :
    (∀ i ∈ ins, isAvx2DoitOk i = true) ∧
    avx2RunTrace 0 ins s₁ = avx2RunTrace 0 ins s₂ ∧
    (policy.requireExitZero = true →
      ∀ r : Avx2.Ymm, r ∉ policy.exemptYmms → post.ymm.getYmm r = .pub) := by
  unfold checkAvx2Ct at hchk
  simp only [bind, Except.bind] at hchk
  cases hseq : checkAvx2Seq 0 (Avx2AbsState.ofPolicy policy) ins with
  | error e => simp [hseq] at hchk
  | ok mid =>
      simp only [hseq] at hchk
      have ⟨hdoit, htrace⟩ := checkAvx2Seq_sound ins 0 _ mid s₁ s₂ hseq heq
      cases hz : policy.requireExitZero with
      | false =>
          simp only [hz, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
          subst hchk
          exact ⟨hdoit, htrace, fun h => Bool.false_ne_true h |>.elim⟩
      | true =>
          simp only [hz, ↓reduceIte] at hchk
          cases he : checkAvx2ExitZero ins.length mid policy.exemptYmms Avx2.Ymm.all with
          | error e => simp [he] at hchk
          | ok u =>
              simp only [he, pure, Except.pure, Except.ok.injEq] at hchk
              subst hchk
              refine ⟨hdoit, htrace, fun _ r hne => ?_⟩
              exact checkAvx2ExitZero_sound ins.length mid policy.exemptYmms Avx2.Ymm.all he r
                (Avx2.Ymm.mem_all r) hne

private theorem checkAvx512Seq_sound :
    ∀ (ins : List Avx2.Avx512.Avx512Instr) (idx : Nat) (abs post : Avx512AbsState)
      (s₁ s₂ : Avx2.Avx512.Avx512State),
      checkAvx512Seq idx abs ins = .ok post →
      Avx512LowEq abs s₁ s₂ →
      (∀ i ∈ ins, isAvx512DoitOk i = true) ∧
      avx512RunTrace idx ins s₁ = avx512RunTrace idx ins s₂
  | [], _, _, _, _, _, _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | i :: rest, idx, abs, post, s₁, s₂, hchk, heq => by
      simp only [checkAvx512Seq, bind, Except.bind] at hchk
      cases hi : checkAvx512Instr idx abs i with
      | error e => simp [hi] at hchk
      | ok mid =>
          simp only [hi] at hchk
          obtain ⟨hdoit, hobs, hnext⟩ := checkAvx512Instr_sound (pc := idx) hi heq
          simp only [avx512RunTrace]
          cases hs1 : (avx512StepTrace idx i s₁).2 with
          | none =>
              cases hs2 : (avx512StepTrace idx i s₂).2 with
              | none =>
                  refine ⟨fun x _ => by cases x <;> rfl, ?_⟩
                  simp [hobs]
              | some _ => simp [hs1, hs2] at hnext
          | some s₁' =>
              cases hs2 : (avx512StepTrace idx i s₂).2 with
              | none => simp [hs1, hs2] at hnext
              | some s₂' =>
                  simp only [hs1, hs2] at hnext
                  obtain ⟨hrestD, hrestT⟩ := checkAvx512Seq_sound rest (idx + 1) mid post s₁' s₂' hchk hnext
                  constructor
                  · intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
                    · exact hdoit
                    · exact hrestD x hmem
                  · simp [hobs, hrestT]

private theorem checkAvx512ExitZero_sound (exitIdx : Nat) (abs : Avx512AbsState)
    (exempt rs : List Avx2.Avx512.Zmm)
    (h : checkAvx512ExitZero exitIdx abs exempt rs = .ok ()) :
    ∀ r ∈ rs, r ∉ exempt → abs.zmm.getZmm r = .pub := by
  induction rs with
  | nil => intro _ hm; nomatch hm
  | cons x xs ih =>
      unfold checkAvx512ExitZero at h
      split at h
      · next hc =>
          intro r hr hne
          rcases List.mem_cons.mp hr with rfl | hmem
          · simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hc
            rcases hc with hin | hpub
            · exact absurd hin hne
            · exact hpub
          · exact ih h r hmem hne
      · cases h

/-- **End-to-End AVX-512 Constant-Time & `DOIT` Soundness Theorem**:
If `checkAvx512Ct policy ins = .ok post`, then every pair of low-equivalent `Avx512State`s
emits a **bit-identical** microarchitectural leakage trace `avx512RunTrace`, every instruction
satisfies `isAvx512DoitOk`, and when `policy.requireExitZero = true` every non-exempt `zmm`
register is `.pub` on exit. -/
theorem checkAvx512Ct_sound {policy : Avx512CtPolicy} {ins : List Avx2.Avx512.Avx512Instr}
    {post : Avx512AbsState} {s₁ s₂ : Avx2.Avx512.Avx512State}
    (hchk : checkAvx512Ct policy ins = .ok post)
    (heq : Avx512LowEq (Avx512AbsState.ofPolicy policy) s₁ s₂) :
    (∀ i ∈ ins, isAvx512DoitOk i = true) ∧
    avx512RunTrace 0 ins s₁ = avx512RunTrace 0 ins s₂ ∧
    (policy.requireExitZero = true →
      ∀ r : Avx2.Avx512.Zmm, r ∉ policy.exemptZmms → post.zmm.getZmm r = .pub) := by
  unfold checkAvx512Ct at hchk
  simp only [bind, Except.bind] at hchk
  cases hseq : checkAvx512Seq 0 (Avx512AbsState.ofPolicy policy) ins with
  | error e => simp [hseq] at hchk
  | ok mid =>
      simp only [hseq] at hchk
      have ⟨hdoit, htrace⟩ := checkAvx512Seq_sound ins 0 _ mid s₁ s₂ hseq heq
      cases hz : policy.requireExitZero with
      | false =>
          simp only [hz, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hchk
          subst hchk
          exact ⟨hdoit, htrace, fun h => Bool.false_ne_true h |>.elim⟩
      | true =>
          simp only [hz, ↓reduceIte] at hchk
          cases he : checkAvx512ExitZero ins.length mid policy.exemptZmms Avx2.Avx512.Zmm.all with
          | error e => simp [he] at hchk
          | ok u =>
              simp only [he, pure, Except.pure, Except.ok.injEq] at hchk
              subst hchk
              refine ⟨hdoit, htrace, fun _ r hne => ?_⟩
              exact checkAvx512ExitZero_sound ins.length mid policy.exemptZmms Avx2.Avx512.Zmm.all he r
                (Avx2.Avx512.Zmm.mem_all r) hne

/-- `vpxor dst, src, src` clears taint of `dst` to `.pub` and zeroes concrete `dst`. -/
theorem checkAvx2Instr_vpxor_self_zero (idx : Nat) (abs : Avx2AbsState)
    (dst src : Avx2.Ymm) (st : Avx2.Avx2State) :
    checkAvx2Instr idx abs (.vpxor dst src src) =
      .ok { abs with ymm := abs.ymm.setYmm dst .pub } ∧
    Avx2.Avx2State.execInstr (.vpxor dst src src) st = .ok (st.setYmm dst 0) := by
  constructor
  · simp [checkAvx2Instr, isAvx2DoitOk]
  · simp [Avx2.Avx2State.execInstr, Avx2.vec256Xor, BitVec.xor_self]

/-- `vpxorq dst, src, src` clears taint of `dst` to `.pub` and zeroes concrete `dst`. -/
theorem checkAvx512Instr_vpxorq_self_zero (idx : Nat) (abs : Avx512AbsState)
    (dst src : Avx2.Avx512.Zmm) (st : Avx2.Avx512.Avx512State) :
    checkAvx512Instr idx abs (.vpxorq dst src src) =
      .ok { abs with zmm := abs.zmm.setZmm dst .pub } ∧
    Avx2.Avx512.Avx512State.execInstr (.vpxorq dst src src) st = .ok (st.setZmm dst 0) := by
  constructor
  · simp [checkAvx512Instr, isAvx512DoitOk]
  · simp [Avx2.Avx512.Avx512State.execInstr, Avx2.Avx512.vec512Xor, BitVec.xor_self]

end IxCC.X86.Ct
