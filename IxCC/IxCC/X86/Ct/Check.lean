import IxCC.X86.Ct.Leakage
import IxCC.X86.Encode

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

/-- Abstract transfer for a non-control row `o` applied to `args`. -/
def checkLinearOp (off : Nat) (rip : Word) (abs : AbsState) (o : Op) (args : List Arg) :
    Except CtViolation AbsState := do
  let d := desc o
  let mkErr (k : ViolationKind) : CtViolation :=
    { offset := off, rip, operation := some (.op o args), kind := k }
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

end IxCC.X86.Ct
