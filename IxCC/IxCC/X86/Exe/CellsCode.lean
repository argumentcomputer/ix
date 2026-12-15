import IxCC.X86.Exe.Validate
import IxCC.X86.Exe.Code
import IxCC.Rt.Rc.Classes
import IxCC.Rt.Rc.Array.Layout
import IxCC.X86.ELFRodata

/-!
# The shell of a counted-cells executable (`Nat`s of any size)

The shell `ixcc compile --nat-cells --exe FILE` writes. It is `--exe`'s shell (`Code.lean`) with
the same blocks at the same numbers, except that a `Nat` crosses the shell in its tagged form
(`2n + 1` below `2^63`, a counted leaf cell of its limbs from `2^63` on), as the program's own
values do. The model it is meant to keep is `X86.LinkedAt.callBig`.

**What changes, in order.**
1. Arguments. The routine `parse` is unchanged: it reads every argument to its NUL and decides
   whether it is a numeral before anything is called, so a non-numeral ends with status 3 whatever
   its value. A numeral below `2^63` is stored as its tagged word `2n + 1`; any other numeral (one
   of `2^63` or more, of any size) leaves the slot `0`, to be placed.
2. Placement. After a status-0 `cx_init`, the bump pointer and the limit are read from the context
   block (`region + 24`, `region + 32`) and checked as the standard-input shell checks them
   (`X86.placeArgs`). For each slot left `0`, left to right, the argument is read again, in chunks
   of at most 19 digits, into limbs from `bump + 24` (`limbs := limbs · 10^c + chunk`, a new top
   limb only for a nonzero carry and only below the limit); the least size class holding the
   header, size and capacity words and the limbs is looked up in a table of the classes' words
   in the read-only data; then, if the class fits below the limit, the cell's header, size and
   capacity are written, the slot gets the cell's address and the bump pointer advances by the
   class's bytes and is stored back: `Rt.placeLeaf`'s bytes. A failed check reports heap
   exhaustion (status 65).
3. The root's export called is the one on placed words (`Cfg.Rc.NatCells.placedSymbol`).
4. Result. An odd word is rendered as before. At `Nat`, an even word is checked exactly as
   `Rt.readbackNatWord` reads it over the region Lir uses (`[region + 16, region + size)`): the
   three header words inside it, scan byte `0`, tag `0x7F03`, size at most capacity, the limbs
   inside it, the limbs canonical; any failure is status 71. A cell that passes is printed in
   decimal: a buffer of `20·size + 64` bytes is taken from the region above the cell (ending at
   the region's end) or else below it (ending at the cell); with room on neither side the run
   reports heap exhaustion. The limbs are divided by `10^19` in place, top limb first; each pass
   that leaves a nonzero quotient writes its remainder as exactly 19 digits, right to left, and
   the last remainder is written as its numeral; then the line is written as before.

The system calls are `--exe`'s. The render blocks are generated for any block numbering
(`renderBlocks`), so another shell can use them.
-/

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe (Spec Message ResultKind initSymbol le64 messageAt fprogAddr)

/-! ## The read-only data -/

/-- The words (header included) of each size class `1 … Rt.Rc.maxClass`, in order, as
little-endian 64-bit words. -/
def classTable : List UInt8 :=
  (List.range Rt.Rc.maxClass).flatMap fun i => le64 (Rt.Rc.classWords (i + 1))

/-- The offset of the class table in the read-only data: `--exe`'s data, padded to a multiple
of 8. (`Exe.dataBytes`'s size does not depend on its address.) -/
def tableOffset (arity : Nat) : Nat := ((X86.Exe.dataBytes arity 0).size + 7) / 8 * 8

/-- The read-only data at absolute address `addr`: `--exe`'s (the filter, its `struct
sock_fprog`, the messages), zero padding, then the class table at `classTableAt`. -/
def dataBytes (arity addr : Nat) : ByteArray :=
  let base := X86.Exe.dataBytes arity addr
  ⟨(base.data.toList ++ List.replicate (tableOffset arity - base.size) (0 : UInt8) ++
    classTable).toArray⟩

/-- The class table's absolute address. -/
def classTableAt (arity addr : Nat) : Nat := addr + tableOffset arity

/-! ## The code -/

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr := ins (X86.Instr.mov .w64 d (.reg s))
private def addr (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none) (scale : Scale := .one) : MemAddr :=
  { base := some b, index, scale, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def ld8 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w8 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w8 a s)
private def lea (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.lea d a)
private def addI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def subI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def andI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .sub .w64 d (.reg s))
private def shrI (r : GPR) (k : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat k)])
private def shlI (r : GPR) (k : Nat) : Shell.Instr :=
  ins (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat k)])
private def mulR (r : GPR) : Shell.Instr := ins (.op (Op.mulM .w64) [.reg r])
private def divR (r : GPR) : Shell.Instr := ins (.op (Op.divM .w64) [.reg r])
private def call (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))

private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) } c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s } c (UInt32.ofNat t) (UInt32.ofNat f)
/-- `test r, r` and branch if nonzero. -/
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
/-- `add d, s` and branch on its carry. -/
private def addCarry (d s : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .add, w := .w64, form := .MR } [.reg d, .reg s] .unsignedLt (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }

end Builders

/-! ### Rendering a cell result -/

/-- Where the render blocks go when they leave: the report of a word that is not a value, the
report of heap exhaustion, the `write` routine and the `exit` block. -/
structure RenderTargets where
  notValue : Nat
  heap : Nat
  write : Nat
  exit : Nat

/-! The render blocks' numbers, from the first. -/
namespace RB
def big0 := 0
def big1 := 1
def big2 := 2
def big3 := 3
def big4 := 4
def big5 := 5
def big6 := 6
def big7 := 7
def big8 := 8
def big9 := 9
def room := 10
def above := 11
def below0 := 12
def below := 13
def start := 14
def divOuter := 15
def divInner := 16
def divStep := 17
def strip := 18
def strip1 := 19
def strip2 := 20
def padInit := 21
def padDigit := 22
def lastInit := 23
def lastDigit := 24
def output := 25
/-- The number of render blocks. -/
def count := 26
end RB

/-- `10^19`, the largest power of ten below `2^64`: each division pass splits off 19 digits. -/
def chunkBase : Nat := 10 ^ 19

/-- **The render blocks**, numbered from `base`, for the region `[R, E)`, entered at
`base + RB.big0` with the result word in `rdx`. Registers: `r8` the cell, `r9` its size and then
the number of limbs still live, `r10` `10^19`, `rbx` the buffer's end, `rsi` the next byte
written (right to left), `rcx` the limb index or the divisor `10`, `rdx` the remainder, `rax` the
quotient, `r11` the digits of a 19-digit chunk still to write. -/
def renderBlocks (base : Nat) (t : RenderTargets) (R E : Nat) : Array Shell.Block :=
  let b := fun (i : Nat) => base + i
  #[-- big0: the header inside the region Lir uses: R + 16 ≤ w
    blk #[movR .r8 .rdx, movI .rax (R + 16)] (cmpR .r8 .rax .unsignedLt t.notValue (b RB.big1)),
    -- big1: w + 24 ≤ E, compared without overflow
    blk #[movI .rax (E - 24)] (cmpR .r8 .rax .unsignedGt t.notValue (b RB.big2)),
    -- big2: scan byte 0
    blk #[ld .rax (addr .r8), movR .rcx .rax, andI .rcx 0xFF] (cmpI .rcx 0 .ne t.notValue (b RB.big3)),
    -- big3: the limb-array tag
    blk #[movR .rcx .rax, shrI .rcx 16, andI .rcx 0xFFFF]
      (cmpI .rcx X86.ELFRodata.tagLimbArray .ne t.notValue (b RB.big4)),
    -- big4: size at most capacity
    blk #[ld .r9 (addr .r8 8), ld .rax (addr .r8 16)] (cmpR .r9 .rax .unsignedGt t.notValue (b RB.big5)),
    -- big5: the limbs inside the region: size ≤ (E - 24 - w) / 8
    blk #[movI .rax (E - 24), subR .rax .r8, shrI .rax 3] (cmpR .r9 .rax .unsignedGt t.notValue (b RB.big6)),
    -- big6: at least one limb
    blk #[] (cmpI .r9 0 .eq t.notValue (b RB.big7)),
    -- big7: one limb or more
    blk #[] (cmpI .r9 1 .eq (b RB.big8) (b RB.big9)),
    -- big8: a single limb is at least 2^63
    blk #[ld .rax (addr .r8 24)] (cmpI .rax 0 .signedGe t.notValue (b RB.room)),
    -- big9: the top limb is nonzero
    blk #[ld .rax (addr .r8 16 (some .r9) .eight)] (ifNonzero .rax (b RB.room) t.notValue),
    -- room: need = 20 size + 64; above the cell if E - (w + 24 + 8 size) ≥ need
    blk #[lea .rcx (addr .r9 0 (some .r9) .four), addR .rcx .rcx, addR .rcx .rcx, addI .rcx 64,
        lea .rdx (addr .r8 24 (some .r9) .eight), movI .rax E, subR .rax .rdx]
      (cmpR .rax .rcx .unsignedGe (b RB.above) (b RB.below0)),
    -- above: the buffer ends at E
    blk #[movI .rbx E] (jump (b RB.start)),
    -- below0: below the cell if w - R ≥ need, else no room
    blk #[movR .rax .r8, movI .rdx R, subR .rax .rdx] (cmpR .rax .rcx .unsignedGe (b RB.below) t.heap),
    -- below: the buffer ends at the cell
    blk #[movR .rbx .r8] (jump (b RB.start)),
    -- start: the newline, the divisor
    blk #[movR .rsi .rbx, subI .rsi 1, movI .rax 10, st8 (addr .rsi) .rax, movI .r10 chunkBase]
      (jump (b RB.divOuter)),
    -- divOuter: one pass of division by 10^19, top limb first
    blk #[movI .rdx 0, movR .rcx .r9] (jump (b RB.divInner)),
    blk #[] (cmpI .rcx 0 .eq (b RB.strip) (b RB.divStep)),
    -- divStep: limb rcx - 1 := (rdx:limb) / 10^19, rdx := the remainder
    blk #[subI .rcx 1, ld .rax (addr .r8 24 (some .rcx) .eight), divR .r10,
        st (addr .r8 24 (some .rcx) .eight) .rax]
      (jump (b RB.divInner)),
    -- strip: drop zero top limbs; none left is the last remainder
    blk #[] (cmpI .r9 0 .eq (b RB.lastInit) (b RB.strip1)),
    blk #[ld .rax (addr .r8 16 (some .r9) .eight)] (ifNonzero .rax (b RB.padInit) (b RB.strip2)),
    blk #[subI .r9 1] (jump (b RB.strip)),
    -- padInit: the remainder as exactly 19 digits
    blk #[movR .rax .rdx, movI .r11 19, movI .rcx 10] (jump (b RB.padDigit)),
    blk #[movI .rdx 0, divR .rcx, addI .rdx 48, subI .rsi 1, st8 (addr .rsi) .rdx, subI .r11 1]
      (ifNonzero .r11 (b RB.padDigit) (b RB.divOuter)),
    -- lastInit: the last remainder as its numeral
    blk #[movR .rax .rdx, movI .rcx 10] (jump (b RB.lastDigit)),
    blk #[movI .rdx 0, divR .rcx, addI .rdx 48, subI .rsi 1, st8 (addr .rsi) .rdx]
      (ifNonzero .rax (b RB.lastDigit) (b RB.output)),
    -- output: write(1, line) and exit(0)
    blk #[movR .rdx .rbx, subR .rdx .rsi, movI .rdi 1, call t.write, movI .rdi 0] (jump t.exit)]

/-! ### The shell -/

/-! Block numbers: `--exe`'s (`X86.Exe.B`) for blocks 0 to 47, then the cells shell's own. -/
namespace B
def storeTag := 48
def storeZero := 49
def place0 := 50
def place1 := 51
def place2 := 52
def place3 := 53
def placeInit := 54
def placeHead := 55
def placeSlot := 56
def placeNext := 57
def placeCell := 58
def chunkStart := 59
def chunkLoop := 60
def chunkDigit := 61
def chunkEnd := 62
def maInit := 63
def maLoop := 64
def maMul := 65
def maCarry := 66
def maStore := 67
def maTail := 68
def maGrow := 69
def maPush := 70
def cls0 := 71
def clsLoop := 72
def clsTest := 73
def clsNext := 74
def clsFound := 75
def cellWrite := 76
/-- The first render block (`renderBlocks`). -/
def render0 := 77
end B

/-- The region's end: its first byte plus its size. -/
def regionEnd (L : Layout) : Nat := L.regionStart + L.region

/-- The blocks of the cells shell from 48 on: the argument stores, the placement, the render
blocks. Placement registers: `r8` the bump pointer, `r9` the limit, `r10` the cell's limb count,
`rsi` the next character, `rcx` the chunk and then the carry, `rdi` `10^c` for a chunk of `c`
digits and then the table, `rbx` the chunk's digit count and then the limb index, `rax`/`rdx`
the products; `r15` the argument index. -/
def extraBlocks (s : Spec) : Array Shell.Block :=
  let L := s.layout
  let heap := B.message .heap
  #[-- storeTag: below 2^63, the tagged word 2n + 1
    blk #[lea .rax (addr .rax 1 (some .rax) .one), st (addr .rbp 0 (some .r15) .eight) .rax, addI .r15 1]
      (jump B.loopHead),
    -- storeZero: placed after cx_init
    blk #[movI .rax 0, st (addr .rbp 0 (some .r15) .eight) .rax, addI .r15 1] (jump B.loopHead),
    -- place0: the bump pointer and the limit; the bump pointer 8-aligned
    blk #[ld .r8 (addr .r14 24), ld .r9 (addr .r14 32), movR .rax .r8, andI .rax 7]
      (cmpI .rax 0 .ne heap B.place1),
    -- place1: past the context block
    blk #[lea .rax (addr .r14 640)] (cmpR .r8 .rax .unsignedLt heap B.place2),
    -- place2: the bump pointer at most the limit
    blk #[] (cmpR .r8 .r9 .unsignedGt heap B.place3),
    -- place3: the limit at most the region's end
    blk #[movI .rax (regionEnd L)] (cmpR .r9 .rax .unsignedGt heap B.placeInit),
    -- placeInit
    blk #[movI .r15 0] (jump B.placeHead),
    -- placeHead: every slot done calls the root
    blk #[] (cmpI .r15 s.arity .unsignedGe B.callRoot B.placeSlot),
    -- placeSlot: a tagged word stays
    blk #[ld .rax (addr .rbp 0 (some .r15) .eight)] (ifNonzero .rax B.placeNext B.placeCell),
    -- placeNext
    blk #[addI .r15 1] (jump B.placeHead),
    -- placeCell: rsi := argv[i + 1], no limbs yet
    blk #[ld .rsi (addr .r12 8 (some .r15) .eight), movI .r10 0] (jump B.chunkStart),
    -- chunkStart: an empty chunk
    blk #[movI .rcx 0, movI .rdi 1, movI .rbx 0] (jump B.chunkLoop),
    -- chunkLoop: the NUL ends the chunk
    blk #[ld8 .rax (addr .rsi)] (cmpI .rax 0 .eq B.chunkEnd B.chunkDigit),
    -- chunkDigit: chunk := 10 chunk + digit, rdi := 10 rdi; 19 digits end the chunk
    blk #[subI .rax 48, lea .rcx (addr .rcx 0 (some .rcx) .four), addR .rcx .rcx, addR .rcx .rax,
        lea .rdi (addr .rdi 0 (some .rdi) .four), addR .rdi .rdi, addI .rsi 1, addI .rbx 1]
      (cmpI .rbx 19 .eq B.chunkEnd B.chunkLoop),
    -- chunkEnd: an empty chunk is the end of the numeral
    blk #[] (cmpI .rbx 0 .eq B.cls0 B.maInit),
    -- maInit: limbs := limbs · rdi + chunk, from limb 0, the chunk the first carry
    blk #[movI .rbx 0] (jump B.maLoop),
    blk #[] (cmpR .rbx .r10 .eq B.maTail B.maMul),
    -- maMul: rdx:rax := limb · rdi + carry
    blk #[ld .rax (addr .r8 24 (some .rbx) .eight), mulR .rdi] (addCarry .rax .rcx B.maCarry B.maStore),
    blk #[addI .rdx 1] (jump B.maStore),
    -- maStore: the low word is the limb, the high word the carry
    blk #[st (addr .r8 24 (some .rbx) .eight) .rax, movR .rcx .rdx, addI .rbx 1] (jump B.maLoop),
    -- maTail: a nonzero carry is a new top limb
    blk #[] (cmpI .rcx 0 .eq B.chunkStart B.maGrow),
    -- maGrow: the new limb below the limit
    blk #[lea .rax (addr .r8 32 (some .r10) .eight)] (cmpR .rax .r9 .unsignedGt heap B.maPush),
    blk #[st (addr .r8 24 (some .r10) .eight) .rcx, addI .r10 1] (jump B.chunkStart),
    -- cls0: the cell's words, 3 + limbs; the class table
    blk #[lea .rax (addr .r10 Rt.Rc.Array.arrayHeaderWords), movI .rdi (classTableAt s.arity s.data),
        movI .rcx 0]
      (jump B.clsLoop),
    -- clsLoop: no class holds the cell
    blk #[] (cmpI .rcx Rt.Rc.maxClass .eq heap B.clsTest),
    -- clsTest: class rcx + 1 holds it
    blk #[ld .rdx (addr .rdi 0 (some .rcx) .eight)] (cmpR .rdx .rax .unsignedGe B.clsFound B.clsNext),
    blk #[addI .rcx 1] (jump B.clsLoop),
    -- clsFound: the class's bytes below the limit
    blk #[lea .rdi (addr .r8 0 (some .rdx) .eight)] (cmpR .rdi .r9 .unsignedGt heap B.cellWrite),
    -- cellWrite: header, size, capacity; the slot; the bump pointer advanced and stored
    blk #[lea .rax (addr .rcx 1), shlI .rax 8, addI .rax (65536 * X86.ELFRodata.tagLimbArray),
        st (addr .r8) .rax, st (addr .r8 8) .r10, movR .rax .rdx, subI .rax Rt.Rc.Array.arrayHeaderWords,
        st (addr .r8 16) .rax, st (addr .rbp 0 (some .r15) .eight) .r8, movR .r8 .rdi, st (addr .r14 24) .r8]
      (jump B.placeNext)] ++
  renderBlocks B.render0
    { notValue := B.message .notValue, heap, write := B.write, exit := B.exit }
    L.regionStart (regionEnd L)

/-- **The cells shell** (see the module note): `X86.Exe.shell`'s blocks with the argument
store, the call after `cx_init` and the result test redirected, then `extraBlocks`. -/
def shell (s : Spec) : Shell.Program :=
  let base := (X86.Exe.shell s).blocks
  let blocks := base
    |>.set! B.parseErr (blk #[] (cmpI .rdx 1 .eq B.storeZero (B.message .numeral)))
    |>.set! B.storeArg (blk #[] (cmpI .rax 0 .signedLt B.storeZero B.storeTag))
    |>.set! B.initBack (blk #[movI .rsp s.layout.shellTop] (ifNonzero .rax B.fail B.place0))
    |>.set! B.result
      (blk #[movR .rax .rdx, movR .rcx .rdx, ins (X86.Instr.alu .and .w32 .rcx (.imm 1))]
        (cmpI .rcx 0 .eq
          (match s.result with
           | .nat => B.render0
           | .enum _ => B.message .notValue) B.tag))
  { blocks := blocks ++ extraBlocks s }

/-! ## The executable -/

/-- The frame of a cells executable: the cells shell for `input`, calling `cx_init` and then
`input.root` (the root's export on placed words), over `--exe`'s segments. -/
def frame (input : Input) : Frame where
  data := dataBytes input.arity
  code := fun data =>
    shell { arity := input.arity, result := input.result, root := input.root, layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- The results the shell renders: a `Nat`, or an enumeration of at least one and fewer than
`2 ^ 31` constructors. -/
def resultKindOk : ResultKind → Bool
  | .enum n => decide (0 < n) && decide (n < 2 ^ 31)
  | .nat => true

/-- A checked cells executable: the frame's check, the layout, arity and result checks, the
calls' return addresses inside the text's image, and the shell's text in the file as the shell
check establishes it. (Stated for any frame, so that the structure does not unfold the shell.) -/
structure CertifiedFor (f : Frame) (input : Input) where
  checked : Checked f input.object
  layoutOk : input.layout.check = true
  arityOk : input.arity ≤ 5
  resultOk : resultKindOk input.result = true
  calls : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧ c.ret < dataBase
  shell : Shell.Valid (f.code (fileBase + checked.plan.placement.dataOffset)) checked.bytes
    checked.plan.placement.shellOffset (exportAt input.object checked.plan.placement)

/-- A checked cells executable of `input`. -/
abbrev Certified (input : Input) := CertifiedFor (frame input) input

/-- Write the cells executable of `input`, check it (`writeFor`'s check and the shell check),
and refuse if any check fails. -/
def writeChecked (input : Input) : Except Error (Certified input) :=
  if hL : input.layout.check = true then
    if ha : input.arity ≤ 5 then
      if hr : resultKindOk input.result = true then
        match writeFor (frame input) input.object with
        | .error e => .error e
        | .ok c =>
          if hc : ∀ x ∈ c.plan.calls, fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ x.ret ∧
              x.ret < dataBase then
            if hs : shellOk (frame input) input.object c.plan c.bytes = true then
              .ok (CertifiedFor.mk c hL ha hr hc (Shell.check_sound hs))
            else .error .invalidExecutable
          else .error .contract
      else .error .enumeration
    else .error (.arity input.arity)
  else .error .layout

end IxCC.X86.Exe.Cells
