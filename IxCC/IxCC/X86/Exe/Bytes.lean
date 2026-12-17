import IxCC.X86.Exe.Validate
import IxCC.X86.Exe.Code
import IxCC.Rt.Layout

/-!
# The shell of a standard-input executable

`ixcc compile --exe FILE --stdin` writes the executable of a root that takes one
`ByteArray`: the whole of standard input. Like `--exe`'s shell (`Code.lean`) it
is a `Shell.Program` encoded by the compiler's own encoder and laid out by the
frame writer (`writeFor`); `writeChecked` refuses a file whose shell bytes the
independent decoder does not read back as this program (`Shell.check`). Most
of its blocks are `--exe`'s, at the same numbers (the result, the rendering,
the `write` loop, the failure dispatch and the reports); the argument parser is
replaced by a `read` loop and the cell builder below.

**What it does, in order.**
1. It confines the process: `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)`, then
   `seccomp` with the filter `filter`, which kills the process on any system
   call but `read` from file descriptor 0, `write` to 1 or 2, and `exit` (and on
   any architecture but x86-64). A refusal ends the run with status 75.
2. It requires `argc = 1` (no arguments; status 2 otherwise).
3. It reads standard input to its end into the input buffer, the last
   `inputCap` bytes of the region's segment (`Layout.inputBase`): one
   `read(0, buffer + n, inputCap − n)` after another until one returns 0. A
   failed `read` (a negative result, or one larger than the count) ends with
   status 77; an input that fills the buffer, with status 76. So at most
   `inputCap − 1` bytes are accepted.
4. It stores the stack budget at `region + 16` and calls `cx_init(region,
   heap, budget)` with `heap = region − inputCap` (`Layout.heap`): the input
   buffer lies past the heap, outside the memory the object's calls are given
   (`Layout.bytesDriverAt`), so no call can change it.
5. It builds the input value in the heap, as the runtime allocates
   (`Input.layList`): from the bump pointer and the limit `cx_init` stored in
   the context block (`region + 24`, `region + 32`), after checking that the
   bump pointer is 8-aligned, past the context block, at most the limit, the
   limit at most the heap's end, and that `24 n` bytes fit (else status 65,
   heap exhausted), it writes one immortal `List.cons` cell per byte, from the
   last byte to the first (header, the byte's tagged word `2b + 1`, the tail),
   with `List.nil` (the word 1) at the end, and stores the advanced bump
   pointer. **The representation is a stopgap**: it is the one the certified
   route gives a `ByteArray` today (erased to its `List UInt8`); a packed
   `ByteArray` cell (lane B's B3) replaces `layList` and this loop.
6. It calls the root's export with the region in `rdi` and the list's word in
   `rsi`, then checks the stack, maps a nonzero status to a report, and
   renders the result exactly as `--exe` does (`Code.lean`, steps 4 and 5).

So a run makes `prctl`, `seccomp`, `read`s from file descriptor 0, then
`write` and `exit`. `X86.Exe.Bytes.Proof` proves that every finite trace of
the process is what this note says, from the platform's three specifications
(`X86/Exe/Process/`).
-/

namespace IxCC.X86.Exe.Bytes

open IxCC.X86 IxCC.X86.Exe

/-! ## Memory -/

/-- The input buffer's size: a 32nd of the region, in whole pages (none below
128 KiB of region). The rest of the region is the heap `cx_init` is given, at
least 4 KiB for every region `Layout.check` accepts, and at least 24 bytes per
input byte (the stopgap `List UInt8` cells). -/
def inputCap (L : Layout) : Nat := L.region / 32 / 4096 * 4096

/-- The heap: the region less the input buffer. -/
def heap (L : Layout) : Nat := L.region - inputCap L

/-- The input buffer's first byte: right after the heap. -/
def inputBase (L : Layout) : Nat := L.regionStart + heap L

/-- The heap's end. -/
def heapEnd (L : Layout) : Nat := L.regionStart + heap L

/-- The driver a call whose return address is `ret` is meant to see: `--exe`'s
(`Layout.driverAt`) with the heap for the region, so the input buffer is
outside every call's mapping. -/
def bytesDriverAt (L : Layout) (textOffset ret : Nat) (init : Word → UInt8)
    (flags : ByteEval.Flags) (other : GPR → Word) : Driver :=
  { L.driverAt textOffset ret init flags other with size := UInt64.ofNat (heap L) }

/-! ## The input value -/

/-- The header of a `List.cons` cell the shell builds: two scanned fields, tag
1, immortal (`Rt.immortalHeader`: never counted, never freed). -/
def consHeader : Word := Rt.immortalHeader 2 1

/-- The word of a byte, as the certified route tags a `UInt8`: `2b + 1`. -/
def byteWord (b : UInt8) : Word := UInt64.ofNat (2 * b.toNat + 1)

/-- The word of `List.nil` (a field-less constructor, tag 0). -/
def nilWord : Word := 1

/-- Write the cells of `bs` from `addr` on, last byte first: each cell is the
header, the byte's word and the tail's word; the first cell's tail is `tail`.
Returns the bytes, the next free address and the list's word. -/
def writeCells (m : Word → UInt8) (addr tail : Word) : List UInt8 → (Word → UInt8) × Word × Word
  | [] => (m, addr, tail)
  | b :: rest =>
    let mem : Memory := ⟨m, fun _ => true, fun _ => true⟩
    let mem := ((mem.write .w64 addr consHeader).write .w64 (addr + 8) (byteWord b)).write .w64 (addr + 16) tail
    writeCells mem.bytes (addr + 24) addr rest

/-- **The input value laid out as the runtime allocates it** (step 5 of the
module note), on the bytes `m` `cx_init` left, for a driver `D` (its region and
size): the bump pointer and the limit read from the context block, the checks,
the cells of `bs` (last byte first) from the bump pointer, and the advanced bump
pointer stored back. `none` when a check fails (the shell reports heap
exhaustion). Returns the bytes the root is called on and the list's word. -/
def layList (D : Driver) (m : Word → UInt8) (bs : List UInt8) : Option ((Word → UInt8) × Word) :=
  let mem : Memory := ⟨m, fun _ => true, fun _ => true⟩
  let bump := mem.read64 (D.region + 24)
  let limit := mem.read64 (D.region + 32)
  if bump.toNat % 8 = 0 ∧ D.region.toNat + 640 ≤ bump.toNat ∧ limit.toNat ≤ D.region.toNat + D.size.toNat ∧
      bump.toNat ≤ limit.toNat ∧ 24 * bs.length ≤ limit.toNat - bump.toNat then
    let r := writeCells m bump nilWord bs.reverse
    some (((⟨r.1, fun _ => true, fun _ => true⟩ : Memory).write .w64 (D.region + 24) r.2.1).bytes, r.2.2)
  else none

/-! ## The read-only data -/

/-- The shell's messages, each with a status: `--exe`'s, with the arguments'
messages replaced by standard input's. -/
inductive Message where
  | count | readFail | heap | stack | natOverflow | trap | abi | notValue | confine | tooLarge
  deriving BEq, DecidableEq, Repr, Inhabited

/-- In the order of their blocks: `--exe`'s order, with `readFail` in place of
`numeral`, then `tooLarge`. -/
def Message.all : List Message :=
  [.count, .readFail, .heap, .stack, .natOverflow, .trap, .abi, .notValue, .confine, .tooLarge]

def Message.text : Message → String
  | .count => "ixcc: expected no arguments; the input is read from standard input\n"
  | .readFail => "ixcc: cannot read standard input\n"
  | .heap => X86.Exe.Message.text 0 .heap
  | .stack => X86.Exe.Message.text 0 .stack
  | .natOverflow => X86.Exe.Message.text 0 .natOverflow
  | .trap => X86.Exe.Message.text 0 .trap
  | .abi => X86.Exe.Message.text 0 .abi
  | .notValue => X86.Exe.Message.text 0 .notValue
  | .confine => X86.Exe.Message.text 0 .confine
  | .tooLarge => "ixcc: standard input does not fit in the input buffer\n"

def Message.status : Message → Nat
  | .count => 2
  | .readFail => 77
  | .heap => 65
  | .stack => 66
  | .natOverflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .confine => 75
  | .tooLarge => 76

/-- The seccomp filter, over `struct seccomp_data` (the system-call number at
0, the architecture at 4, the first argument at 16, its high half at 20): allow
`exit` (60), `write` (1) to file descriptor 1 or 2, and `read` (0) from file
descriptor 0; kill the process for anything else or another architecture. -/
def filter : List UInt8 :=
  bpf 0x20 0 0 4 ++                 -- 0: A := arch
  bpf 0x15 0 13 0xC000003E ++       -- 1: x86-64, else kill (15)
  bpf 0x20 0 0 0 ++                 -- 2: A := nr
  bpf 0x15 12 0 60 ++               -- 3: exit: allow (16)
  bpf 0x15 1 0 1 ++                 -- 4: write: 6
  bpf 0x15 5 9 0 ++                 -- 5: read: 11, else kill (15)
  bpf 0x20 0 0 20 ++                -- 6: A := high half of the descriptor
  bpf 0x15 0 7 0 ++                 -- 7: zero, else kill (15)
  bpf 0x20 0 0 16 ++                -- 8: A := the descriptor
  bpf 0x15 6 0 1 ++                 -- 9: 1: allow (16)
  bpf 0x15 5 4 2 ++                 -- 10: 2: allow (16), else kill (15)
  bpf 0x20 0 0 20 ++                -- 11: A := high half of the descriptor
  bpf 0x15 0 2 0 ++                 -- 12: zero, else kill (15)
  bpf 0x20 0 0 16 ++                -- 13: A := the descriptor
  bpf 0x15 1 0 0 ++                 -- 14: 0: allow (16), else kill (15)
  bpf 0x06 0 0 0x80000000 ++        -- 15: SECCOMP_RET_KILL_PROCESS
  bpf 0x06 0 0 0x7fff0000           -- 16: SECCOMP_RET_ALLOW

def filterLength : Nat := 17

/-- The read-only data at absolute address `addr` (8-aligned): the filter, its
`struct sock_fprog` (length, padding, pointer), then the messages. -/
def dataBytes (addr : Nat) : ByteArray :=
  ⟨(filter ++ le16 filterLength ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    (Message.all.flatMap fun (m : Message) => m.text.toUTF8.toList)).toArray⟩

/-- The address of the `struct sock_fprog`. -/
def fprogAddr (addr : Nat) : Nat := addr + 8 * filterLength

/-- The address and length of a message. -/
def messageAt (addr : Nat) (m : Message) : Nat × Nat :=
  let before := Message.all.takeWhile (· != m)
  (fprogAddr addr + 16 + (before.map fun (m' : Message) => m'.text.utf8ByteSize).sum, m.text.utf8ByteSize)

/-! ## The code -/

/-- What the shell is built for. -/
structure Spec where
  result : ResultKind
  /-- The root's export symbol. -/
  root : String
  layout : Layout
  /-- The absolute address of the read-only data (`dataBytes`). -/
  data : Nat
  deriving Inhabited

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movW (r : GPR) (v : Word) : Shell.Instr := ins (X86.Instr.mov .w64 r (.imm v))
private def movR (d s : GPR) : Shell.Instr := ins (X86.Instr.mov .w64 d (.reg s))
private def addr (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none) (scale : Scale := .one) : MemAddr :=
  { base := some b, index, scale, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def ld8 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w8 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w8 a s)
private def addI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def subI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def andI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .sub .w64 d (.reg s))
private def call (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))

private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) } c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s } c (UInt32.ofNat t) (UInt32.ofNat f)
/-- `test r, r` and branch if nonzero. -/
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)

end Builders

/-! Block numbers: `--exe`'s (`X86.Exe.B`) where the block is `--exe`'s. -/
namespace B
def start := 0
def seccomp := 1
def args := 2
def readHead := 3
def readSys := 4
def readGot := 5
def readAdv := 6
def readStep := 7
def callInit := 8
def initBack := 9
def callRoot := 10
def rootBack := 11
def result := 12
def tag := 13
def render := 14
def digit := 15
def output := 16
def exit := 17
def write := 18
def writeSys := 19
def writeAdv := 20
def writeRet := 21
def writeErr := 22
def build0 := 23
def build1 := 24
def build2 := 25
def build3 := 26
def build4 := 27
def build5 := 28
def loopHead := 29
def loopBody := 30
def loopNext := 31
def done := 32
def fail := 33
def fail2 := 34
def fail3 := 35
def fail4 := 36
def report := 37
/-- The message blocks, in `Message.all`'s order. -/
def message (m : Message) : Nat := 38 + (Message.all.takeWhile (· != m)).length
/-- Advance `rsi`/`rdx` after `writeAdv` verifies `rax <= rdx` (`BE-2`). -/
def writeStep := 38 + Message.all.length
end B

/-- A message block: the message's address and length, its status, then the
report. -/
private def messageBlock (s : Spec) (m : Message) : Shell.Block :=
  let (a, n) := messageAt s.data m
  { instructions := #[movI .rsi a, movI .rdx n, movI .r15 m.status]
    terminator := jump B.report }

/-- The shell (see the module note). Registers: `rbp` the 256-byte scratch area
at `L.stackTop` (the decimal output buffer at `[rbp + 40, rbp + 104)`, the
shell's own call stack above it, to `L.shellTop`), `r12` the input buffer,
`r13` the program call stack's top (`L.stackTop`), `r14` the region, `r15` the
number of bytes read (later the exit status); the cell builder uses `r8` (the
next cell), `r9` (the limit), `r10` (the header), `rcx` (the byte index) and
`rdx` (the tail). Never writes below Linux's initial `rsp`. -/
def shell (s : Spec) : Shell.Program :=
  let L := s.layout
  let blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  let body : Array Shell.Block := #[
    -- start: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
    blk #[movI .rax 157, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
      (ifNonzero .rax (B.message .confine) B.seccomp),
    -- seccomp: seccomp(SECCOMP_SET_MODE_FILTER, 0, &program)
    blk #[movI .rax 317, movI .rdi 1, movI .rsi 0, movI .rdx (fprogAddr s.data), .syscall]
      (ifNonzero .rax (B.message .confine) B.args),
    -- args: argc from Linux's initial rsp, then the shell's own stack and registers
    blk #[ld .rbx (addr .rsp), movI .rsp L.shellTop, movI .rbp L.stackTop, movI .r14 L.regionStart,
        movI .r13 L.stackTop, movI .r12 (inputBase L), movI .r15 0]
      (cmpI .rbx 1 .ne (B.message .count) B.readHead),
    -- readHead: a full buffer is too large an input
    blk #[movI .rax (inputCap L)] (cmpR .r15 .rax .unsignedGe (B.message .tooLarge) B.readSys),
    -- readSys: read(0, buffer + n, cap - n)
    blk #[movI .rax 0, movI .rdi 0, ins (X86.Instr.lea .rsi (addr .r12 0 (some .r15) .one)),
        movI .rdx (inputCap L), subR .rdx .r15, .syscall]
      (cmpI .rax 0 .signedLt (B.message .readFail) B.readGot),
    -- readGot: 0 is the end of the input
    blk #[] (cmpI .rax 0 .eq B.callInit B.readAdv),
    -- readAdv: refuse a result past the count
    blk #[] (cmpR .rax .rdx .unsignedGt (B.message .readFail) B.readStep),
    -- readStep
    blk #[addR .r15 .rax] (jump B.readHead),
    -- callInit: the budget at region + 16, then cx_init(region, heap, budget, 0, 0, 0)
    blk #[movI .rax L.budget, st (addr .r14 16) .rax, movR .rdi .r14, movI .rsi (heap L),
        movI .rdx L.budget, movI .rcx 0, movI .r8 0, movI .r9 0, movR .rsp .r13, .callExport initSymbol]
      (cmpR .rsp .r13 .ne (B.message .abi) B.initBack),
    -- initBack
    blk #[movI .rsp L.shellTop] (ifNonzero .rax B.fail B.build0),
    -- callRoot: root(region, list)
    blk #[movR .rdi .r14, movR .rsi .rdx, movI .rdx 0, movI .rcx 0, movI .r8 0, movI .r9 0,
        movI .r10 0, movI .r11 0, movI .rax 0, movR .rsp .r13, .callExport s.root]
      (cmpR .rsp .r13 .ne (B.message .abi) B.rootBack),
    -- rootBack
    blk #[movI .rsp L.shellTop] (ifNonzero .rax B.fail B.result),
    -- result: the value word must be odd
    blk #[movR .rax .rdx, movR .rcx .rdx, ins (X86.Instr.alu .and .w32 .rcx (.imm 1))]
      (cmpI .rcx 0 .eq (B.message .notValue) B.tag),
    -- tag: rax := the number or the constructor index
    blk #[ins (.op { mn := .shr, w := .w64, form := .MI } [.reg .rax, .imm 1])]
      (match s.result with
       | .nat => jump B.render
       | .enum n => cmpI .rax n .unsignedGe (B.message .notValue) B.render),
    -- render: the newline at rbp + 103
    blk #[ins (X86.Instr.lea .rsi (addr .rbp 103)), movI .r8 10, st8 (addr .rsi) .r8] (jump B.digit),
    -- digit: one decimal digit, right to left
    blk #[movI .rdx 0, movI .rcx 10, ins (.op (Op.divM .w64) [.reg .rcx]), addI .rdx 48, subI .rsi 1,
        st8 (addr .rsi) .rdx]
      (ifNonzero .rax B.digit B.output),
    -- output: '#' for a constructor, then write(1, line) and exit(0)
    blk ((match s.result with
          | .nat => #[]
          | .enum _ => #[movI .rdx 35, subI .rsi 1, st8 (addr .rsi) .rdx]) ++
        #[ins (X86.Instr.lea .rdx (addr .rbp 104)), subR .rdx .rsi, movI .rdi 1, call B.write, movI .rdi 0])
      (jump B.exit),
    -- exit(rdi); ud2 fallback if exit ever returned
    blk #[movI .rax 60, .syscall, .ud2] (jump B.exit),
    -- write(edi, rsi, rdx) until done
    blk #[] (cmpI .rdx 0 .eq B.writeRet B.writeSys),
    blk #[movI .rax 1, .syscall] (cmpI .rax 0 .signedLe B.writeErr B.writeAdv),
    -- writeAdv: refuse short-write overrun (`rax > rdx`, `BE-2`)
    blk #[] (cmpR .rax .rdx .unsignedGt B.writeErr B.writeStep),
    blk #[] .ret,
    blk #[movI .rdi writeFailed] (jump B.exit),
    -- build0: the bump pointer and the limit; the bump pointer 8-aligned
    blk #[ld .r8 (addr .r14 24), ld .r9 (addr .r14 32), movR .rax .r8, andI .rax 7]
      (cmpI .rax 0 .ne (B.message .heap) B.build1),
    -- build1: past the context block
    blk #[ins (X86.Instr.lea .rax (addr .r14 640))] (cmpR .r8 .rax .unsignedLt (B.message .heap) B.build2),
    -- build2: the limit at most the heap's end
    blk #[movI .rax (heapEnd L)] (cmpR .r9 .rax .unsignedGt (B.message .heap) B.build3),
    -- build3: the bump pointer at most the limit
    blk #[] (cmpR .r8 .r9 .unsignedGt (B.message .heap) B.build4),
    -- build4: 24 n bytes fit
    blk #[movR .rax .r9, subR .rax .r8, ins (X86.Instr.lea .rcx (addr .r15 0 (some .r15) .two)),
        addR .rcx .rcx, addR .rcx .rcx, addR .rcx .rcx]
      (cmpR .rcx .rax .unsignedGt (B.message .heap) B.build5),
    -- build5: the tail nil, the index n, the header
    blk #[movI .rdx 1, movR .rcx .r15, movW .r10 consHeader] (jump B.loopHead),
    -- loopHead
    blk #[] (cmpI .rcx 0 .eq B.done B.loopBody),
    -- loopBody: the cell of byte rcx - 1 at r8
    blk #[subI .rcx 1, ld8 .rax (addr .r12 0 (some .rcx) .one), ins (X86.Instr.lea .rax (addr .rax 1 (some .rax) .one)),
        st (addr .r8) .r10, st (addr .r8 8) .rax, st (addr .r8 16) .rdx]
      (jump B.loopNext),
    -- loopNext: the tail is this cell
    blk #[movR .rdx .r8, addI .r8 24] (jump B.loopHead),
    -- done: the advanced bump pointer
    blk #[st (addr .r14 24) .r8] (jump B.callRoot),
    -- fail: rax is the status
    blk #[] (cmpI .rax 1 .eq (B.message .heap) B.fail2),
    blk #[] (cmpI .rax 2 .eq (B.message .stack) B.fail3),
    blk #[] (cmpI .rax 3 .eq (B.message .natOverflow) B.fail4),
    blk #[] (cmpI .rax 4 .eq (B.message .trap) (B.message .abi)),
    -- report: switch to dedicated shell stack, write message to stderr, then exit with r15
    blk #[movI .rsp L.shellTop, movI .rdi 2, call B.write, movR .rdi .r15] (jump B.exit)]
  { blocks := body ++ (Message.all.map (messageBlock s)).toArray ++
      #[blk #[addR .rsi .rax, subR .rdx .rax] (jump B.write)] }

/-! ## The executable -/

/-- The frame of a standard-input executable: the shell for `input`, calling
`cx_init` and then the root, over `--exe`'s two zero-filled segments. -/
def frame (input : Input) : Frame where
  data := dataBytes
  code := fun data => shell { result := input.result, root := input.root, layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- The results the shell renders: a `Nat`, or an enumeration of at least one and
fewer than `2 ^ 31` constructors (as `--exe`'s `plan` requires). -/
def resultKindOk : ResultKind → Bool
  | .enum n => decide (0 < n) && decide (n < 2 ^ 31)
  | .nat => true

/-- A checked standard-input executable: the frame's check, the layout and
result checks, and the shell's text in the file as the shell check establishes
it (`Shell.Valid`). (Stated for any frame, so that the structure's declaration
does not unfold the shell.) -/
structure CertifiedFor (f : Frame) (input : Input) where
  checked : Checked f input.object
  layoutOk : input.layout.check = true
  resultOk : resultKindOk input.result = true
  calls : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧ c.ret < dataBase
  shell : Shell.Valid (f.code (fileBase + checked.plan.placement.dataOffset)) checked.bytes
    checked.plan.placement.shellOffset (exportAt input.object checked.plan.placement)

/-- A checked standard-input executable of `input`. -/
abbrev Certified (input : Input) := CertifiedFor (frame input) input

/-- Write the executable of `input` (its root takes one `ByteArray`; `arity`
is ignored), check it (`writeFor`'s check and the shell check), and refuse if
any fails. -/
def writeChecked (input : Input) : Except Error (Certified input) :=
  if hL : input.layout.check = true then
    if hr : resultKindOk input.result = true then
      match writeFor (frame input) input.object with
      | .error e => .error e
      | .ok c =>
        if hc : ∀ x ∈ c.plan.calls, fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ x.ret ∧
            x.ret < dataBase then
          if hs : shellOk (frame input) input.object c.plan c.bytes = true then
            .ok (CertifiedFor.mk c hL hr hc (Shell.check_sound hs))
          else .error .invalidExecutable
        else .error .contract
    else .error .enumeration
  else .error .layout

/-- Every row of the standard-input shell, its branches' flag producers included, is a portable
x86-64 (base tier) row, whatever the layout and data it is built for. -/
theorem shell_allows_base (s : Spec) : (shell s).allows .base = true := by
  simp only [shell, Shell.Program.allows, Array.toList_append, List.all_append, List.map_cons,
    List.map_nil, Message.all, List.all_cons, List.all_nil, Bool.and_eq_true, and_true, ins, movI,
    movW, movR, ld, ld8, st, st8, addI, subI, andI, addR, subR, call, cmpI, cmpR, ifNonzero, jump,
    messageBlock, Shell.allows_mov_base, Shell.allows_alu_base, Shell.termAllows_compare_base]
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | rfl
    | (split <;> first | rfl | simp only [Shell.termAllows_compare_base])

end IxCC.X86.Exe.Bytes
