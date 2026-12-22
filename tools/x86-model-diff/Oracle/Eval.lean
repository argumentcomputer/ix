import X86.Decode.Decoder
import X86.Encode.Encoder
import X86.Insn.Instr

/-! # Deterministic Single-Instruction Runner for Vendored `x86-model`

Provides a minimal 64-bit user-mode `CpuModel`, `Dialect`, flat identity-mapped
memory state, and deterministic `Prog`/`Sem` runner over `X86.Instr.exec`.

Two-pass undefined-value detection:
- Answering `Choice.free _` with `true` makes `Sem.undefine` draw fresh bits via
  `Req.any`. Running with `anyFill = false` (`0`) vs `anyFill = true` (`bound`)
  distinguishes architecturally defined flags (`some b`) from undefined flags
  (`none`) without hardcoding per-instruction flag tables.
- Non-`free` vendor/erratum choices answer `false` (strict baseline behavior),
  and any `Exit.stuck` or `Exit.raise` is returned explicitly. -/

namespace X86ModelDiff

open X86

/-- Baseline 64-bit CPU model enabling all ISA features covered by `IxCC.X86.Op.rows`
(`base`, `sse2`, `ssse3`, `sse42`, `popcnt`, `aes`, `pclmulqdq`, `lzcnt`/`abm`,
`bmi1`, `bmi2`, `adx`, `avx`, `avx2`). -/
def oracleCpu : CpuModel :=
  let enabled : List Feature := [
    .fpu, .tsc, .msr, .pae, .cmov, .fxsave, .sse, .sse2, .sse3, .ssse3,
    .sse41, .sse42, .popcnt, .aes, .pclmulqdq, .xsave, .osxsave, .avx,
    .bmi1, .bmi2, .avx2, .adx, .lzcnt, .syscall, .nx, .longMode
  ]
  { vendor := .intel
    cpuid := fun leaf subleaf =>
      let setBit (r : CpuidResult) (f : Feature) : CpuidResult :=
        if f.leaf == leaf && f.subleaf == subleaf then
          match f.reg with
          | .eax => { r with eax := r.eax.setBit f.bit true }
          | .ebx => { r with ebx := r.ebx.setBit f.bit true }
          | .ecx => { r with ecx := r.ecx.setBit f.bit true }
          | .edx => { r with edx := r.edx.setBit f.bit true }
        else r
      enabled.foldl setBit ⟨0#32, 0#32, 0#32, 0#32⟩
    result := fun _ w _ => 0#w
    lacksMsr := fun _ => false
    features := fun f => enabled.contains f
    vmx := .absent }

def oracleDialect : X86.Decode.Dialect :=
  { cpu := oracleCpu
    mode := .long64
    apxEnabled := false
    allSegments := false }

def initialRegs (rip : Bits 64) (rsp : Bits 64) (flags : Flags)
    (gprs : List (Gpr × Bits 64)) (vecs : List (VReg × Bits 128)) : Regs :=
  let gprTable : Table Gpr (Bits 64) :=
    gprs.foldl (fun t p => t.set p.1 p.2) (Table.const 0#64)
  let gprTable := gprTable.set .rsp rsp
  let vecTable : Table VReg (Bits 512) :=
    vecs.foldl (fun t p => t.set p.1 (Bits.zext 512 p.2)) (Table.const 0#512)
  let userCs := Selector.mk 6#13 false ring3
  let userDs := Selector.mk 5#13 false ring3
  let cr0 : Cr0 := { Cr0.ofBits 0#64 with pe := true, mp := true, ne := true, pg := true }
  let cr4 : Cr4 := { Cr4.ofBits 0#64 with pae := true, osfxsr := true, osxmmexcpt := true, osxsave := true }
  let efer : Efer := { Efer.initial with sce := true, lme := true, lma := true, nxe := true }
  let xcr0 : Xcr0 := {
    x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false,
    opmask := false, zmmHi256 := false, hi16Zmm := false, pkru := false,
    tilecfg := false, tiledata := false, apx := false
  }
  let sysFlags : SystemFlags := SystemFlags.ofBits 0x202#64
  { user := {
      gpr := gprTable
      rip := rip
      flags := flags
      systemFlags := sysFlags
      es := Segment.flatData userDs ring3
      cs := Segment.flatCode64 userCs ring3
      ss := Segment.flatData userDs ring3
      ds := Segment.flatData userDs ring3
      fs := Segment.null ring3
      gs := Segment.null ring3
      vec := vecTable
      mask := Table.const 0#64
      x87 := X87.initial
      mxcsr := Mxcsr.initial
      tiles := Tiles.initial
      pkru := 0#32
      ssp := 0#64 }
    system := {
      ldtr := SystemSegment.empty (.null ring0)
      tr := { SystemSegment.empty (.null ring0) with size := .b32 }
      gdtr := ⟨0#64, 0#16⟩
      idtr := ⟨0#64, 0#16⟩
      cpl := ring3
      cr0 := cr0
      cr2 := 0#64
      cr3 := Cr3.ofBits 0#64
      cr4 := cr4
      cr8 := 0#4
      xcr0 := xcr0
      xss := 0#64
      xfd := 0#64
      xfdErr := 0#64
      efer := efer
      debug := Debug.initial
      star := Star.ofBits 0#64
      lstar := 0#64
      cstar := 0#64
      fmask := 0#64
      kernelGsBase := 0#64
      sysenter := { cs := .null ring0, rsp := 0#64, rip := 0#64, spare := 0#16 }
      tscAux := 0#32
      tscAdjust := 0#64
      pat := 0#64
      pkrs := 0#32
      pasid := 0#64
      userMsrCtl := 0#64
      cet := Cet.initial
      fred := Fred.initial
      uintr := Uintr.initial
      virt := Virt.initial }
    hidden := HiddenRegs.initial }

/-- Decode bytes with `X86.decode` (strict first, then accepting `mayReject` /
`reserved` branches). Returns `(instr, length, lenientNotes)`. -/
def decodeBytes (bs : List Byte) : Option (Instr × Nat × List String) :=
  let rec go (notes : List String) (consumed : Nat) : Decode.Parser Instr → List Byte → Option (Instr × Nat × List String)
    | .ret i, _ => some (i, consumed, notes)
    | .next k, b :: rest => go notes (consumed + 1) (k b) rest
    | .mayReject _ p, rest => go ("mayReject" :: notes) consumed p rest
    | .reserved _ p, rest => go ("reserved" :: notes) consumed p rest
    | _, _ => none
  go [] 0 (X86.decode oracleDialect) bs

/-- Decode strictly, rejecting `mayReject`/`reserved`/unmodelled/length mismatch. -/
def decodeExact (bs : List Byte) : Except String Instr :=
  let rec go : Decode.Parser Instr → List Byte → Except String Instr
    | .ret i, [] => .ok i
    | .ret _, rest => .error s!"trailing {rest.length} byte(s)"
    | .next k, b :: rest => go (k b) rest
    | .next _, [] => .error "truncated"
    | .invalid, _ => .error "invalid (#UD)"
    | .tooLong, _ => .error "tooLong (#GP)"
    | .unmodelled, _ => .error "unmodelled"
    | .mayReject _ _, _ => .error "mayReject"
    | .reserved _ _, _ => .error "reserved"
  go (X86.decode oracleDialect) bs

structure FlatMem where
  bytes : Table PAddr Byte := Table.const 0#8
  writes : List (PAddr × Byte) := []

def FlatMem.ofBytes (entries : List (PAddr × Byte)) : FlatMem :=
  { bytes := entries.foldl (fun t p => t.set p.1 p.2) (Table.const 0#8) }

def FlatMem.readLoc (m : FlatMem) (loc : Loc) : Bits (8 * loc.length) :=
  Contents.read m.bytes (8 * loc.length) loc

def FlatMem.writeBytes (m : FlatMem) (bs : Bytes) : FlatMem :=
  { bytes := Contents.write m.bytes bs, writes := m.writes ++ bs }

inductive OracleOutcome where
  | ok (regs : Regs) (mem : FlatMem) (notes : List String)
  | fault (name : String)
  | stuck (reason : String)

private def exceptionName : Exception → String
  | .divideError => "#DE"
  | .debug _ => "#DB"
  | .boundRange => "#BR"
  | .invalidOpcode => "#UD"
  | .deviceNotAvailable => "#NM"
  | .xfd _ => "#NM(xfd)"
  | .doubleFault => "#DF"
  | .invalidTss _ => "#TS"
  | .segmentNotPresent _ => "#NP"
  | .stackFault _ => "#SS"
  | .generalProtection _ => "#GP"
  | .pageFault _ _ _ => "#PF"
  | .x87Error => "#MF"
  | .alignmentCheck _ => "#AC"
  | .simdError => "#XM"
  | .virtualization => "#VE"
  | .controlProtection _ => "#CP"

def OracleOutcome.describe : OracleOutcome → String
  | .ok _ _ _ => "ok"
  | .fault e => s!"fault({e})"
  | .stuck s => s!"stuck({s})"

/-- Interpret a `Prog` deterministically against `FlatMem`.
`anyFill = false` picks `0` for `Req.any`; `anyFill = true` picks `bound`. -/
def runProg {α : Type} (anyFill : Bool) (mem : FlatMem) (fuel : Nat) (p : Prog α) :
    Except String (α × FlatMem × List String) :=
  let rec go (m : FlatMem) (notes : List String) : Nat → Prog α → Except String (α × FlatMem × List String)
    | 0, _ => .error "out-of-fuel"
    | _ + 1, .ret a => .ok (a, m, notes)
    | _, .exit (.raise e) => .error s!"FAULT:{exceptionName e}"
    | _, .exit (.stuck .instruction) => .error "STUCK:instruction"
    | _, .exit (.stuck .memory) => .error "STUCK:memory"
    | _, .exit (.stuck .system) => .error "STUCK:system"
    | _, .exit (.stuck .staleCode) => .error "STUCK:staleCode"
    | _, .exit (.stuck .controlBlock) => .error "STUCK:controlBlock"
    | _, .exit (.stop _) => .error "STUCK:stop"
    | _, .exit .resume => .error "STUCK:resume"
    | fuel + 1, .ask (.any bound) k =>
      go m notes fuel (k (if anyFill then bound else 0))
    | fuel + 1, .ask (.choice (.free _)) k =>
      go m ("free" :: notes) fuel (k true)
    | fuel + 1, .ask (.choice _) k =>
      go m notes fuel (k false)
    | fuel + 1, .ask (.translate la _) k =>
      go m notes fuel (k (.ok la.toNat))
    | fuel + 1, .ask (.translatePhysical a _) k =>
      go m notes fuel (k (.ok a))
    | fuel + 1, .ask (.load loc) k =>
      go m notes fuel (k (m.readLoc loc))
    | fuel + 1, .ask (.store _ bs) k =>
      go (m.writeBytes bs) notes fuel (k ())
    | fuel + 1, .ask (.rmw _ loc f) k =>
      let old := m.readLoc loc
      let next := f old
      go (m.writeBytes (loc.place next)) notes fuel (k old)
    | fuel + 1, .ask (.fence _) k =>
      go m notes fuel (k ())
    | fuel + 1, .ask (.persist _) k =>
      go m notes fuel (k ())
    | fuel + 1, .ask (.fetch loc) k =>
      go m notes fuel (k (some (loc.map m.bytes.get)))
    | _, .ask _ _ => .error "STUCK:unsupported-req"
  go mem [] fuel p

/-- Run one decoded `X86.Instr` directly via `Instr.exec` with `rip` already
advanced to `nextRip` (matching x86 instruction execution where RIP points to
the following instruction for control/RIP-relative effects). -/
def execInstr (instr : Instr) (startRegs : Regs) (nextRip : Bits 64) (mem : FlatMem)
    (anyFill : Bool) : OracleOutcome :=
  let r := { startRegs with rip := nextRip }
  let prog := Sem.run instr.dispatch oracleCpu r
  match runProg anyFill mem 256 prog with
  | .ok (r', m', notes) => .ok r' m' notes
  | .error s =>
    if s.startsWith "FAULT:" then .fault (s.drop 6).toString
    else .stuck s

structure OptFlags where
  cf : Option Bool
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
  deriving BEq, DecidableEq, Repr

/-- Merge two deterministic runs (`anyFill = false` and `anyFill = true`) to
recover `Option Bool` for each of the four flags modelled by `IxCC`. -/
def mergeFlags (f0 f1 : Flags) : OptFlags :=
  { cf := if f0.cf == f1.cf then some f0.cf else none
    zf := if f0.zf == f1.zf then some f0.zf else none
    sf := if f0.sf == f1.sf then some f0.sf else none
    of := if f0.of == f1.of then some f0.of else none }

end X86ModelDiff
