import IxCC.X86.StreamRun

/-! Bytewise memory correspondence for physical return addresses. A call
adds eight differing bytes; an ordinary write clears the bytes it overwrites.
RET retains residual differences in the released slot, so stack reuse does
not rely on an incorrect equality after popping a frame. -/

namespace IxCC.X86.Stream

abbrev Holes := Word → Prop

def inRange (address : Word) (count : Nat) (candidate : Word) : Prop :=
  ∃ index < count, candidate = address + UInt64.ofNat index

def addRange (holes : Holes) (address : Word) (count : Nat) : Holes :=
  fun candidate => holes candidate ∨ inRange address count candidate

def clearRange (holes : Holes) (address : Word) (count : Nat) : Holes :=
  fun candidate => holes candidate ∧ ¬inRange address count candidate

def ReadableData (holes : Holes) (address : Word) (count : Nat) : Prop :=
  ∀ index < count, ¬holes (address + UInt64.ofNat index)

structure MemoryRelated (holes : Holes) (logical physical : Memory) : Prop where
  readable : logical.readable = physical.readable
  writable : logical.writable = physical.writable
  bytes : ∀ address, ¬holes address → logical.bytes address = physical.bytes address

theorem MemoryRelated.refl (memory : Memory) : MemoryRelated (fun _ => False) memory memory :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem MemoryRelated.read {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (width : Width) (address : Word)
    (data : ReadableData holes address width.bytes) : logical.read width address = physical.read width address :=
  Memory.readLittle_congr _ _ _ _ (fun index bound => related.bytes _ (data index bound))

theorem MemoryRelated.read? {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (width : Width) (address : Word)
    (data : ReadableData holes address width.bytes) : logical.read? width address = physical.read? width address := by
  simp only [Memory.read?, related.readable, related.read width address data]

private theorem addr_add8_add (address : Word) (i : Nat) :
    address + UInt64.ofNat (8 + i) = address + 8 + UInt64.ofNat i := by
  rw [UInt64.ofNat_add, ← UInt64.add_assoc]
  rfl

theorem MemoryRelated.read128? {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (address : Word)
    (data : ReadableData holes address 16) : logical.read128? address = physical.read128? address := by
  have d0 : ReadableData holes address 8 := fun i hi => data i (by omega)
  have d1 : ReadableData holes (address + 8) 8 := fun i hi => by
    have := data (8 + i) (by omega)
    rwa [addr_add8_add] at this
  have r0 : logical.read64 address = physical.read64 address := related.read .w64 address d0
  have r1 : logical.read64 (address + 8) = physical.read64 (address + 8) := related.read .w64 (address + 8) d1
  simp only [Memory.read128?, Memory.read128, related.readable, r0, r1]

@[simp] theorem writeLittle_readable (memory : Memory) (address value : Word) (count : Nat) :
    (memory.writeLittle address value count).readable = memory.readable := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

@[simp] theorem writeLittle_writable (memory : Memory) (address value : Word) (count : Nat) :
    (memory.writeLittle address value count).writable = memory.writable := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

theorem outside_range {address candidate : Word} {count : Nat}
    (outside : ¬inRange address count candidate) :
    ∀ index < count, candidate ≠ address + UInt64.ofNat index := by
  intro index bound equal
  exact outside ⟨index, bound, equal⟩

theorem MemoryRelated.write_same {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (address value : Word) (count : Nat)
    (bound : count ≤ 8) :
    MemoryRelated (clearRange holes address count)
      (logical.writeLittle address value count) (physical.writeLittle address value count) := by
  refine ⟨by simpa using related.readable, by simpa using related.writable, ?_⟩
  intro candidate visible
  by_cases inside : inRange address count candidate
  · obtain ⟨index, indexBound, rfl⟩ := inside
    rw [Memory.writeLittle_bytes _ _ _ bound indexBound, Memory.writeLittle_bytes _ _ _ bound indexBound]
  · have wasVisible : ¬holes candidate := fun hidden => visible ⟨hidden, inside⟩
    rw [Memory.writeLittle_bytes_outside _ _ _ _ _ (outside_range inside),
      Memory.writeLittle_bytes_outside _ _ _ _ _ (outside_range inside), related.bytes _ wasVisible]

theorem MemoryRelated.write_different {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (address logicalValue physicalValue : Word) (count : Nat) :
    MemoryRelated (addRange holes address count)
      (logical.writeLittle address logicalValue count) (physical.writeLittle address physicalValue count) := by
  refine ⟨by simpa using related.readable, by simpa using related.writable, ?_⟩
  intro candidate visible
  have wasVisible : ¬holes candidate := fun hidden => visible (Or.inl hidden)
  have outside : ¬inRange address count candidate := fun inside => visible (Or.inr inside)
  rw [Memory.writeLittle_bytes_outside _ _ _ _ _ (outside_range outside),
    Memory.writeLittle_bytes_outside _ _ _ _ _ (outside_range outside), related.bytes _ wasVisible]

def SlotMapped (program : Program) (base : Word) (memory : Memory) (frame : ReturnFrame) : Prop :=
  ∃ offset, pcOffset? program frame.continuation = some offset ∧
    memory.read64 frame.returnSlot = base + UInt64.ofNat offset

def FramesMapped (program : Program) (base : Word) (memory : Memory) (frames : List ReturnFrame) : Prop :=
  ∀ frame ∈ frames, SlotMapped program base memory frame

/-- Ordinary writes may reuse retired return slots. Active frames still
protect their concrete eight-byte return-address ranges. -/
def FramesDisjoint (frames : List ReturnFrame) (address : Word) (count : Nat) : Prop :=
  ∀ frame ∈ frames, ∀ i < 8, ∀ j < count,
    frame.returnSlot + UInt64.ofNat i ≠ address + UInt64.ofNat j

/-- `unwind` keeps a suffix of the ghost frames. -/
theorem _root_.IxCC.X86.cutAt_suffix {sp : Word} {frames rest : List ReturnFrame}
    (cut : cutAt sp frames = some rest) : rest <:+ frames := by
  cases frames with
  | nil =>
      simp only [cutAt, Option.some.injEq] at cut
      subst cut
      exact List.nil_suffix
  | cons frame frames =>
      simp only [cutAt, Option.map_eq_some_iff] at cut
      obtain ⟨index, _, rfl⟩ := cut
      exact List.drop_suffix _ _

/-- Every frame of a suffix is one of the mapped frames. -/
theorem FramesMapped.suffix {program : Program} {base : Word} {memory : Memory} {frames rest : List ReturnFrame}
    (mapped : FramesMapped program base memory frames) (suffix : rest <:+ frames) :
    FramesMapped program base memory rest :=
  fun frame member => mapped frame (suffix.subset member)

theorem FramesMapped.write {program : Program} {base : Word} {memory : Memory} {frames : List ReturnFrame}
    (mapped : FramesMapped program base memory frames) (address value : Word) (count : Nat)
    (disjoint : FramesDisjoint frames address count) :
    FramesMapped program base (memory.writeLittle address value count) frames := by
  intro frame member
  obtain ⟨offset, pc, slot⟩ := mapped frame member
  refine ⟨offset, pc, ?_⟩
  have same : (memory.writeLittle address value count).read64 frame.returnSlot = memory.read64 frame.returnSlot := by
    apply Memory.readLittle_congr
    intro i bound
    exact Memory.writeLittle_bytes_outside _ _ _ _ _ (disjoint frame member i bound)
  rw [same, slot]

theorem clearRange_16 (holes : Holes) (address : Word) :
    clearRange (clearRange holes address 8) (address + 8) 8 = clearRange holes address 16 := by
  funext candidate
  apply propext
  simp only [clearRange, inRange]
  constructor
  · rintro ⟨⟨hh, h0⟩, h1⟩
    refine ⟨hh, ?_⟩
    rintro ⟨i, hi, rfl⟩
    by_cases hlt : i < 8
    · exact h0 ⟨i, hlt, rfl⟩
    · refine h1 ⟨i - 8, by omega, ?_⟩
      rw [← addr_add8_add, show 8 + (i - 8) = i by omega]
  · rintro ⟨hh, h16⟩
    refine ⟨⟨hh, fun ⟨i, hi, heq⟩ => h16 ⟨i, by omega, heq⟩⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    refine h16 ⟨8 + i, by omega, (addr_add8_add address i).symm⟩

theorem MemoryRelated.write128_same {holes : Holes} {logical physical : Memory}
    (related : MemoryRelated holes logical physical) (address : Word) (value : Vec128) :
    MemoryRelated (clearRange holes address 16)
      (logical.write128 address value) (physical.write128 address value) := by
  rw [← clearRange_16]
  exact (related.write_same address value.lo 8 (by decide)).write_same (address + 8) value.hi 8 (by decide)

theorem FramesMapped.write128 {program : Program} {base : Word} {memory : Memory} {frames : List ReturnFrame}
    (mapped : FramesMapped program base memory frames) (address : Word) (value : Vec128)
    (disjoint : FramesDisjoint frames address 16) :
    FramesMapped program base (memory.write128 address value) frames := by
  have d0 : FramesDisjoint frames address 8 := fun f hf i hi j hj => disjoint f hf i hi j (by omega)
  have d1 : FramesDisjoint frames (address + 8) 8 := fun f hf i hi j hj => by
    have := disjoint f hf i hi (8 + j) (by omega)
    rwa [addr_add8_add] at this
  exact (mapped.write address value.lo 8 d0).write (address + 8) value.hi 8 d1

structure CoreRelated (program : Program) (base : Word) (holes : Holes) (frames : List ReturnFrame)
    (logical physical : Core) : Prop where
  registers : logical.registers = physical.registers
  xmms : logical.xmms = physical.xmms
  zmms : logical.zmms = physical.zmms
  memory : MemoryRelated holes logical.memory physical.memory
  frames : FramesMapped program base physical.memory frames

theorem CoreRelated.readReg {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical) (register : GPR) :
    logical.readReg register = physical.readReg register := congrFun related.registers register

theorem CoreRelated.readXmm {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical) (register : XMM) :
    logical.readXmm register = physical.readXmm register := congrFun related.xmms register

theorem CoreRelated.address {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical) (address : MemAddr) :
    address.eval logical = address.eval physical := by
  simp [MemAddr.eval, related.readReg]

theorem CoreRelated.setReg {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (register : GPR) (value : Word) :
    CoreRelated program base holes frames (logical.setReg register value) (physical.setReg register value) :=
  ⟨congrArg (fun registers => registers.set register value) related.registers, related.xmms, related.zmms, related.memory, related.frames⟩

theorem CoreRelated.setXmm {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (register : XMM) (value : Vec128) :
    CoreRelated program base holes frames (logical.setXmm register value) (physical.setXmm register value) :=
  ⟨related.registers, congrArg (fun xmms => xmms.set register value) related.xmms, related.zmms, related.memory, related.frames⟩

theorem CoreRelated.writeReg {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (width : Width) (register : GPR) (value : Word) :
    CoreRelated program base holes frames (logical.writeReg width register value) (physical.writeReg width register value) := by
  cases width <;> simp only [Core.writeReg, related.readReg] <;> exact related.setReg _ _

/-- Implicit register writes keep cores related: they touch no memory. -/
theorem CoreRelated.implicits {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (implicits : List Implicit) (results : List Word) :
    CoreRelated program base holes frames (writeImplicits logical implicits results)
      (writeImplicits physical implicits results) := by
  induction implicits generalizing logical physical results with
  | nil => simpa using related
  | cons implicit implicits ih =>
      simp only [writeImplicits]
      split
      · exact ih (related.writeReg _ _ _) _
      · exact ih related _

theorem CoreRelated.write {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (address value : Word) (count : Nat) (bound : count ≤ 8) (disjoint : FramesDisjoint frames address count) :
    CoreRelated program base (clearRange holes address count) frames
      { logical with memory := logical.memory.writeLittle address value count }
      { physical with memory := physical.memory.writeLittle address value count } :=
  ⟨related.registers, related.xmms, related.zmms, related.memory.write_same address value count bound,
    related.frames.write address value count disjoint⟩

theorem CoreRelated.write128 {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (address : Word) (value : Vec128) (disjoint : FramesDisjoint frames address 16) :
    CoreRelated program base (clearRange holes address 16) frames
      { logical with memory := logical.memory.write128 address value }
      { physical with memory := physical.memory.write128 address value } :=
  ⟨related.registers, related.xmms, related.zmms, related.memory.write128_same address value,
    related.frames.write128 address value disjoint⟩

end IxCC.X86.Stream
