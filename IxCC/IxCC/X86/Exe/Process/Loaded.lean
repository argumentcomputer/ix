import IxCC.X86.Exe.Validate
import IxCC.X86.ELFRodata

/-!
# The loader's post-state (a specification)

One of the three hypotheses of the shell theorem (with `Process.Syscall` and
`Process.Step`): the state in which the kernel starts an executable
`X86.Exe.writeFor` wrote, with arguments `args`. It transcribes:

- **the ELF loader** (System V gABI, chapter 5, "Program Loading"; Linux
  `fs/binfmt_elf.c`, `load_elf_binary`): each `PT_LOAD` mapped at its virtual
  address with the file's bytes at its offset, so the file's first segment
  (offset 0, address `fileBase`) holds the whole file; control enters at
  `e_entry`, which the checked header gives as the shell's first byte;
- **the initial stack** (System V x86-64 psABI, §3.4.1 "Initial Stack and
  Register State", Figure 3.9; Linux `create_elf_tables`): `argc` at `rsp`,
  then `argv[0]` to `argv[argc − 1]` and a null pointer, `argv[i]` for
  `i ≥ 1` pointing at the bytes of the `i`-th argument and a NUL. The block
  lies outside the frame's zero-filled segments, since the kernel's mappings
  do not overlap.

**Not assumed**: any permission (a fault only ends a trace), the zero fill of
the zero-filled segments, the other registers, the flags, `argv[0]`'s bytes,
`envp` and the auxiliary vector. The shell reads nothing but the argument
block that it has not written itself.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Process

/-- Argument bytes a C string can carry: each byte of each argument is
nonzero. -/
def ArgsOk (args : List (List Nat)) : Prop := ∀ a ∈ args, ∀ b ∈ a, 0 < b ∧ b < 256

/-- **The initial stack** at `sp` (System V x86-64 psABI §3.4.1, Figure 3.9):
`argc`, then `argv[0]` … `argv[argc − 1]` and a null pointer; for `i ≥ 1`,
`argv[i]` points at the bytes of `args[i − 1]` and a NUL (`argc = 0` is the
empty block). Every word of it and every byte of the arguments lies where
`apart` says. -/
def ArgBlock (m : Memory) (sp : Word) (args : List (List Nat)) (apart : Word → Prop) : Prop :=
  ∃ argc : Nat, argc < 2 ^ 61 ∧
    m.read64 sp = UInt64.ofNat argc ∧
    ((argc = 0 ∧ args = []) ∨ argc = args.length + 1) ∧
    m.read64 (sp + UInt64.ofNat (8 * (argc + 1))) = 0 ∧
    (∀ i a, args[i]? = some a →
      m.read64 (sp + UInt64.ofNat (8 * (i + 2))) ≠ 0 ∧
      (∀ j < a.length, m.bytes (m.read64 (sp + UInt64.ofNat (8 * (i + 2))) + UInt64.ofNat j) = UInt8.ofNat a[j]!) ∧
      m.bytes (m.read64 (sp + UInt64.ofNat (8 * (i + 2))) + UInt64.ofNat a.length) = 0) ∧
    (∀ i ≤ argc + 1, ∀ b < 8, apart (sp + UInt64.ofNat (8 * i + b))) ∧
    (∀ i a, args[i]? = some a → ∀ j ≤ a.length,
      apart (m.read64 (sp + UInt64.ofNat (8 * (i + 2))) + UInt64.ofNat j))

/-- A canonical Linux x86-64 user-space virtual address (`< 2^47`, `BE-7`). -/
def CanonicalUser (a : Word) : Prop := a.toNat < 2 ^ 47

theorem ArgBlock.mono {m : Memory} {sp : Word} {args : List (List Nat)} {p q : Word → Prop}
    (h : ∀ a, p a → q a) (hab : ArgBlock m sp args p) : ArgBlock m sp args q := by
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  exact ⟨argc, h1, h2, h3, h4, h5, fun i hi b hb => h _ (h6 i hi b hb),
    fun i a ha j hj => h _ (h7 i a ha j hj)⟩

/-- Outside the zero-filled segments `segments` (each `(address, size)`). -/
def OutsideSegments (segments : List (Nat × Nat)) (a : Word) : Prop :=
  ∀ seg ∈ segments, a.toNat < seg.1 ∨ seg.1 + seg.2 ≤ a.toNat

/-- **The loader's post-state** for an executable `c` of frame `f`, run with
arguments `args` (see the module note): `rip` the entry (the shell's first
byte, `e_entry`), the file's bytes at `fileBase`, and the argument block at
`rsp`, at canonical user-space addresses (`< 2^47`) outside the frame's
zero-filled segments (`BE-7`). Nothing is assumed of permissions, other
registers, the flags or the zero fill. -/
def Loaded {f : Frame} {object : ByteArray} (c : Checked f object) (args : List (List Nat))
    (s : ByteEval.State) : Prop :=
  s.rip = UInt64.ofNat (fileBase + c.plan.placement.shellOffset) ∧
  (∀ i < c.bytes.size, s.core.memory.bytes (UInt64.ofNat (fileBase + i)) = c.bytes[i]!) ∧
  ArgBlock s.core.memory (s.core.readReg .rsp) args
    (fun a => OutsideSegments f.segments a ∧ CanonicalUser a)

/-- **The `.rodata` `PT_LOAD` mapping** (Linux `fs/binfmt_elf.c`, `PF_R` strictly read-only,
non-writable and non-executable): whenever `object` carries a non-empty `.rodata` section,
the ELF loader maps `[p.rodataOffset, p.rodataOffset + p.rodataSize)` of the executable file
at `rodataBase` (`0x08000000`) with `readable = true` and `writable = false`. -/
def LoadedRodata {f : Frame} {object : ByteArray} (c : Checked f object) (m : Memory) : Prop :=
  ∀ ro : ByteArray, ELFRead.rodata? object = some ro → 0 < ro.size →
    ∀ i (_hi : i < c.plan.placement.rodataSize),
      m.bytes (UInt64.ofNat (rodataBase + i)) = c.bytes[c.plan.placement.rodataOffset + i]! ∧
      m.readable (UInt64.ofNat (rodataBase + i)) = true ∧
      m.writable (UInt64.ofNat (rodataBase + i)) = false

/-- Loader post-state carrying both the executable image / argument block (`Loaded`) and the
strictly read-only `.rodata` `PT_LOAD` mapping (`LoadedRodata`). -/
def LoadedWithRodata {f : Frame} {object : ByteArray} (c : Checked f object)
    (args : List (List Nat)) (s : ByteEval.State) : Prop :=
  Loaded c args s ∧ LoadedRodata c s.core.memory

private theorem alignUp_ge (v a : Nat) (ha : 0 < a) : v ≤ alignUp v a := by
  unfold alignUp
  have h1 := Nat.div_add_mod (v + a - 1) a
  have h2 := Nat.mod_lt (v + a - 1) ha
  have h3 : (v + a - 1) / a * a = a * ((v + a - 1) / a) := Nat.mul_comm _ _
  omega

/-- Helper: from `ELFRead.slice bytes off n = some ro`, extract `off + n ≤ bytes.size`,
`ro.size = n`, and bytewise equality `bytes[off + i]! = ro[i]`. -/
private theorem slice_rodata_eq {bytes ro : ByteArray} {off n : Nat}
    (h : ELFRead.slice bytes off n = some ro) :
    off + n ≤ bytes.size ∧ ro.size = n ∧
    ∀ i (hi : i < ro.size), bytes[off + i]! = ro[i]'hi := by
  unfold ELFRead.slice at h
  split at h
  · rename_i hle
    cases h
    have hsz : (bytes.extract off (off + n)).size = n := by
      show (bytes.extract off (off + n)).data.size = n
      rw [ByteArray.data_extract, Array.size_extract]
      change off + n ≤ bytes.data.size at hle
      omega
    refine ⟨hle, hsz, fun i hi => ?_⟩
    have hi' : i < n := hsz ▸ hi
    have hlt : off + i < bytes.size := by omega
    rw [getElem!_pos bytes (off + i) hlt]
    exact (ByteArray.getElem_extract (by omega)).symm
  · cases h

/-- **Proved `.rodata` bridge to `X86.ELFRodata.RodataMapped`**:
for any checked standalone executable `c` whose object carries a non-empty `.rodata` section
`ro`, `LoadedRodata c m` establishes `X86.ELFRodata.RodataMapped (UInt64.ofNat rodataBase) ro m`,
discharging the exact read-only memory invariant required by `Rt/Rc/Array/Invariant.lean`,
`Rt/Proof/ArrayWire.lean`, and `Rt/BigNat/LowerBigProof.lean`. -/
theorem LoadedRodata.rodataMapped {f : Frame} {object : ByteArray}
    (c : Checked f object) {m : Memory} (hro : LoadedRodata c m)
    {ro : ByteArray} (hobj : ELFRead.rodata? object = some ro) (hpos : 0 < ro.size) :
    X86.ELFRodata.RodataMapped (UInt64.ofNat rodataBase) ro m := by
  obtain ⟨_, _, _, hf⟩ := c.valid
  unfold ELFRead.rodata? at hobj
  cases hp : ELFRead.parse object with
  | none => simp [hp] at hobj
  | some parsed =>
    rw [hp] at hobj
    have hrv := hf.rodata parsed hp
    have hroEq : parsed.rodata = some ro := hobj
    rw [hroEq] at hrv
    have hne : ro.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte] at hrv
    obtain ⟨_, _, _, _, hdb, _, hslice⟩ := hrv
    obtain ⟨_, hroSz, hbytes⟩ := slice_rodata_eq hslice
    have hrb_nat : (UInt64.ofNat rodataBase).toNat = rodataBase := by decide
    have hdb_val : dataBase = 0x10000000 := rfl
    have hle_al : ro.size ≤ alignUp ro.size 0x1000 := alignUp_ge ro.size 0x1000 (by decide)
    have hfit : (UInt64.ofNat rodataBase).toNat + ro.size < 2 ^ 63 := by
      rw [hrb_nat]; omega
    have haddr : ∀ i, i < ro.size → UInt64.ofNat rodataBase + UInt64.ofNat i = UInt64.ofNat (rodataBase + i) := by
      intro i hi
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change ((UInt64.ofNat rodataBase + UInt64.ofNat i).toNat) = (UInt64.ofNat (rodataBase + i)).toNat
      have h1 : (UInt64.ofNat rodataBase + UInt64.ofNat i).toNat = (UInt64.ofNat rodataBase).toNat + i :=
        X86.ELFRodata.rodataAddr_toNat hfit hi
      rw [h1, hrb_nat, UInt64.toNat_ofNat_of_lt' (by show rodataBase + i < 18446744073709551616; omega)]
    refine ⟨by decide, by rw [hrb_nat]; exact rodataBase_aligned_8, hfit, ?_, ?_, ?_⟩
    · intro i hi
      have hmi := hro ro (by unfold ELFRead.rodata?; rw [hp]; exact hroEq) hpos i (hroSz ▸ hi)
      rw [haddr i hi, hmi.1, hbytes i hi]
    · intro i hi
      have hmi := hro ro (by unfold ELFRead.rodata?; rw [hp]; exact hroEq) hpos i (hroSz ▸ hi)
      rw [haddr i hi]
      exact hmi.2.1
    · intro i hi
      have hmi := hro ro (by unfold ELFRead.rodata?; rw [hp]; exact hroEq) hpos i (hroSz ▸ hi)
      rw [haddr i hi]
      exact hmi.2.2

/-- **Disjointness of `.rodata` from `PT_LOAD[0]` (`fileBase`) and RW segments (`≥ dataBase`)**:
for any checked executable with non-empty `.rodata`, the RX image ends at or below `rodataBase`,
and the `.rodata` mapping ends at or below `dataBase`. -/
theorem rodata_disjoint_bounds {f : Frame} {object : ByteArray} (c : Checked f object)
    {ro : ByteArray} (hobj : ELFRead.rodata? object = some ro) (hpos : 0 < ro.size) :
    fileBase + c.bytes.size ≤ rodataBase ∧ rodataBase + alignUp ro.size 0x1000 ≤ dataBase := by
  obtain ⟨_, _, _, hf⟩ := c.valid
  unfold ELFRead.rodata? at hobj
  cases hp : ELFRead.parse object with
  | none => simp [hp] at hobj
  | some parsed =>
    rw [hp] at hobj
    have hrv := hf.rodata parsed hp
    have hroEq : parsed.rodata = some ro := hobj
    rw [hroEq] at hrv
    have hne : ro.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte] at hrv
    exact ⟨hf.size ▸ hrv.2.2.2.1, hrv.2.2.2.2.1⟩

/-- **Non-vacuity of `LoadedRodata`**: mapping an object's `.rodata` via `X86.ELFRodata.mapRodata`
at `rodataBase` always satisfies `LoadedRodata c`. -/
theorem LoadedRodata.of_mapRodata {f : Frame} {object : ByteArray} (c : Checked f object)
    (baseMem : Memory) {ro : ByteArray} (hobj : ELFRead.rodata? object = some ro) :
    LoadedRodata c (X86.ELFRodata.mapRodata baseMem (UInt64.ofNat rodataBase) ro) := by
  intro ro' hobj' hpos i hi
  rw [hobj] at hobj'
  cases hobj'
  obtain ⟨_, _, _, hf⟩ := c.valid
  unfold ELFRead.rodata? at hobj
  cases hp : ELFRead.parse object with
  | none => simp [hp] at hobj
  | some parsed =>
    rw [hp] at hobj
    have hrv := hf.rodata parsed hp
    have hroEq : parsed.rodata = some ro := hobj
    rw [hroEq] at hrv
    have hne : ro.size ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne, ↓reduceIte] at hrv
    obtain ⟨_, _, _, _, hdb, _, hslice⟩ := hrv
    obtain ⟨_, hroSz, hbytes⟩ := slice_rodata_eq hslice
    have hrb_nat : (UInt64.ofNat rodataBase).toNat = rodataBase := by decide
    have hdb_val : dataBase = 0x10000000 := rfl
    have hle_al : ro.size ≤ alignUp ro.size 0x1000 := alignUp_ge ro.size 0x1000 (by decide)
    have hfit : (UInt64.ofNat rodataBase).toNat + ro.size < 2 ^ 63 := by
      rw [hrb_nat]; omega
    have hm := X86.ELFRodata.mapRodata_mapped baseMem (rodataBase := UInt64.ofNat rodataBase)
      (rodata := ro) (by decide) (by rw [hrb_nat]; exact rodataBase_aligned_8) hfit
    have hi' : i < ro.size := hroSz.symm ▸ hi
    have haddr : UInt64.ofNat rodataBase + UInt64.ofNat i = UInt64.ofNat (rodataBase + i) := by
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (UInt64.ofNat rodataBase + UInt64.ofNat i).toNat = (UInt64.ofNat (rodataBase + i)).toNat
      have h1 := X86.ELFRodata.rodataAddr_toNat hfit hi'
      rw [h1, hrb_nat, UInt64.toNat_ofNat_of_lt' (by show rodataBase + i < 18446744073709551616; omega)]
    rw [← haddr, hm.bytes_eq i hi', hbytes i hi']
    exact ⟨rfl, hm.readable i hi', hm.readonly i hi'⟩

end IxCC.X86.Exe.Process
