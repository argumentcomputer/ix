import IxCC.Bootstrap.ByteCarrier
import IxCC.Bootstrap.B0Elf
import IxCC.Bootstrap.MiniLir
import IxCC.Bootstrap.A1Compiler
import IxCC.X86.Exe.Read

/-!
# Kernel-Only Bootstrap Ladder 3 Capstone (`IxCC.Bootstrap.Capstone`)

Connects all five pillars of the Kernel-Only Bootstrap Ladder 3 with **ZERO
`native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `sorry`**,
and standard axioms strictly `⊆ [propext, Classical.choice, Quot.sound]` (with
`IxCC.Bootstrap.a1_elf_eq` and `IxCC.Bootstrap.a1_elf_checked_eq` strictly `∅`!):

1. **Pure Kernel `Eq.refl` Rung-1 Emission (`∅` axioms):**
   `B0Elf.emitStaticElf A1Compiler.a1Prog = A1Compiler.a1ElfBytes` and
   `B0Elf.emitStaticElfChecked A1Compiler.a1Prog = some A1Compiler.a1ElfBytes`.
2. **Independent Static W^X Zero-Libc ELF64 Parsing (`IxCC.X86.Exe.Read.parse`):**
   Universal theorem `parse_b0_static_elf` proving that **every** ELF64 emitted by
   `B0Elf` (`A₁`) or `MiniLir.compileRef` (Stage-2 `fib.elf`, `hash_mix.elf`,
   `sum_loop.elf`, …) parses under the independent reader `IxCC.X86.Exe.Read.parse`
   as `ET_EXEC` (`2`), `EM_X86_64` (`62`), `e_entry = 0x4000E8`, `3` program headers,
   `0` `PT_INTERP`, `0` `PT_DYNAMIC`, and W^X (`∀ ph ∈ view.programs, ph.flags ≠ 7`).
3. **Byte-Exact Instruction Soundness (`B₀` ↔ `IxCC.X86.Encode`):**
   Every non-label/syscall/ud2 `MicroInstr` emitted by Peano-free `B0Elf` agrees
   byte-for-byte with `IxCC.X86.Encode.encodeList` and matches `B0Elf.instrLen`.
4. **`MiniLir` Wire Codec & Operational Semantics Soundness:**
   Lossless 16-byte binary wire roundtrip (`MiniLir.Program.decodeWire_encodeWire`)
   and fuel monotonicity (`MiniLir.eval_fuel_mono`), plus well-formedness proofs for
   `fibProgram`, `hashMixProgram`, and `sumLoopProgram`.
5. **Unified Capstone (`bootstrap_ladder3_capstone`):**
   Single top-level theorem combining all guarantees.
-/

namespace IxCC.Bootstrap

open IxCC.X86
open IxCC.X86.ELFRead
open IxCC.X86.Exe

/-! ## Independent Reader (`IxCC.X86.Exe.Read.parse`) Lemmas for B₀ & Stage-2 Static ELF64 -/

/-- Exact 64-byte static ELF64 header byte list shared by `B0Elf` (`A₁`) and `MiniLir.compileRef`. -/
def staticElfHeaderBytes : List UInt8 := B0Elf.elfHeader.toByteList.toListUInt8

/-- Exact 168-byte static W^X program header byte list (`PT_LOAD RX`, `PT_LOAD RW BSS`,
`PT_GNU_STACK RW`) parameterized by `fileSz : Word32`. -/
def staticProgramHeaderBytes (fileSz : Word32) : List UInt8 :=
  (B0Elf.programHeaders fileSz).toByteList.toListUInt8

private theorem byteArray_getElem?_eq_list (l : List UInt8) (i : Nat) :
    (ByteArray.mk l.toArray)[i]? = l[i]? := by
  by_cases hi : i < l.length
  · have hba : i < (ByteArray.mk l.toArray).size := by
      change i < l.toArray.size; simp [hi]
    simp only [getElem?_pos, hba, hi]
    rfl
  · have hba : ¬(i < (ByteArray.mk l.toArray).size) := by
      change ¬(i < l.toArray.size); simp [hi]
    rw [getElem?_neg (ByteArray.mk l.toArray) i hba, getElem?_neg l i hi]

private def naturalList (l : List UInt8) (off : Nat) : Nat → Option Nat
  | 0 => some 0
  | k + 1 => do
      let lower ← naturalList l off k
      let byte ← l[off + k]?
      return lower + byte.toNat * 256 ^ k

private theorem natural_eq_naturalList (l : List UInt8) (off k : Nat) :
    ELFRead.natural (ByteArray.mk l.toArray) off k = naturalList l off k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold ELFRead.natural naturalList
    rw [ih, byteArray_getElem?_eq_list]

private theorem naturalList_append_left (pre tail : List UInt8) (off k : Nat)
    (h : off + k ≤ pre.length) :
    naturalList (pre ++ tail) off k = naturalList pre off k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold naturalList
    rw [ih (by omega), List.getElem?_append_left (by omega)]

private theorem naturalList_append_right (p q : List UInt8) (off k : Nat)
    (ho : p.length ≤ off) :
    naturalList (p ++ q) off k = naturalList q (off - p.length) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold naturalList
    rw [ih, List.getElem?_append_right (by omega)]
    have heq : off + k - p.length = off - p.length + k := by omega
    rw [heq]

private def programHeaderList (l : List UInt8) (off : Nat) : Option Read.ProgramHeader := do
  return ⟨← naturalList l off 4, ← naturalList l (off + 4) 4, ← naturalList l (off + 8) 8,
    ← naturalList l (off + 16) 8, ← naturalList l (off + 24) 8, ← naturalList l (off + 32) 8,
    ← naturalList l (off + 40) 8, ← naturalList l (off + 48) 8⟩

private theorem programHeader_eq_list (l : List UInt8) (off : Nat) :
    Read.programHeader (ByteArray.mk l.toArray) off = programHeaderList l off := by
  unfold Read.programHeader programHeaderList
  simp only [natural_eq_naturalList]

private theorem programHeaderList_append_left (pre tail : List UInt8) (off : Nat)
    (h : off + 56 ≤ pre.length) :
    programHeaderList (pre ++ tail) off = programHeaderList pre off := by
  unfold programHeaderList
  rw [naturalList_append_left pre tail off 4 (by omega),
      naturalList_append_left pre tail (off + 4) 4 (by omega),
      naturalList_append_left pre tail (off + 8) 8 (by omega),
      naturalList_append_left pre tail (off + 16) 8 (by omega),
      naturalList_append_left pre tail (off + 24) 8 (by omega),
      naturalList_append_left pre tail (off + 32) 8 (by omega),
      naturalList_append_left pre tail (off + 40) 8 (by omega),
      naturalList_append_left pre tail (off + 48) 8 (by omega)]

private theorem programHeaderList_append_right (p q : List UInt8) (off : Nat)
    (ho : p.length ≤ off) :
    programHeaderList (p ++ q) off = programHeaderList q (off - p.length) := by
  unfold programHeaderList
  rw [naturalList_append_right p q off 4 ho,
      naturalList_append_right p q (off + 4) 4 (by omega),
      naturalList_append_right p q (off + 8) 8 (by omega),
      naturalList_append_right p q (off + 16) 8 (by omega),
      naturalList_append_right p q (off + 24) 8 (by omega),
      naturalList_append_right p q (off + 32) 8 (by omega),
      naturalList_append_right p q (off + 40) 8 (by omega),
      naturalList_append_right p q (off + 48) 8 (by omega)]
  have e1 : off + 4 - p.length = off - p.length + 4 := by omega
  have e2 : off + 8 - p.length = off - p.length + 8 := by omega
  have e3 : off + 16 - p.length = off - p.length + 16 := by omega
  have e4 : off + 24 - p.length = off - p.length + 24 := by omega
  have e5 : off + 32 - p.length = off - p.length + 32 := by omega
  have e6 : off + 40 - p.length = off - p.length + 40 := by omega
  have e7 : off + 48 - p.length = off - p.length + 48 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]

private theorem ph0Bytes_eq (fileSz : Word32) :
    (B0Elf.programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x5⟩)
      Word64.zero (Word64.ofWord32 B0Elf.fileBaseW32) (Word64.ofWord32 fileSz)
      (Word64.ofWord32 fileSz) (Word64.ofWord32 B0Elf.pageAlignW32)).toByteList.toListUInt8 =
      [1, 0, 0, 0, 5, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0x40, 0, 0, 0, 0, 0,
       0, 0, 0x40, 0, 0, 0, 0, 0] ++
      [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
      [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
      [0, 0x10, 0, 0, 0, 0, 0, 0] := by
  have hsz : (DList.pushW64 (Word64.ofWord32 fileSz)).toByteList.toListUInt8 =
      [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] := rfl
  have h1 : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x1⟩)).toByteList.toListUInt8 = [1, 0, 0, 0] := rfl
  have h2 : (DList.pushW32 (Word32.ofSByte ⟨.x0, .x5⟩)).toByteList.toListUInt8 = [5, 0, 0, 0] := rfl
  have h3 : (DList.pushW64 Word64.zero).toByteList.toListUInt8 = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have h4 : (DList.pushW64 (Word64.ofWord32 B0Elf.fileBaseW32)).toByteList.toListUInt8 =
      [0, 0, 0x40, 0, 0, 0, 0, 0] := rfl
  have h5 : (DList.pushW64 (Word64.ofWord32 B0Elf.pageAlignW32)).toByteList.toListUInt8 =
      [0, 0x10, 0, 0, 0, 0, 0, 0] := rfl
  have hph : (B0Elf.programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x5⟩)
      Word64.zero (Word64.ofWord32 B0Elf.fileBaseW32) (Word64.ofWord32 fileSz)
      (Word64.ofWord32 fileSz) (Word64.ofWord32 B0Elf.pageAlignW32)).toByteList.toListUInt8 =
      [1, 0, 0, 0] ++ [5, 0, 0, 0] ++ [0, 0, 0, 0, 0, 0, 0, 0] ++
      [0, 0, 0x40, 0, 0, 0, 0, 0] ++ [0, 0, 0x40, 0, 0, 0, 0, 0] ++
      [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
      [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
      [0, 0x10, 0, 0, 0, 0, 0, 0] := by
    have hsplit : ∀ (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64),
        (B0Elf.programHeader pType pFlags pOffset pAddr pFileSz pMemSz pAlign).toByteList.toListUInt8 =
          (DList.pushW32 pType).toByteList.toListUInt8 ++
          (DList.pushW32 pFlags).toByteList.toListUInt8 ++
          (DList.pushW64 pOffset).toByteList.toListUInt8 ++
          (DList.pushW64 pAddr).toByteList.toListUInt8 ++
          (DList.pushW64 pAddr).toByteList.toListUInt8 ++
          (DList.pushW64 pFileSz).toByteList.toListUInt8 ++
          (DList.pushW64 pMemSz).toByteList.toListUInt8 ++
          (DList.pushW64 pAlign).toByteList.toListUInt8 := by
      intro pType pFlags pOffset pAddr pFileSz pMemSz pAlign
      unfold B0Elf.programHeader
      rw [B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW32 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW32 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW64 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW64 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW64 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW64 _),
          B0Elf.DList.toListUInt8_append (B0Elf.DList.isAppend_pushW64 _)]
      simp only [List.append_assoc]
    rw [hsplit, h1, h2, h3, h4, h5, hsz]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hph

private theorem naturalList_word32_le64 (w : Word32) :
    naturalList [w.b0.toUInt8, w.b1.toUInt8, w.b2.toUInt8, w.b3.toUInt8, 0, 0, 0, 0] 0 8 =
      some w.toNat := by
  have hb0 := w.b0.toUInt8_toNat
  have hb1 := w.b1.toUInt8_toNat
  have hb2 := w.b2.toUInt8_toNat
  have hb3 := w.b3.toUInt8_toNat
  have h0 : (0 : UInt8).toNat = 0 := rfl
  simp only [naturalList, bind, Option.bind, pure, Nat.zero_add,
             List.getElem?_cons_zero, List.getElem?_cons_succ]
  congr 1
  unfold Word32.toNat
  rw [hb0, hb1, hb2, hb3, h0]
  omega

private theorem parse_ph0 (fileSz : Word32) :
    programHeaderList
      ([1, 0, 0, 0, 5, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0x40, 0, 0, 0, 0, 0,
        0, 0, 0x40, 0, 0, 0, 0, 0] ++
       [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
       [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0] ++
       [0, 0x10, 0, 0, 0, 0, 0, 0]) 0 =
      some { kind := 1, flags := 5, offset := 0, address := 0x400000, physical := 0x400000,
             fileSize := fileSz.toNat, memorySize := fileSz.toNat, alignment := 0x1000 } := by
  let p32 : List UInt8 :=
    [1, 0, 0, 0, 5, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0x40, 0, 0, 0, 0, 0,
     0, 0, 0x40, 0, 0, 0, 0, 0]
  let fs8 : List UInt8 :=
    [fileSz.b0.toUInt8, fileSz.b1.toUInt8, fileSz.b2.toUInt8, fileSz.b3.toUInt8, 0, 0, 0, 0]
  let a8 : List UInt8 := [0, 0x10, 0, 0, 0, 0, 0, 0]
  change programHeaderList (p32 ++ fs8 ++ fs8 ++ a8) 0 = _
  unfold programHeaderList
  have hpre : p32 ++ fs8 ++ fs8 ++ a8 = p32 ++ (fs8 ++ (fs8 ++ a8)) := by simp [List.append_assoc]
  have h32 : p32.length = 32 := rfl
  have hfs : fs8.length = 8 := rfl
  have hn0 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 0 4 = some 1 := by
    rw [naturalList_append_left p32 _ 0 4 (by omega)]; rfl
  have hn1 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 4 4 = some 5 := by
    rw [naturalList_append_left p32 _ 4 4 (by omega)]; rfl
  have hn2 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 8 8 = some 0 := by
    rw [naturalList_append_left p32 _ 8 8 (by omega)]; rfl
  have hn3 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 16 8 = some 0x400000 := by
    rw [naturalList_append_left p32 _ 16 8 (by omega)]; rfl
  have hn4 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 24 8 = some 0x400000 := by
    rw [naturalList_append_left p32 _ 24 8 (by omega)]; rfl
  have hn5 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 32 8 = some fileSz.toNat := by
    rw [naturalList_append_right p32 _ 32 8 (by omega), h32, show 32 - 32 = 0 from rfl,
        naturalList_append_left fs8 _ 0 8 (by omega)]
    exact naturalList_word32_le64 fileSz
  have hn6 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 40 8 = some fileSz.toNat := by
    rw [naturalList_append_right p32 _ 40 8 (by omega), h32, show 40 - 32 = 8 from rfl,
        naturalList_append_right fs8 _ 8 8 (by omega), hfs, show 8 - 8 = 0 from rfl,
        naturalList_append_left fs8 a8 0 8 (by omega)]
    exact naturalList_word32_le64 fileSz
  have hn7 : naturalList (p32 ++ (fs8 ++ (fs8 ++ a8))) 48 8 = some 0x1000 := by
    rw [naturalList_append_right p32 _ 48 8 (by omega), h32, show 48 - 32 = 16 from rfl,
        naturalList_append_right fs8 _ 16 8 (by omega), hfs, show 16 - 8 = 8 from rfl,
        naturalList_append_right fs8 a8 8 8 (by omega), hfs, show 8 - 8 = 0 from rfl]
    rfl
  rw [hpre]
  simp only [Nat.zero_add, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
  rfl

private def staticElfHeaderLit : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   2, 0, 62, 0, 1, 0, 0, 0,
   0xe8, 0x00, 0x40, 0x00, 0, 0, 0, 0,
   64, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 64, 0, 56, 0,
   3, 0, 64, 0, 0, 0, 0, 0]

private theorem staticElfHeaderBytes_eq : staticElfHeaderBytes = staticElfHeaderLit := rfl

private def ph1Lit : List UInt8 :=
  [1, 0, 0, 0, 6, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0x60, 0, 0, 0, 0, 0,
   0, 0, 0x60, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0x40, 0, 0, 0, 0, 0,
   0, 0x10, 0, 0, 0, 0, 0, 0]

private def ph2Lit : List UInt8 :=
  [0x51, 0xe5, 0x74, 0x64, 6, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   16, 0, 0, 0, 0, 0, 0, 0]

private theorem parse_ph1_lit :
    programHeaderList ph1Lit 0 =
      some { kind := 1, flags := 6, offset := 0, address := 0x600000, physical := 0x600000,
             fileSize := 0, memorySize := 0x400000, alignment := 0x1000 } := by
  have n0 : naturalList ph1Lit 0 4 = some 1 := rfl
  have n1 : naturalList ph1Lit 4 4 = some 6 := rfl
  have n2 : naturalList ph1Lit 8 8 = some 0 := rfl
  have n3 : naturalList ph1Lit 16 8 = some 0x600000 := rfl
  have n4 : naturalList ph1Lit 24 8 = some 0x600000 := rfl
  have n5 : naturalList ph1Lit 32 8 = some 0 := rfl
  have n6 : naturalList ph1Lit 40 8 = some 0x400000 := rfl
  have n7 : naturalList ph1Lit 48 8 = some 0x1000 := rfl
  unfold programHeaderList
  simp only [Nat.zero_add, n0, n1, n2, n3, n4, n5, n6, n7]
  rfl

private theorem parse_ph2_lit :
    programHeaderList ph2Lit 0 =
      some { kind := 0x6474e551, flags := 6, offset := 0, address := 0, physical := 0,
             fileSize := 0, memorySize := 0, alignment := 16 } := by
  have n0 : naturalList ph2Lit 0 4 = some 0x6474e551 := rfl
  have n1 : naturalList ph2Lit 4 4 = some 6 := rfl
  have n2 : naturalList ph2Lit 8 8 = some 0 := rfl
  have n3 : naturalList ph2Lit 16 8 = some 0 := rfl
  have n4 : naturalList ph2Lit 24 8 = some 0 := rfl
  have n5 : naturalList ph2Lit 32 8 = some 0 := rfl
  have n6 : naturalList ph2Lit 40 8 = some 0 := rfl
  have n7 : naturalList ph2Lit 48 8 = some 16 := rfl
  unfold programHeaderList
  simp only [Nat.zero_add, n0, n1, n2, n3, n4, n5, n6, n7]
  rfl

private theorem parse_ehdr_fields (ident : ByteArray) :
    (do
      return ({ ident := ← (some ident : Option ByteArray),
                objectType := ← naturalList staticElfHeaderLit 16 2,
                machine := ← naturalList staticElfHeaderLit 18 2,
                version := ← naturalList staticElfHeaderLit 20 4,
                entry := ← naturalList staticElfHeaderLit 24 8,
                programOffset := ← naturalList staticElfHeaderLit 32 8,
                sectionOffset := ← naturalList staticElfHeaderLit 40 8,
                flags := ← naturalList staticElfHeaderLit 48 4,
                headerSize := ← naturalList staticElfHeaderLit 52 2,
                programEntrySize := ← naturalList staticElfHeaderLit 54 2,
                programCount := ← naturalList staticElfHeaderLit 56 2,
                sectionEntrySize := ← naturalList staticElfHeaderLit 58 2,
                sectionCount := ← naturalList staticElfHeaderLit 60 2,
                sectionNames := ← naturalList staticElfHeaderLit 62 2 } : ELFRead.Header)) =
      some { ident := ident,
             objectType := 2, machine := 62, version := 1, entry := 0x4000E8,
             programOffset := 64, sectionOffset := 0, flags := 0, headerSize := 64,
             programEntrySize := 56, programCount := 3, sectionEntrySize := 64,
             sectionCount := 0, sectionNames := 0 } := by
  have n0 : naturalList staticElfHeaderLit 16 2 = some 2 := rfl
  have n1 : naturalList staticElfHeaderLit 18 2 = some 62 := rfl
  have n2 : naturalList staticElfHeaderLit 20 4 = some 1 := rfl
  have n3 : naturalList staticElfHeaderLit 24 8 = some 0x4000E8 := rfl
  have n4 : naturalList staticElfHeaderLit 32 8 = some 64 := rfl
  have n5 : naturalList staticElfHeaderLit 40 8 = some 0 := rfl
  have n6 : naturalList staticElfHeaderLit 48 4 = some 0 := rfl
  have n7 : naturalList staticElfHeaderLit 52 2 = some 64 := rfl
  have n8 : naturalList staticElfHeaderLit 54 2 = some 56 := rfl
  have n9 : naturalList staticElfHeaderLit 56 2 = some 3 := rfl
  have n10 : naturalList staticElfHeaderLit 58 2 = some 64 := rfl
  have n11 : naturalList staticElfHeaderLit 60 2 = some 0 := rfl
  have n12 : naturalList staticElfHeaderLit 62 2 = some 0 := rfl
  simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
  rfl

/-- **UNIVERSAL STATIC W^X ELF64 PARSE THEOREM (`parse_b0_static_elf`):**
For **any** file size `fileSz : Word32` and **any** `.text` payload `tail : List UInt8`,
the binary `staticElfHeaderBytes ++ staticProgramHeaderBytes fileSz ++ tail` parses cleanly
under the independent ELF64 reader `IxCC.X86.Exe.Read.parse` as a zero-libc, static, W^X
Linux x86-64 `ET_EXEC` executable (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `e_entry = 0x4000E8`). -/
theorem parse_b0_static_elf (fileSz : Word32) (tail : List UInt8) :
    ∃ view : Read.View,
      Read.parse (ByteArray.mk (staticElfHeaderBytes ++ staticProgramHeaderBytes fileSz ++ tail).toArray) =
        some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      view.programs =
        [{ kind := 1, flags := 5, offset := 0, address := 0x400000, physical := 0x400000,
           fileSize := fileSz.toNat, memorySize := fileSz.toNat, alignment := 0x1000 },
         { kind := 1, flags := 6, offset := 0, address := 0x600000, physical := 0x600000,
           fileSize := 0, memorySize := 0x400000, alignment := 0x1000 },
         { kind := 0x6474e551, flags := 6, offset := 0, address := 0, physical := 0,
           fileSize := 0, memorySize := 0, alignment := 16 }] := by
  have hhdrLen : staticElfHeaderBytes.length = 64 := rfl
  have hphdrLen : (staticProgramHeaderBytes fileSz).length = 168 := by
    unfold staticProgramHeaderBytes
    rw [ByteList.length_toListUInt8]
    exact B0Elf.programHeaders_length fileSz
  let full := staticElfHeaderBytes ++ staticProgramHeaderBytes fileSz ++ tail
  let ba := ByteArray.mk full.toArray
  have hbaSize : 232 ≤ ba.size := by
    change 232 ≤ full.toArray.size
    simp only [full, List.size_toArray, List.length_append, hhdrLen, hphdrLen]
    omega
  have hhdrVal : ELFRead.header ba =
      some { ident := ba.extract 0 16,
             objectType := 2, machine := 62, version := 1, entry := 0x4000E8,
             programOffset := 64, sectionOffset := 0, flags := 0, headerSize := 64,
             programEntrySize := 56, programCount := 3, sectionEntrySize := 64,
             sectionCount := 0, sectionNames := 0 } := by
    have hf : full = staticElfHeaderBytes ++ (staticProgramHeaderBytes fileSz ++ tail) := by
      simp [full, List.append_assoc]
    have hslice : ELFRead.slice ba 0 16 = some (ba.extract 0 16) := by
      unfold ELFRead.slice
      have h16 : 0 + 16 ≤ ba.size := by omega
      simp only [h16, ↓reduceIte]
    have hnat : ∀ off k, off + k ≤ 64 →
        ELFRead.natural ba off k = naturalList staticElfHeaderLit off k := by
      intro off k hle
      change ELFRead.natural (ByteArray.mk full.toArray) off k = _
      rw [natural_eq_naturalList, hf, naturalList_append_left staticElfHeaderBytes _ off k (by omega),
          staticElfHeaderBytes_eq]
    unfold ELFRead.header
    rw [hslice,
        hnat 16 2 (by omega), hnat 18 2 (by omega), hnat 20 4 (by omega),
        hnat 24 8 (by omega), hnat 32 8 (by omega), hnat 40 8 (by omega),
        hnat 48 4 (by omega), hnat 52 2 (by omega), hnat 54 2 (by omega),
        hnat 56 2 (by omega), hnat 58 2 (by omega), hnat 60 2 (by omega),
        hnat 62 2 (by omega)]
    exact parse_ehdr_fields (ba.extract 0 16)
  -- Split the 3 program headers cleanly
  let ph0L := (B0Elf.programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x5⟩)
    Word64.zero (Word64.ofWord32 B0Elf.fileBaseW32) (Word64.ofWord32 fileSz)
    (Word64.ofWord32 fileSz) (Word64.ofWord32 B0Elf.pageAlignW32)).toByteList.toListUInt8
  let ph1L := (B0Elf.programHeader (Word32.ofSByte ⟨.x0, .x1⟩) (Word32.ofSByte ⟨.x0, .x6⟩)
    Word64.zero (Word64.ofWord32 B0Elf.bssBaseW32) Word64.zero
    (Word64.ofWord32 B0Elf.bssSizeW32) (Word64.ofWord32 B0Elf.pageAlignW32)).toByteList.toListUInt8
  let ph2L := (B0Elf.programHeader ⟨⟨.x5, .x1⟩, ⟨.xE, .x5⟩, ⟨.x7, .x4⟩, ⟨.x6, .x4⟩⟩
    (Word32.ofSByte ⟨.x0, .x6⟩) Word64.zero Word64.zero Word64.zero Word64.zero
    (Word64.ofSByte ⟨.x1, .x0⟩)).toByteList.toListUInt8
  have hph1Eq : ph1L = ph1Lit := rfl
  have hph2Eq : ph2L = ph2Lit := rfl
  have hphSplit : staticProgramHeaderBytes fileSz = ph0L ++ (ph1L ++ ph2L) := by
    unfold staticProgramHeaderBytes B0Elf.programHeaders
    have his : ∀ (pType pFlags : Word32) (pOffset pAddr pFileSz pMemSz pAlign : Word64),
        B0Elf.DList.IsAppend (B0Elf.programHeader pType pFlags pOffset pAddr pFileSz pMemSz pAlign) := by
      intro pType pFlags pOffset pAddr pFileSz pMemSz pAlign
      unfold B0Elf.programHeader
      exact B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW32 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW32 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
        B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) (B0Elf.DList.isAppend_pushW64 _)
    rw [B0Elf.DList.toListUInt8_append (his _ _ _ _ _ _ _),
        B0Elf.DList.toListUInt8_append (his _ _ _ _ _ _ _)]
  have hph0Len : ph0L.length = 56 := by
    have h : ph0L = _ := ph0Bytes_eq fileSz; rw [h]; rfl
  have hph1Len : ph1L.length = 56 := by rw [hph1Eq]; rfl
  have hph2Len : ph2L.length = 56 := by rw [hph2Eq]; rfl
  have hph0 : Read.programHeader ba 64 =
      some { kind := 1, flags := 5, offset := 0, address := 0x400000, physical := 0x400000,
             fileSize := fileSz.toNat, memorySize := fileSz.toNat, alignment := 0x1000 } := by
    have hf : full = staticElfHeaderBytes ++ (ph0L ++ (ph1L ++ ph2L ++ tail)) := by
      simp [full, hphSplit, List.append_assoc]
    change Read.programHeader (ByteArray.mk full.toArray) 64 = _
    rw [programHeader_eq_list, hf,
        programHeaderList_append_right staticElfHeaderBytes _ 64 (by omega), hhdrLen,
        show 64 - 64 = 0 from rfl,
        programHeaderList_append_left ph0L _ 0 (by omega)]
    rw [show ph0L = _ from ph0Bytes_eq fileSz]
    exact parse_ph0 fileSz
  have hph1 : Read.programHeader ba 120 =
      some { kind := 1, flags := 6, offset := 0, address := 0x600000, physical := 0x600000,
             fileSize := 0, memorySize := 0x400000, alignment := 0x1000 } := by
    have hf : full = (staticElfHeaderBytes ++ ph0L) ++ (ph1L ++ (ph2L ++ tail)) := by
      simp [full, hphSplit, List.append_assoc]
    change Read.programHeader (ByteArray.mk full.toArray) 120 = _
    rw [programHeader_eq_list, hf,
        programHeaderList_append_right (staticElfHeaderBytes ++ ph0L) _ 120 (by simp [hhdrLen, hph0Len]),
        List.length_append, hhdrLen, hph0Len, show 120 - (64 + 56) = 0 from rfl,
        programHeaderList_append_left ph1L _ 0 (by omega), hph1Eq]
    exact parse_ph1_lit
  have hph2 : Read.programHeader ba 176 =
      some { kind := 0x6474e551, flags := 6, offset := 0, address := 0, physical := 0,
             fileSize := 0, memorySize := 0, alignment := 16 } := by
    have hf : full = (staticElfHeaderBytes ++ ph0L ++ ph1L) ++ (ph2L ++ tail) := by
      simp [full, hphSplit, List.append_assoc]
    change Read.programHeader (ByteArray.mk full.toArray) 176 = _
    rw [programHeader_eq_list, hf,
        programHeaderList_append_right (staticElfHeaderBytes ++ ph0L ++ ph1L) _ 176
          (by simp [hhdrLen, hph0Len, hph1Len]),
        List.length_append, List.length_append, hhdrLen, hph0Len, hph1Len,
        show 176 - (64 + 56 + 56) = 0 from rfl,
        programHeaderList_append_left ph2L tail 0 (by omega), hph2Eq]
    exact parse_ph2_lit
  refine ⟨{ header := { ident := ba.extract 0 16,
                        objectType := 2, machine := 62, version := 1, entry := 0x4000E8,
                        programOffset := 64, sectionOffset := 0, flags := 0, headerSize := 64,
                        programEntrySize := 56, programCount := 3, sectionEntrySize := 64,
                        sectionCount := 0, sectionNames := 0 },
            programs :=
              [{ kind := 1, flags := 5, offset := 0, address := 0x400000, physical := 0x400000,
                 fileSize := fileSz.toNat, memorySize := fileSz.toNat, alignment := 0x1000 },
               { kind := 1, flags := 6, offset := 0, address := 0x600000, physical := 0x600000,
                 fileSize := 0, memorySize := 0x400000, alignment := 0x1000 },
               { kind := 0x6474e551, flags := 6, offset := 0, address := 0, physical := 0,
                 fileSize := 0, memorySize := 0, alignment := 16 }] },
          ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Read.parse
  simp only [Read.mul56_eq]
  change (do
    let h ← ELFRead.header ba
    ELFRead.require (h.programEntrySize == 56 && decide (h.programCount ≤ 16) &&
      decide (h.programOffset + 56 * h.programCount ≤ ba.size))
    let programs ← (List.range h.programCount).mapM fun i => Read.programHeader ba (h.programOffset + 56 * i)
    return ({ header := h, programs } : Read.View)) = _
  rw [hhdrVal]
  have hreq : ((56 == 56) && decide (3 ≤ 16) && decide (64 + 56 * 3 ≤ ba.size)) = true := by
    simp [hbaSize]
  have hr3 : List.range 3 = [0, 1, 2] := rfl
  simp only [bind, Option.bind, pure, ELFRead.require, hreq, ↓reduceIte, hr3,
             List.mapM_cons, List.mapM_nil, Nat.mul_zero, Nat.add_zero, hph0, hph1, hph2]

/-! ## Rung-1 (`A₁`) & Stage-2 (`MiniLir.compileRef`) W^X Static ELF64 Theorems -/

/-- Exact byte length of the kernel-emitted Rung-1 native compiler `A₁`. -/
theorem a1_elf_length : A1Compiler.a1ElfBytes.length = 3235 := rfl

/-- Every `B0Elf`-emitted static ELF64 (including `A₁`) parses cleanly under the independent
reader `IxCC.X86.Exe.Read.parse` as a zero-libc, static, W^X Linux x86-64 executable. -/
theorem b0_emitStaticElfChecked_valid_elf {prog : B0Elf.MicroProg} {elf : ByteTree}
    (h : B0Elf.emitStaticElfChecked prog = some elf) :
    ∃ view : Read.View,
      Read.parse elf.toByteArray = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) := by
  have hhdr := B0Elf.emitStaticElfChecked_headers_eq_ixcc h
  dsimp only at hhdr
  generalize hm : B0Elf.measureProg prog Word32.zero Trie8.empty = m at hhdr
  rcases m with ⟨textSz, labels⟩
  rcases hhdr with ⟨endPc, textBytes, _, hbytes⟩
  have hprefix : elf.toListUInt8 =
      staticElfHeaderBytes ++ staticProgramHeaderBytes (Word32.add B0Elf.hdrBytesW32 textSz) ++
      textBytes.toListUInt8 := by
    unfold staticElfHeaderBytes staticProgramHeaderBytes
    rw [B0Elf.elfHeader_eq_ixcc, B0Elf.programHeaders_eq_ixcc]
    exact hbytes
  have hba : elf.toByteArray =
      ByteArray.mk (staticElfHeaderBytes ++
        staticProgramHeaderBytes (Word32.add B0Elf.hdrBytesW32 textSz) ++
        textBytes.toListUInt8).toArray := by
    unfold ByteTree.toByteArray
    rw [hprefix]
  rw [hba]
  rcases parse_b0_static_elf (Word32.add B0Elf.hdrBytesW32 textSz) textBytes.toListUInt8 with
    ⟨view, hparse, ht, hm, he, hpc, hsc, hprogs⟩
  refine ⟨view, hparse, ht, hm, he, hpc, hsc, ?_⟩
  intro ph hmem
  rw [hprogs] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> (dsimp only; decide)

/-- **THEOREM (`a1_elf_valid_static_wx`):** The kernel-`Eq.refl`-emitted Rung-1 native
compiler `A1Compiler.a1ElfBytes` (`3,235 B`) is a valid zero-libc, static, W^X Linux
x86-64 `ET_EXEC` binary (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `e_entry = 0x4000E8`). -/
theorem a1_elf_valid_static_wx :
    ∃ view : Read.View,
      Read.parse A1Compiler.a1ElfBytes.toByteArray = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) :=
  b0_emitStaticElfChecked_valid_elf a1_elf_checked_eq

/-- **THEOREM (`compileRef_valid_static_wx`):** Every Stage-2 executable produced by the
`MiniLir` reference compiler (`MiniLir.compileRef`) parses cleanly under `IxCC.X86.Exe.Read.parse`
as a zero-libc, static, W^X Linux x86-64 `ET_EXEC` binary (`PT_INTERP = 0`, `PT_DYNAMIC = 0`). -/
theorem compileRef_valid_static_wx {p : MiniLir.Program} {elf : ByteArray}
    (h : MiniLir.compileRef p = some elf) :
    ∃ view : Read.View,
      Read.parse elf = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7) := by
  unfold MiniLir.compileRef at h
  simp only [bind, Option.bind, pure] at h
  cases hwf : p.wireWF with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    generalize hp1 : MiniLir.refPass1 p.insns = p1 at h
    rcases p1 with ⟨textSz, tbl⟩
    cases hent : MiniLir.lookupLabel tbl p.entryLabel with
    | none => simp [hent] at h
    | some entryOff =>
      simp only [hent] at h
      by_cases hsz : 232 + textSz ≥ 0x2E0000
      · simp [hsz] at h
      · simp only [hsz, ↓reduceIte] at h
        cases hp2 : MiniLir.refPass2 tbl MiniLir.startTrampolineLen p.insns with
        | none => simp [hp2] at h
        | some bodyBytes =>
          simp only [hp2, Option.some.injEq] at h
          subst h
          have heh : B0Elf.DList.IsAppend B0Elf.elfHeader := by
            unfold B0Elf.elfHeader
            exact B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_push4 _ _ _ _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_push4 _ _ _ _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_push4 _ _ _ _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_push4 _ _ _ _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW32 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW64 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW32 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _) <|
              B0Elf.DList.isAppend_append (B0Elf.DList.isAppend_pushW16 _)
                (B0Elf.DList.isAppend_pushW16 _)
          let fileSzW32 := Word32.ofNat (232 + textSz)
          have hhdr : (DList.append B0Elf.elfHeader (B0Elf.programHeaders fileSzW32)).toByteList.toListUInt8 =
              staticElfHeaderBytes ++ staticProgramHeaderBytes fileSzW32 := by
            rw [B0Elf.DList.toListUInt8_append heh]
            rfl
          rw [List.append_assoc, hhdr]
          rcases parse_b0_static_elf fileSzW32 _ with ⟨view, hparse, ht, hm, he, hpc, hsc, hprogs⟩
          refine ⟨view, hparse, ht, hm, he, hpc, hsc, ?_⟩
          intro ph hmem
          rw [hprogs] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl <;> (dsimp only; decide)

/-! ## Benchmark Program Well-Formedness & Pure Specification Locks -/

theorem fibProgram_wireWF (n : UInt64) : (MiniLir.fibProgram n).wireWF = true := rfl

theorem hashMixProgram_wireWF (n : UInt64) : (MiniLir.hashMixProgram n).wireWF = true := rfl

theorem sumLoopProgram_wireWF (n : UInt64) : (MiniLir.sumLoopProgram n).wireWF = true := rfl

theorem fibSpec_40 : MiniLir.fibSpec 40 = 102334155 := rfl

/-! ## Unified Kernel-Only Bootstrap Ladder 3 Capstone Theorem -/

/-- **UNIFIED CAPSTONE (`IxCC.Bootstrap.bootstrap_ladder3_capstone`):**
Connects pure kernel `Eq.refl` emission of Rung-1 `A₁` (`∅` axioms, zero `native_decide`),
independent W^X static ELF64 verification of `A₁` and all Stage-2 `MiniLir` outputs,
byte-exact `B₀` ↔ `IxCC.X86.Encode` instruction soundness, `MiniLir` binary wire roundtrip,
and `MiniLir.eval` fuel monotonicity. -/
theorem bootstrap_ladder3_capstone :
    -- (1) Pure kernel Eq.refl emission of A₁ (∅ axioms, zero native_decide)
    (B0Elf.emitStaticElf A1Compiler.a1Prog = A1Compiler.a1ElfBytes ∧
     B0Elf.emitStaticElfChecked A1Compiler.a1Prog = some A1Compiler.a1ElfBytes ∧
     A1Compiler.a1ElfBytes.length = 3235) ∧
    -- (2) Independent W^X zero-libc static ELF64 validity of A₁
    (∃ view : Read.View,
      Read.parse A1Compiler.a1ElfBytes.toByteArray = some view ∧
      view.header.objectType = 2 ∧
      view.header.machine = 62 ∧
      view.header.entry = 0x4000E8 ∧
      view.header.programCount = 3 ∧
      view.header.sectionCount = 0 ∧
      (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7)) ∧
    -- (3) Byte-exact agreement of B₀ instruction emission with IxCC.X86.Encode
    (∀ (labels : Trie Word32) (pc nextPc : Word32) (ins : B0Elf.MicroInstr)
       (dl : DList) (op : Op) (args : List Arg),
      B0Elf.encodeInstrChecked labels pc ins = some (nextPc, dl) →
      B0Elf.toIxccRow labels pc ins = some (op, args) →
      dl.toByteList.toListUInt8 = Encode.encodeList op args ∧
      dl.toByteList.length = (B0Elf.instrLen ins).toNat) ∧
    -- (4) Lossless MiniLir 16-byte wire codec roundtrip
    (∀ p : MiniLir.Program, p.wireWF = true → MiniLir.Program.decodeWire p.encodeWire = some p) ∧
    -- (5) MiniLir operational semantics fuel monotonicity
    (∀ (p : MiniLir.Program) (stdin : List UInt8) (f₁ f₂ : Nat) (out : MiniLir.EvalOutcome),
      f₁ ≤ f₂ → MiniLir.eval p stdin f₁ = out → out ≠ .outOfFuel →
      MiniLir.eval p stdin f₂ = out) ∧
    -- (6) Independent W^X zero-libc static ELF64 validity of every Stage-2 MiniLir.compileRef binary
    (∀ (p : MiniLir.Program) (elf : ByteArray),
      MiniLir.compileRef p = some elf →
      ∃ view : Read.View,
        Read.parse elf = some view ∧
        view.header.objectType = 2 ∧
        view.header.machine = 62 ∧
        view.header.entry = 0x4000E8 ∧
        view.header.programCount = 3 ∧
        view.header.sectionCount = 0 ∧
        (∀ ph ∈ view.programs, ph.kind ≠ 2 ∧ ph.kind ≠ 3 ∧ ph.flags ≠ 7)) := by
  refine ⟨⟨a1_elf_eq, a1_elf_checked_eq, a1_elf_length⟩,
          a1_elf_valid_static_wx,
          ?_,
          MiniLir.Program.decodeWire_encodeWire,
          fun p stdin f₁ f₂ out hle he hne => MiniLir.eval_fuel_mono p stdin hle he hne,
          fun p elf hc => compileRef_valid_static_wx hc⟩
  intro labels pc nextPc ins dl op args he hr
  exact ⟨B0Elf.encodeInstr_eq_ixcc labels pc nextPc ins dl op args he hr,
         (B0Elf.encodeInstrChecked_length he).2⟩

end IxCC.Bootstrap
