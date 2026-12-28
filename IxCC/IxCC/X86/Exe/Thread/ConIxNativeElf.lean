/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.X86.Exe.Thread.ConIxShellProof
import IxCC.X86.Exe.Thread.ConIxAsm
import IxCC.X86.Exe.Thread.IxckShell

/-!
# `IxCC.X86.Exe.Thread.ConIxNativeElf`: Static Certification Proofs, Barrel Re-Export & CLI

Re-exports `ConIxShell`, `ConIxShellProof`, and `ConIxAsm` and proves Section 7 theorems
plus Section 8 `emit-con-ix` CLI entrypoint.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.ConIxNativeElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.Verifiers.ConIxVerify
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf

/-! ## Section 7: Static `ELF.checkK` / `ELF.Valid` Proofs & Headline Theorems 1–4 -/

/-- Exact combined 7-root + `8,880 B` AVX-512 `B2M16` + `MerkleV1` + dual-ingress adapter `ELF.Input`. -/
def conIxRefWorkerObjInput : ELF.Input :=
  { encoded := {
      text := conIxRefWorkerText
      blockOffsets := #[0, 15460, 17168]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance }

/-- Emitted relocatable ELF64 worker object for the certified reference `ConIxNativeElf`. -/
def conIxRefWorkerObjList : List UInt8 :=
  ELF.unwrapWriteK (ELF.writeK conIxRefWorkerObjInput)

def conIxRefWorkerObjBytes : ByteArray := ⟨⟨conIxRefWorkerObjList⟩⟩

private def mkCiRefWorkerObjParam (tx : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 15460, 17168]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance }

private theorem ciWorkerObjInput_eq_param :
    conIxRefWorkerObjInput = mkCiRefWorkerObjParam conIxRefWorkerTextList := rfl

private def ciSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"]

private def ciSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesK

private def ciSkelNote : List UInt8 :=
  ELF.provenanceNoteK conIxProvenance

private def ciSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 17545 0 "cx_init" [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)]
      [] [] ciSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def ciSkelHdr : List UInt8 := ELF.elfHeaderK 17976 8 7

private def ciSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 17545, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 17616, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 17616, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 17736, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 17856, size := 43, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 17899, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 3, offset := 17899, size := 71, alignment := 1 }

private def ciSkelTail : List UInt8 :=
  ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++
    ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs

private def ciRefElfParam (tx : List UInt8) : List UInt8 :=
  ciSkelHdr ++ tx ++ ciSkelTail

private theorem ciSkel_lengths :
    ciSkelHdr.length = 64 ∧
    ciSkelNote.length = 116 ∧
    ciSkelSymtab.length = 120 ∧
    ciSkelStrings.bytes.length = 43 ∧
    ciSkelSectionStrings.bytes.length = 71 ∧
    ciSkelShdrs.length = 512 := by
  have hNote : ciSkelNote.length = 116 := ELF.provenanceNoteK_ixir2_length _
  have hRest : ciSkelHdr.length = 64 ∧ ciSkelSymtab.length = 120 ∧
      ciSkelStrings.bytes.length = 43 ∧ ciSkelSectionStrings.bytes.length = 71 ∧
      ciSkelShdrs.length = 512 := by decide +kernel
  exact ⟨hRest.1, hNote, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2⟩

private theorem ciSkel_tail_length : ciSkelTail.length = 879 := by
  have ⟨_, hNote, hSym, hStr, hShstr, hShdrs⟩ := ciSkel_lengths
  simp only [ciSkelTail, List.length_append, hNote, hSym, hStr, hShstr, hShdrs,
    ELF.zerosK, List.length_replicate]

private theorem ciSkel_symtab_ok :
    ELF.symbolBytesK 17545 0 "cx_init" [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)]
      [] [] ciSkelStrings = .ok ciSkelSymtab := rfl

private theorem ciSkel_shstr_offsets :
    ELF.requireOffsetK ciSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".shstrtab" = .ok 61 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ciWriteK_param_eq (tx : List UInt8) (htx : tx.length = 17545) :
    ELF.writeK (mkCiRefWorkerObjParam tx) = .ok (ciRefElfParam tx) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _⟩ := ciSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := ciSkel_shstr_offsets
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 15460, 17168], relocations := #[] }
      [] ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"] [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)] =
      .ok [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv1 : (!ELF.validNameK "cx_conix_phase_a") = false := by decide
    have hd1 : ([].contains "cx_conix_phase_a" || ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].count "cx_conix_phase_a" != 1) = false := by decide
    have hv2 : (!ELF.validNameK "cx_conix_phase_b") = false := by decide
    have hd2 : ([].contains "cx_conix_phase_b" || ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].count "cx_conix_phase_b" != 1) = false := by decide
    have hOff1 : ([0, 15460, 17168] : List Nat)[(1 : UInt32).toNat]? = some 15460 := rfl
    have hOff2 : ([0, 15460, 17168] : List Nat)[(2 : UInt32).toNat]? = some 17168 := rfl
    have hlt1 : ¬ (tx.length ≤ 15460) := by omega
    have hlt2 : ¬ (tx.length ≤ 17168) := by omega
    simp only [hv1, hd1, hv2, hd2, hOff1, hOff2, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte,
      ELF.concatMapK, List.cons_append, List.nil_append, List.append_nil]
  have hOffs :
      ELF.alignUp16 64 = 64 ∧ ELF.alignUp8 (64 + 17545) = 17616 ∧ ELF.alignUp4 (17616 + 0) = 17616 ∧
      ELF.alignUp8 (17616 + 116) = 17736 ∧ 17736 + 120 = 17856 ∧ 17856 + 43 = 17899 ∧
      ELF.alignUp8 (17899 + 71) = 17976 := by decide
  have hW := ELF.writeK_noRodata_noReloc_eq (mkCiRefWorkerObjParam tx)
    17545 0 116 120 43 71
    64 17616 17616 17736 17856 17899 17976
    [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)] ciSkelStrings ciSkelSectionStrings ciSkelSymtab
    1 7 18 29 37 45 61
    rfl rfl rfl (show ELF.validNameK "cx_init" = true by decide) rfl htx (by decide) hExpOff
    rfl ciSkel_symtab_ok rfl hNote hSym hStr hShstr
    hOffs.1 hOffs.2.1 hOffs.2.2.1 hOffs.2.2.2.1 hOffs.2.2.2.2.1 hOffs.2.2.2.2.2.1 hOffs.2.2.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ho1 ho2 ho3 ho4 ho5 ho6 ho7
  rw [hW]
  apply congrArg Except.ok
  change ciSkelHdr ++ ELF.zerosK 0 ++ tx ++ ELF.zerosK 7 ++ ELF.zerosK 0 ++ ciSkelNote ++
    ELF.zerosK 4 ++ ciSkelSymtab ++ ELF.zerosK 0 ++ ciSkelStrings.bytes ++ ELF.zerosK 0 ++
    ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs =
    ciSkelHdr ++ tx ++ (ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++
      ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
  simp only [show ELF.zerosK 0 = [] from rfl, List.append_nil, List.append_assoc]

private def ciSkelHdrVal : ELFRead.Header := ELF.expectedHeader 17976 false
private def ciSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def ciSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 17545, 0, 0, 16, 0⟩
private def ciSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 17616, 0, 4, 1, 8, 24⟩
private def ciSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 17616, 116, 0, 0, 4, 0⟩
private def ciSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 17736, 120, 5, 2, 8, 24⟩
private def ciSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 17856, 43, 0, 0, 1, 0⟩
private def ciSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 17899, 0, 0, 0, 1, 0⟩
private def ciSkelSh7 : ELFRead.SectionHeader := ⟨61, 3, 0, 0, 17899, 71, 0, 0, 1, 0⟩

private def ciSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 17545⟩,
    ⟨9, "cx_conix_phase_a".toUTF8, 0x12, 0, 1, 15460, 2085⟩,
    ⟨26, "cx_conix_phase_b".toUTF8, 0x12, 0, 1, 17168, 377⟩ ]

private def ciSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK conIxProvenance⟩⟩⟩

private theorem ciSkel_parse_pieces :
    ELFRead.headerK ⟨⟨ciSkelHdr⟩⟩ = some ciSkelHdrVal ∧
    (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ciSkelShdrs (i * 64) 64) 0) =
      some [ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7] ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ciSkelSymtab⟩⟩ ⟨⟨ciSkelStrings.bytes⟩⟩ (i * 24)) =
      some ciSkelSymsVal ∧
    ELFRead.noteK ⟨⟨ciSkelNote⟩⟩ = some ciSkelNoteVal ∧
    ELFRead.provenanceK ciSkelNoteVal.descriptor = some (.ixir2 conIxClaimRoot.hash) := by
  have hBase :
      ELFRead.headerK ⟨⟨ciSkelHdr⟩⟩ = some ciSkelHdrVal ∧
      (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ciSkelShdrs (i * 64) 64) 0) =
        some [ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7] ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
      ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
      (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ciSkelSymtab⟩⟩ ⟨⟨ciSkelStrings.bytes⟩⟩ (i * 24)) =
        some ciSkelSymsVal := by
    decide +kernel
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.2.2,
    ELF.noteK_provenanceNoteK_ixir2 _, ELF.provenanceK_bytesK_ixir2 _⟩

private theorem ciSkel_meta_checks :
    ELF.sectionShapeK false 0 ⟨ciSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 2 ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 3 ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 4 ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 5 ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 6 ⟨ciSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 7 ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (ciSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    ciSkelNoteVal.noteType = 0x43495801 := by
  have hBase :
      ELF.sectionShapeK false 0 ⟨ciSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 2 ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 4 ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 5 ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 6 ⟨ciSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK false 7 ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true := by
    decide +kernel
  have hS3 : ∀ d, ELF.sectionShapeK false 3 ⟨ciSkelSh3, ".note.ixcc".toUTF8, d⟩ = true := fun _ => rfl
  exact ⟨hBase.1, hBase.2.1, hS3 _, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2, rfl, rfl⟩

private theorem ciElfParam_slices (tx : List UInt8) (htx : tx.length = 17545) :
    let L := ciRefElfParam tx
    L.length = 18488 ∧
    ELFRead.window L 0 64 = ⟨⟨ciSkelHdr⟩⟩ ∧
    L.drop 17976 = ciSkelShdrs ∧
    ELFRead.sliceL L 18488 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 64 17545 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 18488 17616 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 17616 116 = some ⟨⟨ciSkelNote⟩⟩ ∧
    ELFRead.sliceL L 18488 17736 120 = some ⟨⟨ciSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 18488 17856 43 = some ⟨⟨ciSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 18488 17899 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 17899 71 = some ⟨⟨ciSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _⟩ := ciSkel_lengths
  have hTail := ciSkel_tail_length
  have hz7 : (ELF.zerosK 7).length = 7 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  have hz6 : (ELF.zerosK 6).length = 6 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ciRefElfParam, List.length_append, hHdr, htx, hTail]
  · unfold ELFRead.window ciRefElfParam
    have h1 := drop_take_seg_ci [] ciSkelHdr (tx ++ ciSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
        ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6).length = 17976 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym, hStr, hShstr, hz6]
    have hassoc : ciSkelHdr ++ tx ++
        (ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++
          ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs) =
        (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
          ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6) ++ ciSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam
    have h1 := drop_take_seg_ci ciSkelHdr tx ciSkelTail 64 17545 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7).length = 17616 := by
      simp only [List.length_append, hHdr, htx, hz7]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7) ciSkelNote
      (ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17616 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4).length = 17736 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4) ciSkelSymtab
      (ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17736 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab).length = 17856 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab)
      ciSkelStrings.bytes (ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17856 43 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
        ciSkelSymtab ++ ciSkelStrings.bytes).length = 17899 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym, hStr]
    have h1 := drop_take_seg_ci
      (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes)
      ciSkelSectionStrings.bytes (ELF.zerosK 6 ++ ciSkelShdrs) 17899 71 hpre hShstr
    simpa [List.append_assoc] using h1

private theorem ciOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem ciOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem ciCheckK_of_slices (L tx : List UInt8)
    (hLen : L.length = 18488) (htx : tx.length = 17545)
    (hWin : ELFRead.window L 0 64 = ⟨⟨ciSkelHdr⟩⟩)
    (hDrop : L.drop 17976 = ciSkelShdrs)
    (hs0 : ELFRead.sliceL L 18488 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 18488 64 17545 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 18488 17616 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 18488 17616 116 = some ⟨⟨ciSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 18488 17736 120 = some ⟨⟨ciSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 18488 17856 43 = some ⟨⟨ciSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 18488 17899 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 18488 17899 71 = some ⟨⟨ciSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkCiRefWorkerObjParam tx) ⟨⟨L⟩⟩ = true := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hSyms, hNote, hProv⟩ := ciSkel_parse_pieces
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hT5, hT7, hNoteName, hNoteType⟩ := ciSkel_meta_checks
  have hS1 : ELF.sectionShapeK false 1 ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK ciSkelSh1; simp [ELF.bytesEq]
  let secsList : List ELFRead.Section :=
    [⟨ciSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩,
     ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩,
     ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩,
     ⟨ciSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7].mapM
      (fun sectionInfo => do
        return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
          ← ELFRead.sliceL L 18488 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hSymSz : (⟨⟨ciSkelSymtab⟩⟩ : ByteArray).size = 120 := ciSkel_lengths.2.2.1
  have hParse : ELFRead.parseL L 18488 =
      some ⟨ciSkelHdrVal, secsList.toArray, ⟨⟨tx⟩⟩,
            ciSkelSymsVal.toArray, #[], ciSkelNoteVal, .ixir2 conIxClaimRoot.hash, none⟩ := by
    have hHdrSC : ciSkelHdrVal.sectionCount = 8 := rfl
    have hHdrSN : ciSkelHdrVal.sectionNames = 7 := rfl
    have hHdrSE : ciSkelHdrVal.sectionEntrySize = 64 := rfl
    have hHdrSO : ciSkelHdrVal.sectionOffset = 17976 := rfl
    have hHasRo : (8 == 9 && 7 == 8) = false := rfl
    have hReq1 : ELFRead.require ((8 == 8 && 7 == 7) || false) = some () := rfl
    have hReq2 : ELFRead.require (64 == 64) = some () := rfl
    have hReq3 : ELFRead.require (decide (17976 + 8 * 64 ≤ 18488)) = some () := rfl
    have hNames : ([ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7].toArray)[7]? = some ciSkelSh7 := rfl
    have hSh7O : ciSkelSh7.offset = 17899 := rfl
    have hSh7S : ciSkelSh7.size = 71 := rfl
    have hSec1 : secsList.toArray[1]? = some ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
    have hSec2 : secsList.toArray[2]? = some ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
    have hSec3 : secsList.toArray[3]? = some ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩ := rfl
    have hSec4 : secsList.toArray[4]? = some ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩ := rfl
    have hSec5 : secsList.toArray[5]? = some ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ := rfl
    have hSh4L : ciSkelSh4.link = 5 := rfl
    have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
    have hDivSym : 120 / 24 = 5 := rfl
    have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
    have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
    have hRela0 : (List.range (0 / 24)).mapM (fun index =>
        ELFRead.relocation ⟨⟨[]⟩⟩ ciSkelSymsVal.toArray (index * 24)) = some [] := rfl
    unfold ELFRead.parseL
    rw [hWin, hHdr, ciOpt_bind_some]
    simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, Bool.false_eq_true, ↓reduceIte, ciOpt_bind_some]
    rw [hDrop, hShdrs, ciOpt_bind_some]
    rw [hNames, ciOpt_bind_some]
    rw [hSh7O, hSh7S, hs7, ciOpt_bind_some]
    rw [hSecs, ciOpt_bind_some]
    rw [hSec1, ciOpt_bind_some]
    rw [hSec4, ciOpt_bind_some]; dsimp only
    rw [hSh4L, hSec5, ciOpt_bind_some]; dsimp only
    rw [hSymSz, hReqSym, ciOpt_bind_some]
    rw [hDivSym, hSyms, ciOpt_bind_some]
    rw [hSec2, ciOpt_bind_some]; dsimp only
    rw [hNilSz, hReqRela, ciOpt_bind_some]
    rw [hRela0, ciOpt_bind_some]
    rw [hSec3, ciOpt_bind_some]; dsimp only
    rw [hNote, ciOpt_bind_some]
    rw [hProv, ciOpt_bind_some]
    rw [ciOpt_pure_eq, ciOpt_bind_some]
    rfl
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkCiRefWorkerObjParam tx) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 17545 := htx
  have hNoteSz : (⟨⟨ciSkelNote⟩⟩ : ByteArray).size = 116 := ciSkel_lengths.2.1
  have hStrSz : (⟨⟨ciSkelStrings.bytes⟩⟩ : ByteArray).size = 43 := ciSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨ciSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 71 := ciSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : ciSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 18488
      ⟨ciSkelHdrVal, secsList.toArray, ⟨⟨tx⟩⟩,
       ciSkelSymsVal.toArray, #[], ciSkelNoteVal, .ixir2 conIxClaimRoot.hash, none⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [secsList, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7,
      hT5, hT7, hNoteName, hNoteType,
      hTxSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [ciSkelHdrVal, ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3,
      ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hExpOk : ELF.exportsOkK (mkCiRefWorkerObjParam tx) = true := by
    unfold ELF.exportsOkK mkCiRefWorkerObjParam
    have h1 : decide (["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (15460 < tx.length) && decide (17168 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkCiRefWorkerObjParam tx) = true := rfl
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hMatch0 : (mkCiRefWorkerObjParam tx).encoded.blockOffsets[(mkCiRefWorkerObjParam tx).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : ciSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 17545⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkCiRefWorkerObjParam, hValidName, hTxEq, hTxSz,
    ELF.optBytesEq, ciSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, conIxProvenance,
    List.map_cons, List.map_nil, List.all_nil, List.cons_append, List.nil_append,
    conIxMk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem ciCheckK_param_eq (tx : List UInt8) (htx : tx.length = 17545) :
    ELF.checkK (mkCiRefWorkerObjParam tx) ⟨⟨ciRefElfParam tx⟩⟩ = true := by
  have ⟨hLen, hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ciElfParam_slices tx htx
  exact ciCheckK_of_slices (ciRefElfParam tx) tx hLen htx hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7

/-- **Headline Theorem 1 (`conIxNativeElf_valid`):**
1. On the emitted 64 B-`B2M16`-provenance combined `conIxRefWorkerObjBytes`
   (`7-root ConIxABI ref kernel + 8,880 B blake2b512_compress_8way_zmm + dual-ingress .ixe v6 / Arena adapter`):
   - `ELF.checkK` (`ELFCheckK`) succeeds (`= true`),
   - `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`,
   - `ELFRead.parse` succeeds with exact 64-byte `B2M16` `Provenance.ixir2 conIxClaimRoot.hash`;
2. `conIxShell` passes `Shell.Program.valid` on ALL three `ConIxNativeElf` configurations
   (`conIxProdConfig32`, `conIxCompactConfig32`, `conIxRefConfig4`);
3. For EVERY emitted `e : EmittedConIxNativeElf cfg` (including Track 1+2's real `IxCC`-compiled `con_ix.o`!),
   `Shell.Valid`, `ELFRead.parse e.linked.objBytes`, `lockXaddStubBytes` (`F0 48 0F C1 07 C3`),
   AND `ldmxcsrStubBytes` (`0x1F80`) hold inside the RX `PT_LOAD` segment! -/
theorem conIxNativeElf_valid :
    ELF.checkK conIxRefWorkerObjInput conIxRefWorkerObjBytes = true ∧
    ELF.check conIxRefWorkerObjInput conIxRefWorkerObjBytes = true ∧
    ELF.Valid conIxRefWorkerObjInput conIxRefWorkerObjBytes ∧
    (∃ view, ELFRead.parse conIxRefWorkerObjBytes = some view ∧
      view.provenance = .ixir2 conIxClaimRoot.hash ∧ conIxClaimRoot.hash.size = 64) ∧
    (conIxShell { config := conIxProdConfig32 }).valid = true ∧
    (conIxShell { config := conIxCompactConfig32 }).valid = true ∧
    (conIxShell { config := conIxRefConfig4 }).valid = true ∧
    (∀ {cfg : ConIxShellConfig} (e : EmittedConIxNativeElf cfg),
      Shell.Valid ((mkConIxInput e.linked.objBytes cfg).frame.code
          (fileBase + e.shellCert.checked.plan.placement.dataOffset))
        e.shellCert.checked.bytes e.shellCert.checked.plan.placement.shellOffset
        (ixckExportAt e.linked.objBytes e.shellCert.checked.plan.placement) ∧
      (ELFRead.parse e.linked.objBytes).isSome = true ∧
      ELFRead.slice e.shellCert.checked.bytes
        (lockXaddStubOffset e.shellCert.checked.plan.placement) lockXaddStubBytes.size =
        some lockXaddStubBytes ∧
      ELFRead.slice e.shellCert.checked.bytes
        (mxcsrStubOffset e.shellCert.checked.plan.placement) ldmxcsrStubBytes.size =
        some ldmxcsrStubBytes) := by
  have hBytesEq : conIxRefWorkerObjBytes = ⟨⟨ciRefElfParam conIxRefWorkerTextList⟩⟩ := by
    have hW : ELF.writeK conIxRefWorkerObjInput = .ok (ciRefElfParam conIxRefWorkerTextList) := by
      rw [ciWorkerObjInput_eq_param]
      exact ciWriteK_param_eq conIxRefWorkerTextList conIxRefWorkerTextList_length
    exact congrArg (fun x => (⟨⟨ELF.unwrapWriteK x⟩⟩ : ByteArray)) hW
  have hCheckK : ELF.checkK conIxRefWorkerObjInput conIxRefWorkerObjBytes = true := by
    rw [ciWorkerObjInput_eq_param, hBytesEq]
    exact ciCheckK_param_eq conIxRefWorkerTextList conIxRefWorkerTextList_length
  have hCheck : ELF.check conIxRefWorkerObjInput conIxRefWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid conIxRefWorkerObjInput conIxRefWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩,
    ⟨view, hParse, hFields.provenance, conIxClaimRoot_size⟩,
    conIxShell_valid_prod32, conIxShell_valid_compact32, conIxShell_valid_ref4, ?_⟩
  intro cfg e
  obtain ⟨_, _, _, hF⟩ := e.shellCert.checked.valid
  obtain ⟨_, hPO, _⟩ := hF.text
  dsimp [mkConIxInput] at hPO
  exact ⟨e.shellCert.shell, by rw [hPO]; rfl, hF.lockXaddStub, hF.mxcsrStub⟩

/-- **Headline Theorem 2 (`conIxNativeElf_seccomp_and_seal`):**
Certifies dual pre-seccomp ingress (`mmap(PROT_READ)` for `.ixe` v6 + `mmap(RW)/read/mprotect(PROT_READ)`
for pipe/`stdin`/`--olean`) + `PhaseA` `env_region` `mprotect(PROT_READ)` seal + 29-instruction
`seccomp` confinement + 1-instruction `lock xadd` work-stealing across `1T..32T` (up to `64T`)! -/
theorem conIxNativeElf_seccomp_and_seal (s : ConIxShellSpec) :
    (conIxProdConfig32.check = true ∧ conIxCompactConfig32.check = true ∧ conIxRefConfig4.check = true) ∧
    (∀ i < conIxProdConfig32.base.layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (ixckEnvRegionSegment conIxProdConfig32.base)).disjoint
        (ixckWorkerRegion conIxProdConfig32.base i)) ∧
    (CIB.mmapOpen < CIB.mmapMap ∧ CIB.mmapMap < CIB.pipeMmap ∧
      CIB.pipeMmap < CIB.pipeRead ∧ CIB.pipeRead < CIB.sealInput ∧
      CIB.sealInput < CIB.sealEnv ∧ CIB.sealEnv < CIB.prctl ∧
      CIB.prctl < CIB.seccomp ∧ CIB.seccomp < CIB.postSeccomp ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasMprotectSyscall ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.sealInput ∨ idx = CIB.sealEnv) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrOpenat ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.mmapOpen ∨ idx = CIB.oleanOpen) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrMmap ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.mmapMap ∨ idx = CIB.pipeMmap) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrRead ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.pipeRead) ∧
      (∀ (b : Nat) (hb : b < (conIxShell s).blocks.size), CIB.postSeccomp ≤ b →
        (∀ t ∈ ixckBlockTermTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) ∧
        (∀ t ∈ ixckBlockCallTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t))) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Shell.Valid (conIxShell s) image origin ex →
      fileBase + image.size < 2 ^ 64 →
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.sealInput →
        let bl := sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.sealInput bl 4 ∧
          st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
          st'.core.readReg .rsi = UInt64.ofNat s.config.pipeMaxBytes ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .rax = UInt64.ofNat nrMprotect) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.sealEnv →
        let bl := sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.sealEnv bl 4 ∧
          st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
          st'.core.readReg .rsi = UInt64.ofNat s.config.base.envArea ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .rax = UInt64.ofNat nrMprotect) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.mmapMap →
        let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.mmapMap bl 7 ∧
          st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
          st'.core.readReg .rsi = st.core.readReg .r15 ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
          st'.core.readReg .r8 = st.core.readReg .rbx ∧
          st'.core.readReg .r9 = 0 ∧
          st'.core.readReg .rax = UInt64.ofNat nrMmap)) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrRead,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrMprotect,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrMmap,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess) ∧
    (encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07] ∧
      (∀ (batchSize totalTasks : Nat), 1 ≤ batchSize →
        (∀ t < totalTasks,
          ∃ k, k < workStealChunkCount batchSize totalTasks ∧
            (let (lo, hi) := workStealChunk batchSize totalTasks k; lo ≤ t ∧ t < hi) ∧
            (∀ k', k' < workStealChunkCount batchSize totalTasks →
              (let (lo, hi) := workStealChunk batchSize totalTasks k'; lo ≤ t ∧ t < hi) → k' = k)) ∧
        (((List.range (workStealChunkCount batchSize totalTasks)).map fun k =>
            let (lo, hi) := workStealChunk batchSize totalTasks k
            hi - lo).sum = totalTasks))) := by
  have hPre := conIxShell_syscalls_strictly_pre_seccomp s
  have hLx := ixckShell_lock_xadd_decode_encode
  refine ⟨⟨conIxProdConfig32_check, conIxCompactConfig32_check, conIxRefConfig4_check⟩,
    (ixckEnvRegion_disjoint conIxProdConfig32.base conIxProdBase32_check).2.1,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2, conIxShell_postSeccomp_closed s⟩,
    fun hv hfit =>
      ⟨fun st hr => conIxShell_sealInput_byteEval s hv hfit st hr,
       fun st hr => conIxShell_sealEnv_byteEval s hv hfit st hr,
       fun st hr => conIxShell_mmap_byteEval s hv hfit st hr⟩,
    fun a0l a0h a1l a1h a2l a2h =>
      let h := ixckShell_seccomp_kills_mprotect a0l a0h a1l a1h a2l a2h
      ⟨conIxSeccomp_kills_read a0l a0h a1l a1h a2l a2h, h.1, h.2.1, h.2.2.1⟩,
    ⟨hLx.1, hLx.2.2.2⟩⟩

/-- **Headline Theorem 3 (`conIxNativeElf_b2m16_certified`):**
Certifies the verbatim embedded `8,880 B` AVX-512 8-way `B2M16` `LeafKernel`
(`blake2b512_compress_8way_zmm`) inside BOTH the statically certified reference worker AND
ANY linked `ConIxNativeElf`, together with RFC 7693 `B2M16` + `MerkleV1` single-block
personalizations (`ixB2mLeafPersonal`, `ixB2mNodePersonal`, `ixMrkLeafPersonal`, `ixMrkNodePersonal`)! -/
theorem conIxNativeElf_b2m16_certified :
    ((conIxRefWorkerTextList.drop conIxRefB2m16Off).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    (∀ (w : LinkedConIxWorker),
      (w.combinedText.data.toList.drop w.b2m16LeafOff).take blake2b512_compress_8way_zmm.emitList.length =
        blake2b512_compress_8way_zmm.emitList) ∧
    (blake2b512_compress_8way_zmm.emitList.length = 8880) ∧
    (blake2b512_compress_8way_zmm.fpSeq = []) ∧
    (mrkLeafBaseH = initState512 ByteArray.empty ixMrkLeafPersonal ∧
     mrkNodeBaseH = initState512 ByteArray.empty ixMrkNodePersonal) ∧
    (Avx2.Avx512.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 }) ∧
    (∀ {st st' : Avx2.Avx512.Avx512State},
      execAvx512List blake2b512_compress_8way_zmm.avx512Seq st = Except.ok st' →
      (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) ∧
    (∀ off ∈ instructionBoundaryOffsets blake2b512_compress_8way_zmm.body,
      Fp.isDeniedControlAt (blake2b512_compress_8way_zmm.emitList.drop off) = none) ∧
    (∀ {a b c d x y : Avx2.Avx512.Zmm},
      a ≠ b → a ≠ c → a ≠ d → a ≠ x → a ≠ y →
      b ≠ c → b ≠ d → b ≠ x → b ≠ y →
      c ≠ d → c ≠ x → c ≠ y → d ≠ x → d ≠ y →
      ∀ (st : Avx2.Avx512.Avx512State),
        ∃ st', execAvx512List (blake2bG8Way a b c d x y) st = Except.ok st' ∧
          st'.core.registers = st.core.registers ∧ st'.flags = st.flags ∧
          ∀ k : Fin 8,
            (Avx2.Avx512.lane64_512 (st'.readZmm a) k, Avx2.Avx512.lane64_512 (st'.readZmm b) k,
             Avx2.Avx512.lane64_512 (st'.readZmm c) k, Avx2.Avx512.lane64_512 (st'.readZmm d) k) =
            IxCC.Crypto.B2M16.mix
              (Avx2.Avx512.lane64_512 (st.readZmm a) k) (Avx2.Avx512.lane64_512 (st.readZmm b) k)
              (Avx2.Avx512.lane64_512 (st.readZmm c) k) (Avx2.Avx512.lane64_512 (st.readZmm d) k)
              (Avx2.Avx512.lane64_512 (st.readZmm x) k) (Avx2.Avx512.lane64_512 (st.readZmm y) k)) := by
  have hB2Ver := all_shipped_leafKernels_verified blake2b512_compress_8way_zmm (by simp)
  have hZeroFp := crypto_ntt_leafKernels_zero_hwfp
  refine ⟨?_, fun w => w.hLeafSlice, blake2bLeaf_emitList_length_ci, hZeroFp.2.1,
    ⟨rfl, rfl⟩,
    ⟨hB2Ver.2.2.2.1, hB2Ver.2.2.2.2⟩,
    (leafKernel_preserves_callee_saved blake2b512_compress_8way_zmm hB2Ver.1).1,
    hB2Ver.2.2.1,
    fun hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st =>
      blake2bG8Way_sound hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st⟩
  unfold conIxRefWorkerTextList
  exact drop_take_seg_ci conIxRefKernelPad blake2b512_compress_8way_zmm.emitList conIxRefAdapterAssembled.1
    conIxRefB2m16Off blake2b512_compress_8way_zmm.emitList.length conIxRefKernelPad_length rfl

private theorem encodeUnifiedBodyV1_size_lt_ci
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Headline Theorem 4 (`conIxNativeElf_trailer_integrity`):**
For ANY emitted standalone zero-C `ConIxNativeElf` executable `e : EmittedConIxNativeElf cfg`,
proves exact core prefix recovery, strict `0xCC` (`INT3`) RX page-tail trap sled, exact `.ix.cert`
placement, lossless `decodeUnifiedV1`, 64-byte `B2M16` core binding, `conIxClaimRoot`,
`conIxIsaMask`, `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem conIxNativeElf_trailer_integrity {cfg : ConIxShellConfig} (e : EmittedConIxNativeElf cfg) :
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.coreB2m16Root.hash.size = 64 ∧
    e.unifiedCert.payload.publicPropertyClaim = conIxClaimRoot ∧
    e.unifiedCert.payload.isaFeatureMask = conIxIsaMask ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkConIxUnifiedCert cfg e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_ci
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      conIxClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      conIxClaimRoot_size
      conIxIsaMask
      (UInt64.ofNat cfg.base.layout.stack)
      ixckAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkConIxUnifiedCert cfg e.coreBytes)
    (mkConIxUnifiedCert_wf cfg e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

/-! ## Section 8: Standalone `emit-con-ix` CLI Entrypoint -/

private structure EmitCliOpts where
  objPath?      : Option String := none
  profile       : String := "compact32"
  envRegion?    : Option Nat := none
  pipeMax?      : Option Nat := none
  outPath?      : Option String := none
  dumpMlir?     : Option String := none
  dumpA1Ndjson? : Option String := none

private def parseNatCliArg (flag s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"emit-con-ix: {flag} expects a natural number, got '{s}'"

private def parseEmitCliArgs (acc : EmitCliOpts) : List String → Except String EmitCliOpts
  | [] => .ok acc
  | "--obj" :: p :: rest => parseEmitCliArgs { acc with objPath? := some p } rest
  | "--profile" :: pr :: rest => parseEmitCliArgs { acc with profile := pr } rest
  | "--region" :: v :: rest => do
      let n ← parseNatCliArg "--region" v
      parseEmitCliArgs { acc with envRegion? := some n } rest
  | "--env-region" :: v :: rest => do
      let n ← parseNatCliArg "--env-region" v
      parseEmitCliArgs { acc with envRegion? := some n } rest
  | "--region-mb" :: v :: rest => do
      let n ← parseNatCliArg "--region-mb" v
      parseEmitCliArgs { acc with envRegion? := some (n * 2 ^ 20) } rest
  | "--region-gb" :: v :: rest => do
      let n ← parseNatCliArg "--region-gb" v
      parseEmitCliArgs { acc with envRegion? := some (n * 2 ^ 30) } rest
  | "--pipe-max" :: v :: rest => do
      let n ← parseNatCliArg "--pipe-max" v
      parseEmitCliArgs { acc with pipeMax? := some n } rest
  | "-o" :: p :: rest => parseEmitCliArgs { acc with outPath? := some p } rest
  | "--out" :: p :: rest => parseEmitCliArgs { acc with outPath? := some p } rest
  | "--dump-mlir" :: p :: rest => parseEmitCliArgs { acc with dumpMlir? := some p } rest
  | "--dump-a1-ndjson" :: p :: rest => parseEmitCliArgs { acc with dumpA1Ndjson? := some p } rest
  | x :: _ => .error s!"emit-con-ix: unrecognized argument '{x}'"

/-- CLI driver for `lean_exe «emit-con-ix»`. -/
def emitConIxMain (args : List String) : IO UInt32 := do
  match parseEmitCliArgs {} args with
  | .error e =>
    IO.eprintln e
    IO.eprintln "usage: emit-con-ix [--obj <con_ix.o>] [--profile ref4|compact32|prod32] [--region <bytes>|--region-mb <N>|--region-gb <N>] [--pipe-max <bytes>] [-o <con-ix.elf>] [--dump-mlir <out.mlir>] [--dump-a1-ndjson <out.ndjson>]"
    return 1
  | .ok opts =>
    if let some mlirPath := opts.dumpMlir? then
      IO.FS.writeBinFile ⟨mlirPath⟩ conIxStage2CheckProg.encodeWire
      IO.println s!"emit-con-ix: wrote Stage-2 MiniLir verifier ({conIxStage2CheckProg.encodeWire.size} B) -> {mlirPath}"
    if let some ndPath := opts.dumpA1Ndjson? then
      let txt := buildA1Lean4ExportNdjson IxCC.Bootstrap.A1Compiler.a1ElfBytes
      IO.FS.writeFile ⟨ndPath⟩ txt
      IO.println s!"emit-con-ix: wrote lean4export 3.1.0 a1ElfBytes NDJSON ({txt.utf8ByteSize} B) -> {ndPath}"
    if let some outPath := opts.outPath? then
      let cfg0 : ConIxShellConfig ←
        match opts.profile with
        | "ref4" => pure conIxRefConfig4
        | "compact32" => pure conIxCompactConfig32
        | "prod32" => pure conIxProdConfig32
        | other =>
          IO.eprintln s!"emit-con-ix: unknown --profile '{other}' (expected ref4|compact32|prod32)"
          return 1
      let cfg1 : ConIxShellConfig :=
        match opts.envRegion? with
        | some bytes => { cfg0 with base := { cfg0.base with envRegionBytes := bytes } }
        | none => cfg0
      let cfg : ConIxShellConfig :=
        match opts.pipeMax? with
        | some bytes => { cfg1 with pipeMaxBytes := bytes }
        | none => cfg1
      unless cfg.check do
        IO.eprintln s!"emit-con-ix: invalid ConIxShellConfig (env_region={cfg.base.envRegionBytes} B, max={maxIxckEnvRegionBytes} B, pipe_max={cfg.pipeMaxBytes} B)"
        return 1
      let kernelObj ← match opts.objPath? with
        | some p => IO.FS.readBinFile ⟨p⟩
        | none => pure conIxRefKernelObj
      match emitConIxNativeElf kernelObj cfg with
      | .error e =>
        IO.eprintln s!"emit-con-ix: {e}"
        return 1
      | .ok emitted =>
        IO.FS.writeBinFile ⟨outPath⟩ emitted.fullElfBytes
        let _ ← IO.Process.output { cmd := "chmod", args := #["+x", outPath] }
        IO.println s!"emit-con-ix: emitted {outPath} ({emitted.fullElfBytes.size} B; core={emitted.coreBytes.size} B, E9 09={emitted.e909Bytes.size} B, profile={opts.profile}, env_region={cfg.base.envRegionBytes} B)"
    else if opts.dumpMlir?.isNone && opts.dumpA1Ndjson?.isNone then
      IO.eprintln "emit-con-ix: specify at least one of -o <out.elf>, --dump-mlir <out.mlir>, or --dump-a1-ndjson <out.ndjson>"
      return 1
    return 0

end IxCC.X86.Exe.Thread.ConIxNativeElf

def main (args : List String) : IO UInt32 :=
  IxCC.X86.Exe.Thread.ConIxNativeElf.emitConIxMain args
