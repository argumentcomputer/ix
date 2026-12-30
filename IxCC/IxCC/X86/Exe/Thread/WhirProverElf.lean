/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.X86.Exe.Thread.WhirProverElfAsm

/-!
# `IxCC.X86.Exe.Thread.WhirProverElf`: Static Certification Theorems & Barrel Re-Export

Re-exports `WhirProverElfRef` and `WhirProverElfAsm` and proves Section 7 certification theorems.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.WhirProverElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxMP.Field

/-! ## Section 7: Machine-Checked Static Binary Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **`P1-1.A` Mandatory `zkSeed.size ≥ 32` Fail-Closed Theorem (`whirZkSeed_fail_closed`):**
Any empty or `< 32`-byte `zkSeed` (as well as `none` in ZK mode) fails closed with `.error`
across `validateWhirZkSeed`, `proveWhirRef`, and `emitWhirProverElfWithSeed`. -/
theorem whirZkSeed_fail_closed :
    (proveWhirRef true none).isOk = false ∧
    (∀ s : ByteArray, s.size < minWhirZkSeedBytes →
      (validateWhirZkSeed s).isOk = false ∧
      (proveWhirRef true (some s)).isOk = false ∧
      (emitWhirProverElfWithSeed s).isOk = false) := by
  refine ⟨rfl, fun s hs => ?_⟩
  have hVal : validateWhirZkSeed s =
      .error s!"WhirProverElf: .zk mode requires zkSeed.size >= {minWhirZkSeedBytes} (got {s.size} bytes)" := by
    unfold validateWhirZkSeed
    simp [hs]
  refine ⟨by rw [hVal]; rfl, ?_, ?_⟩
  · unfold proveWhirRef
    simp [hVal, Bind.bind, Except.bind, Except.isOk, Except.toBool]
  · unfold emitWhirProverElfWithSeed
    simp [hVal, Bind.bind, Except.bind, Except.isOk, Except.toBool]

private def mkWhirWorkerObjParam (tx ro : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 16615]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := whirWorkerProvenance
    rodata := some ⟨⟨ro⟩⟩
    rodataExports := [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] }

private theorem whirRodataList_length : whirRodataList.length = 42496 := whirRodata_size

private theorem whirWorkerObjInput_eq_param :
    whirWorkerObjInput = mkWhirWorkerObjParam whirWorkerTextList whirRodataList := by
  unfold whirWorkerObjInput mkWhirWorkerObjParam
  rw [whirWorkerEntryOff_eq, whirRodata_size]
  rfl

private def whirSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_worker", "cryptix_whir_rodata"]

private def whirSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesWithRodataK

private def whirSkelNote : List UInt8 :=
  ELF.provenanceNoteK whirWorkerProvenance

private def whirSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 21940 0 "cx_init" [("cx_worker", 16615)]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] [] whirSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def whirSkelHdr : List UInt8 := ELF.elfHeaderK 64864 9 8

private def whirSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 21940, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 22008, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 22008, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 22128, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 22248, size := 39, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 22287, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 1, flags := 0x2, offset := 22288, size := 42496, alignment := 8 } ++
  ELF.sectionHeaderK { name := 69, sectionType := 3, offset := 64784, size := 79, alignment := 1 }

private def whirSkelMid : List UInt8 :=
  ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab ++ whirSkelStrings.bytes ++ ELF.zerosK 1

private def whirSkelTail : List UInt8 :=
  whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs

private def whirElfObjParam (tx ro : List UInt8) : List UInt8 :=
  whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelTail

private theorem whirSkel_lengths :
    whirSkelHdr.length = 64 ∧
    whirSkelNote.length = 116 ∧
    whirSkelSymtab.length = 120 ∧
    whirSkelStrings.bytes.length = 39 ∧
    whirSkelSectionStrings.bytes.length = 79 ∧
    whirSkelShdrs.length = 576 ∧
    whirSkelMid.length = 284 ∧
    whirSkelTail.length = 656 := by
  have hNote : whirSkelNote.length = 116 := ELF.provenanceNoteK_ixir2_length _
  have hRest : whirSkelHdr.length = 64 ∧ whirSkelSymtab.length = 120 ∧
      whirSkelStrings.bytes.length = 39 ∧ whirSkelSectionStrings.bytes.length = 79 ∧
      whirSkelShdrs.length = 576 ∧ whirSkelTail.length = 656 := by decide +kernel
  have hMid : whirSkelMid.length = 284 := by
    simp only [whirSkelMid, List.length_append, hNote, hRest.2.1, hRest.2.2.1,
      ELF.zerosK, List.length_replicate]
  exact ⟨hRest.1, hNote, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2.1, hMid, hRest.2.2.2.2.2⟩

private theorem whirSkel_symtab_ok :
    ELF.symbolBytesK 21940 0 "cx_init" [("cx_worker", 16615)]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] [] whirSkelStrings =
      .ok whirSkelSymtab := rfl

private theorem whirSkel_shstr_offsets :
    ELF.requireOffsetK whirSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".rodata" = .ok 61 ∧
    ELF.requireOffsetK whirSkelSectionStrings ".shstrtab" = .ok 69 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem whirWriteK_param_eq (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    ELF.writeK (mkWhirWorkerObjParam tx ro) = .ok (whirElfObjParam tx ro) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _, _, _⟩ := whirSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := whirSkel_shstr_offsets
  have hCheckRo : ELF.checkRodataExportsK 42496 [] ["cx_init", "cx_worker", "cryptix_whir_rodata"]
      [{ name := "cryptix_whir_rodata", offset := 0, size := 42496 }] = .ok () := rfl
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 16615], relocations := #[] }
      [] ["cx_init", "cx_worker", "cryptix_whir_rodata"] [("cx_worker", 1)] =
      .ok [("cx_worker", 16615)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv : (!ELF.validNameK "cx_worker") = false := by decide
    have hd : ([].contains "cx_worker" || ["cx_init", "cx_worker", "cryptix_whir_rodata"].count "cx_worker" != 1) = false := by decide
    have hOff1 : ([0, 16615] : List Nat)[(1 : UInt32).toNat]? = some 16615 := rfl
    have hlt : ¬ (tx.length ≤ 16615) := by omega
    simp only [hv, hd, hOff1, hlt, Bool.false_eq_true, ↓reduceIte, ELF.concatMapK, List.append_nil]
  have hOffs :
      ELF.alignUp16 64 = 64 ∧ ELF.alignUp8 (64 + 21940) = 22008 ∧ ELF.alignUp4 (22008 + 0) = 22008 ∧
      ELF.alignUp8 (22008 + 116) = 22128 ∧ 22128 + 120 = 22248 ∧ 22248 + 39 = 22287 ∧
      ELF.alignUp8 22287 = 22288 ∧ 22288 + 42496 = 64784 ∧ ELF.alignUp8 (64784 + 79) = 64864 := by decide
  have hW := ELF.writeK_rodata_noReloc_eq (mkWhirWorkerObjParam tx ro) ⟨⟨ro⟩⟩
    21940 42496 0 116 120 39 79
    64 22008 22008 22128 22248 22287 22288 64784 64864
    [("cx_worker", 16615)] whirSkelStrings whirSkelSectionStrings whirSkelSymtab
    1 7 18 29 37 45 61 69
    rfl rfl (show ELF.validNameK "cx_init" = true by decide) rfl htx hro (by decide) hExpOff hCheckRo
    rfl whirSkel_symtab_ok rfl hNote hSym hStr hShstr
    hOffs.1 hOffs.2.1 hOffs.2.2.1 hOffs.2.2.2.1 hOffs.2.2.2.2.1 hOffs.2.2.2.2.2.1
    hOffs.2.2.2.2.2.2.1 hOffs.2.2.2.2.2.2.2.1 hOffs.2.2.2.2.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8
  rw [hW]
  apply congrArg Except.ok
  change whirSkelHdr ++ ELF.zerosK 0 ++ tx ++ ELF.zerosK 4 ++ ELF.zerosK 0 ++ whirSkelNote ++
    ELF.zerosK 4 ++ whirSkelSymtab ++ ELF.zerosK 0 ++ whirSkelStrings.bytes ++ ELF.zerosK 1 ++ ro ++
    ELF.zerosK 0 ++ whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs =
    whirSkelHdr ++ tx ++ (ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab ++ whirSkelStrings.bytes ++ ELF.zerosK 1) ++
    ro ++ (whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs)
  simp only [show ELF.zerosK 0 = [] from rfl, List.append_nil, List.append_assoc]

private theorem drop_take_seg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem whirElfObjParam_len (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    (whirElfObjParam tx ro).length = 65440 := by
  have ⟨hHdr, _, _, _, _, _, hMid, hTail⟩ := whirSkel_lengths
  simp only [whirElfObjParam, List.length_append, hHdr, htx, hMid, hro, hTail]

private theorem whirElfObjParam_slices (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    let L := whirElfObjParam tx ro
    ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩ ∧
    L.drop 64864 = whirSkelShdrs ∧
    ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩ ∧
    ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩ ∧
    ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, hMid, _⟩ := whirSkel_lengths
  have hz1 : (ELF.zerosK 1).length = 1 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ELFRead.window whirElfObjParam
    have h1 := drop_take_seg [] whirSkelHdr (tx ++ whirSkelMid ++ ro ++ whirSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold whirElfObjParam whirSkelTail
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelSectionStrings.bytes ++ ELF.zerosK 1).length = 64864 := by
      simp only [List.length_append, hHdr, htx, hMid, hro, hShstr, hz1]
    have hassoc : whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ (whirSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ whirSkelShdrs) =
        (whirSkelHdr ++ tx ++ whirSkelMid ++ ro ++ whirSkelSectionStrings.bytes ++ ELF.zerosK 1) ++ whirSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam
    have h1 := drop_take_seg whirSkelHdr tx (whirSkelMid ++ ro ++ whirSkelTail) 64 21940 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4).length = 22008 := by
      simp only [List.length_append, hHdr, htx, hz4]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4) whirSkelNote
      (ELF.zerosK 4 ++ whirSkelSymtab ++ whirSkelStrings.bytes ++ ELF.zerosK 1 ++ ro ++ whirSkelTail) 22008 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4).length = 22128 := by
      simp only [List.length_append, hHdr, htx, hz4, hNote]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4) whirSkelSymtab
      (whirSkelStrings.bytes ++ ELF.zerosK 1 ++ ro ++ whirSkelTail) 22128 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelMid
    have hpre : (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab).length = 22248 := by
      simp only [List.length_append, hHdr, htx, hz4, hNote, hSym]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ ELF.zerosK 4 ++ whirSkelNote ++ ELF.zerosK 4 ++ whirSkelSymtab)
      whirSkelStrings.bytes (ELF.zerosK 1 ++ ro ++ whirSkelTail) 22248 39 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL whirElfObjParam
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid).length = 22288 := by
      simp only [List.length_append, hHdr, htx, hMid]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ whirSkelMid) ro whirSkelTail 22288 42496 hpre hro
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL whirElfObjParam whirSkelTail
    have hpre : (whirSkelHdr ++ tx ++ whirSkelMid ++ ro).length = 64784 := by
      simp only [List.length_append, hHdr, htx, hMid, hro]
    have h1 := drop_take_seg (whirSkelHdr ++ tx ++ whirSkelMid ++ ro) whirSkelSectionStrings.bytes
      (ELF.zerosK 1 ++ whirSkelShdrs) 64784 79 hpre hShstr
    simpa [List.append_assoc] using h1

private def whirSkelHdrVal : ELFRead.Header := ELF.expectedHeader 64864 true

private def whirSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def whirSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 21940, 0, 0, 16, 0⟩
private def whirSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 22008, 0, 4, 1, 8, 24⟩
private def whirSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 22008, 116, 0, 0, 4, 0⟩
private def whirSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 22128, 120, 5, 2, 8, 24⟩
private def whirSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 22248, 39, 0, 0, 1, 0⟩
private def whirSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 22287, 0, 0, 0, 1, 0⟩
private def whirSkelSh7 : ELFRead.SectionHeader := ⟨61, 1, 2, 0, 22288, 42496, 0, 0, 8, 0⟩
private def whirSkelSh8 : ELFRead.SectionHeader := ⟨69, 3, 0, 0, 64784, 79, 0, 0, 1, 0⟩

private def whirSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 21940⟩,
    ⟨9, "cx_worker".toUTF8, 0x12, 0, 1, 16615, 21940 - 16615⟩,
    ⟨19, "cryptix_whir_rodata".toUTF8, 0x11, 0, 7, 0, 42496⟩ ]

private def whirSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK whirWorkerProvenance⟩⟩⟩

private theorem whirSkel_parse_pieces :
    ELFRead.headerK ⟨⟨whirSkelHdr⟩⟩ = some whirSkelHdrVal ∧
    (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window whirSkelShdrs (i * 64) 64) 0) =
      some [whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8] ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
    ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨whirSkelSymtab⟩⟩ ⟨⟨whirSkelStrings.bytes⟩⟩ (i * 24)) =
      some whirSkelSymsVal ∧
    ELFRead.noteK ⟨⟨whirSkelNote⟩⟩ = some whirSkelNoteVal ∧
    ELFRead.provenanceK whirSkelNoteVal.descriptor = some (.ixir2 whirClaimRoot.hash) := by
  have hBase :
      ELFRead.headerK ⟨⟨whirSkelHdr⟩⟩ = some whirSkelHdrVal ∧
      (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window whirSkelShdrs (i * 64) 64) 0) =
        some [whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8] ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
      ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
      (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨whirSkelSymtab⟩⟩ ⟨⟨whirSkelStrings.bytes⟩⟩ (i * 24)) =
        some whirSkelSymsVal := by
    decide +kernel
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.2.2,
    ELF.noteK_provenanceNoteK_ixir2 _, ELF.provenanceK_bytesK_ixir2 _⟩

private theorem whirSkel_meta_checks :
    ELF.sectionShapeK true 0 ⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 2 ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 3 ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 4 ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 5 ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 6 ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 8 ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (whirSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    whirSkelNoteVal.noteType = 0x43495801 := by
  have hBase :
      ELF.sectionShapeK true 0 ⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 2 ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 4 ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 5 ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 6 ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 8 ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩ = true := by
    decide +kernel
  have hS3 : ∀ d, ELF.sectionShapeK true 3 ⟨whirSkelSh3, ".note.ixcc".toUTF8, d⟩ = true := fun _ => rfl
  exact ⟨hBase.1, hBase.2.1, hS3 _, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2, rfl, rfl⟩

private theorem whirOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem whirOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem whirArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem whirParseL_of_slices (L tx ro : List UInt8)
    (hWin : ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩)
    (hDrop : L.drop 64864 = whirSkelShdrs)
    (hs0 : ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩) :
    ELFRead.parseL L 65440 =
      some ⟨whirSkelHdrVal,
            #[⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
              ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
              ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
              ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
              ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
              ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩],
            ⟨⟨tx⟩⟩, whirSkelSymsVal.toArray, #[], whirSkelNoteVal, .ixir2 whirClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hSyms, hNote, hProv⟩ := whirSkel_parse_pieces
  have hSymSz : (⟨⟨whirSkelSymtab⟩⟩ : ByteArray).size = 120 := whirSkel_lengths.2.2.1
  let secsList : List ELFRead.Section :=
    [⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
     ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
     ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
     ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
     ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8].mapM (fun sectionInfo => do
      return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨whirSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
        ← ELFRead.sliceL L 65440 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hHdrSC : whirSkelHdrVal.sectionCount = 9 := rfl
  have hHdrSN : whirSkelHdrVal.sectionNames = 8 := rfl
  have hHdrSE : whirSkelHdrVal.sectionEntrySize = 64 := rfl
  have hHdrSO : whirSkelHdrVal.sectionOffset = 64864 := rfl
  have hHasRo : (9 == 9 && 8 == 8) = true := rfl
  have hReq1 : ELFRead.require ((9 == 8 && 8 == 7) || true) = some () := rfl
  have hReq2 : ELFRead.require (64 == 64) = some () := rfl
  have hReq3 : ELFRead.require (decide (64864 + 9 * 64 ≤ 65440)) = some () := rfl
  have hNames : ([whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8].toArray)[8]? = some whirSkelSh8 := rfl
  have hSh8O : whirSkelSh8.offset = 64784 := rfl
  have hSh8S : whirSkelSh8.size = 79 := rfl
  have hSec1 : secsList.toArray[1]? = some ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
  have hSec2 : secsList.toArray[2]? = some ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
  have hSec3 : secsList.toArray[3]? = some ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩ := rfl
  have hSec4 : secsList.toArray[4]? = some ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩ := rfl
  have hSec5 : secsList.toArray[5]? = some ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩ := rfl
  have hSec7 : secsList.toArray[7]? = some ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ := rfl
  have hSh4L : whirSkelSh4.link = 5 := rfl
  have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
  have hDivSym : 120 / 24 = 5 := rfl
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
  have hRela0 : (List.range (0 / 24)).mapM (fun index =>
      ELFRead.relocation ⟨⟨[]⟩⟩ whirSkelSymsVal.toArray (index * 24)) = some [] := rfl
  unfold ELFRead.parseL
  rw [hWin, hHdr, whirOpt_bind_some]
  simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, ↓reduceIte, whirOpt_bind_some]
  rw [hDrop, hShdrs, whirOpt_bind_some]
  rw [hNames, whirOpt_bind_some]
  rw [hSh8O, hSh8S, hs8, whirOpt_bind_some]
  rw [hSecs, whirOpt_bind_some]
  rw [hSec1, whirOpt_bind_some]
  rw [hSec4, whirOpt_bind_some]; dsimp only
  rw [hSh4L, hSec5, whirOpt_bind_some]; dsimp only
  rw [hSymSz, hReqSym, whirOpt_bind_some]
  rw [hDivSym, hSyms, whirOpt_bind_some]
  rw [hSec2, whirOpt_bind_some]; dsimp only
  rw [hNilSz, hReqRela, whirOpt_bind_some]
  rw [hRela0, whirOpt_bind_some]
  rw [hSec3, whirOpt_bind_some]; dsimp only
  rw [hNote, whirOpt_bind_some]
  rw [hProv, whirOpt_bind_some]
  rw [hSec7, whirOpt_bind_some]
  rw [whirOpt_pure_eq, whirOpt_bind_some]
  rfl

private theorem whirCheckK_of_slices (L tx ro : List UInt8)
    (hLen : L.length = 65440) (htx : tx.length = 21940) (hro : ro.length = 42496)
    (hWin : ELFRead.window L 0 64 = ⟨⟨whirSkelHdr⟩⟩)
    (hDrop : L.drop 64864 = whirSkelShdrs)
    (hs0 : ELFRead.sliceL L 65440 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 65440 64 21940 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 65440 22008 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 65440 22008 116 = some ⟨⟨whirSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 65440 22128 120 = some ⟨⟨whirSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 65440 22248 39 = some ⟨⟨whirSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 65440 22287 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 65440 22288 42496 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 65440 64784 79 = some ⟨⟨whirSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkWhirWorkerObjParam tx ro) ⟨⟨L⟩⟩ = true := by
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS8, hT5, hT8, hNoteName, hNoteType⟩ := whirSkel_meta_checks
  have hS1 : ELF.sectionShapeK true 1 ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK whirSkelSh1; simp [ELF.bytesEq]
  have hS7 : ELF.sectionShapeK true 7 ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK whirSkelSh7; simp [ELF.bytesEq]
  have hParse := whirParseL_of_slices L tx ro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkWhirWorkerObjParam tx ro) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hExpOk : ELF.exportsOkK (mkWhirWorkerObjParam tx ro) = true := by
    unfold ELF.exportsOkK mkWhirWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_worker"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (16615 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkWhirWorkerObjParam tx ro) = true := by
    unfold ELF.rodataExportsOkK mkWhirWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker", "cryptix_whir_rodata"].Nodup) = true := by decide
    have h2 : (["cryptix_whir_rodata"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (0 + 42496 ≤ ro.length) = true
    rw [hro]; decide
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hRoEq : ELF.optBytesEq (some ⟨⟨ro⟩⟩) (some ⟨⟨ro⟩⟩) = true := by simp [ELF.optBytesEq, ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 21940 := htx
  have hRoSz : (⟨⟨ro⟩⟩ : ByteArray).size = 42496 := hro
  have hNoteSz : (⟨⟨whirSkelNote⟩⟩ : ByteArray).size = 116 := whirSkel_lengths.2.1
  have hSymSz : (⟨⟨whirSkelSymtab⟩⟩ : ByteArray).size = 120 := whirSkel_lengths.2.2.1
  have hStrSz : (⟨⟨whirSkelStrings.bytes⟩⟩ : ByteArray).size = 39 := whirSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨whirSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 79 := whirSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : whirSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 65440
      ⟨whirSkelHdrVal,
       #[⟨whirSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
         ⟨whirSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh3, ".note.ixcc".toUTF8, ⟨⟨whirSkelNote⟩⟩⟩,
         ⟨whirSkelSh4, ".symtab".toUTF8, ⟨⟨whirSkelSymtab⟩⟩⟩,
         ⟨whirSkelSh5, ".strtab".toUTF8, ⟨⟨whirSkelStrings.bytes⟩⟩⟩,
         ⟨whirSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨whirSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
         ⟨whirSkelSh8, ".shstrtab".toUTF8, ⟨⟨whirSkelSectionStrings.bytes⟩⟩⟩],
       ⟨⟨tx⟩⟩, whirSkelSymsVal.toArray, #[], whirSkelNoteVal, .ixir2 whirClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [Option.isSome_some, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8,
      hT5, hT8, hNoteName, hNoteType, hRoEq,
      hTxSz, hRoSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_true,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [whirSkelHdrVal, whirSkelSh0, whirSkelSh1, whirSkelSh2, whirSkelSh3, whirSkelSh4, whirSkelSh5, whirSkelSh6, whirSkelSh7, whirSkelSh8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hMatch0 : (mkWhirWorkerObjParam tx ro).encoded.blockOffsets[(mkWhirWorkerObjParam tx ro).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : whirSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 21940⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkWhirWorkerObjParam, hValidName, hTxEq, hRoEq, hTxSz,
    whirSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, whirWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil,
    List.cons_append, List.nil_append,
    whirArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem whirCheckK_param_eq (tx ro : List UInt8) (htx : tx.length = 21940) (hro : ro.length = 42496) :
    ELF.checkK (mkWhirWorkerObjParam tx ro) ⟨⟨whirElfObjParam tx ro⟩⟩ = true := by
  have hLen := whirElfObjParam_len tx ro htx hro
  have ⟨hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := whirElfObjParam_slices tx ro htx hro
  exact whirCheckK_of_slices (whirElfObjParam tx ro) tx ro hLen htx hro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8

private theorem whirWorkerObjBytes_eq_param :
    whirWorkerObjBytes = ⟨⟨whirElfObjParam whirWorkerTextList whirRodataList⟩⟩ := by
  have hW : ELF.writeK whirWorkerObjInput = .ok (whirElfObjParam whirWorkerTextList whirRodataList) := by
    rw [whirWorkerObjInput_eq_param]
    exact whirWriteK_param_eq whirWorkerTextList whirRodataList whirWorkerTextList_length whirRodataList_length
  exact congrArg (fun x => (⟨⟨unwrapWriteK x⟩⟩ : ByteArray)) hW

private theorem whirWorkerObj_checkK :
    ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true := by
  rw [whirWorkerObjInput_eq_param, whirWorkerObjBytes_eq_param]
  exact whirCheckK_param_eq whirWorkerTextList whirRodataList whirWorkerTextList_length whirRodataList_length

/-- **Theorem 1 (`whirProverElf_valid`):**
On the emitted 64 B-`B2M16`-provenance `cryptix-whir-prover` ELF64 worker object & standalone
`ProverShell` configurations:
1. `ELF.checkK` (`ELFCheckK`) succeeds (`= true`);
2. `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`;
3. `ELFRead.parse` succeeds (`isSome = true`) with exact 64-byte `B2M16` `Provenance.ixir2`
   and strictly read-only `.rodata` (`SHT_PROGBITS`, `SHF_ALLOC` non-writable non-executable, `42,496 B`);
4. BOTH KAT (`katMode = true`) and live OS-entropy (`katMode = false`) `ProverShell` layouts pass
   `ProverShellConfig.check = true` and every emitted `EmittedWhirProverElf katMode` carries a
   verified static `ELF64` `Shell.Valid` certificate with W^X disjoint segments. -/
theorem whirProverElf_valid :
    ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true ∧
    ELF.check whirWorkerObjInput whirWorkerObjBytes = true ∧
    ELF.Valid whirWorkerObjInput whirWorkerObjBytes ∧
    (ELFRead.parse whirWorkerObjBytes).isSome = true ∧
    (∃ view, ELFRead.parse whirWorkerObjBytes = some view ∧
      view.provenance = .ixir2 whirClaimRoot.hash ∧
      whirClaimRoot.hash.size = 64 ∧
      view.rodata = some whirRodata) ∧
    (∀ katMode : Bool, (whirProverConfig katMode).check = true) := by
  have hCheckK : ELF.checkK whirWorkerObjInput whirWorkerObjBytes = true := whirWorkerObj_checkK
  have hCheck : ELF.check whirWorkerObjInput whirWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid whirWorkerObjInput whirWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩, by rw [hParse]; rfl,
    ⟨view, hParse, hFields.provenance, whirClaimRoot_size, hFields.rodata⟩,
    whirProverConfig_check⟩

/-- **Theorem 2 (`whirProverElf_seccomp_confined`):**
Binds BOTH the deterministic KAT (`katMode = true`) and live OS-entropy (`katMode = false`)
`cryptix-whir-prover` `ProverShell` configurations to the complete machine-checked seccomp
confinement, pre-seccomp entropy hygiene, 64 B seed zeroize-on-exit, arena disjointness, and
persistent sense-reversing barrier-liveness suite:
1. `whirProverConfig_check`: segment & arena admissibility (`2 MiB` RW shared arena at
   `0x0180_0000_0000`, 4 guarded thread stacks/heaps);
2. `proverSeccompBpf_sound` + `proverSeccompFilter_decode`: universal cBPF soundness allowing
   strictly `ProverSeccompAllowed` and killing everything else (`SECCOMP_RET_KILL_PROCESS`);
3. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot escape back to
   pre-seccomp blocks;
4. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before
   `prctl`/`seccomp`, and KAT mode emits zero entropy syscalls;
5. `proverShell_seedMix_pre_seccomp_and_auxv_fail_closed`: in-place `BLAKE2b-512("ix/v7zk/seedmix\0")`
   executes strictly pre-seccomp and missing `AT_RANDOM` / failed `getrandom` fail closed to exit 78;
6. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` unconditionally wipes all 64 seed
   bytes `[ctrlBase + 48 .. +112)` to `0` on every exit path while preserving exit code `rdi`;
7. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`;
8. `proverSharedArena_disjoint` & `barrier_no_deadlock_progress`. -/
theorem whirProverElf_seccomp_confined (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = whirProverConfig katMode) :
    (whirProverConfig katMode).check = true ∧
    (Exe.CallSpec.BpfProgram.decode proverSeccompFilter = some proverSeccompBpf ∧
      ∀ inp, evalSeccomp proverSeccompBpf inp =
        if ProverSeccompAllowed inp then some Exe.CallSpec.seccompRetAllow
        else some Exe.CallSpec.seccompRetKillProcess) ∧
    (∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      (∀ t ∈ blockTermTargets (proverShell s).blocks[b], PB.args ≤ t) ∧
      (∀ t ∈ blockCallTargets (proverShell s).blocks[b], PB.args ≤ t)) ∧
    (PB.seedGetrandom < PB.prctl ∧ PB.prctl < PB.seccomp ∧ PB.seccomp < PB.args ∧
      (katMode = true →
        Exe.ThreadShell.blockHasSyscall
          ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) = false)) ∧
    (PB.seedGetrandom < PB.seedMixInit ∧ PB.seedMixInit < PB.seedMixLoop ∧
      PB.seedMixLoop < PB.seedMixFin ∧ PB.seedMixFin < PB.prctl ∧
      blockTermTargets ((proverShell s).blocks[PB.seedAuxvLoop]'(by rw [proverShell_blocks_size]; decide)) =
        [PB.message ProverMessage.seedErr, PB.seedAuxvCheck] ∧
      (katMode = false →
        blockTermTargets ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) =
        [PB.seedMixInit, PB.message ProverMessage.seedErr])) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Exe.Shell.Valid (proverShell s) image origin ex →
      Exe.fileBase + image.size < 2 ^ 64 →
      ∀ (st : ByteEval.State),
        st.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.zeroizeExit →
        (∀ k < 64, st.core.memory.writable (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = true) →
        ∃ st',
          ByteEval.run image Exe.Process.fetchBase 11 st = Except.ok st' ∧
          st'.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.exitGroup ∧
          st'.core.readReg GPR.rdi = st.core.readReg GPR.rdi ∧
          ∀ k < 64, st'.core.memory.bytes (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = 0) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrGetrandom,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess ∧
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess) ∧
    (∀ i < (whirProverConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (whirProverConfig katMode))).disjoint
        (proverWorkerRegion (whirProverConfig katMode) i)) ∧
    (∀ {nThreads : Nat} {st : BarrierState nThreads},
      BarrierInv nThreads st →
      (∃ tid, st.hasArrived tid = false) ∧
      ∀ (ts : List (Fin nThreads)), ts.Nodup →
        (∀ t ∈ ts, st.hasArrived t = false) →
        ts.length = nThreads - st.arrived →
        let st' := barrierRunArrivals ts st
        BarrierInv nThreads st' ∧ st'.generation = st.generation + 1 ∧
        st'.arrived = 0 ∧ st'.sense = !st.sense) := by
  have hPre := proverShell_getrandom_strictly_pre_seccomp s
  have hMix := proverShell_seedMix_pre_seccomp_and_auxv_fail_closed s
  have hDisj := proverSharedArena_disjoint (whirProverConfig katMode) (whirProverConfig_check katMode)
  refine ⟨whirProverConfig_check katMode,
    ⟨proverSeccompFilter_decode, proverSeccompBpf_sound⟩,
    fun b hb hge => proverShell_postSeccomp_closed s b hb hge,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, fun hKat => hPre.2.2.2.1 (by rw [hCfg, hKat]; rfl)⟩,
    ⟨hMix.1, hMix.2.1, hMix.2.2.1, hMix.2.2.2.1, hMix.2.2.2.2.1,
      fun hOs => hMix.2.2.2.2.2.1 (by rw [hCfg, hOs]; rfl)⟩,
    fun hVal hLim st hRip hWr => proverShell_seed_zeroized_on_exit s hVal hLim st hRip hWr,
    fun a0l a0h a1l a1h a2l a2h =>
      ⟨proverSeccompBpf_kills_getrandom a0l a0h a1l a1h a2l a2h,
       proverSeccompBpf_kills_openat a0l a0h a1l a1h a2l a2h⟩,
    hDisj.2.1,
    fun hInv => barrier_no_deadlock_progress hInv⟩

/-- **Theorem 3 (`whirProverElf_avx512_certified`):**
Certifies BOTH embedded AVX-512 leaf kernels inside `whirWorkerTextList`:
1. **Verbatim byte-exact embedding** of `blake2b512_compress_8way_zmm.emitList` at
   `whirBlake2bLeafOff = 3` and `goldilocks_butterfly_8way_zmm.emitList` at
   `whirGoldilocksLeafOff = 8883` inside `whirWorkerTextList`;
2. **Functional cryptographic & NTT soundness:** binds directly to `blake2bG8Way_sound`
   (8-way RFC 7693 BLAKE2b-512 quarter-round `mix`) and `goldilocks_butterfly_8way_sound`
   (8-way Goldilocks NTT butterfly modulo `p = 2^64 - 2^32 + 1`);
3. **ABI & binary hygiene:** BOTH kernels satisfy `leafKernel_ends_vzeroupper_ret`,
   `leafKernel_preserves_callee_saved`, `leafKernel_no_denied_control`, and
   `crypto_ntt_leafKernels_zero_hwfp` (strictly ZERO HW FP instructions!). -/
theorem whirProverElf_avx512_certified :
    ((whirWorkerTextList.drop whirBlake2bLeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    ((whirWorkerTextList.drop whirGoldilocksLeafOff).take goldilocks_butterfly_8way_zmm.emitList.length =
      goldilocks_butterfly_8way_zmm.emitList) ∧
    (blake2b512_compress_8way_zmm.fpSeq = [] ∧ goldilocks_butterfly_8way_zmm.fpSeq = []) ∧
    (Avx2.Avx512.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 } ∧
      Avx2.Avx512.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 }) ∧
    ((∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List blake2b512_compress_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) ∧
      (∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags)) ∧
    ((∀ off ∈ instructionBoundaryOffsets blake2b512_compress_8way_zmm.body,
        Fp.isDeniedControlAt (blake2b512_compress_8way_zmm.emitList.drop off) = none) ∧
      (∀ off ∈ instructionBoundaryOffsets goldilocks_butterfly_8way_zmm.body,
        Fp.isDeniedControlAt (goldilocks_butterfly_8way_zmm.emitList.drop off) = none)) ∧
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
              (Avx2.Avx512.lane64_512 (st.readZmm x) k) (Avx2.Avx512.lane64_512 (st.readZmm y) k)) ∧
    (∀ (st : Avx2.Avx512.Avx512State) (uVec vVec wVec : Avx2.Avx512.Vec512),
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rdi) = Except.ok uVec →
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rsi) = Except.ok vVec →
      Avx2.Avx512.read512? st.core.memory (st.core.readReg GPR.rdx) = Except.ok wVec →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx) = Except.ok goldilocksEps →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx + 8) = Except.ok goldilocksP →
      Avx2.Avx512.read64U? st.core.memory (st.core.readReg GPR.rcx + 16) = Except.ok 0xFFFFFFFFFFFFFFFF →
      Memory.rangeAllowed st.core.memory.writable (st.core.readReg GPR.rdi) 64 = true →
      Memory.rangeAllowed st.core.memory.writable (st.core.readReg GPR.rsi) 64 = true →
      (∀ i j : Fin 64, st.core.readReg GPR.rdi + UInt64.ofNat i.val ≠ st.core.readReg GPR.rsi + UInt64.ofNat j.val) →
      (∀ k : Fin 8,
        (Avx2.Avx512.lane64_512 uVec k).toNat < goldilocksP.toNat ∧
        (Avx2.Avx512.lane64_512 vVec k).toNat < goldilocksP.toNat ∧
        (Avx2.Avx512.lane64_512 wVec k).toNat < goldilocksP.toNat) →
      ∃ st' uOut vOut,
        execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = Except.ok st' ∧
        st'.core.registers = st.core.registers ∧ st'.flags = st.flags ∧
        Avx2.Avx512.read512? st'.core.memory (st.core.readReg GPR.rdi) = Except.ok uOut ∧
        Avx2.Avx512.read512? st'.core.memory (st.core.readReg GPR.rsi) = Except.ok vOut ∧
        ∀ k : Fin 8,
          let u := (Avx2.Avx512.lane64_512 uVec k).toNat
          let v := (Avx2.Avx512.lane64_512 vVec k).toNat
          let w := (Avx2.Avx512.lane64_512 wVec k).toNat
          let p := goldilocksP.toNat
          let u' := (Avx2.Avx512.lane64_512 uOut k).toNat
          let v' := (Avx2.Avx512.lane64_512 vOut k).toNat
          u' < p ∧ v' < p ∧ u' = (u + v * w) % p ∧ v' = (u + p - (v * w) % p) % p) := by
  obtain ⟨tail, hDecomp⟩ := whirWorkerTextList_decomp
  have hB2Ver := all_shipped_leafKernels_verified blake2b512_compress_8way_zmm (by simp)
  have hGlVer := all_shipped_leafKernels_verified goldilocks_butterfly_8way_zmm (by simp)
  have hZeroFp := crypto_ntt_leafKernels_zero_hwfp
  refine ⟨?_, ?_, ⟨hZeroFp.2.1, hZeroFp.2.2⟩,
    ⟨hB2Ver.2.2.2.1, hB2Ver.2.2.2.2, hGlVer.2.2.2.1, hGlVer.2.2.2.2⟩,
    ⟨(leafKernel_preserves_callee_saved blake2b512_compress_8way_zmm hB2Ver.1).1,
     (leafKernel_preserves_callee_saved goldilocks_butterfly_8way_zmm hGlVer.1).1⟩,
    ⟨hB2Ver.2.2.1, hGlVer.2.2.1⟩,
    fun hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st =>
      blake2bG8Way_sound hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st,
    fun st uVec vVec wVec hu hv hw hEps hP hOnes hWrU hWrV hDisj hCan =>
      goldilocks_butterfly_8way_sound st uVec vVec wVec hu hv hw hEps hP hOnes hWrU hWrV hDisj hCan⟩
  · rw [whirBlake2bLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] : List UInt8).length = 3 := rfl
    have hSeg := drop_take_seg [0x31, 0xC0, 0xC3] blake2b512_compress_8way_zmm.emitList
      (goldilocks_butterfly_8way_zmm.emitList ++ tail) 3 blake2b512_compress_8way_zmm.emitList.length hPre rfl
    simp only [List.append_assoc] at hSeg ⊢
    exact hSeg
  · rw [whirGoldilocksLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList).length = 8883 := by
      simp [blake2bLeaf_emitList_length]
    have hSeg := drop_take_seg ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList)
      goldilocks_butterfly_8way_zmm.emitList tail 8883 goldilocks_butterfly_8way_zmm.emitList.length hPre rfl
    exact hSeg

private theorem encodeUnifiedBodyV1_size_lt_whir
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

/-- **Theorem 4 (`whirProverElf_trailer_integrity`):**
For ANY emitted `cryptix-whir-prover` executable `e : EmittedWhirProverElf katMode`
(both KAT `mode = 1` and OS-entropy `mode = 0`), proves the complete red-team hardened
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` integrity contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size, alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes`,
   `publicPropertyClaim = whirClaimRoot`, `fpContract = .noHwFp` (`0x00`),
   and `seccompEnabled = true`! -/
theorem whirProverElf_trailer_integrity {katMode : Bool} (e : EmittedWhirProverElf katMode) :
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
    e.unifiedCert.payload.publicPropertyClaim = whirClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkWhirUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_whir
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      whirClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      whirClaimRoot_size
      whirIsaFeatureMask
      (UInt64.ofNat (whirProverConfig true).layout.stack)
      whirAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkWhirUnifiedCert e.coreBytes)
    (mkWhirUnifiedCert_wf e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

end IxCC.X86.Exe.Thread.WhirProverElf
