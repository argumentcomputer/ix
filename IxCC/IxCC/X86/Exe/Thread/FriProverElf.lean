/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.X86.Exe.Thread.FriProverElfAsm

/-!
# `IxCC.X86.Exe.Thread.FriProverElf`: Static Certification Theorems & Barrel Re-Export

Re-exports `FriProverElfRef` and `FriProverElfAsm` and proves Section 7 certification theorems.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.FriProverElf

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

/-- **`P1-2` Mandatory `zkSeed.size ≥ 32` & Non-Zero Prefix Fail-Closed Theorem (`friZkSeed_fail_closed`):**
Any empty, `< 32`-byte, or all-zero-32B-prefix seed fails closed across
`validateFriZkSeed`, `RefCsprng.init`, `proveFriRef true`, and `emitFriProverElfWithSeed`. -/
theorem friZkSeed_fail_closed (s : ByteArray)
    (hBad : s.size < minFriZkSeedBytes ∨ friZkSeedPrefixNonZero s = false) :
    (validateFriZkSeed s).isOk = false ∧
    RefCsprng.init s = none ∧
    proveFriRef true s = none ∧
    (emitFriProverElfWithSeed s).isOk = false := by
  have hCond : (decide (s.size < minFriZkSeedBytes) || !friZkSeedPrefixNonZero s) = true := by
    rcases hBad with hlt | hz
    · simp [hlt]
    · simp [hz]
  have hInit : RefCsprng.init s = none := by
    unfold RefCsprng.init
    simp [hCond]
  have hVal : (validateFriZkSeed s).isOk = false := by
    unfold validateFriZkSeed
    rcases hBad with hlt | hz
    · simp [hlt, Except.isOk, Except.toBool]
    · by_cases hlt : s.size < minFriZkSeedBytes
      · simp [hlt, Except.isOk, Except.toBool]
      · simp [hlt, hz, Except.isOk, Except.toBool]
  have hValErr : ∃ e, validateFriZkSeed s = .error e := by
    cases h : validateFriZkSeed s with
    | error e => exact ⟨e, rfl⟩
    | ok _ => rw [h] at hVal; cases hVal
  refine ⟨hVal, hInit, ?_, ?_⟩
  · dsimp only [proveFriRef]
    rw [ite_eq_left rfl, hInit]
    rfl
  · obtain ⟨e, he⟩ := hValErr
    dsimp only [emitFriProverElfWithSeed]
    rw [he]
    rfl

private def mkFriWorkerObjParam (tx ro : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 15706]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := friWorkerProvenance
    rodata := some ⟨⟨ro⟩⟩
    rodataExports := [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] }

private theorem friRodataList_length : friRodataList.length = 8128 := friRodata_size

private theorem friWorkerObjInput_eq_param :
    friWorkerObjInput = mkFriWorkerObjParam friWorkerTextList friRodataList := by
  unfold friWorkerObjInput mkFriWorkerObjParam
  rw [friWorkerEntryOff_eq, friRodata_size]
  rfl

private def friSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_worker", "cryptix_fri_rodata"]

private def friSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesWithRodataK

private def friSkelNote : List UInt8 :=
  ELF.provenanceNoteK friWorkerProvenance

private def friSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 19544 0 "cx_init" [("cx_worker", 15706)]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] [] friSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def friSkelHdr : List UInt8 := ELF.elfHeaderK 28096 9 8

private def friSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 19544, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 19608, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 19608, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 19728, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 19848, size := 38, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 19886, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 1, flags := 0x2, offset := 19888, size := 8128, alignment := 8 } ++
  ELF.sectionHeaderK { name := 69, sectionType := 3, offset := 28016, size := 79, alignment := 1 }

private def friSkelMid : List UInt8 :=
  friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab ++ friSkelStrings.bytes ++ ELF.zerosK 2

private def friSkelTail : List UInt8 :=
  friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs

private def friElfObjParam (tx ro : List UInt8) : List UInt8 :=
  friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelTail

private theorem friSkel_lengths :
    friSkelHdr.length = 64 ∧
    friSkelNote.length = 116 ∧
    friSkelSymtab.length = 120 ∧
    friSkelStrings.bytes.length = 38 ∧
    friSkelSectionStrings.bytes.length = 79 ∧
    friSkelShdrs.length = 576 ∧
    friSkelMid.length = 280 ∧
    friSkelTail.length = 656 := by
  have hNote : friSkelNote.length = 116 := ELF.provenanceNoteK_ixir2_length _
  have hRest : friSkelHdr.length = 64 ∧ friSkelSymtab.length = 120 ∧
      friSkelStrings.bytes.length = 38 ∧ friSkelSectionStrings.bytes.length = 79 ∧
      friSkelShdrs.length = 576 ∧ friSkelTail.length = 656 := by decide +kernel
  have hMid : friSkelMid.length = 280 := by
    simp only [friSkelMid, List.length_append, hNote, hRest.2.1, hRest.2.2.1,
      ELF.zerosK, List.length_replicate]
  exact ⟨hRest.1, hNote, hRest.2.1, hRest.2.2.1, hRest.2.2.2.1, hRest.2.2.2.2.1, hMid, hRest.2.2.2.2.2⟩

private theorem friSkel_symtab_ok :
    ELF.symbolBytesK 19544 0 "cx_init" [("cx_worker", 15706)]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] [] friSkelStrings =
      .ok friSkelSymtab := rfl

private theorem friSkel_shstr_offsets :
    ELF.requireOffsetK friSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK friSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK friSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK friSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK friSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK friSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK friSkelSectionStrings ".rodata" = .ok 61 ∧
    ELF.requireOffsetK friSkelSectionStrings ".shstrtab" = .ok 69 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem friWriteK_param_eq (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    ELF.writeK (mkFriWorkerObjParam tx ro) = .ok (friElfObjParam tx ro) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _, _, _⟩ := friSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := friSkel_shstr_offsets
  have hCheckRo : ELF.checkRodataExportsK 8128 [] ["cx_init", "cx_worker", "cryptix_fri_rodata"]
      [{ name := "cryptix_fri_rodata", offset := 0, size := 8128 }] = .ok () := rfl
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 15706], relocations := #[] }
      [] ["cx_init", "cx_worker", "cryptix_fri_rodata"] [("cx_worker", 1)] =
      .ok [("cx_worker", 15706)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv : (!ELF.validNameK "cx_worker") = false := by decide
    have hd : ([].contains "cx_worker" || ["cx_init", "cx_worker", "cryptix_fri_rodata"].count "cx_worker" != 1) = false := by decide
    have hOff1 : ([0, 15706] : List Nat)[(1 : UInt32).toNat]? = some 15706 := rfl
    have hlt : ¬ (tx.length ≤ 15706) := by omega
    simp only [hv, hd, hOff1, hlt, Bool.false_eq_true, ↓reduceIte, ELF.concatMapK, List.append_nil]
  have hOffs :
      ELF.alignUp16 64 = 64 ∧ ELF.alignUp8 (64 + 19544) = 19608 ∧ ELF.alignUp4 (19608 + 0) = 19608 ∧
      ELF.alignUp8 (19608 + 116) = 19728 ∧ 19728 + 120 = 19848 ∧ 19848 + 38 = 19886 ∧
      ELF.alignUp8 19886 = 19888 ∧ 19888 + 8128 = 28016 ∧ ELF.alignUp8 (28016 + 79) = 28096 := by decide
  have hW := ELF.writeK_rodata_noReloc_eq (mkFriWorkerObjParam tx ro) ⟨⟨ro⟩⟩
    19544 8128 0 116 120 38 79
    64 19608 19608 19728 19848 19886 19888 28016 28096
    [("cx_worker", 15706)] friSkelStrings friSkelSectionStrings friSkelSymtab
    1 7 18 29 37 45 61 69
    rfl rfl (show ELF.validNameK "cx_init" = true by decide) rfl htx hro (by decide) hExpOff hCheckRo
    rfl friSkel_symtab_ok rfl hNote hSym hStr hShstr
    hOffs.1 hOffs.2.1 hOffs.2.2.1 hOffs.2.2.2.1 hOffs.2.2.2.2.1 hOffs.2.2.2.2.2.1
    hOffs.2.2.2.2.2.2.1 hOffs.2.2.2.2.2.2.2.1 hOffs.2.2.2.2.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ho1 ho2 ho3 ho4 ho5 ho6 ho7 ho8
  rw [hW]
  apply congrArg Except.ok
  change friSkelHdr ++ ELF.zerosK 0 ++ tx ++ ELF.zerosK 0 ++ ELF.zerosK 0 ++ friSkelNote ++
    ELF.zerosK 4 ++ friSkelSymtab ++ ELF.zerosK 0 ++ friSkelStrings.bytes ++ ELF.zerosK 2 ++ ro ++
    ELF.zerosK 0 ++ friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs =
    friSkelHdr ++ tx ++ (friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab ++ friSkelStrings.bytes ++ ELF.zerosK 2) ++
    ro ++ (friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs)
  simp only [show ELF.zerosK 0 = [] from rfl, List.append_nil, List.append_assoc]

private theorem drop_take_seg (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem friElfObjParam_len (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    (friElfObjParam tx ro).length = 28672 := by
  have ⟨hHdr, _, _, _, _, _, hMid, hTail⟩ := friSkel_lengths
  simp only [friElfObjParam, List.length_append, hHdr, htx, hMid, hro, hTail]

private theorem friElfObjParam_slices (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    let L := friElfObjParam tx ro
    ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩ ∧
    L.drop 28096 = friSkelShdrs ∧
    ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩ ∧
    ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩ ∧
    ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _, hMid, _⟩ := friSkel_lengths
  have hz1 : (ELF.zerosK 1).length = 1 := rfl
  have hz2 : (ELF.zerosK 2).length = 2 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ELFRead.window friElfObjParam
    have h1 := drop_take_seg [] friSkelHdr (tx ++ friSkelMid ++ ro ++ friSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold friElfObjParam friSkelTail
    have hpre : (friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelSectionStrings.bytes ++ ELF.zerosK 1).length = 28096 := by
      simp only [List.length_append, hHdr, htx, hMid, hro, hShstr, hz1]
    have hassoc : friSkelHdr ++ tx ++ friSkelMid ++ ro ++ (friSkelSectionStrings.bytes ++ ELF.zerosK 1 ++ friSkelShdrs) =
        (friSkelHdr ++ tx ++ friSkelMid ++ ro ++ friSkelSectionStrings.bytes ++ ELF.zerosK 1) ++ friSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam
    have h1 := drop_take_seg friSkelHdr tx (friSkelMid ++ ro ++ friSkelTail) 64 19544 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx).length = 19608 := by
      simp only [List.length_append, hHdr, htx]
    have h1 := drop_take_seg (friSkelHdr ++ tx) friSkelNote
      (ELF.zerosK 4 ++ friSkelSymtab ++ friSkelStrings.bytes ++ ELF.zerosK 2 ++ ro ++ friSkelTail) 19608 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4).length = 19728 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4) friSkelSymtab
      (friSkelStrings.bytes ++ ELF.zerosK 2 ++ ro ++ friSkelTail) 19728 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelMid
    have hpre : (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab).length = 19848 := by
      simp only [List.length_append, hHdr, htx, hNote, hz4, hSym]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelNote ++ ELF.zerosK 4 ++ friSkelSymtab)
      friSkelStrings.bytes (ELF.zerosK 2 ++ ro ++ friSkelTail) 19848 38 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL friElfObjParam
    have hpre : (friSkelHdr ++ tx ++ friSkelMid).length = 19888 := by
      simp only [List.length_append, hHdr, htx, hMid]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelMid) ro friSkelTail 19888 8128 hpre hro
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL friElfObjParam friSkelTail
    have hpre : (friSkelHdr ++ tx ++ friSkelMid ++ ro).length = 28016 := by
      simp only [List.length_append, hHdr, htx, hMid, hro]
    have h1 := drop_take_seg (friSkelHdr ++ tx ++ friSkelMid ++ ro) friSkelSectionStrings.bytes
      (ELF.zerosK 1 ++ friSkelShdrs) 28016 79 hpre hShstr
    simpa [List.append_assoc] using h1

private def friSkelHdrVal : ELFRead.Header := ELF.expectedHeader 28096 true

private def friSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def friSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 19544, 0, 0, 16, 0⟩
private def friSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 19608, 0, 4, 1, 8, 24⟩
private def friSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 19608, 116, 0, 0, 4, 0⟩
private def friSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 19728, 120, 5, 2, 8, 24⟩
private def friSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 19848, 38, 0, 0, 1, 0⟩
private def friSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 19886, 0, 0, 0, 1, 0⟩
private def friSkelSh7 : ELFRead.SectionHeader := ⟨61, 1, 2, 0, 19888, 8128, 0, 0, 8, 0⟩
private def friSkelSh8 : ELFRead.SectionHeader := ⟨69, 3, 0, 0, 28016, 79, 0, 0, 1, 0⟩

private def friSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 19544⟩,
    ⟨9, "cx_worker".toUTF8, 0x12, 0, 1, 15706, 19544 - 15706⟩,
    ⟨19, "cryptix_fri_rodata".toUTF8, 0x11, 0, 7, 0, 8128⟩ ]

private def friSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK friWorkerProvenance⟩⟩⟩

private theorem friSkel_parse_pieces :
    ELFRead.headerK ⟨⟨friSkelHdr⟩⟩ = some friSkelHdrVal ∧
    (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window friSkelShdrs (i * 64) 64) 0) =
      some [friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8] ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
    ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨friSkelSymtab⟩⟩ ⟨⟨friSkelStrings.bytes⟩⟩ (i * 24)) =
      some friSkelSymsVal ∧
    ELFRead.noteK ⟨⟨friSkelNote⟩⟩ = some friSkelNoteVal ∧
    ELFRead.provenanceK friSkelNoteVal.descriptor = some (.ixir2 friClaimRoot.hash) := by
  have hBase :
      ELFRead.headerK ⟨⟨friSkelHdr⟩⟩ = some friSkelHdrVal ∧
      (List.range 9).mapM (fun i => ELFRead.sectionHeader (ELFRead.window friSkelShdrs (i * 64) 64) 0) =
        some [friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8] ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 61 = some ".rodata".toUTF8 ∧
      ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ 69 = some ".shstrtab".toUTF8 ∧
      (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨friSkelSymtab⟩⟩ ⟨⟨friSkelStrings.bytes⟩⟩ (i * 24)) =
        some friSkelSymsVal := by
    decide +kernel
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.2.2.2,
    ELF.noteK_provenanceNoteK_ixir2 _, ELF.provenanceK_bytesK_ixir2 _⟩

private theorem friSkel_meta_checks :
    ELF.sectionShapeK true 0 ⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 2 ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 3 ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 4 ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 5 ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 6 ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK true 8 ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (friSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    friSkelNoteVal.noteType = 0x43495801 := by
  have hBase :
      ELF.sectionShapeK true 0 ⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 2 ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 4 ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 5 ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 6 ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
      ELF.sectionShapeK true 8 ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ = true ∧
      ELF.terminated ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩ = true := by
    decide +kernel
  have hS3 : ∀ d, ELF.sectionShapeK true 3 ⟨friSkelSh3, ".note.ixcc".toUTF8, d⟩ = true := fun _ => rfl
  exact ⟨hBase.1, hBase.2.1, hS3 _, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1,
    hBase.2.2.2.2.2.1, hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2, rfl, rfl⟩

private theorem friOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem friOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem friArray_mk_toList {α : Type} (l : List α) :
    (Array.mk l).toList = l := rfl

private theorem friParseL_of_slices (L tx ro : List UInt8)
    (hWin : ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩)
    (hDrop : L.drop 28096 = friSkelShdrs)
    (hs0 : ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩) :
    ELFRead.parseL L 28672 =
      some ⟨friSkelHdrVal,
            #[⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
              ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
              ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
              ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
              ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
              ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
              ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩],
            ⟨⟨tx⟩⟩, friSkelSymsVal.toArray, #[], friSkelNoteVal, .ixir2 friClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hSyms, hNote, hProv⟩ := friSkel_parse_pieces
  have hSymSz : (⟨⟨friSkelSymtab⟩⟩ : ByteArray).size = 120 := friSkel_lengths.2.2.1
  let secsList : List ELFRead.Section :=
    [⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
     ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
     ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
     ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
     ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8].mapM (fun sectionInfo => do
      return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨friSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
        ← ELFRead.sliceL L 28672 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hHdrSC : friSkelHdrVal.sectionCount = 9 := rfl
  have hHdrSN : friSkelHdrVal.sectionNames = 8 := rfl
  have hHdrSE : friSkelHdrVal.sectionEntrySize = 64 := rfl
  have hHdrSO : friSkelHdrVal.sectionOffset = 28096 := rfl
  have hHasRo : (9 == 9 && 8 == 8) = true := rfl
  have hReq1 : ELFRead.require ((9 == 8 && 8 == 7) || true) = some () := rfl
  have hReq2 : ELFRead.require (64 == 64) = some () := rfl
  have hReq3 : ELFRead.require (decide (28096 + 9 * 64 ≤ 28672)) = some () := rfl
  have hNames : ([friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8].toArray)[8]? = some friSkelSh8 := rfl
  have hSh8O : friSkelSh8.offset = 28016 := rfl
  have hSh8S : friSkelSh8.size = 79 := rfl
  have hSec1 : secsList.toArray[1]? = some ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
  have hSec2 : secsList.toArray[2]? = some ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
  have hSec3 : secsList.toArray[3]? = some ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩ := rfl
  have hSec4 : secsList.toArray[4]? = some ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩ := rfl
  have hSec5 : secsList.toArray[5]? = some ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩ := rfl
  have hSec7 : secsList.toArray[7]? = some ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ := rfl
  have hSh4L : friSkelSh4.link = 5 := rfl
  have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
  have hDivSym : 120 / 24 = 5 := rfl
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
  have hRela0 : (List.range (0 / 24)).mapM (fun index =>
      ELFRead.relocation ⟨⟨[]⟩⟩ friSkelSymsVal.toArray (index * 24)) = some [] := rfl
  unfold ELFRead.parseL
  rw [hWin, hHdr, friOpt_bind_some]
  simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, ↓reduceIte, friOpt_bind_some]
  rw [hDrop, hShdrs, friOpt_bind_some]
  rw [hNames, friOpt_bind_some]
  rw [hSh8O, hSh8S, hs8, friOpt_bind_some]
  rw [hSecs, friOpt_bind_some]
  rw [hSec1, friOpt_bind_some]
  rw [hSec4, friOpt_bind_some]; dsimp only
  rw [hSh4L, hSec5, friOpt_bind_some]; dsimp only
  rw [hSymSz, hReqSym, friOpt_bind_some]
  rw [hDivSym, hSyms, friOpt_bind_some]
  rw [hSec2, friOpt_bind_some]; dsimp only
  rw [hNilSz, hReqRela, friOpt_bind_some]
  rw [hRela0, friOpt_bind_some]
  rw [hSec3, friOpt_bind_some]; dsimp only
  rw [hNote, friOpt_bind_some]
  rw [hProv, friOpt_bind_some]
  rw [hSec7, friOpt_bind_some]
  rw [friOpt_pure_eq, friOpt_bind_some]
  rfl

private theorem friCheckK_of_slices (L tx ro : List UInt8)
    (hLen : L.length = 28672) (htx : tx.length = 19544) (hro : ro.length = 8128)
    (hWin : ELFRead.window L 0 64 = ⟨⟨friSkelHdr⟩⟩)
    (hDrop : L.drop 28096 = friSkelShdrs)
    (hs0 : ELFRead.sliceL L 28672 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 28672 64 19544 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 28672 19608 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 28672 19608 116 = some ⟨⟨friSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 28672 19728 120 = some ⟨⟨friSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 28672 19848 38 = some ⟨⟨friSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 28672 19886 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 28672 19888 8128 = some ⟨⟨ro⟩⟩)
    (hs8 : ELFRead.sliceL L 28672 28016 79 = some ⟨⟨friSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkFriWorkerObjParam tx ro) ⟨⟨L⟩⟩ = true := by
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS8, hT5, hT8, hNoteName, hNoteType⟩ := friSkel_meta_checks
  have hS1 : ELF.sectionShapeK true 1 ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK friSkelSh1; simp [ELF.bytesEq]
  have hS7 : ELF.sectionShapeK true 7 ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK friSkelSh7; simp [ELF.bytesEq]
  have hParse := friParseL_of_slices L tx ro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkFriWorkerObjParam tx ro) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hExpOk : ELF.exportsOkK (mkFriWorkerObjParam tx ro) = true := by
    unfold ELF.exportsOkK mkFriWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_worker"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (15706 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkFriWorkerObjParam tx ro) = true := by
    unfold ELF.rodataExportsOkK mkFriWorkerObjParam
    have h1 : decide (["cx_init", "cx_worker", "cryptix_fri_rodata"].Nodup) = true := by decide
    have h2 : (["cryptix_fri_rodata"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (0 + 8128 ≤ ro.length) = true
    rw [hro]; decide
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hRoEq : ELF.optBytesEq (some ⟨⟨ro⟩⟩) (some ⟨⟨ro⟩⟩) = true := by simp [ELF.optBytesEq, ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 19544 := htx
  have hRoSz : (⟨⟨ro⟩⟩ : ByteArray).size = 8128 := hro
  have hNoteSz : (⟨⟨friSkelNote⟩⟩ : ByteArray).size = 116 := friSkel_lengths.2.1
  have hSymSz : (⟨⟨friSkelSymtab⟩⟩ : ByteArray).size = 120 := friSkel_lengths.2.2.1
  have hStrSz : (⟨⟨friSkelStrings.bytes⟩⟩ : ByteArray).size = 38 := friSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨friSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 79 := friSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : friSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 28672
      ⟨friSkelHdrVal,
       #[⟨friSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
         ⟨friSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh3, ".note.ixcc".toUTF8, ⟨⟨friSkelNote⟩⟩⟩,
         ⟨friSkelSh4, ".symtab".toUTF8, ⟨⟨friSkelSymtab⟩⟩⟩,
         ⟨friSkelSh5, ".strtab".toUTF8, ⟨⟨friSkelStrings.bytes⟩⟩⟩,
         ⟨friSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
         ⟨friSkelSh7, ".rodata".toUTF8, ⟨⟨ro⟩⟩⟩,
         ⟨friSkelSh8, ".shstrtab".toUTF8, ⟨⟨friSkelSectionStrings.bytes⟩⟩⟩],
       ⟨⟨tx⟩⟩, friSkelSymsVal.toArray, #[], friSkelNoteVal, .ixir2 friClaimRoot.hash, some ⟨⟨ro⟩⟩⟩ = true := by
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
    simp only [friSkelHdrVal, friSkelSh0, friSkelSh1, friSkelSh2, friSkelSh3, friSkelSh4, friSkelSh5, friSkelSh6, friSkelSh7, friSkelSh8,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hMatch0 : (mkFriWorkerObjParam tx ro).encoded.blockOffsets[(mkFriWorkerObjParam tx ro).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : friSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 19544⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkFriWorkerObjParam, hValidName, hTxEq, hRoEq, hTxSz,
    friSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, friWorkerProvenance,
    List.map_cons, List.map_nil, List.all_nil,
    List.cons_append, List.nil_append,
    friArray_mk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem friCheckK_param_eq (tx ro : List UInt8) (htx : tx.length = 19544) (hro : ro.length = 8128) :
    ELF.checkK (mkFriWorkerObjParam tx ro) ⟨⟨friElfObjParam tx ro⟩⟩ = true := by
  have hLen := friElfObjParam_len tx ro htx hro
  have ⟨hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := friElfObjParam_slices tx ro htx hro
  exact friCheckK_of_slices (friElfObjParam tx ro) tx ro hLen htx hro hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8

private theorem friWorkerObjBytes_eq_param :
    friWorkerObjBytes = ⟨⟨friElfObjParam friWorkerTextList friRodataList⟩⟩ := by
  have hW : ELF.writeK friWorkerObjInput = .ok (friElfObjParam friWorkerTextList friRodataList) := by
    rw [friWorkerObjInput_eq_param]
    exact friWriteK_param_eq friWorkerTextList friRodataList friWorkerTextList_length friRodataList_length
  exact congrArg (fun x => (⟨⟨ELF.unwrapWriteK x⟩⟩ : ByteArray)) hW

/-- **Theorem 1 (`friProverElf_valid`):**
On the emitted 64 B-`B2M16`-provenance `cryptix-fri-prover` ELF64 worker object:
1. `ELF.checkK` (`ELFCheckK`) succeeds (`= true`);
2. `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`;
3. `ELFRead.parse` succeeds (`isSome = true`) with exact 64-byte `B2M16` `Provenance.ixir2`
   and strictly read-only `.rodata` (`SHT_PROGBITS`, `SHF_ALLOC` non-writable non-executable, `8,128 B`). -/
theorem friProverElf_valid :
    ELF.checkK friWorkerObjInput friWorkerObjBytes = true ∧
    ELF.check friWorkerObjInput friWorkerObjBytes = true ∧
    ELF.Valid friWorkerObjInput friWorkerObjBytes ∧
    (ELFRead.parse friWorkerObjBytes).isSome = true ∧
    (∃ view, ELFRead.parse friWorkerObjBytes = some view ∧
      view.provenance = .ixir2 friClaimRoot.hash ∧
      friClaimRoot.hash.size = 64 ∧
      view.rodata = some friRodata) := by
  have hBytesEq : friWorkerObjBytes = ⟨⟨friElfObjParam friWorkerTextList friRodataList⟩⟩ :=
    friWorkerObjBytes_eq_param
  have hCheckK : ELF.checkK friWorkerObjInput friWorkerObjBytes = true := by
    rw [friWorkerObjInput_eq_param, hBytesEq]
    exact friCheckK_param_eq friWorkerTextList friRodataList friWorkerTextList_length friRodataList_length
  have hCheck : ELF.check friWorkerObjInput friWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid friWorkerObjInput friWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩, by rw [hParse]; rfl,
    ⟨view, hParse, hFields.provenance, friClaimRoot_size, hFields.rodata⟩⟩

/-- **Theorem 2 (`friProverElf_seccomp_and_zeroize`):**
Binds BOTH the deterministic KAT (`katMode = true`) and live OS-entropy (`katMode = false`)
`cryptix-fri-prover` `ProverShell` configurations to the full suite of machine-checked
confinement, entropy-hygiene, arena-isolation, and barrier-liveness theorems:
1. `friProverConfig_check`: segment & arena admissibility (`2 MiB` RW shared arena at
   `0x0180_0000_0000`, 4 guarded thread stacks/heaps);
2. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot escape back to
   pre-seccomp blocks;
3. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before
   `prctl`/`seccomp`, and KAT mode emits zero entropy syscalls;
4. `proverShell_seedMix_pre_seccomp_and_auxv_fail_closed`: in-place `BLAKE2b-512("ix/v7zk/seedmix\0")`
   executes strictly pre-seccomp and missing `AT_RANDOM` / failed `getrandom` fail closed to exit 78;
5. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` unconditionally wipes all 64 seed
   bytes `[ctrlBase + 48 .. +112)` to `0` on every exit path while preserving exit code `rdi`;
6. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`: seccomp BPF kills
   post-confinement `getrandom(318)` and `openat(257)` with `SIGSYS`;
7. `proverSharedArena_disjoint` & `barrier_no_deadlock_progress`. -/
theorem friProverElf_seccomp_and_zeroize (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = friProverConfig katMode) :
    (friProverConfig katMode).check = true ∧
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
    (∀ i < (friProverConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (friProverConfig katMode))).disjoint
        (proverWorkerRegion (friProverConfig katMode) i)) ∧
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
  have hDisj := proverSharedArena_disjoint (friProverConfig katMode) (friProverConfig_check katMode)
  refine ⟨friProverConfig_check katMode,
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

/-- **Theorem 3 (`friProverElf_leafKernels_certified`):**
Certifies BOTH embedded AVX-512 leaf kernels inside `friWorkerTextList`:
1. **Verbatim byte-exact embedding** of `blake2b512_compress_8way_zmm.emitList` at
   `friBlake2bLeafOff = 3` and `goldilocks_butterfly_8way_zmm.emitList` at
   `friGoldilocksLeafOff = 8883` inside `friWorkerTextList`;
2. **Functional cryptographic & NTT soundness:** binds directly to `blake2bG8Way_sound`
   (8-way RFC 7693 BLAKE2b-512 quarter-round `mix`) and `goldilocks_butterfly_8way_sound`
   (8-way Goldilocks NTT butterfly modulo `p = 2^64 - 2^32 + 1`);
3. **ABI & binary hygiene:** BOTH kernels satisfy `leafKernel_ends_vzeroupper_ret`,
   `leafKernel_preserves_callee_saved`, `leafKernel_no_denied_control`, and
   `crypto_ntt_leafKernels_zero_hwfp` (strictly ZERO HW FP instructions in crypto/NTT!). -/
theorem friProverElf_leafKernels_certified :
    ((friWorkerTextList.drop friBlake2bLeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    ((friWorkerTextList.drop friGoldilocksLeafOff).take goldilocks_butterfly_8way_zmm.emitList.length =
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
  obtain ⟨tail, hDecomp⟩ := friWorkerTextList_decomp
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
  · rw [friBlake2bLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] : List UInt8).length = 3 := rfl
    have hSeg := drop_take_seg [0x31, 0xC0, 0xC3] blake2b512_compress_8way_zmm.emitList
      (goldilocks_butterfly_8way_zmm.emitList ++ tail) 3 blake2b512_compress_8way_zmm.emitList.length hPre rfl
    simp only [List.append_assoc] at hSeg ⊢
    exact hSeg
  · rw [friGoldilocksLeafOff_eq, hDecomp]
    have hPre : ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList).length = 8883 := by
      simp [blake2bLeaf_emitList_length]
    have hSeg := drop_take_seg ([0x31, 0xC0, 0xC3] ++ blake2b512_compress_8way_zmm.emitList)
      goldilocks_butterfly_8way_zmm.emitList tail 8883 goldilocks_butterfly_8way_zmm.emitList.length hPre rfl
    exact hSeg

private theorem encodeUnifiedBodyV1_size_lt_fri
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

/-- **Theorem 4 (`friProverElf_trailer_integrity`):**
For ANY emitted `cryptix-fri-prover` executable `e : EmittedFriProverElf katMode`
(both KAT `mode = 1` and OS-entropy `mode = 0`), proves the complete red-team hardened
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` integrity contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size, alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes` (covering the entire ELF
   headers, `.text`, and `.rodata`), `publicPropertyClaim = friClaimRoot`,
   `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem friProverElf_trailer_integrity {katMode : Bool} (e : EmittedFriProverElf katMode) :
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
    e.unifiedCert.payload.publicPropertyClaim = friClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkFriUnifiedCert e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_fri
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      friClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      friClaimRoot_size
      friIsaFeatureMask
      (UInt64.ofNat (friProverConfig true).layout.stack)
      friAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkFriUnifiedCert e.coreBytes)
    (mkFriUnifiedCert_wf e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

end IxCC.X86.Exe.Thread.FriProverElf
