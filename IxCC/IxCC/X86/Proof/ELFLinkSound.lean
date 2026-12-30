import IxCC.X86.ELFLink
import IxCC.X86.Exe.Write
import IxCC.X86.Exe.Validate
import IxCC.X86.EncodePatch

/-!
# Formal Soundness of Modular Multi-Object Linking (`B12a`)

Proves end-to-end soundness for `IxCC.X86.ELFLink.linkObjects` and
`IxCC.X86.Exe.writeLinkedChecked` strictly inside `[propext, Classical.choice, Quot.sound]`
(zero `sorry`, `admit`, `axiom`, `native_decide`, or `bv_decide`):

1. **Patcher frame & byte-preservation laws** (`patchSigned32_size`,
   `patchSigned32_getElem?_outside`, `patchSigned32_slice_eq`):
   patching a 4-byte `R_X86_64_PC32` slot leaves the `.text` size and every
   byte outside `[offset, offset + 4)` untouched and writes exact little-endian
   `signed32Bytes` inside `[offset, offset + 4)`.
2. **Multi-relocation soundness (`elfLink_reloc_sound`)**:
   for any `Applied symbols relocs before after` with pairwise-disjoint 4-byte
   windows (`RelocsDisjoint relocs`), every byte outside all relocation windows
   is preserved, every `r ∈ relocs` resolves to its symbol with exact signed
   32-bit `S + A - P` displacement in `after`, and for `call rel32` (`addend = -4`),
   `ByteEval.relative` transfers RIP to `ELFLink.address base target`.
3. **Fail-closed unresolved symbol (`elfLink_missing_symbol_fails`)**:
   if any relocation references a symbol mapped to `none`, `ELFLink.apply` can
   never return `.ok`.
4. **Multi-object linking soundness (`linkObjects_reloc_sound`)**:
   every `LinkedUnit` returned by `ELFLink.linkObjects` satisfies size
   preservation, non-relocation byte preservation, and exact relocation readback.
5. **Certified static W^X executable soundness (`writeLinkedChecked_valid_wx` &
   `writeLinkedFor_valid_wx`)**:
   every executable emitted by `Exe.writeLinkedChecked` / `Exe.writeLinkedFor`
   parses as a static x86-64 `ET_EXEC` ELF64 with zero section headers, zero
   `PT_INTERP`, zero `PT_DYNAMIC`, strict W^X on every `PT_LOAD`, non-executable
   `PT_GNU_STACK`, strictly read-only `.rodata` (when present), verbatim
   `B2M16` provenance note and linked `.text`, exact shell & cross-unit
   relocation targets, `Driver.CanonicalOk`, and `Shell.Valid`.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof.ELFLinkSound

open IxCC.X86
open IxCC.X86.ELFLink
open IxCC.X86.Exe

/-! ## `Encode.patchSigned32` frame and slice laws -/

private theorem signed32Bytes_size (v : Int) : (Encode.signed32Bytes v).size = 4 := rfl

private theorem foldl_set_size (bs : ByteArray) (off : Nat) (val : Int) (idxs : List Nat) :
    (idxs.foldl (fun acc i => acc.set! (off + i) ((Encode.signed32Bytes val).get! i)) bs).size =
      bs.size := by
  induction idxs generalizing bs with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp only [ByteArray.size, ByteArray.set!, Array.set!_eq_setIfInBounds,
        Array.size_setIfInBounds]

private theorem getElem?_set!_ne (bs : ByteArray) (idx pos : Nat) (b : UInt8) (hne : idx ≠ pos) :
    (bs.set! idx b)[pos]? = bs[pos]? := by
  change (bs.data.set! idx b)[pos]? = bs.data[pos]?
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hne]

private theorem getElem?_set!_eq (bs : ByteArray) (idx : Nat) (b : UInt8) (hlt : idx < bs.size) :
    (bs.set! idx b)[idx]? = some b := by
  change (bs.data.set! idx b)[idx]? = some b
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [hlt]

private theorem foldl_set_getElem?_outside (bs : ByteArray) (off : Nat) (val : Int)
    (idxs : List Nat) (pos : Nat) (hnot : ∀ i ∈ idxs, off + i ≠ pos) :
    (idxs.foldl (fun acc i => acc.set! (off + i) ((Encode.signed32Bytes val).get! i)) bs)[pos]? =
      bs[pos]? := by
  induction idxs generalizing bs with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun j hj => hnot j (List.mem_cons_of_mem _ hj))]
      exact getElem?_set!_ne bs (off + i) pos _ (hnot i (List.mem_cons_self ..))

private theorem foldl_set_getElem?_mem (bs : ByteArray) (off : Nat) (val : Int)
    (idxs : List Nat) (k : Nat) (hmem : k ∈ idxs) (hnodup : idxs.Nodup)
    (hlt : off + k < bs.size) :
    (idxs.foldl (fun acc i => acc.set! (off + i) ((Encode.signed32Bytes val).get! i)) bs)[off + k]? =
      some ((Encode.signed32Bytes val).get! k) := by
  induction idxs generalizing bs with
  | nil => cases hmem
  | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | hrest
      · rw [foldl_set_getElem?_outside _ off val rest (off + k)]
        · exact getElem?_set!_eq bs (off + k) _ hlt
        · intro j hj heq
          have hjk : j = k := by omega
          exact hnodup.1 (hjk ▸ hj)
      · exact ih _ hrest hnodup.2 (by
          simp only [ByteArray.size, ByteArray.set!, Array.set!_eq_setIfInBounds,
            Array.size_setIfInBounds]
          exact hlt)

/-- `Encode.patchSigned32` preserves byte-array size and guarantees `off + 4 ≤ before.size`. -/
theorem patchSigned32_size {before after : ByteArray} {off : Nat} {val : Int}
    (h : Encode.patchSigned32 before off val = .ok after) :
    after.size = before.size ∧ off + 4 ≤ before.size := by
  unfold Encode.patchSigned32 at h
  split at h
  · rename_i hle
    cases h
    exact ⟨foldl_set_size before off val (List.range 4), hle⟩
  · cases h

/-- `Encode.patchSigned32` leaves every byte outside `[off, off + 4)` untouched. -/
theorem patchSigned32_getElem?_outside {before after : ByteArray} {off : Nat} {val : Int}
    (h : Encode.patchSigned32 before off val = .ok after) {pos : Nat}
    (hout : pos < off ∨ off + 4 ≤ pos) :
    after[pos]? = before[pos]? := by
  unfold Encode.patchSigned32 at h
  split at h
  · cases h
    apply foldl_set_getElem?_outside
    intro i hi
    have hilt := List.mem_range.mp hi
    omega
  · cases h

/-- `Encode.patchSigned32` writes exact byte `j` of `signed32Bytes val` at `off + j` (`j < 4`). -/
theorem patchSigned32_getElem?_inside {before after : ByteArray} {off : Nat} {val : Int}
    (h : Encode.patchSigned32 before off val = .ok after) {j : Nat} (hj : j < 4) :
    after[off + j]? = (Encode.signed32Bytes val)[j]? := by
  unfold Encode.patchSigned32 at h
  split at h
  · rename_i hle
    cases h
    have hmem : j ∈ List.range 4 := List.mem_range.mpr hj
    have hnodup : (List.range 4).Nodup := List.nodup_range
    rw [foldl_set_getElem?_mem before off val (List.range 4) j hmem hnodup (by omega)]
    have hjSz : j < (Encode.signed32Bytes val).size := by rw [signed32Bytes_size]; exact hj
    have hj' : j < (Encode.signed32Bytes val).data.size := hjSz
    change some ((Encode.signed32Bytes val).get! j) = (Encode.signed32Bytes val).data[j]?
    rw [Array.getElem?_eq_getElem hj']
    simp [ByteArray.get!, hjSz]
  · cases h

private theorem byteArray_ext_getElem? {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i, i < a.size → a[i]? = b[i]?) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i ha hb
    have h := hget i ha
    have ha' : a[i]? = some a.data[i] := Array.getElem?_eq_getElem ha
    have hb' : b[i]? = some b.data[i] := Array.getElem?_eq_getElem hb
    rw [ha', hb'] at h
    exact Option.some.inj h

private theorem extract_getElem? (bs : ByteArray) (lo hi i : Nat)
    (hhi : hi ≤ bs.size) (hi_lt : i < hi - lo) :
    (bs.extract lo hi)[i]? = bs[lo + i]? := by
  have hsz : (bs.extract lo hi).size = hi - lo := by
    rw [ByteArray.size_extract]; omega
  have h1 : i < (bs.extract lo hi).data.size := by
    change i < (bs.extract lo hi).size; omega
  have h2 : lo + i < bs.data.size := by
    change lo + i < bs.size; omega
  change (bs.extract lo hi).data[i]? = bs.data[lo + i]?
  rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2]
  congr 1
  exact ByteArray.getElem_extract h1

/-- Reading the 4-byte slice at `off` after `patchSigned32` yields `signed32Bytes val`. -/
theorem patchSigned32_slice_eq {before after : ByteArray} {off : Nat} {val : Int}
    (h : Encode.patchSigned32 before off val = .ok after) :
    ELFRead.slice after off 4 = some (Encode.signed32Bytes val) := by
  obtain ⟨hsz, hle⟩ := patchSigned32_size h
  unfold ELFRead.slice
  rw [ite_eq_left (by omega)]
  congr 1
  apply byteArray_ext_getElem?
  · rw [ByteArray.size_extract, signed32Bytes_size]; omega
  · intro i hi
    have hi4 : i < 4 := by rw [ByteArray.size_extract] at hi; omega
    rw [extract_getElem? after off (off + 4) i (by omega) (by omega)]
    exact patchSigned32_getElem?_inside h hi4

/-! ## Multi-relocation `ELFLink.Applied` soundness (`elfLink_reloc_sound`) -/

/-- Applying any list of `R_X86_64_PC32` relocations preserves `.text` size. -/
theorem applied_size_eq {symbols : Symbols} {relocs : List ELFRead.Relocation}
    {before after : ByteArray} (h : Applied symbols relocs before after) :
    after.size = before.size := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ patched _ ih =>
      exact ih.trans (patchSigned32_size patched).1

/-- Applying relocations preserves every `.text` byte outside all relocation windows. -/
theorem applied_preserves_outside {symbols : Symbols} {relocs : List ELFRead.Relocation}
    {before after : ByteArray} (h : Applied symbols relocs before after) {pos : Nat}
    (hout : ∀ r ∈ relocs, pos < r.offset ∨ r.offset + 4 ≤ pos) :
    after[pos]? = before[pos]? := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ patched _ ih =>
      have h1 := ih (fun r hr => hout r (List.mem_cons_of_mem _ hr))
      have h2 := patchSigned32_getElem?_outside patched (hout _ (List.mem_cons_self ..))
      exact h1.trans h2

/-- **Certified multi-relocation soundness (`elfLink_reloc_sound`)**:
for any `Applied symbols relocs before after` with pairwise-disjoint 4-byte
relocation windows (`RelocsDisjoint relocs`), every relocation `r ∈ relocs`
resolves to a symbol `name ↦ target` (`relocationType = 2`, `fitsSigned32 = true`),
its 4-byte slice in `after` holds the exact little-endian `signed32Bytes (pc32 target r.addend r.offset)`,
every byte `j < 4` matches, and for `call rel32` (`r.addend = -4`), `ByteEval.relative`
from `base + (r.offset + 4)` lands at `ELFLink.address base target`. -/
theorem elfLink_reloc_sound {symbols : Symbols} {relocs : List ELFRead.Relocation}
    {before after : ByteArray} (hdisj : RelocsDisjoint relocs)
    (happ : Applied symbols relocs before after) :
    ∀ r ∈ relocs,
      ∃ name target,
        name.toUTF8 = r.symbolName ∧
        symbols name = some target ∧
        r.relocationType = 2 ∧
        Encode.fitsSigned32 (pc32 target r.addend r.offset) = true ∧
        ELFRead.slice after r.offset 4 = some (Encode.signed32Bytes (pc32 target r.addend r.offset)) ∧
        (r.addend = -4 → ∀ base : Word,
          ByteEval.relative (base + UInt64.ofNat (r.offset + 4))
            (Stream.externalDisplacement (r.offset + 4) target) =
            ELFLink.address base target) := by
  induction happ with
  | nil =>
      intro r hr
      cases hr
  | @cons rel rest before middle after name nameBytes target resolved kind fits patched remaining ih =>
      obtain ⟨hhead, htail⟩ := hdisj
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · refine ⟨name, target, nameBytes, resolved, kind, fits, ?_, ?_⟩
        · have hmidSz := (patchSigned32_size patched).1
          have hle := (patchSigned32_size patched).2
          have haftSz := applied_size_eq remaining
          unfold ELFRead.slice
          rw [ite_eq_left (by omega)]
          congr 1
          apply byteArray_ext_getElem?
          · rw [ByteArray.size_extract, signed32Bytes_size]; omega
          · intro j hj
            have hj4 : j < 4 := by rw [ByteArray.size_extract] at hj; omega
            rw [extract_getElem? after r.offset (r.offset + 4) j (by omega) (by omega)]
            have hpres : after[r.offset + j]? = middle[r.offset + j]? := by
              apply applied_preserves_outside remaining
              intro r' hr'
              rcases hhead r' hr' with hlt | hgt
              · left; omega
              · right; omega
            rw [hpres]
            exact patchSigned32_getElem?_inside patched hj4
        · intro hadd base
          have hfits' : Encode.fitsSigned32 (target - (r.offset + 4 : Nat)) = true := by
            have heq : pc32 target r.addend r.offset = target - (r.offset + 4 : Nat) := by
              unfold pc32; rw [hadd]; omega
            rwa [heq] at fits
          exact external_resolves base (r.offset + 4) target hfits'
      · exact ih htail r hmem

/-- **Fail-closed unresolved symbol theorem**: if any relocation in `relocs` names
a UTF-8 symbol mapped to `none` under `symbols`, `ELFLink.apply` cannot succeed. -/
theorem elfLink_missing_symbol_fails {symbols : Symbols} {relocs : List ELFRead.Relocation}
    {before : ByteArray} {r : ELFRead.Relocation} {name : String}
    (hmem : r ∈ relocs) (hutf : name.toUTF8 = r.symbolName)
    (hmiss : symbols name = none) :
    ∀ app, ELFLink.apply symbols relocs before ≠ .ok app := by
  intro app hok
  have ⟨name', target, hutf', hres⟩ := app.applied.resolves r hmem
  have hnameEq : name' = name := String.toByteArray_inj.mp (hutf'.trans hutf.symm)
  rw [hnameEq, hmiss] at hres
  cases hres

/-- **Multi-object linker soundness (`linkObjects_reloc_sound`)**: every `LinkedUnit`
returned by `ELFLink.linkObjects` preserves `.text` size, preserves every non-relocation
byte of `unit.rawText`, and writes the exact signed 32-bit `S + A - P` displacement for
every cross-unit `R_X86_64_PC32` relocation. -/
theorem linkObjects_reloc_sound {objects : List ByteArray} {unit : LinkedUnit}
    (_h : linkObjects objects = .ok unit) :
    unit.mergedText.size = unit.rawText.size ∧
    (∀ pos, (∀ r ∈ unit.relocations, pos < r.offset ∨ r.offset + 4 ≤ pos) →
      unit.mergedText[pos]? = unit.rawText[pos]?) ∧
    (∀ r ∈ unit.relocations,
      ∃ name target,
        name.toUTF8 = r.symbolName ∧
        unit.symbols.lookup name = some target ∧
        r.relocationType = 2 ∧
        Encode.fitsSigned32 (pc32 (Int.ofNat target) r.addend r.offset) = true ∧
        ELFRead.slice unit.mergedText r.offset 4 =
          some (Encode.signed32Bytes (pc32 (Int.ofNat target) r.addend r.offset))) := by
  refine ⟨applied_size_eq unit.applied,
    fun pos hout => applied_preserves_outside unit.applied hout, ?_⟩
  intro r hr
  obtain ⟨name, targetInt, hutf, hres, hkind, hfits, hslice, _⟩ :=
    elfLink_reloc_sound unit.relocsDisjoint unit.applied r hr
  unfold lookupSymbol at hres
  cases hlu : unit.symbols.lookup name with
  | none => simp [hlu] at hres
  | some target =>
      simp only [hlu, Option.map_some, Option.some.injEq] at hres
      subst hres
      exact ⟨name, target, hutf, hlu, hkind, hfits, hslice⟩

/-! ## Static W^X zero-`PT_INTERP` / zero-`PT_DYNAMIC` ELF64 Executable Soundness -/

/-- Strict W^X on a program header: never simultaneously executable (`PF_X = 1`)
and writable (`PF_W = 2`). -/
def ProgramHeaderWX (ph : Read.ProgramHeader) : Prop :=
  ¬(ph.flags % 2 = 1 ∧ (ph.flags / 2) % 2 = 1) ∧ (ph.flags &&& 3) ≠ 3

/-- Static W^X zero-`PT_INTERP` / zero-`PT_DYNAMIC` ELF64 executable invariant. -/
structure StaticWX (view : Read.View) (entry : Nat) : Prop where
  isExec : view.header.objectType = 2
  isX86_64 : view.header.machine = 62
  entryExact : view.header.entry = entry
  noSections : view.header.sectionCount = 0
  noInterp : ∀ ph ∈ view.programs, ph.kind ≠ 3
  noDynamic : ∀ ph ∈ view.programs, ph.kind ≠ 2
  loadWX : ∀ ph ∈ view.programs, ph.kind = 1 → ProgramHeaderWX ph
  nonExecStack : ∃ ph ∈ view.programs, ph.kind = 0x6474e551 ∧ ph.flags = 6
  rodataReadOnly : ∀ ph ∈ view.programs, ph.kind = 1 ∧ ph.address = rodataBase → ph.flags = 4

theorem linkedExpectedHeader_eq (p : Placement) :
    linkedExpectedHeader p = expectedHeader p := rfl

theorem linkedExpectedPrograms_eq (L : Layout) (p : Placement) :
    linkedExpectedPrograms L p = expectedPrograms L p := rfl

private theorem expectedProgramsFor_staticWX {segments : List (Nat × Nat)} {p : Placement}
    {view : Read.View}
    (hh : view.header = linkedExpectedHeaderFor (programCountWith segments.length p.hasRodata) p)
    (hp : view.programs = linkedExpectedProgramsFor segments p)
    (hsegNe : ∀ seg ∈ segments, seg.1 ≠ rodataBase) :
    StaticWX view (fileBase + p.shellOffset) := by
  have hmem : ∀ ph ∈ view.programs,
      ph = ⟨1, 5, 0, fileBase, fileBase, p.fileSize, p.fileSize, 0x1000⟩ ∨
      (p.hasRodata = true ∧ ph = ⟨1, 4, p.rodataOffset, rodataBase, rodataBase, p.rodataSize, p.rodataSize, 0x1000⟩) ∨
      (∃ seg ∈ segments, ph = ⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩) ∨
      ph = ⟨4, 4, p.noteOffset, fileBase + p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4⟩ ∨
      ph = ⟨0x6474e551, 6, 0, 0, 0, 0, 0, 16⟩ := by
    intro ph hph
    rw [hp] at hph
    unfold linkedExpectedProgramsFor at hph
    obtain ⟨h, hm, rfl⟩ := List.mem_map.mp hph
    rcases programHeadersFor_mem_iff.mp hm with rfl | ⟨hro, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨hro, rfl⟩)
    · exact .inr (.inr (.inl ⟨seg, hseg, rfl⟩))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inr (.inr rfl)))
  refine ⟨by rw [hh]; rfl, by rw [hh]; rfl, by rw [hh]; rfl, by rw [hh]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro ph hph
    rcases hmem ph hph with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl <;> (dsimp only; decide)
  · intro ph hph
    rcases hmem ph hph with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl <;> (dsimp only; decide)
  · intro ph hph _
    rcases hmem ph hph with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl
    all_goals exact ⟨by dsimp only; decide, by dsimp only; decide⟩
  · refine ⟨⟨0x6474e551, 6, 0, 0, 0, 0, 0, 16⟩, ?_, rfl, rfl⟩
    rw [hp]
    unfold linkedExpectedProgramsFor
    exact List.mem_map.mpr ⟨(0x6474e551, 6, 0, 0, 0, 0, 16),
      programHeadersFor_mem_iff.mpr (.inr (.inr (.inr (.inr rfl)))), rfl⟩
  · intro ph hph ⟨hk, haddr⟩
    rcases hmem ph hph with rfl | ⟨_, rfl⟩ | ⟨seg, hseg, rfl⟩ | rfl | rfl
    · exfalso; simp [fileBase, rodataBase] at haddr
    · rfl
    · exfalso; exact hsegNe seg hseg haddr
    · exfalso; simp at hk
    · exfalso; simp at hk

private theorem layout_segments_ne_rodataBase (L : Layout) :
    ∀ seg ∈ L.segments, seg.1 ≠ rodataBase := by
  intro seg hseg
  unfold Layout.segments at hseg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hseg
  rcases hseg with rfl | rfl
  · dsimp only; decide
  · simp only [Layout.regionStart, dataBase, rodataBase, guardGap]
    omega

/-- **Certified static W^X executable soundness (`writeLinkedChecked_valid_wx`)**:
every executable certified by `Exe.writeLinkedChecked` parses via independent
`Exe.Read.parse` as a static x86-64 `ET_EXEC` ELF64 satisfying strict W^X,
zero `PT_INTERP`, zero `PT_DYNAMIC`, non-executable `PT_GNU_STACK`, strictly
read-only `.rodata` (when present), verbatim `B2M16` provenance note and linked
`.text`, exact shell export calls and cross-unit `R_X86_64_PC32` displacements,
`Driver.CanonicalOk`, and `Shell.Valid`. -/
theorem writeLinkedChecked_valid_wx {input : LinkedInput} {cert : CertifiedLinked input}
    (_h : writeLinkedChecked input = .ok cert) :
    (∃ view, Read.parse cert.bytes = some view ∧
      StaticWX view (fileBase + cert.plan.placement.shellOffset)) ∧
    ELFRead.slice cert.bytes cert.plan.placement.noteOffset cert.plan.placement.noteSize =
      some cert.unit.note ∧
    ELFRead.slice cert.bytes cert.plan.placement.textOffset cert.plan.placement.textSize =
      some cert.unit.mergedText ∧
    (∀ c ∈ cert.plan.calls, ∃ offset, cert.unit.symbols.lookup c.symbol = some offset ∧
      Read.callTarget cert.bytes fileBase c.field =
        some ((fileBase + cert.plan.placement.textOffset + offset : Nat) : Int)) ∧
    (∀ r ∈ cert.unit.relocations, ∃ name target,
      name.toUTF8 = r.symbolName ∧ r.relocationType = 2 ∧
      cert.unit.symbols.lookup name = some target ∧
      Encode.fitsSigned32 (ELFLink.pc32 (Int.ofNat target) r.addend r.offset) = true ∧
      ELFRead.slice cert.bytes (cert.plan.placement.textOffset + r.offset) 4 =
        some (Encode.signed32Bytes (ELFLink.pc32 (Int.ofNat target) r.addend r.offset))) ∧
    (∀ c ∈ cert.plan.calls,
      (input.layout.driver cert.plan.placement.textOffset c.ret).CanonicalOk
        cert.plan.placement.textSize) ∧
    Shell.Valid (input.frame.code (fileBase + cert.plan.placement.dataOffset)) cert.bytes
      cert.plan.placement.shellOffset (linkedExportAt cert.unit cert.plan.placement) := by
  obtain ⟨_, _, _, hf⟩ := cert.valid
  obtain ⟨view, hv, hh, hp⟩ := hf.header
  exact ⟨⟨view, hv, expectedProgramsFor_staticWX hh hp (layout_segments_ne_rodataBase input.layout)⟩,
    hf.note, hf.text, hf.lands, hf.relocs, cert.contract, cert.shell⟩

/-- Arbitrary-frame static W^X soundness for `Exe.writeLinkedFor`. -/
theorem writeLinkedFor_valid_wx {f : Frame} {objects : List ByteArray}
    {cert : CheckedLinked f objects}
    (_h : writeLinkedFor f objects = .ok cert)
    (hsegNe : ∀ seg ∈ f.segments, seg.1 ≠ rodataBase) :
    (∃ view, Read.parse cert.bytes = some view ∧
      StaticWX view (fileBase + cert.plan.placement.shellOffset)) ∧
    ELFRead.slice cert.bytes cert.plan.placement.noteOffset cert.plan.placement.noteSize =
      some cert.unit.note ∧
    ELFRead.slice cert.bytes cert.plan.placement.textOffset cert.plan.placement.textSize =
      some cert.unit.mergedText ∧
    Shell.Valid (f.code (fileBase + cert.plan.placement.dataOffset)) cert.bytes
      cert.plan.placement.shellOffset (linkedExportAt cert.unit cert.plan.placement) := by
  obtain ⟨_, _, _, hf⟩ := cert.valid
  obtain ⟨view, hv, hh, hp⟩ := hf.header
  exact ⟨⟨view, hv, expectedProgramsFor_staticWX hh hp hsegNe⟩, hf.note, hf.text, cert.shell⟩

end IxCC.X86.Proof.ELFLinkSound
