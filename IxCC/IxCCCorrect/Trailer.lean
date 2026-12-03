import IxCC.Exe.Plain.Kept
import IxCC.Exe.CertShaped
import IxCCCorrect.ComposeExit
import IxCCCorrect.Today

/-!
# Shipped `.ix.cert` File Transfer (`IxCCCorrect.Trailer`)

Transfers `LayoutIs`, `Tier1`, `Tier2`, and `CorrectToday` from checked core
executables directly to shipped `.ix.cert` trailered ELF64 files on disk:

- **Structural ELF & loader transfer**:
  - `execImage_checked`, `execImage_trailer`: identifies `execImage` for both
    checked cores (`c.bytes`) and trailered shipped files
    (`shipped.extract 0 (alignUp c.bytes.size 0x1000)`).
  - `layoutIs_checked`, `layoutIs_trailer`: proves `LayoutIs claim exe`.
  - `writable_checked_iff`, `writable_trailer_iff`: proves
    `¬ Writable exe a ↔ OutsideSegments f.segments a`, equating `Kept exe` with
    `OutsideSegments` preservation.
  - `loadedFile_trailer_to_core`: turns any `LoadedFile shipped args s_img` into
    a `HeaderEquiv` core loader state `s_core` satisfying `Loaded c args s_core`
    and `ArgBlock ... (OutsideSegments ∧ CanonicalUser ∧ ¬ HeaderAddr)`.
  - `coreOf_of_checkTrailer`, `binds_of_checkTrailer`: connects `checkTrailer`
    directly to `coreOf` and `Claim.Binds`.
- **Tier 1 on the shipped file**:
  - `plain_exe_tier1_shipped`, `tier1Check_sound_shipped`: proves
    `Tier1 claim envBytes shipped` directly over `LoadedFile shipped` and
    `FileTrace shipped`, closing the shipped-file link of `IxCCCorrect.ComposeExit`.
- **Tier 2 (`SysAllowed ∧ ¬ Unspecified ∧ Kept`) for Plain executables**:
  - `sysAllowed_of_outcome`, `tier2_plain_core`, `tier2_plain_shipped`: proves
    full `Tier2 claim exe` for both checked cores and shipped `.ix.cert` files.
- **Combined Tier 1 + Tier 2 + LayoutIs and shipped-file `CorrectToday`**:
  - `correct_tier1_tier2_shipped`: proves
    `LayoutIs claim shipped ∧ Tier1 claim envBytes shipped ∧ Tier2 claim shipped`.
  - `CorrectTodayShipped`, `correctToday_shipped_of_verifyExeBytes`: eliminates
    the core-vs-shipped gap in `IxCCCorrect.Today`, establishing `PlainExeOutcome`,
    `¬ Unspecified`, and `Kept` directly on the shipped file.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain
open IxCC.Sem (Obs Lang Result)

universe u

/-! ## Structural ELF64, `execImage`, `LayoutIs`, `Writable`, and `Binds` -/

private theorem checked_fileSize_ge64 {f : Frame} {object : ByteArray} (c : Checked f object) :
    64 ≤ c.plan.placement.fileSize := by
  have h64 := (checked_offsets_ge64 c).2.2
  have hfs : c.plan.placement.fileSize = c.plan.placement.shellOffset + c.plan.placement.shellSize := rfl
  omega

private theorem byteArray_extract_full {b : ByteArray} {n : Nat} (hle : b.size ≤ n) :
    b.extract 0 n = b := by
  apply ByteArray.ext
  apply Array.ext
  · change (b.extract 0 n).size = b.size
    rw [ByteArray.size_extract]
    omega
  · intro i h1 h2
    have hget : (b.extract 0 n).data[i]? = b.data[i]? := by
      rw [ByteArray.data_extract, Array.getElem?_extract]
      have hlt : i < min n b.data.size - 0 := by
        change i < b.size at h2
        change i < min n b.size - 0
        omega
      rw [ite_eq_left hlt, Nat.zero_add]
    rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at hget
    exact Option.some.inj hget

private theorem expectedProgramsFor_head {segs : List (Nat × Nat)} {p : Placement} :
    (expectedProgramsFor segs p)[0]? =
      some ⟨1, 5, 0, fileBase, fileBase, p.fileSize, p.fileSize, 0x1000⟩ := rfl

private theorem expectedProgramsFor_zeroFilled_filter {segs : List (Nat × Nat)} {p : Placement}
    (hpos : 0 < p.fileSize) :
    ((expectedProgramsFor segs p).filter fun ph => ph.kind == 1 && ph.fileSize == 0).map
      (fun ph => (ph.address, ph.memorySize)) = segs :=
  X86.Exe.programHeadersFor_zeroFilled_filter hpos

private theorem expectedProgramsFor_zeroFilled_mem {segs : List (Nat × Nat)} {p : Placement}
    (hpos : 0 < p.fileSize) {ph : Read.ProgramHeader} :
    (ph ∈ expectedProgramsFor segs p ∧ ph.kind = 1 ∧ ph.fileSize = 0) ↔
      ∃ seg ∈ segs, ph = ⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩ :=
  X86.Exe.expectedProgramsFor_zeroFilled_mem hpos

private theorem certified_layout_check {inp : X86.Exe.Input} (ce : X86.Exe.Certified inp) :
    inp.layout.check = true := by
  obtain ⟨parts, -, hq, -⟩ := ce.valid
  unfold X86.Exe.plan at hq
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hq
  split at hq
  · cases hres : inp.result with
    | nat =>
      simp only [hres] at hq
      split at hq
      · assumption
      · cases hq
    | enum n =>
      simp only [hres] at hq
      split at hq
      · cases hq
      · split at hq
        · assumption
        · cases hq
  · cases hq

/-- `execImage` of a checked core executable is the core itself (local helper; public
`IxCC.Correct.execImage_checked` lives in `IxCCCorrect.Compile`). -/
private theorem execImage_checked_core {f : Frame} {object : ByteArray} (c : Checked f object) :
    execImage c.bytes = c.bytes := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hparse, -, hprog⟩ := hf.header
  unfold execImage
  rw [hparse]
  dsimp only
  rw [hprog, expectedProgramsFor_head]
  simp only [and_self, ↓reduceIte]
  rw [← hf.size]
  exact byteArray_extract_full (le_alignUp c.bytes.size 0x1000 (by decide))

/-- `execImage` of a trailered shipped `.ix.cert` file is the page-aligned prefix
covering the core plus its `int3` tail. -/
theorem execImage_trailer {f : Frame} {object : ByteArray} (c : Checked f object)
    {payload shipped : ByteArray} (hchk : checkTrailer c.bytes payload shipped = true) :
    execImage shipped = shipped.extract 0 (alignUp c.bytes.size certPageSize) := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  unfold execImage
  rw [hparse']
  dsimp only
  rw [hprog', hprog, expectedProgramsFor_head]
  simp only [and_self, ↓reduceIte]
  rw [← hf.size]
  rfl

/-- `LayoutIs` for a checked plain executable core. -/
theorem layoutIs_checked {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.Certified inp) :
    LayoutIs claim ce.bytes := by
  obtain ⟨parts, -, -, hf⟩ := (Certified.checked ce).valid
  obtain ⟨view, hparse, -, hprog⟩ := hf.header
  have hpos : 0 < (Certified.checked ce).plan.placement.fileSize := by
    have := checked_fileSize_ge64 (Certified.checked ce); omega
  refine ⟨by rw [← hlay]; exact certified_layout_check ce, view, hparse, ?_⟩
  rw [hprog, expectedProgramsFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

/-- `LayoutIs` transfers identically to any shipped `.ix.cert` trailered file. -/
theorem layoutIs_trailer {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.Certified inp)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true) :
    LayoutIs claim shipped := by
  obtain ⟨parts, -, -, hf⟩ := (Certified.checked ce).valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  have hpos : 0 < (Certified.checked ce).plan.placement.fileSize := by
    have := checked_fileSize_ge64 (Certified.checked ce); omega
  refine ⟨by rw [← hlay]; exact certified_layout_check ce, view', hparse', ?_⟩
  rw [hprog', hprog, expectedProgramsFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

/-- For a checked core, non-`Writable` addresses are exactly `OutsideSegments`. -/
theorem writable_checked_iff {f : Frame} {object : ByteArray} (c : Checked f object) (a : Word) :
    ¬ Writable c.bytes a ↔ OutsideSegments f.segments a := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hparse, -, hprog⟩ := hf.header
  have hpos : 0 < c.plan.placement.fileSize := by
    have := checked_fileSize_ge64 c; omega
  constructor
  · intro hnw seg hseg
    by_cases hlt : a.toNat < seg.1
    · exact .inl hlt
    · by_cases hge : seg.1 + seg.2 ≤ a.toNat
      · exact .inr hge
      · exfalso
        apply hnw
        refine ⟨view, hparse, ⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩, ?_, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
        rw [hprog]
        exact ((expectedProgramsFor_zeroFilled_mem hpos).mpr ⟨seg, hseg, rfl⟩).1
  · intro hout ⟨view', hparse', ph, hmem, hk, hfs, hlo, hhi⟩
    have hv : view' = view := Option.some.inj (hparse'.symm.trans hparse)
    subst hv
    rw [hprog] at hmem
    obtain ⟨seg, hseg, rfl⟩ := (expectedProgramsFor_zeroFilled_mem hpos).mp ⟨hmem, hk, hfs⟩
    dsimp only at hlo hhi
    rcases hout seg hseg with h1 | h2 <;> omega

/-- For a shipped `.ix.cert` trailered file, non-`Writable` addresses are also
exactly `OutsideSegments` of the underlying checked core. -/
theorem writable_trailer_iff {f : Frame} {object : ByteArray} (c : Checked f object)
    {payload shipped : ByteArray} (hchk : checkTrailer c.bytes payload shipped = true) (a : Word) :
    ¬ Writable shipped a ↔ OutsideSegments f.segments a := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  have hpos : 0 < c.plan.placement.fileSize := by
    have := checked_fileSize_ge64 c; omega
  constructor
  · intro hnw seg hseg
    by_cases hlt : a.toNat < seg.1
    · exact .inl hlt
    · by_cases hge : seg.1 + seg.2 ≤ a.toNat
      · exact .inr hge
      · exfalso
        apply hnw
        refine ⟨view', hparse', ⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩, ?_, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
        rw [hprog', hprog]
        exact ((expectedProgramsFor_zeroFilled_mem hpos).mpr ⟨seg, hseg, rfl⟩).1
  · intro hout ⟨view'', hparse'', ph, hmem, hk, hfs, hlo, hhi⟩
    have hv : view'' = view' := Option.some.inj (hparse''.symm.trans hparse')
    subst hv
    rw [hprog', hprog] at hmem
    obtain ⟨seg, hseg, rfl⟩ := (expectedProgramsFor_zeroFilled_mem hpos).mp ⟨hmem, hk, hfs⟩
    dsimp only at hlo hhi
    rcases hout seg hseg with h1 | h2 <;> omega

/-- `coreOf` of any trailered file passing `checkTrailer c.bytes payload shipped`
recovers the exact checked core bytes `c.bytes`. -/
theorem coreOf_of_checkTrailer {f : Frame} {object : ByteArray} (c : Checked f object)
    {payload shipped : ByteArray} (hchk : checkTrailer c.bytes payload shipped = true) :
    coreOf shipped = some c.bytes := by
  unfold coreOf
  rw [extractTrailer_of_checked c hchk]
  exact congrArg some (checkTrailer_core_eq hchk)

/-- `Claim.Binds` for any trailered file passing `checkTrailer c.bytes payload shipped`
reduces directly to the BLAKE3 digest of `c.bytes`. -/
theorem binds_of_checkTrailer {claim : Claim} {f : Frame} {object : ByteArray}
    (c : Checked f object) {payload shipped : ByteArray}
    (hchk : checkTrailer c.bytes payload shipped = true)
    (hhash : Ixon.Address.blake3Pure c.bytes = claim.exeCore) :
    claim.Binds shipped := by
  unfold Claim.Binds
  rw [coreOf_of_checkTrailer c hchk, Option.map_some, hhash]

/-! ## `LoadedFile` Bridge to Core `Loaded` + `¬ HeaderAddr` + `HeaderEquiv` -/

/-- `OutsideLoads` over a checked core's program headers implies both
`OutsideSegments` and `¬ HeaderAddr`. -/
private theorem outsideLoads_implies_parts {f : Frame} {object : ByteArray} (c : Checked f object)
    {a : Word} (h : OutsideLoads (expectedProgramsFor f.segments c.plan.placement) a) :
    OutsideSegments f.segments a ∧ ¬ HeaderAddr a := by
  have h64 := checked_fileSize_ge64 c
  have hpos : 0 < c.plan.placement.fileSize := by omega
  constructor
  · intro seg hseg
    have hmem : (⟨1, 6, 0, seg.1, seg.1, 0, seg.2, 0x1000⟩ : Read.ProgramHeader) ∈
        expectedProgramsFor f.segments c.plan.placement :=
      ((expectedProgramsFor_zeroFilled_mem hpos).mpr ⟨seg, hseg, rfl⟩).1
    exact h _ hmem rfl
  · intro hh
    have hmem0 : (⟨1, 5, 0, fileBase, fileBase, c.plan.placement.fileSize,
        c.plan.placement.fileSize, 0x1000⟩ : Read.ProgramHeader) ∈
        expectedProgramsFor f.segments c.plan.placement :=
      X86.Exe.expectedProgramsFor_file_mem
    have hout0 := h _ hmem0 rfl
    dsimp only at hout0
    unfold HeaderAddr at hh
    omega

/-- On a checked core, `LoadedFile c.bytes args s` also places the argument block
strictly outside the 64-byte ELF64 header. -/
theorem loadedFile_core_argBlock_noHeader {f : Frame} {object : ByteArray}
    (c : Checked f object) {args : List (List Nat)} {s : ByteEval.State}
    (h : LoadedFile c.bytes args s) :
    ArgBlock s.core.memory (s.core.readReg .rsp) args
      (fun a => OutsideSegments f.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
  obtain ⟨view, hparse, -, -, hargs⟩ := h
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view', hparse', -, hprog⟩ := hf.header
  have hv : view = view' := Option.some.inj (hparse.symm.trans hparse')
  subst hv
  rw [hprog] at hargs
  exact ArgBlock.mono (fun a ha =>
    let ⟨hseg, hnh⟩ := outsideLoads_implies_parts c ha.1
    ⟨hseg, ha.2, hnh⟩) hargs

/-- **Loader bridge for shipped `.ix.cert` files**: from any `LoadedFile shipped args s_img`
of a trailered file passing `checkTrailer c.bytes payload shipped = true`,
`restoreHeaderState c.bytes s_img` yields a `HeaderEquiv` core state satisfying
`Loaded c args` and `ArgBlock ... (OutsideSegments ∧ CanonicalUser ∧ ¬ HeaderAddr)`. -/
theorem loadedFile_trailer_to_core {f : Frame} {object : ByteArray}
    (c : Checked f object) {payload shipped : ByteArray}
    (hchk : checkTrailer c.bytes payload shipped = true)
    {args : List (List Nat)} {s_img : ByteEval.State}
    (h : LoadedFile shipped args s_img) :
    let s_core := restoreHeaderState c.bytes s_img
    Loaded c args s_core ∧
    ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments f.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) ∧
    HeaderEquiv s_core s_img := by
  intro s_core
  obtain ⟨view, hparse, hrip, hbytes, hargs⟩ := h
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view0, hparse0, hhdr0, hprog0⟩ := hf.header
  have hpoff : 64 ≤ view0.header.programOffset := by
    rw [congrArg ELFRead.Header.programOffset hhdr0]; exact Nat.le_refl 64
  obtain ⟨view', hparse', hentry', hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse0 hpoff
  have hv : view = view' := Option.some.inj (hparse.symm.trans hparse')
  subst hv
  have hmem0 : (⟨1, 5, 0, fileBase, fileBase, c.plan.placement.fileSize,
      c.plan.placement.fileSize, 0x1000⟩ : Read.ProgramHeader) ∈ view.programs := by
    rw [hprog', hprog0]
    exact X86.Exe.expectedProgramsFor_file_mem
  have hfit : fileBase + c.bytes.size < 2 ^ 64 := by
    have hlt40 := (checkTrailer_sizes hchk).2.1
    have hfb : fileBase = 4194304 := rfl
    omega
  have heq : HeaderEquiv s_core s_img := headerEquiv_restoreHeaderState c.bytes s_img
  have hargImg : ArgBlock s_img.core.memory (s_img.core.readReg .rsp) args
      (fun a => (OutsideSegments f.segments a ∧ CanonicalUser a) ∧ ¬ HeaderAddr a) := by
    rw [hprog', hprog0] at hargs
    exact ArgBlock.mono (fun a ha =>
      let ⟨hseg, hnh⟩ := outsideLoads_implies_parts c ha.1
      ⟨⟨hseg, ha.2⟩, hnh⟩) hargs
  have hargCore' : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => (OutsideSegments f.segments a ∧ CanonicalUser a) ∧ ¬ HeaderAddr a) :=
    restoreHeaderState_argBlock hargImg
  have hargCore : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments f.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) :=
    ArgBlock.mono (fun _ ha => ⟨ha.1.1, ha.1.2, ha.2⟩) hargCore'
  refine ⟨⟨?_, ?_, ArgBlock.mono (fun a ha => ⟨ha.1, ha.2.1⟩) hargCore⟩, hargCore, heq⟩
  · show s_img.rip = UInt64.ofNat (fileBase + c.plan.placement.shellOffset)
    rw [hrip, hentry', congrArg ELFRead.Header.entry hhdr0]; rfl
  · refine restoreHeaderState_file_bytes (by omega) fun i hge64 hi => ?_
    have hi' : i < c.plan.placement.fileSize := by rw [← hf.size]; exact hi
    have hb := hbytes _ hmem0 rfl i hi'
    rw [Nat.zero_add] at hb
    rw [hb]
    have hshipSz : c.bytes.size ≤ shipped.size := by
      have hsz := checkTrailer_sizes hchk
      have hpe := le_alignUp c.bytes.size certPageSize (by decide)
      have hsh := le_alignUp (alignUp c.bytes.size certPageSize + payload.size + shstrtabBytes.size) 8 (by decide)
      omega
    have hget : shipped.data[i]? = c.bytes.data[i]? :=
      checkTrailer_bytes_eq hchk hi (.inr (.inr hge64))
    have h1 : shipped[i]! = shipped[i]'(by omega) := by
      rw [getElem!_def, getElem?_pos shipped i (by omega)]
    have h2 : c.bytes[i]! = c.bytes[i]'hi := by
      rw [getElem!_def, getElem?_pos c.bytes i hi]
    rw [h1, h2]
    have hget' : shipped[i]? = c.bytes[i]? := hget
    rw [getElem?_pos shipped i (by omega), getElem?_pos c.bytes i hi] at hget'
    exact Option.some.inj hget'

/-! ## Tier 1 on Shipped `.ix.cert` Files -/

/-- **Both clauses of `Tier1` on the shipped `.ix.cert` file** (immortal and
zero-RC objects), from `Recheck.run`, `Exe.build`, `groundShapeCheck`, and
`checkTrailer`. -/
theorem plain_exe_tier1_shipped {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩) {inp : Recheck.Input} {sc : Shape2.Cert}
    {claim : Claim} (hg : groundShapeCheck inp c a sc claim.target = .ok claim.abi)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true) :
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile shipped args s₀ → ∀ σ, FileTrace shipped s₀ σ →
      Tier1StdoutAt.{u} claim inp.kernel.acc args σ ∧ Tier1ExitAt.{u} claim inp.kernel.acc args σ := by
  have hs := groundShapeCheck_sound hg
  have harity := recheck_arity h hb hs.ground
  have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
    fun ns hns => hs.neverWrong ns (hns.trans harity.symm)
  have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
    fun ns hns => hs.canon ns (hns.trans harity.symm)
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer (Certified.checked ce) hchk
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout0 := plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ'
  have hout : PlainExeOutcome (srcPlainEval a.src a.checked a.front.view) (fun _ => False)
      inp'.arity inp'.result (fileBase + ce.plan.placement.dataOffset) args σ :=
    plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw) hout0
  exact ⟨tier1Stdout_of_outcome (view := a.front.view) hs.ground (viewNat_viewOf _ _ 0) harity
      hcanon hout,
    tier1Exit_of_outcome (view := a.front.view) hs.ground (viewNat_viewOf _ _ 0) harity hcanon
      hout⟩

/-- **`Tier1 claim envBytes shipped`**: the tier-1 check plus a checked `.ix.cert`
trailer yields the full public `Tier1` proposition directly on the shipped file
on disk. -/
theorem tier1Check_sound_shipped {claim : Claim} {envBytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {inp : Recheck.Input}
    (hin : Recheck.ingress envBytes equations roots claim.kernelLimits = .ok inp)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {a : Recheck.Artifact}
    (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩) {sc : Shape2.Cert}
    (hcheck : tier1Check claim inp c a sc = true)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true) :
    Tier1.{u} claim envBytes shipped := by
  unfold tier1Check at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨henv, hrole⟩, hg⟩ := hcheck
  cases hgs : groundShapeCheck inp c a sc claim.target with
  | error e => rw [hgs] at hg; cases hg
  | ok abi =>
    rw [hgs] at hg
    have habi : abi = claim.abi := of_decide_eq_true hg
    subst habi
    exact ⟨inp.kernel.acc,
      admits_of_ingress hin henv hrole (groundShapeCheck_sound hgs).ground.target_key,
      plain_exe_tier1_shipped h hb hgs hchk⟩

/-! ## Tier 2 (`SysAllowed ∧ ¬ Unspecified ∧ Kept`) for Plain Executables -/

private theorem sysAllowed_writeSeq {fd : Word} (hfd : fd = 1 ∨ fd = 2) {status : Nat} :
    ∀ {m : List UInt8} {ok : Bool} {ρ : List Sys}, WriteSeq fd status m ok ρ →
      ∀ e ∈ ρ, SysAllowed e
  | _, _, _, .done, e, hm => by
    simp only [List.mem_singleton] at hm; subst hm; trivial
  | _, _, _, .step _ _ _ hrest, e, hm => by
    rcases List.mem_cons.mp hm with rfl | h2
    · exact hfd
    · exact sysAllowed_writeSeq hfd hrest e h2
  | _, _, _, .refused _ _, e, hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hfd
    · trivial

private theorem sysAllowed_prefix {p q : List Sys} (hp : p <+: q)
    (hq : ∀ e ∈ q, SysAllowed e) : ∀ e ∈ p, SysAllowed e := by
  obtain ⟨t, rfl⟩ := hp
  intro e hm
  exact hq e (List.mem_append_left t hm)

private theorem sysAllowed_reportsMsg {arity : Nat} {m : Message} {ρ : List Sys}
    (h : ReportsMsg arity m ρ) : ∀ e ∈ ρ, SysAllowed e := by
  obtain ⟨ok, full, hw, hp⟩ := h
  exact sysAllowed_prefix hp (sysAllowed_writeSeq (.inr rfl) hw)

private theorem sysAllowed_started {D : Nat} : ∀ e ∈ started D, SysAllowed e := by
  intro e hm
  simp only [started, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Every system call in an escape-free `PlainExeOutcome` satisfies `SysAllowed`. -/
theorem sysAllowed_of_outcome {srcEval : List Nat → Option Obs → Prop} {arity : Nat}
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcome srcEval (fun _ => False) arity result D args σ) :
    ∀ e ∈ σ, SysAllowed e := by
  rcases h with href | hpre | ⟨ρ, rfl, hbody⟩
  · rcases href with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
    · refine sysAllowed_prefix hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2
      · exact ⟨rfl, rfl⟩
      · exact sysAllowed_reportsMsg hrep e h2
    · refine sysAllowed_prefix hp fun e hm => ?_
      rcases List.mem_cons.mp hm with rfl | h2
      · exact ⟨rfl, rfl⟩
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact ⟨rfl, rfl⟩
        · exact sysAllowed_reportsMsg hrep e h3
  · exact sysAllowed_prefix hpre sysAllowed_started
  · intro e hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact sysAllowed_started e h1
    · rcases hbody with ⟨-, hrep⟩ | ⟨-, hparse⟩
      · exact sysAllowed_reportsMsg hrep e h2
      · cases hp : parseArgsList args with
        | overflow => rw [hp] at hparse; exact sysAllowed_reportsMsg hparse e h2
        | bad => rw [hp] at hparse; exact sysAllowed_reportsMsg hparse e h2
        | ok ns =>
          rw [hp] at hparse
          rcases hparse with ⟨v, _, _, ok, full, hw, hpr⟩ | ⟨_, _, _, hrep⟩ | ⟨_, _, hrep⟩ | rfl | hfalse
          · exact sysAllowed_prefix hpr (sysAllowed_writeSeq (.inl rfl) hw) e h2
          · exact sysAllowed_reportsMsg hrep e h2
          · exact sysAllowed_reportsMsg hrep e h2
          · cases h2
          · exact hfalse.elim

/-- **`Tier2` for a checked plain executable core** when the source is `NeverWrong`
on all inputs of the executable's arity. -/
theorem tier2_plain_core {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns))
    (claim : Claim) :
    Tier2 claim ce.bytes := by
  have himg : execImage ce.bytes = ce.bytes := execImage_checked_core (Certified.checked ce)
  have hag := ExecAgree.refl ce.bytes
  intro args hargs s₀ hload
  have hcoreLoad := LoadedFile.toLoaded (Certified.checked ce) hload
  have hargNH := loadedFile_core_argBlock_noHeader (Certified.checked ce) hload
  have heq := HeaderEquiv.refl s₀
  constructor
  · intro σ hσ
    have hσ' : Trace ce.bytes s₀ σ := by unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (plain_exe_trailer_sound h hb hag hargs hcoreLoad hargNH heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run ce.bytes s₀ σ s := by unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ :=
        plain_exe_trailer_unspecified h hb hag hargs hcoreLoad hargNH heq hr' hu
      exact not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_checked_iff (Certified.checked ce) addr).mp hnw
      rcases plain_exe_kept h hb hag hargs hcoreLoad hargNH heq hr' with hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-- **`Tier2` for a checked plain-RC executable core** when the source is `NeverWrong`
on all inputs of the executable's arity. -/
theorem Rc.tier2_plain_core {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong rc.front.source (0, ns))
    (claim : Claim) :
    Tier2 claim ce.bytes := by
  have himg : execImage ce.bytes = ce.bytes := execImage_checked_core (Certified.checked ce)
  have hag := ExecAgree.refl ce.bytes
  intro args hargs s₀ hload
  have hcoreLoad := LoadedFile.toLoaded (Certified.checked ce) hload
  have hargNH := loadedFile_core_argBlock_noHeader (Certified.checked ce) hload
  have heq := HeaderEquiv.refl s₀
  constructor
  · intro σ hσ
    have hσ' : Trace ce.bytes s₀ σ := by unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (Rc.plain_exe_trailer_sound h hto hb hag hargs hcoreLoad hargNH heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run ce.bytes s₀ σ s := by unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ :=
        Rc.plain_exe_trailer_unspecified h hto hb hag hargs hcoreLoad hargNH heq hr' hu
      exact rc_not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_checked_iff (Certified.checked ce) addr).mp hnw
      rcases Rc.plain_exe_kept h hto hb hag hargs hcoreLoad hargNH heq hr' with hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (rc_not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-- **`Tier2` for a shipped `.ix.cert` plain executable** when the source is
`NeverWrong` on all inputs of the executable's arity. -/
theorem tier2_plain_shipped {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (plain_exe_trailer_sound h hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ :=
        plain_exe_trailer_unspecified h hb hag hargs hcoreLoad hargCore heq hr' hu
      exact not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases plain_exe_kept h hb hag hargs hcoreLoad hargCore heq hr' with hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-- **Combined `LayoutIs ∧ Tier1 ∧ Tier2` directly on the shipped `.ix.cert` file**:
establishes layout conformance, functional correctness (`Tier1`), and full
memory/syscall/processor safety (`Tier2`) from `Recheck.ingress`, `Recheck.run`,
`Exe.build`, `tier1Check`, and `checkTrailer`. -/
theorem correct_tier1_tier2_shipped {claim : Claim} {envBytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {inp : Recheck.Input}
    (hin : Recheck.ingress envBytes equations roots claim.kernelLimits = .ok inp)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {a : Recheck.Artifact}
    (h : Recheck.run cfg P c = .ok a)
    {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a claim.layout = .ok ⟨inp', ce⟩) {sc : Shape2.Cert}
    (hcheck : tier1Check claim inp c a sc = true)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true) :
    LayoutIs claim shipped ∧ Tier1.{u} claim envBytes shipped ∧ Tier2 claim shipped := by
  obtain ⟨r, -, hinp⟩ := build_spec hb
  have hlay : inp'.layout = claim.layout := by rw [hinp]
  have hcheck' := hcheck
  unfold tier1Check at hcheck'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck'
  obtain ⟨⟨-, -⟩, hg⟩ := hcheck'
  cases hgs : groundShapeCheck inp c a sc claim.target with
  | error e => rw [hgs] at hg; cases hg
  | ok abi =>
    rw [hgs] at hg
    have habi : abi = claim.abi := of_decide_eq_true hg
    subst habi
    have hs := groundShapeCheck_sound hgs
    have harity := recheck_arity h hb hs.ground
    have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
      fun ns hns => hs.neverWrong ns (hns.trans harity.symm)
    exact ⟨layoutIs_trailer hlay ce hchk,
      tier1Check_sound_shipped hin h hb hcheck hchk,
      tier2_plain_shipped h hb hp hchk claim⟩

/-! ## Shipped-File `CorrectToday` (Eliminating the Core-vs-Shipped Gap) -/

/-- **Shipped-file `CorrectToday`**: strengthens `CorrectToday` so every trace,
`Unspecified` exclusion, and `Kept` memory-envelope guarantee speaks directly
about the shipped `.ix.cert` file `exe` (`LoadedFile exe`, `FileTrace exe`,
`FileRun exe`, `Kept exe`). -/
def CorrectTodayShipped (claim : CompileClaim) (exe : ByteArray) : Prop :=
  ∃ (envBytes : ByteArray) (equations : Lean.Json) (rootNames : List String)
    (inp : Recheck.Input)
    (srcEval : List Nat → Option Obs → Prop) (goesWrong : List Nat → Prop)
    (core : ByteArray) (arity : Nat) (result : ResultKind) (data : Nat),
    Recheck.ingress envBytes equations
      (CompileClaim.selectTargetRoots { names := rootNames } equations claim.target)
      Src.KernelFront.defaultLimits = .ok inp ∧
    inp.env.root = claim.env ∧
    inp.env.bindingAddress = claim.roleTable ∧
    (∃ rootId, inp.program.roots.head? = some (claim.target, rootId)) ∧
    SourceToday (Recheck.Config.forInput { names := rootNames } inp) inp.program srcEval goesWrong ∧
    coreOf exe = some core ∧
    (∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
      (∀ σ, FileTrace exe s₀ σ →
        PlainExeOutcome srcEval goesWrong arity result data args σ) ∧
      (∀ σ s, FileRun exe s₀ σ s →
        Kept exe s₀ s ∨
        (args.length = arity ∧ ∃ ns, parseArgsList args = .ok ns ∧ goesWrong ns ∧
          started data <+: σ)))

/-- **What `ixcc verify-exe` establishes directly on the shipped `.ix.cert` file**
(all policies: immortal, zero-RC, and plain-RC). -/
theorem correctToday_shipped_of_verifyExeBytes {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {v : IxCC.Exe.Cert.VerifiedExe}
    (h : IxCC.Exe.Cert.verifyExeBytes exe extEnv? extEq? Src.KernelFront.defaultLimits = .ok v)
    (hkind : v.exeKind = .plain)
    (hnoBigNat : v.isBigNat = false) :
    CorrectTodayShipped v.claim exe := by
  obtain ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, hing, henv, hrole, -, -, -, -, -, -, hvp, hchk, -, -, -, -,
    hImmRun, -, hRcRun, hPlain, -⟩ := IxCC.Exe.Cert.verifyExeBytes_sound h
  obtain ⟨inpExe, ce, hb, hceEq⟩ := hPlain hkind
  subst hceEq
  have htarget := IxCC.Exe.Cert.verifyProgramAny_target hvp
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hco := coreOf_of_checkTrailer (Certified.checked ce) hchk
  cases hpol : v.claim.policy with
  | immortal =>
    rcases hImmRun hnoBigNat (.inl hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .replay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .optReplay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact Opt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases Opt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw
  | zeroRc =>
    rcases hImmRun hnoBigNat (.inr hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .replay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .optReplay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact Opt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases Opt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw
  | plainRc =>
    rcases hRcRun hpol with ⟨cert, rcArt, -, hrun, hto⟩ | ⟨cert, rcOptArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view,
        fun ns => rcArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcReplay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact Rc.plain_exe_trailer_sound hrun hto hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases Rc.plain_exe_kept hrun hto hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw
    · refine ⟨envBytes, equations, v.rootNames, inp,
        srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view,
        fun ns => rcOptArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcOptReplay hrun, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact RcOpt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases RcOpt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact .inr hgw

private theorem rcToRecheck_src {rc : Recheck.RcReplay.Artifact}
    {c : Recheck.RcReplay.Cert} {a : Recheck.Artifact}
    (hto : rc.toRecheckArtifact c = .ok a) : a.src = rc.front.src := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.select rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      rfl

/-- **Escape-free shipped-file `CorrectToday`**: `CorrectTodayShipped` with the
"source goes wrong" disjunct empty (`fun _ => False`), so `PlainExeOutcome` has no
escape and `Kept` holds unconditionally on every finite run. -/
def CorrectTodayShippedNoWrongAt (limits : Ix.Kernel.Admission.Limits)
    (claim : CompileClaim) (exe : ByteArray) : Prop :=
  ∃ (envBytes : ByteArray) (equations : Lean.Json) (rootNames : List String)
    (inp : Recheck.Input)
    (srcEval : List Nat → Option Obs → Prop) (goesWrong : List Nat → Prop)
    (core : ByteArray) (arity : Nat) (result : ResultKind) (data : Nat),
    Recheck.ingress envBytes equations
      (CompileClaim.selectTargetRoots { names := rootNames } equations claim.target)
      limits = .ok inp ∧
    inp.env.root = claim.env ∧
    inp.env.bindingAddress = claim.roleTable ∧
    (∃ rootId, inp.program.roots.head? = some (claim.target, rootId)) ∧
    SourceToday (Recheck.Config.forInput { names := rootNames } inp) inp.program srcEval goesWrong ∧
    (∀ ns : List Nat, ns.length = arity → ¬ goesWrong ns) ∧
    coreOf exe = some core ∧
    (∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
      (∀ σ, FileTrace exe s₀ σ →
        PlainExeOutcome srcEval (fun _ => False) arity result data args σ) ∧
      (∀ σ s, FileRun exe s₀ σ s → Kept exe s₀ s))

abbrev CorrectTodayShippedNoWrong (claim : CompileClaim) (exe : ByteArray) : Prop :=
  CorrectTodayShippedNoWrongAt Src.KernelFront.defaultLimits claim exe

/-- **What `ixcc verify-exe --shape-only` (`verifyExeBytesShaped`) establishes directly
on the shipped `.ix.cert` file at ANY kernel `limits`** (all policies: immortal, zero-RC,
and plain-RC, including certified `--opt`): `CorrectTodayShippedNoWrongAt limits`, with the
stuck-source escape empty and `Kept` unconditional. -/
theorem correctTodayShippedNoWrongAt_of_verifyExeBytesShaped {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : IxCC.Exe.Cert.VerifiedExeShaped}
    (h : IxCC.Exe.Cert.verifyExeBytesShaped exe extEnv? extEq? limits = .ok vs)
    (hkind : vs.verified.exeKind = .plain) :
    CorrectTodayShippedNoWrongAt limits vs.verified.claim exe := by
  obtain ⟨-, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, hing, henv, hrole, -, -, -, -, -, -, hvp, hchk, hshape, ⟨r0, hr0, har0⟩,
    hImmRun, hRcRun, hPlain, -⟩ := IxCC.Exe.Cert.verifyExeBytesShaped_sound_at h
  obtain ⟨inpExe, ce, hb, hceEq⟩ := hPlain hkind
  subst hceEq
  obtain ⟨r1, hfrag, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hr1, -, -, -⟩ := IxCC.Exe.Plain.fragment_spec hfrag
  have hrEq : r1 = r0 := Option.some.inj (hr1.symm.trans hr0)
  have harityEq : inpExe.arity = vs.verified.claim.abiArity := by
    have : inpExe.arity = r1.params := by rw [hinp]
    rw [this, hrEq, har0]
  rw [hkind] at hshape
  have htarget := IxCC.Exe.Cert.verifyProgramAny_target hvp
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hco := coreOf_of_checkTrailer (Certified.checked ce) hchk
  cases hpol : vs.verified.claim.policy with
  | immortal =>
    have hnwA : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ a.front.GoesWrong (0, ns) :=
      fun ns hlen => IxCC.Exe.Cert.checkArtifactShape_immortal_notWrong (.inl hpol) hshape ns
        (hlen.trans harityEq)
    rcases hImmRun (.inl hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .replay hrun, hnwA, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwA ns hlen hgw)
          (plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwA ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .optReplay hrun, hnwA, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwA ns hlen hgw)
          (Opt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases Opt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwA ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim
  | zeroRc =>
    have hnwA : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ a.front.GoesWrong (0, ns) :=
      fun ns hlen => IxCC.Exe.Cert.checkArtifactShape_immortal_notWrong (.inr hpol) hshape ns
        (hlen.trans harityEq)
    rcases hImmRun (.inr hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .replay hrun, hnwA, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwA ns hlen hgw)
          (plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwA ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim
    · refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .optReplay hrun, hnwA, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwA ns hlen hgw)
          (Opt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases Opt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwA ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim
  | plainRc =>
    rw [hpol] at hshape
    obtain ⟨hc, hr⟩ := IxCC.Exe.Cert.checkArtifactShape_plainRc_checks hshape
    rcases hRcRun hpol with ⟨cert, rcArt, -, hrun, hto⟩ | ⟨cert, rcOptArt, -, hrun, rfl⟩
    · have hsrcEq := rcToRecheck_src hto
      rw [hsrcEq] at hc hr
      have hnwRc : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ rcArt.front.GoesWrong (0, ns) :=
        fun ns hlen => IxCC.Progress.rc_not_goesWrong_iff.2
          (IxCC.SrcShape.rc_neverWrong_of_check hc ns (by rw [hlen, harityEq]; exact hr))
      refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view,
        fun ns => rcArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcReplay hrun, hnwRc, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwRc ns hlen hgw)
          (Rc.plain_exe_trailer_sound hrun hto hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases Rc.plain_exe_kept hrun hto hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwRc ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim
    · have hnwRc : ∀ ns : List Nat, ns.length = inpExe.arity → ¬ rcOptArt.front.GoesWrong (0, ns) :=
        fun ns hlen => IxCC.Progress.rc_not_goesWrong_iff.2
          (IxCC.SrcShape.rc_neverWrong_of_check hc ns (by rw [hlen, harityEq]; exact hr))
      refine ⟨envBytes, equations, vs.verified.rootNames, inp,
        srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view,
        fun ns => rcOptArt.front.GoesWrong (0, ns),
        ce.bytes, inpExe.arity, inpExe.result, fileBase + ce.plan.placement.dataOffset,
        hing, henv, hrole, htarget, .rcOptReplay hrun, hnwRc, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact plainExeOutcome_mono (fun ns hlen hgw => hnwRc ns hlen hgw)
          (RcOpt.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases RcOpt.plain_exe_kept hrun hb hag hargs hcoreLoad hargCore heq hr' with
          hk | ⟨hlen, ns, hparse, hgw, -⟩
        · exact fun addr hnw => hk addr ((writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw)
        · exact (hnwRc ns ((parseArgsList_ok_length hparse).trans hlen) hgw).elim

/-- Specialization of `correctTodayShippedNoWrongAt_of_verifyExeBytesShaped` at `defaultLimits`. -/
theorem correctTodayShippedNoWrong_of_verifyExeBytesShaped {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {vs : IxCC.Exe.Cert.VerifiedExeShaped}
    (h : IxCC.Exe.Cert.verifyExeBytesShaped exe extEnv? extEq? Src.KernelFront.defaultLimits = .ok vs)
    (hkind : vs.verified.exeKind = .plain) :
    CorrectTodayShippedNoWrong vs.verified.claim exe :=
  correctTodayShippedNoWrongAt_of_verifyExeBytesShaped h hkind

/-! ## Machine Executables on Shipped `.ix.cert` Files -/

/-- **Shipped-file `Process.Outcome` and `Kept` for machine executables (immortal and zero-RC)**:
transfers directly to `LoadedFile shipped`, `FileTrace shipped`, `FileRun shipped`, and `Kept shipped`. -/
theorem machine_exe_file_shipped {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) {r : Recheck.Root}
    (hm : IxCC.Exe.machine a = .ok r) {L : X86.Exe.Machine.Layout}
    (ce : X86.Exe.Machine.Certified L r.symbol a.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true) :
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile shipped args s₀ →
      (∀ σ, FileTrace shipped s₀ σ →
        Outcome (IxCC.Exe.Machine.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
          (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
      (∀ σ s, FileRun shipped s₀ σ s →
        Kept shipped s₀ s ∨
        ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.srcCall a)
            (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
          a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
          started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ) := by
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer ce.checked hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
  refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
  · unfold FileTrace at hσ; rw [himg] at hσ
    exact X86.Exe.Cert.machine_exe_trailer_sound h hm ce hchk hargs hcoreLoad hargCore heq hσ
  · unfold FileRun at hr; rw [himg] at hr
    rcases X86.Exe.Cert.machine_exe_kept h hm ce hargs hcoreLoad hargCore hag heq hr with hk | hgw
    · exact .inl fun addr hnw => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)
    · exact .inr hgw

/-- **Shipped-file `Process.Outcome` and `Kept` for machine executables (plain-RC)**:
transfers directly to `LoadedFile shipped`, `FileTrace shipped`, `FileRun shipped`, and `Kept shipped`. -/
theorem Rc.machine_exe_file_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {a : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok a) {a' : Recheck.Artifact}
    (h' : a.toRecheckArtifact c = .ok a') {r : Recheck.Root}
    (hm : IxCC.Exe.machine a' = .ok r) {L : X86.Exe.Machine.Layout}
    (ce : X86.Exe.Machine.Certified L r.symbol a'.object) {payload shipped : ByteArray}
    (hchk : checkTrailer ce.checked.bytes payload shipped = true) :
    ∀ args, ArgsOk args → ∀ s₀, LoadedFile shipped args s₀ →
      (∀ σ, FileTrace shipped s₀ σ →
        Outcome (IxCC.Exe.Machine.Rc.srcCall a) (fun s e => a.front.GoesWrong (0, [s, e]))
          (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
      (∀ σ s, FileRun shipped s₀ σ s →
        Kept shipped s₀ s ∨
        ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches (IxCC.Exe.Machine.Rc.srcCall a)
            (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
          a.front.GoesWrong (0, [c'.state, c'.event]) ∧ DenotesAll t₀ ρ₀ ∧
          started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ) := by
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer ce.checked hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
  refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
  · unfold FileTrace at hσ; rw [himg] at hσ
    exact X86.Exe.Cert.Rc.machine_exe_trailer_sound h h' hm ce hchk hargs hcoreLoad hargCore heq hσ
  · unfold FileRun at hr; rw [himg] at hr
    rcases X86.Exe.Cert.Rc.machine_exe_kept h h' hm ce hargs hcoreLoad hargCore hag heq hr with hk | hgw
    · exact .inl fun addr hnw => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)
    · exact .inr hgw

/-- **Shipped-file machine executable theorem from `ixcc verify-exe`** (all policies:
immortal, zero-RC, and plain-RC), directly over `LoadedFile exe`, `FileTrace exe`,
`FileRun exe`, `Kept exe`, and `coreOf exe`. -/
theorem machine_shipped_of_verifyExeBytes {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {v : IxCC.Exe.Cert.VerifiedExe}
    (h : IxCC.Exe.Cert.verifyExeBytes exe extEnv? extEq? Src.KernelFront.defaultLimits = .ok v)
    (hkind : v.exeKind = .machine)
    (hnoBigNat : v.isBigNat = false) :
    let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
    ∃ (root : Recheck.Root) (a : Recheck.Artifact)
      (ce : X86.Exe.Machine.Certified L root.symbol a.object)
      (srcCall : IxCC.Exe.Machine.Call) (goesWrong : Nat → Nat → Prop),
      coreOf exe = some ce.checked.bytes ∧
      ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
        (∀ σ, FileTrace exe s₀ σ →
          Outcome srcCall goesWrong
            (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
        (∀ σ s, FileRun exe s₀ σ s →
          Kept exe s₀ s ∨
          ∃ t₀ c' ρ₀, IxCC.Exe.Machine.Reaches srcCall
              (IxCC.Exe.Machine.Config.initial args) t₀ c' ∧
            goesWrong c'.state c'.event ∧ DenotesAll t₀ ρ₀ ∧
            started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ) := by
  intro L
  obtain ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hchk, -, -, -, -,
    hImmRun, -, hRcRun, -, hMach⟩ := IxCC.Exe.Cert.verifyExeBytes_sound h
  obtain ⟨root, ce, hb, hceEq⟩ := hMach hkind
  subst hceEq
  have hm : IxCC.Exe.machine a = .ok root := by
    unfold IxCC.Exe.buildMachine at hb
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    cases hmr : IxCC.Exe.machine a with
    | error e => simp [hmr] at hb
    | ok r0 =>
      simp only [hmr] at hb
      split at hb
      · split at hb
        · simp only [Except.ok.injEq, Sigma.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩
          rfl
        · cases hb
      · cases hb
  have hco := coreOf_of_checkTrailer ce.checked hchk
  cases hpol : v.claim.policy with
  | immortal =>
    rcases hImmRun hnoBigNat (.inl hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · exact ⟨root, a, ce, IxCC.Exe.Machine.srcCall a, fun s e => a.front.GoesWrong (0, [s, e]),
        hco, machine_exe_file_shipped hrun hm ce hchk⟩
    · have hag := execAgree_trailer hchk
      have himg := execImage_trailer ce.checked hchk
      refine ⟨root, optArt.toRecheckArtifact, ce, IxCC.Exe.Machine.Opt.srcCall optArt,
        fun s e => optArt.front.GoesWrong (0, [s, e]), hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)
        · exact .inr hgw
  | zeroRc =>
    rcases hImmRun hnoBigNat (.inr hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · exact ⟨root, a, ce, IxCC.Exe.Machine.srcCall a, fun s e => a.front.GoesWrong (0, [s, e]),
        hco, machine_exe_file_shipped hrun hm ce hchk⟩
    · have hag := execAgree_trailer hchk
      have himg := execImage_trailer ce.checked hchk
      refine ⟨root, optArt.toRecheckArtifact, ce, IxCC.Exe.Machine.Opt.srcCall optArt,
        fun s e => optArt.front.GoesWrong (0, [s, e]), hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)
        · exact .inr hgw
  | plainRc =>
    rcases hRcRun hpol with ⟨cert, rcArt, -, hrun, hto⟩ | ⟨cert, rcOptArt, -, hrun, rfl⟩
    · exact ⟨root, a, ce, IxCC.Exe.Machine.Rc.srcCall rcArt,
        fun s e => rcArt.front.GoesWrong (0, [s, e]),
        hco, Rc.machine_exe_file_shipped hrun hto hm ce hchk⟩
    · have hag := execAgree_trailer hchk
      have himg := execImage_trailer ce.checked hchk
      refine ⟨root, rcOptArt.toRecheckArtifact, ce, IxCC.Exe.Machine.RcOpt.srcCall rcOptArt,
        fun s e => rcOptArt.front.GoesWrong (0, [s, e]), hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact X86.Exe.Cert.RcOpt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ
      · unfold FileRun at hr; rw [himg] at hr
        rcases X86.Exe.Cert.RcOpt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr with hk | hgw
        · exact .inl fun addr hnw => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw)
        · exact .inr hgw

private theorem machine_outcome_noWrong {src : IxCC.Exe.Machine.Call} {bad : Nat → Nat → Prop}
    {data : Nat} {args : List (List Nat)} {σ : List Sys} (hb : ∀ s e, ¬ bad s e)
    (h : Outcome src bad data args σ) : Outcome src (fun _ _ => False) data args σ := by
  rcases h with h | h | ⟨_, _, _, _, hbad, _, _⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact absurd hbad (hb _ _)
  · exact .inr (.inr (.inr h))

/-- **Escape-free shipped-file machine executable theorem from `verifyExeBytesShaped`
at ANY kernel `limits`** (all policies: immortal, zero-RC, and plain-RC, including `--opt`):
the stuck-source escape is empty (`fun _ _ => False`) and `Kept` is unconditional. -/
theorem machine_shippedNoWrong_of_verifyExeBytesShaped {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : IxCC.Exe.Cert.VerifiedExeShaped}
    (h : IxCC.Exe.Cert.verifyExeBytesShaped exe extEnv? extEq? limits = .ok vs)
    (hkind : vs.verified.exeKind = .machine) :
    let L : X86.Exe.Machine.Layout := { stack := vs.verified.layout.stack, region := vs.verified.layout.region }
    ∃ (root : Recheck.Root) (a : Recheck.Artifact)
      (ce : X86.Exe.Machine.Certified L root.symbol a.object)
      (srcCall : IxCC.Exe.Machine.Call),
      coreOf exe = some ce.checked.bytes ∧
      ∀ args, ArgsOk args → ∀ s₀, LoadedFile exe args s₀ →
        (∀ σ, FileTrace exe s₀ σ →
          Outcome srcCall (fun _ _ => False)
            (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
        (∀ σ s, FileRun exe s₀ σ s → Kept exe s₀ s) := by
  intro L
  obtain ⟨-, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hchk, hshape, -,
    hImmRun, hRcRun, -, hMach⟩ := IxCC.Exe.Cert.verifyExeBytesShaped_sound_at h
  obtain ⟨root, ce, hb, hceEq⟩ := hMach hkind
  subst hceEq
  rw [hkind] at hshape
  have hm : IxCC.Exe.machine a = .ok root := by
    unfold IxCC.Exe.buildMachine at hb
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    cases hmr : IxCC.Exe.machine a with
    | error e => simp [hmr] at hb
    | ok r0 =>
      simp only [hmr] at hb
      split at hb
      · split at hb
        · simp only [Except.ok.injEq, Sigma.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩
          rfl
        · cases hb
      · cases hb
  have hco := coreOf_of_checkTrailer ce.checked hchk
  have hag := execAgree_trailer hchk
  have himg := execImage_trailer ce.checked hchk
  cases hpol : vs.verified.claim.policy with
  | immortal =>
    have hnw : ∀ s e, ¬ a.front.GoesWrong (0, [s, e]) :=
      fun s e => IxCC.Exe.Cert.checkArtifactShape_immortal_notWrong (.inl hpol) hshape [s, e] rfl
    rcases hImmRun (.inl hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨root, a, ce, IxCC.Exe.Machine.srcCall a, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hTr, hRun⟩ := machine_exe_file_shipped hrun hm ce hchk args hargs s₀ hload
      refine ⟨fun σ hσ => machine_outcome_noWrong hnw (hTr σ hσ), fun σ s hr => ?_⟩
      rcases hRun σ s hr with hk | ⟨_, c', _, _, hgw, _⟩
      · exact hk
      · exact (hnw c'.state c'.event hgw).elim
    · refine ⟨root, optArt.toRecheckArtifact, ce, IxCC.Exe.Machine.Opt.srcCall optArt, hco,
        fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact machine_outcome_noWrong hnw
          (X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr with
          hk | ⟨_, c', _, _, hgw, _⟩
        · exact fun addr hnw' => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw')
        · exact (hnw c'.state c'.event hgw).elim
  | zeroRc =>
    have hnw : ∀ s e, ¬ a.front.GoesWrong (0, [s, e]) :=
      fun s e => IxCC.Exe.Cert.checkArtifactShape_immortal_notWrong (.inr hpol) hshape [s, e] rfl
    rcases hImmRun (.inr hpol) with ⟨cert, -, hrun⟩ | ⟨cert, optArt, -, hrun, rfl⟩
    · refine ⟨root, a, ce, IxCC.Exe.Machine.srcCall a, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hTr, hRun⟩ := machine_exe_file_shipped hrun hm ce hchk args hargs s₀ hload
      refine ⟨fun σ hσ => machine_outcome_noWrong hnw (hTr σ hσ), fun σ s hr => ?_⟩
      rcases hRun σ s hr with hk | ⟨_, c', _, _, hgw, _⟩
      · exact hk
      · exact (hnw c'.state c'.event hgw).elim
    · refine ⟨root, optArt.toRecheckArtifact, ce, IxCC.Exe.Machine.Opt.srcCall optArt, hco,
        fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact machine_outcome_noWrong hnw
          (X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr; rw [himg] at hr
        rcases X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr with
          hk | ⟨_, c', _, _, hgw, _⟩
        · exact fun addr hnw' => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw')
        · exact (hnw c'.state c'.event hgw).elim
  | plainRc =>
    rw [hpol] at hshape
    obtain ⟨hc, hr⟩ := IxCC.Exe.Cert.checkArtifactShape_plainRc_checks hshape
    rcases hRcRun hpol with ⟨cert, rcArt, -, hrun, hto⟩ | ⟨cert, rcOptArt, -, hrun, rfl⟩
    · have hsrcEq := rcToRecheck_src hto
      rw [hsrcEq] at hc hr
      have hnw : ∀ s e, ¬ rcArt.front.GoesWrong (0, [s, e]) :=
        fun s e => IxCC.Progress.rc_not_goesWrong_iff.2 (IxCC.SrcShape.rc_neverWrong_of_check hc [s, e] hr)
      refine ⟨root, a, ce, IxCC.Exe.Machine.Rc.srcCall rcArt, hco, fun args hargs s₀ hload => ?_⟩
      obtain ⟨hTr, hRun⟩ := Rc.machine_exe_file_shipped hrun hto hm ce hchk args hargs s₀ hload
      refine ⟨fun σ hσ => machine_outcome_noWrong hnw (hTr σ hσ), fun σ s hr' => ?_⟩
      rcases hRun σ s hr' with hk | ⟨_, c', _, _, hgw, _⟩
      · exact hk
      · exact (hnw c'.state c'.event hgw).elim
    · have hnw : ∀ s e, ¬ rcOptArt.front.GoesWrong (0, [s, e]) :=
        fun s e => IxCC.Progress.rc_not_goesWrong_iff.2 (IxCC.SrcShape.rc_neverWrong_of_check hc [s, e] hr)
      refine ⟨root, rcOptArt.toRecheckArtifact, ce, IxCC.Exe.Machine.RcOpt.srcCall rcOptArt, hco,
        fun args hargs s₀ hload => ?_⟩
      obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
      refine ⟨fun σ hσ => ?_, fun σ s hr' => ?_⟩
      · unfold FileTrace at hσ; rw [himg] at hσ
        exact machine_outcome_noWrong hnw
          (X86.Exe.Cert.RcOpt.machine_exe_trailer_sound hrun hm ce hchk hargs hcoreLoad hargCore heq hσ)
      · unfold FileRun at hr'; rw [himg] at hr'
        rcases X86.Exe.Cert.RcOpt.machine_exe_kept hrun hm ce hargs hcoreLoad hargCore hag heq hr' with
          hk | ⟨_, c', _, _, hgw, _⟩
        · exact fun addr hnw' => hk addr ((writable_trailer_iff ce.checked hchk addr).mp hnw')
        · exact (hnw c'.state c'.event hgw).elim

end IxCC.Correct

/-! ## Axiom Fence (`IxCCCorrect.Trailer`) -/

/-- info: 'IxCC.Correct.execImage_trailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.execImage_trailer

/-- info: 'IxCC.Correct.layoutIs_trailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.layoutIs_trailer

/-- info: 'IxCC.Correct.writable_trailer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.writable_trailer_iff

/-- info: 'IxCC.Correct.coreOf_of_checkTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.coreOf_of_checkTrailer

/-- info: 'IxCC.Correct.binds_of_checkTrailer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.binds_of_checkTrailer

/-- info: 'IxCC.Correct.loadedFile_trailer_to_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.loadedFile_trailer_to_core

/-- info: 'IxCC.Correct.tier1Check_sound_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Check_sound_shipped

/-- info: 'IxCC.Correct.tier2_plain_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier2_plain_core

/-- info: 'IxCC.Correct.tier2_plain_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier2_plain_shipped

/-- info: 'IxCC.Correct.correct_tier1_tier2_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correct_tier1_tier2_shipped

/-- info: 'IxCC.Correct.correctToday_shipped_of_verifyExeBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctToday_shipped_of_verifyExeBytes

/-- info: 'IxCC.Correct.machine_exe_file_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_exe_file_shipped

/-- info: 'IxCC.Correct.Rc.machine_exe_file_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.machine_exe_file_shipped

/-- info: 'IxCC.Correct.machine_shipped_of_verifyExeBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_shipped_of_verifyExeBytes

/-- info: 'IxCC.Correct.Rc.tier2_plain_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier2_plain_core

/-- info: 'IxCC.Correct.correctTodayShippedNoWrongAt_of_verifyExeBytesShaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctTodayShippedNoWrongAt_of_verifyExeBytesShaped

/-- info: 'IxCC.Correct.correctTodayShippedNoWrong_of_verifyExeBytesShaped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctTodayShippedNoWrong_of_verifyExeBytesShaped

/-- info: 'IxCC.Correct.machine_shippedNoWrong_of_verifyExeBytesShaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.machine_shippedNoWrong_of_verifyExeBytesShaped
