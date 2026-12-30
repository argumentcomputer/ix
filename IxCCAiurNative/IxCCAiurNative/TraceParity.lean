import Aiur.Execution.CleanRoomInterp
import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxCCAiurNative.LowerPopulate

/-!
# `IxCCAiurNative.TraceParity`: Differential Trace-Matrix Parity & Certification Theorems

Provides:
1. **`decodePopulateStdout`**: parses the `AIURPOP1` binary output envelope emitted by live
   multi-threaded `ProverShell` Stage-1 trace-population binaries (`numRows`, `numCols`,
   `nThreads`, `modeFlags`, `sliceRows`, `batchInvRows`, 64-byte `b2m16Digest`, `avx512Calls`,
   and optional raw SoA trace matrix `cols[col][row]`).
2. **`evalCleanRoomTraceMatrix`**: runs Fence-0 **`Aiur.Execution.CleanRoom.evalTraceSteps`**
   across all rows of an `Aiur.Trace.Result AiurGoldilocksF`, producing the exact SoA trace
   matrix and 64-byte `B2M16` reference digest for cell-for-cell differential verification!
3. **`checkTraceMatrixParity`, `verifyPopulateElfImage`, `verifyPopulateTamperRejection`**:
   cell-for-cell differential parity check and 1-bit tamper rejection on `.text`, `0xCC` sled,
   and `E9 09` trailer.
4. **Machine-checked certification theorems** (strictly `⊆ [propext, Classical.choice, Quot.sound]`,
   zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`):
   - `IxCCAiurNative.batchInv_sound`
   - `IxCCAiurNative.populateElf_valid`
   - `IxCCAiurNative.populateElf_seccomp_confined`
   - `IxCCAiurNative.populateElf_trailer_integrity`
   - `IxCCAiurNative.populateAvx512Kernels_certified`
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell

/-! ## 1. `AIURPOP1` Binary Output Envelope Decoder -/

/-- Decoded output from a live native multi-threaded `ProverShell` Stage-1 populate executable. -/
structure NativePopulateOutput where
  status : Nat
  numRows : Nat
  numCols : Nat
  nThreads : Nat
  modeFlags : Nat
  sliceRows : Nat
  batchInvRows : Nat
  b2m16Digest : ByteArray
  avx512Calls : Nat
  /-- Populated SoA trace slice `cols[col][row]` (`numCols × sliceRows`), empty when `sliceRows == 0`. -/
  cols : Array (Array UInt64)
  deriving Repr, BEq

/-- Parse raw `stdout` bytes from a live native Stage-1 populate `ProverShell` executable. -/
def decodePopulateStdout (bs : ByteArray) : Except String NativePopulateOutput := do
  let readAt (off : Nat) : Except String UInt64 :=
    match readU64LE? bs off with
    | some v => pure v
    | none => throw s!"AIURPOP1: truncated output at byte {off} (size = {bs.size})"
  let magic ← readAt 0x00
  unless magic == popOutMagic do
    throw s!"AIURPOP1: bad magic 0x{String.ofList (Nat.toDigits 16 magic.toNat)}"
  let status := (← readAt 0x08).toNat
  let numRows := (← readAt 0x10).toNat
  let numCols := (← readAt 0x18).toNat
  let nThreads := (← readAt 0x20).toNat
  let modeFlags := (← readAt 0x28).toNat
  let sliceRows := (← readAt 0x30).toNat
  let batchInvRows := (← readAt 0x38).toNat
  unless bs.size ≥ popOutHeaderBytes do
    throw s!"AIURPOP1: truncated header ({bs.size} < {popOutHeaderBytes})"
  let b2m16Digest := bs.extract 0x40 0x80
  let avx512Calls := (← readAt 0x80).toNat
  let expectedSize := popOutHeaderBytes + numCols * sliceRows * 8
  unless bs.size == expectedSize do
    throw s!"AIURPOP1: size mismatch ({bs.size} != expected {expectedSize})"
  let mut cols : Array (Array UInt64) := #[]
  if sliceRows > 0 then
    cols := Array.mkEmpty numCols
    let mut cursor : Nat := popOutHeaderBytes
    for _ in [:numCols] do
      let mut colArr : Array UInt64 := Array.mkEmpty sliceRows
      for _ in [:sliceRows] do
        colArr := colArr.push (← readAt cursor)
        cursor := cursor + 8
      cols := cols.push colArr
  pure {
    status, numRows, numCols, nThreads, modeFlags, sliceRows,
    batchInvRows, b2m16Digest, avx512Calls, cols
  }

/-! ## 2. Direct Fence-0 `Aiur.Execution.CleanRoom.evalTraceSteps` Oracle -/

private def mapPolyToFp (p : Aiur.Optimized.Polynomial Aiur.Library.U32.Goldilocks.F) :
    Aiur.Optimized.Polynomial Aiur.Execution.CleanRoom.Fp :=
  match p with
  | .const c => .const (Aiur.Execution.CleanRoom.Fp.ofNat c.val)
  | .var id => .var id
  | .add a b => .add (mapPolyToFp a) (mapPolyToFp b)
  | .sub a b => .sub (mapPolyToFp a) (mapPolyToFp b)
  | .mul a b => .mul (mapPolyToFp a) (mapPolyToFp b)

private def mapStepToFp (s : Aiur.Trace.Step Aiur.Library.U32.Goldilocks.F) :
    Aiur.Trace.Step Aiur.Execution.CleanRoom.Fp :=
  let op : Aiur.Trace.Operation Aiur.Execution.CleanRoom.Fp :=
    match s.operation with
    | .assign d ps => .assign d (ps.map mapPolyToFp)
    | .inverse d p => .inverse d (mapPolyToFp p)
    | .choose d gs => .choose d (gs.map (·.map mapPolyToFp))
    | .failure d ds => .failure d (ds.map mapPolyToFp)
    | .call name args d => .call name (args.map mapPolyToFp) d
    | .store ty ps d => .store ty (ps.map mapPolyToFp) d
    | .load ty a d => .load ty (mapPolyToFp a) d
    | .hint site ty kty ks d ch => .hint site ty kty (ks.map mapPolyToFp) d ch
  { scope := s.scope, operation := op }

private def mapScopeToFp (sc : Aiur.Optimized.Scope Aiur.Library.U32.Goldilocks.F) :
    Aiur.Optimized.Scope Aiur.Execution.CleanRoom.Fp :=
  { activation := mapPolyToFp sc.activation, path := sc.path }

/-- Evaluate an `Aiur.Trace.Compiler.Result Aiur.Library.U32.Goldilocks.F` across ALL rows of `inp` using Fence-0
**`Aiur.Execution.CleanRoom.evalTraceSteps`**, returning the exact SoA trace matrix `cols[c][r]`
(including optional multiplicity column when `plan.multCol? = some mc`)! -/
def evalCleanRoomTraceMatrix (traceRes : Aiur.Trace.Compiler.Result Aiur.Library.U32.Goldilocks.F)
    (plan : PopulatePlan) (inp : FrozenTraceInput) :
    Except String (Array (Array UInt64)) := do
  let fpSteps := traceRes.steps.map mapStepToFp
  let fpScopes := traceRes.chip.scopes.map mapScopeToFp
  let toFp (w : UInt64) : Aiur.Execution.CleanRoom.Fp :=
    Aiur.Execution.CleanRoom.Fp.ofNat w.toNat
  -- Build CleanRoom lookup tables from FrozenTraceInput
  let mut qMap : Std.HashMap (String × Array Aiur.Execution.CleanRoom.Fp)
      (Array Aiur.Execution.CleanRoom.Fp) := {}
  for qt in inp.queries do
    for (kArr, oArr) in qt.rows do
      qMap := qMap.insert (qt.calleeName, kArr.map toFp) (oArr.map toFp)
  let mut romByVal : Std.HashMap (Nat × Array Aiur.Execution.CleanRoom.Fp) Nat := {}
  let mut romByAddr : Std.HashMap (Nat × Nat) (Array Aiur.Execution.CleanRoom.Fp) := {}
  for rb in inp.roms do
    for addr in [:rb.rows.size] do
      let fpRow := rb.rows[addr]!.map toFp
      romByVal := romByVal.insert (rb.width, fpRow) addr
      romByAddr := romByAddr.insert (rb.width, addr) fpRow
  let mut ioBuf : Aiur.Execution.CleanRoom.IOBuffer := {}
  for ch in inp.ioChannels do
    ioBuf := { ioBuf with data := ioBuf.data.insert (toFp ch.channelId) (ch.words.map toFp) }
  let mut sHints : Std.HashMap (String × List Aiur.Execution.CleanRoom.Fp)
      (List Aiur.Execution.CleanRoom.Fp) := {}
  for h in inp.staticHints do
    sHints := sHints.insert (h.channel, (h.key.map toFp).toList) (h.output.map toFp).toList
  let numRows := inp.rowInputs.size
  let numW := traceRes.chip.roles.size
  let mut cols : Array (Array UInt64) := Array.replicate plan.numCols (Array.replicate numRows 0)
  for r in [:numRows] do
    let inVals := inp.rowInputs[r]!
    let mut initW : Array Aiur.Execution.CleanRoom.Fp := Array.replicate numW 0
    for k in [:min plan.inputCols.size inVals.size] do
      let c := plan.inputCols[k]!
      if c < initW.size then initW := initW.set! c (toFp inVals[k]!)
    let finalW ← Aiur.Execution.CleanRoom.evalTraceSteps
      fpSteps fpScopes initW qMap romByVal romByAddr ioBuf sHints
    for c in [:min numW plan.numCols] do
      let colArr := cols[c]!
      cols := cols.set! c (colArr.set! r (finalW.getD c 0).val)
    if let some mc := plan.multCol? then
      if mc < plan.numCols then
        let colArr := cols[mc]!
        let mCan := (IxMP.Field.Goldilocks.canonicalize ⟨inp.rowMults[r]?.getD 1⟩).val
        cols := cols.set! mc (colArr.set! r mCan)
  pure cols

/-! ## 3. Cell-for-Cell Differential Parity & Fail-Closed Tamper Rejection -/

/-- Verify 100% bit-exact cell-for-cell equality between two SoA trace matrices `nativeCols` and `refCols`. -/
def checkTraceMatrixParity (nativeCols refCols : Array (Array UInt64)) : Except String Unit := do
  unless nativeCols.size == refCols.size do
    throw s!"COLUMN COUNT MISMATCH: native={nativeCols.size} vs ref={refCols.size}"
  for c in [:nativeCols.size] do
    let nc := nativeCols[c]!
    let rc := refCols[c]!
    unless nc.size == rc.size do
      throw s!"ROW COUNT MISMATCH in col {c}: native={nc.size} vs ref={rc.size}"
    for r in [:nc.size] do
      let nv := nc[r]!
      let rv := rc[r]!
      unless nv == rv do
        throw s!"CELL MISMATCH at (row={r}, col={c}): native={nv} vs ref={rv}"
  pure ()

/-- Multi-PHDR-aware `.ix.cert` trailer extractor for `ProverShell` (`1T..64T`, up to `> 16` `PT_LOAD`s
plus `PF_R` `.rodata`), enforcing every hardened static ELF64 & `.ix.cert` v1 invariant:
- `ET_EXEC (2)` & `EM_X86_64 (62)`;
- `PT_INTERP == 0`, `PT_DYNAMIC == 0`, strict W^X (`(flags & 3) != 3`), `PT_NOTE ≤ 1` (`P2-2`);
- `0xCC` RX/file tail sled, page-aligned non-alloc `.ix.cert`, exact `.shstrtab`, zero padding,
  and flush EOF 3-entry SHT. -/
def extractPopulateTrailer (image : ByteArray) : Except String (Nat × ByteArray) := do
  let some v := ThreadShell.parseMultiPhdr image
    | throw "unreadable multi-PHDR ELF64 header or program headers"
  let h := v.header
  unless h.objectType == 2 && h.machine == 62 do
    throw s!"ELF64 header is not ET_EXEC/EM_X86_64 (type={h.objectType}, machine={h.machine})"
  unless v.programs.all (fun ph => ph.kind != 3) do
    throw "static populate ELF forbids PT_INTERP program header"
  unless v.programs.all (fun ph => ph.kind != 2) do
    throw "static populate ELF forbids PT_DYNAMIC program header"
  unless v.programs.all (fun ph => (ph.flags &&& 3) != 3) do
    throw "W^X violation: writable+executable program header forbidden"
  let noteCount := (v.programs.filter (fun ph => ph.kind == 4)).length
  unless noteCount ≤ 1 do
    throw s!"multiple PT_NOTE program headers forbidden (found {noteCount})"
  unless h.sectionEntrySize == Cert.shdrEntrySize do
    throw s!"e_shentsize = {h.sectionEntrySize}, expected 64"
  unless h.sectionCount == Cert.shdrCount do
    throw s!"e_shnum = {h.sectionCount}, expected 3"
  unless h.sectionNames == 2 do
    throw s!"e_shstrndx = {h.sectionNames}, expected 2"
  unless h.sectionOffset + Cert.shdrTableSize == image.size do
    throw "section header table does not end flush at EOF"
  let coreSz := v.programs.foldl (init := 0) fun acc ph =>
    if ph.kind == 1 && ph.fileSize > 0 then max acc (ph.offset + ph.fileSize) else acc
  unless 64 ≤ coreSz && coreSz ≤ image.size do
    throw s!"file-backed PT_LOAD extent {coreSz} out of range"
  let pageEnd := alignUp coreSz Cert.certPageSize
  unless pageEnd ≤ h.sectionOffset do
    throw "section table starts before pageEnd"
  let some s0 := ELFRead.sectionHeader image h.sectionOffset
    | throw "missing section header 0"
  let some s1 := ELFRead.sectionHeader image (h.sectionOffset + 64)
    | throw "missing section header 1"
  let some s2 := ELFRead.sectionHeader image (h.sectionOffset + 128)
    | throw "missing section header 2"
  let nullShdr : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  unless s0 == nullShdr do
    throw "section header 0 is not SHT_NULL"
  unless s1.nameOffset == 1 && s1.sectionType == 1 && s1.flags == 0 && s1.address == 0 &&
      s1.offset == pageEnd && s1.link == 0 && s1.info == 0 && s1.alignment == 8 &&
      s1.entrySize == 0 do
    throw "section header 1 (.ix.cert) violates non-alloc page-aligned layout"
  let certEnd := pageEnd + s1.size
  unless certEnd ≤ h.sectionOffset do
    throw ".ix.cert section extends past section header table"
  unless s2.nameOffset == 10 && s2.sectionType == 3 && s2.flags == 0 && s2.address == 0 &&
      s2.offset == certEnd && s2.size == Cert.shstrtabBytes.size && s2.link == 0 && s2.info == 0 &&
      s2.alignment == 1 && s2.entrySize == 0 do
    throw "section header 2 (.shstrtab) violates exact v1 layout"
  let shstrEnd := certEnd + Cert.shstrtabBytes.size
  unless h.sectionOffset == alignUp shstrEnd 8 do
    throw "e_shoff is not 8-byte aligned immediately after .shstrtab"
  unless Cert.allByteInRange image coreSz pageEnd Cert.trapByte do
    throw "file tail [coreSz, pageEnd) contains a non-0xCC byte (code smuggling rejected)"
  unless image.extract certEnd shstrEnd == Cert.shstrtabBytes do
    throw ".shstrtab bytes do not match exact v1 table"
  unless Cert.allByteInRange image shstrEnd h.sectionOffset 0 do
    throw "section header alignment padding contains a non-zero byte"
  pure (coreSz, image.extract pageEnd certEnd)

/-- Verify an emitted Stage-1 populate `ELF64 || E9 09` binary image end-to-end. -/
def verifyPopulateElfImage (image : ByteArray) : Except String UnifiedBinaryCertV1 := do
  let (coreSz, payload) ← extractPopulateTrailer image
  let cert ← decodeUnifiedV1 payload
  let coreZeroed := Cert.zeroShdr (image.extract 0 coreSz)
  let actualRoot := IxCC.Crypto.B2M16.AddressV1.b2m16Pure coreZeroed
  unless actualRoot == cert.payload.coreB2m16Root do
    throw "populate B2M16 core root mismatch"
  unless cert.payload.publicPropertyClaim == populateClaimRoot do
    throw "populate publicPropertyClaim mismatch"
  unless cert.payload.fpContract == .noHwFp && cert.payload.bounds.seccompEnabled do
    throw "populate security contract flags mismatch"
  pure cert

private def flipPopByteAt (bs : ByteArray) (pos : Nat) : ByteArray :=
  if h : pos < bs.size then
    bs.set! pos (bs.data[pos] ^^^ 0x01)
  else bs

private def setPopU32LE (bs : ByteArray) (pos : Nat) (v : UInt32) : ByteArray := Id.run do
  let mut out := bs
  for i in [:4] do
    if pos + i < out.size then
      out := out.set! (pos + i) ((v >>> UInt32.ofNat (8 * i)).toUInt8)
  return out

/-- Negative-control tamper rejection test for Stage-1 Populate `ELF64 || E9 09` binaries:
1. ACCEPTS the authentic binary;
2. REJECTS a 1-bit flip in `.text` (B2M16 core digest mismatch);
3. REJECTS a 1-bit flip in the `0xCC` RX page-tail trap sled;
4. REJECTS a 1-bit flip in the `E9 09` trailer payload;
5. REJECTS PHDR policy violations (`PT_INTERP`, `PT_DYNAMIC`, W^X `PF_W|PF_X`, duplicate `PT_NOTE`, `P2-2`)! -/
def verifyPopulateTamperRejection (e : EmittedPopulateElf) : Except String Unit := do
  let _ ← verifyPopulateElfImage e.fullElfBytes
  let textFlipOff := e.proverCert.checked.plan.placement.textOffset + 4
  match verifyPopulateElfImage (flipPopByteAt e.fullElfBytes textFlipOff) with
  | .ok _ => throw "SECURITY FAILURE: tampered populate .text was accepted!"
  | .error _ => pure ()
  let coreSz := e.coreBytes.size
  let pageEnd := alignUp coreSz Cert.certPageSize
  if coreSz < pageEnd then
    match verifyPopulateElfImage (flipPopByteAt e.fullElfBytes coreSz) with
    | .ok _ => throw "SECURITY FAILURE: tampered populate 0xCC sled was accepted!"
    | .error _ => pure ()
  match verifyPopulateElfImage (flipPopByteAt e.fullElfBytes (pageEnd + 8)) with
  | .ok _ => throw "SECURITY FAILURE: tampered populate E9 09 trailer was accepted!"
  | .error _ => pure ()
  -- P2-2 PHDR static/W^X/single-PT_NOTE negative controls (PHDR[0] starts at byte 64, PHDR[1] at 120)
  -- Mutate PHDR[0] p_type -> PT_INTERP (3)
  match extractPopulateTrailer (setPopU32LE e.fullElfBytes 64 3) with
  | .ok _ => throw "SECURITY FAILURE: PT_INTERP PHDR was accepted by extractPopulateTrailer!"
  | .error _ => pure ()
  -- Mutate PHDR[0] p_type -> PT_DYNAMIC (2)
  match extractPopulateTrailer (setPopU32LE e.fullElfBytes 64 2) with
  | .ok _ => throw "SECURITY FAILURE: PT_DYNAMIC PHDR was accepted by extractPopulateTrailer!"
  | .error _ => pure ()
  -- Mutate PHDR[0] p_flags -> 7 (PF_R | PF_W | PF_X, W^X violation!)
  match extractPopulateTrailer (setPopU32LE e.fullElfBytes 68 7) with
  | .ok _ => throw "SECURITY FAILURE: RWX W^X violation was accepted by extractPopulateTrailer!"
  | .error _ => pure ()
  -- Mutate PHDR[0] & PHDR[1] p_type -> PT_NOTE (4) (duplicate PT_NOTE > 1!)
  let dupNote := setPopU32LE (setPopU32LE e.fullElfBytes 64 4) 120 4
  match extractPopulateTrailer dupNote with
  | .ok _ => throw "SECURITY FAILURE: multiple PT_NOTE PHDRs were accepted by extractPopulateTrailer!"
  | .error _ => pure ()
  pure ()

/-! ## 4. Machine-Checked Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **Theorem 1 (`IxCCAiurNative.batchInv_sound`):**
Algebraic soundness & exact `B = 256` cost theorem for Montgomery batch Goldilocks `Fp` inversion:
- `1` single Fermat `p - 2` inv + `3 * (B - 1) = 765` muls per `B = 256` batch;
- Zero-safe sentinel (`x[i] = 0 → out[i] = 0`);
- Exact modular inverse (`x[i] ≠ 0 → (x[i] * out[i]) % p = 1`) and canonical `< p`;
- Bit-for-bit equality with `IxMP.Field.Goldilocks.inv` AND `Aiur.Execution.CleanRoom.Fp.inv`. -/
theorem batchInv_sound (xs : Array UInt64)
    (hcan : ∀ (i : Nat) (hi : i < xs.size), xs[i].toNat < glModulusNat) :
    let out := montgomeryBatchInv xs
    out.size = xs.size ∧
    (∀ (i : Nat) (hi : i < xs.size),
      let x := xs[i]'hi
      let y := out[i]'(by rw [(montgomeryBatchInv_sound xs hcan).1]; exact hi)
      y.toNat < glModulusNat ∧
      (x = 0 → y = 0) ∧
      (x ≠ 0 → (x.toNat * y.toNat) % glModulusNat = 1) ∧
      y = (if x == 0 then 0 else (IxMP.Field.Goldilocks.inv ⟨x⟩).val) ∧
      y = (Aiur.Execution.CleanRoom.Fp.inv ⟨x, hcan i hi⟩).val) ∧
    montgomeryBatchInvOpCount montgomeryBatchSize = (1, 765) :=
  montgomeryBatchInv_sound xs hcan

/-- **Theorem 2 (`IxCCAiurNative.populateElf_valid`):**
For ANY emitted Stage-1 trace-population executable `e : EmittedPopulateElf`:
1. Its worker relocatable `.o` passes `ELF.Valid e.objInput e.objCert.bytes` and `ELFRead.parse`
   recovers the exact 64-byte `B2M16` `Provenance.ixir2` root `populateClaimRoot`;
2. Its `ProverShellConfig` is admissible (`e.proverConfig.check = true`);
3. Every x86-64 shell instruction, branch target, `syscall`, `ldmxcsr 0x1F80` stub call, and
   export call passes `Exe.Shell.Valid` (`e.proverCert.shell`)! -/
theorem populateElf_valid (e : EmittedPopulateElf) :
    ELF.Valid e.objInput e.objCert.bytes ∧
    (∃ view, ELFRead.parse e.objCert.bytes = some view ∧
      view.provenance = .ixir2 populateClaimRoot.hash ∧
      populateClaimRoot.hash.size = 64) ∧
    e.proverConfig.check = true ∧
    Exe.Shell.Valid
      ((mkPopulateProverInput e.proverConfig e.objCert.bytes).frame.code
        (fileBase + e.proverCert.checked.plan.placement.dataOffset))
      e.coreBytes e.proverCert.checked.plan.placement.shellOffset
      (threadExportAt e.objCert.bytes e.proverCert.checked.plan.placement) := by
  have hValid := e.objCert.valid
  obtain ⟨view, hParse, hFields⟩ := hValid
  have hProv : view.provenance = .ixir2 populateClaimRoot.hash := by
    rw [hFields.provenance, e.hObjProv]
    rfl
  refine ⟨⟨view, hParse, hFields⟩, ⟨view, hParse, hProv, populateClaimRoot_size⟩,
    e.proverCert.configOk, ?_⟩
  rw [e.hCoreDef]
  exact e.proverCert.shell

/-- **Theorem 3 (`IxCCAiurNative.populateElf_seccomp_confined`):**
For EVERY Stage-1 Populate `ProverShell` configuration (`katMode ∈ {true, false}`, up to `32T`):
1. `defaultPopulateProverConfig_check`: `32` max threads, `64 KiB` stack, `2 MiB` worker slabs,
   `MADV_HUGEPAGE` SoA shared arena at `0x0180_0000_0000`, unmapped 4 KiB MMU guard pages;
2. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot reach pre-seccomp blocks;
3. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before `prctl`/`seccomp`,
   and KAT mode emits ZERO entropy syscalls;
4. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`: post-seccomp `getrandom(318)`
   and `openat(257)` are killed with `SECCOMP_RET_KILL_PROCESS` (`SIGSYS`);
5. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` zeroes ALL 64 seed bytes before `exit_group`;
6. `proverSharedArena_disjoint` & `phasePartition_disjoint`: SoA arena is strictly disjoint from all
   worker stacks/heaps/guard pages, and distinct row stripes owned by threads `i ≠ j` are disjoint! -/
theorem populateElf_seccomp_confined (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = defaultPopulateProverConfig katMode) :
    (defaultPopulateProverConfig katMode).check = true ∧
    (∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      (∀ t ∈ blockTermTargets (proverShell s).blocks[b], PB.args ≤ t) ∧
      (∀ t ∈ blockCallTargets (proverShell s).blocks[b], PB.args ≤ t)) ∧
    (PB.seedGetrandom < PB.prctl ∧ PB.prctl < PB.seccomp ∧ PB.seccomp < PB.args ∧
      (katMode = true →
        blockHasSyscall
          ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) = false)) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrGetrandom,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess ∧
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess) ∧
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
    (∀ i < (defaultPopulateProverConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (defaultPopulateProverConfig katMode))).disjoint
        (proverWorkerRegion (defaultPopulateProverConfig katMode) i)) ∧
    (∀ (pp : PhasePartition) {i j : Nat}, i ≠ j → (pp.workerSlice i).disjoint (pp.workerSlice j)) := by
  have hPre := proverShell_getrandom_strictly_pre_seccomp s
  have hDisj := proverSharedArena_disjoint (defaultPopulateProverConfig katMode)
    (defaultPopulateProverConfig_check katMode)
  refine ⟨defaultPopulateProverConfig_check katMode,
    fun b hb hge => proverShell_postSeccomp_closed s b hb hge,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, fun hKat => hPre.2.2.2.1 (by rw [hCfg, hKat]; rfl)⟩,
    fun a0l a0h a1l a1h a2l a2h =>
      ⟨proverSeccompBpf_kills_getrandom a0l a0h a1l a1h a2l a2h,
       proverSeccompBpf_kills_openat a0l a0h a1l a1h a2l a2h⟩,
    fun hVal hLim st hRip hWr => proverShell_seed_zeroized_on_exit s hVal hLim st hRip hWr,
    hDisj.2.1,
    fun pp {_ _} hne => phasePartition_disjoint pp hne⟩

private theorem encodeUnifiedBodyV1_size_lt_pop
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

/-- **Theorem 4 (`IxCCAiurNative.populateElf_trailer_integrity`):**
For ANY emitted Stage-1 trace-population executable `e : EmittedPopulateElf`, proves the
complete red-team hardened `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled;
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes`, `publicPropertyClaim = populateClaimRoot`,
   `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem populateElf_trailer_integrity (e : EmittedPopulateElf) :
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
    e.unifiedCert.payload.publicPropertyClaim = populateClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkPopulateUnifiedCert e.proverConfig.layout.stack e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_pop
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      populateClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      populateClaimRoot_size
      0x0000_0000_0000_0008
      (UInt64.ofNat e.proverConfig.layout.stack)
      0x0000_0000_0000_003F
  have hRt := decodeUnifiedV1_encodeUnifiedV1
    (mkPopulateUnifiedCert e.proverConfig.layout.stack e.coreBytes)
    (mkPopulateUnifiedCert_wf e.proverConfig.layout.stack e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

/-- **Theorem 5 (`IxCCAiurNative.populateAvx512Kernels_certified`):**
Certifies ALL 7 8-lane AVX-512 Goldilocks SoA column writer `LeafKernel`s linked live into
every Stage-1 Populate executable:
- `wellFormed = true`;
- Lossless `decodeLeafBody` round-trip (`leafKernel_decode_encode`);
- Zero denied control opcodes at every instruction boundary (`leafKernel_no_denied_control`);
- Zero HW FP instructions (`fpSeq = []`);
- Exact `vzeroupper; ret` epilogue;
- SysV callee-saved GPR & flag preservation (`leafKernel_preserves_callee_saved`)! -/
theorem populateAvx512Kernels_certified :
    ∀ k ∈ allPopulateAvx512Kernels,
      k.wellFormed = true ∧
      k.fpSeq = [] ∧
      decodeLeafBody (k.body.length + 1) k.emitList = some (k.body, []) ∧
      (∀ off ∈ instructionBoundaryOffsets k.body 0, Fp.isDeniedControlAt (k.emitList.drop off) = none) ∧
      Avx2.Avx512.decodeAt k.emitBytes (k.emitBytes.size - 4) = some ⟨.vzeroupper, 3⟩ ∧
      Decode.decodeAt k.emitBytes (k.emitBytes.size - 1) = some ⟨Decode.Operation.ret, 1⟩ ∧
      (∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List k.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) := by
  intro k hk
  have hwf : k.wellFormed = true := by
    simp only [allPopulateAvx512Kernels, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact goldilocks_copy_64row_wf
    · exact goldilocks_bcast_64row_wf
    · exact goldilocks_add_64row_wf
    · exact goldilocks_sub_64row_wf
    · exact goldilocks_mul_32row_wf
    · exact goldilocks_select_64row_wf
    · exact goldilocks_eqzero_64row_wf
  have hfp : k.fpSeq = [] := by
    have hall := List.all_eq_true.mp populateAvx512Kernels_zero_hwfp k hk
    exact List.isEmpty_iff.mp hall
  have hdec := leafKernel_decode_encode k hwf []
  rw [List.append_nil] at hdec
  have hepi := leafKernel_ends_vzeroupper_ret k
  exact ⟨hwf, hfp, hdec, leafKernel_no_denied_control k hwf, hepi.2.2.1, hepi.2.2.2,
    (leafKernel_preserves_callee_saved k hwf).1⟩

/-! ## 5. Machine-Checked `execAvx512List` Lane-Wise Functional Soundness (`P1-3`)

Proves lane-wise exact Goldilocks `Fp` (`p = 2^64 - 2^32 + 1`) arithmetic soundness of ALL FOUR
AVX-512 Goldilocks building blocks linked into Stage-1 Populate kernels:
- `popAvxSubWithBorrow_sound` (`Goldilocks.sub`, canonical `< p`)
- `popAvxAddWithCarry_sound` (carry-`ε` addition)
- `popAvxCanon_sound` (`Goldilocks.canonicalize`, canonical `< p`)
- `popAvxAddCanon_sound` (`popAvxAddWithCarry ++ popAvxCanon = Goldilocks.add`, canonical `< p`)
- `popAvxMulCore_sound` (`popAvxMulCore = Goldilocks.mul`, canonical `< p`)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

private def popAllOnes64 : UInt64 := 0xFFFFFFFFFFFFFFFF

private theorem popExecAvx512List_append (xs ys : List Avx512Instr) (st : Avx512State) :
    execAvx512List (xs ++ ys) st = (execAvx512List xs st).bind (execAvx512List ys) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, execAvx512List, bind, Except.bind]
      cases Avx512State.execInstr x st with
      | error e => rfl
      | ok mid => exact ih mid

private theorem popExecAvx512List_append_ok {xs ys : List Avx512Instr} {st st1 st2 : Avx512State}
    (h1 : execAvx512List xs st = .ok st1) (h2 : execAvx512List ys st1 = .ok st2) :
    execAvx512List (xs ++ ys) st = .ok st2 := by
  rw [popExecAvx512List_append, h1]; exact h2

private theorem pop_xor_allOnes_testBit63 (x : UInt64) :
    (x ^^^ popAllOnes64).toNat.testBit 63 = !x.toNat.testBit 63 := by
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  have h1 : popAllOnes64.toNat.testBit 63 = true := by decide
  rw [h1]
  cases x.toNat.testBit 63 <;> rfl

private theorem pop_testBit63_eq_decide (x : UInt64) :
    x.toNat.testBit 63 = decide (2 ^ 63 ≤ x.toNat) := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · have hdiv : x.toNat / 2 ^ 63 = 1 := by omega
    rw [hdiv, decide_eq_true h]; rfl
  · have hdiv : x.toNat / 2 ^ 63 = 0 := by omega
    rw [hdiv, decide_eq_false h]; rfl

private theorem pop_shr64_63_toNat (x : UInt64) :
    (shr64Lane x 63).toNat = if x.toNat.testBit 63 then 1 else 0 := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [pop_testBit63_eq_decide]
  unfold shr64Lane
  have hlt : (63 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftRight,
    show (63 : UInt8).toUInt64.toNat % 64 = 63 from rfl, Nat.shiftRight_eq_div_pow]
  by_cases h : 2 ^ 63 ≤ x.toNat
  · rw [decide_eq_true h, ite_eq_left rfl]; omega
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega

private theorem pop_shr64_32_toNat (x : UInt64) :
    (shr64Lane x 32).toNat = x.toNat / 2 ^ 32 := by
  unfold shr64Lane
  have hlt : (32 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftRight,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]

private theorem pop_shl64_32_toNat (x : UInt64) :
    (shl64Lane x 32).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := by
  unfold shl64Lane
  have hlt : (32 : UInt8).toNat < 64 := by decide
  simp only [hlt, ↓reduceIte, UInt64.toNat_shiftLeft,
    show (32 : UInt8).toUInt64.toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  have hpow : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hpow, Nat.mul_mod_mul_right]

private theorem pop_and_eps_toNat (x : UInt64) :
    (x &&& goldilocksEps).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show goldilocksEps.toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem pop_or_disjoint32_toNat (lo32 hi32 : UInt64) (hlo : lo32.toNat < 2 ^ 32) :
    (lo32 ||| shl64Lane hi32 32).toNat = lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 := by
  have hhi : (shl64Lane hi32 32).toNat = (hi32.toNat % 2 ^ 32) * 2 ^ 32 := pop_shl64_32_toNat hi32
  have hsum_lt : lo32.toNat + (hi32.toNat % 2 ^ 32) * 2 ^ 32 < 2 ^ 64 := by
    have : hi32.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [UInt64.toNat_or, hhi]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm (hi32.toNat % 2 ^ 32), Nat.add_comm lo32.toNat,
      Nat.testBit_two_pow_mul_add _ hlo, Nat.testBit_two_pow_mul]
  by_cases hi : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [hi, hge]
  · have hge : 32 ≤ i := by omega
    have hlt2 : lo32.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) hge)
    simp [hi, hge, Nat.testBit_lt_two_pow hlt2]

private theorem pop_u64_sub_toNat (a b : UInt64) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [UInt64.toNat_sub]
  change (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 = _
  by_cases h : b.toNat ≤ a.toNat <;> simp only [h, ↓reduceIte] <;> omega

private theorem pop_u64_add_toNat (a b : UInt64) :
    (a + b).toNat = if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ 64 := by
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  rw [UInt64.toNat_add]
  change (a.toNat + b.toNat) % 2 ^ 64 = _
  by_cases h : a.toNat + b.toNat < 2 ^ 64 <;> simp only [h, ↓reduceIte] <;> omega

private theorem pop_sub_borrow_bit63 (a b : UInt64) :
    let d := a - b
    let t0 := a ^^^ popAllOnes64
    let w := (t0 &&& b) ||| ((t0 ||| b) &&& d)
    shr64Lane w 63 = if a.toNat < b.toNat then 1 else 0 := by
  intro d t0 w
  apply UInt64.toNat_inj.mp
  rw [pop_shr64_63_toNat]
  have hw : w.toNat.testBit 63 =
      (((!a.toNat.testBit 63) && b.toNat.testBit 63) ||
       (((!a.toNat.testBit 63) || b.toNat.testBit 63) && d.toNat.testBit 63)) := by
    simp only [w, t0, UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and,
      pop_xor_allOnes_testBit63]
  rw [hw, pop_testBit63_eq_decide a, pop_testBit63_eq_decide b, pop_testBit63_eq_decide d]
  have hd : d.toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat :=
    pop_u64_sub_toNat a b
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases hlt : a.toNat < b.toNat
  · have hnotle : ¬ (b.toNat ≤ a.toNat) := by omega
    rw [ite_eq_right hnotle] at hd
    rw [ite_eq_left hlt]
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · have hd63 : 2 ^ 63 ≤ d.toNat := by omega
      rw [decide_eq_true ha63, decide_eq_true hb63, decide_eq_true hd63]; rfl
    · omega
    · rw [decide_eq_false ha63, decide_eq_true hb63]; rfl
    · have hd63 : 2 ^ 63 ≤ d.toNat := by omega
      rw [decide_eq_false ha63, decide_eq_false hb63, decide_eq_true hd63]; rfl
  · have hle : b.toNat ≤ a.toNat := by omega
    rw [ite_eq_left hle] at hd
    rw [ite_eq_right hlt]
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · have hd63 : ¬ (2 ^ 63 ≤ d.toNat) := by omega
      rw [decide_eq_true ha63, decide_eq_true hb63, decide_eq_false hd63]; rfl
    · rw [decide_eq_true ha63, decide_eq_false hb63]; rfl
    · omega
    · have hd63 : ¬ (2 ^ 63 ≤ d.toNat) := by omega
      rw [decide_eq_false ha63, decide_eq_false hb63, decide_eq_false hd63]; rfl

private theorem pop_add_carry_bit63 (a b : UInt64) :
    let s := a + b
    let w := (a &&& b) ||| ((a ||| b) &&& (s ^^^ popAllOnes64))
    shr64Lane w 63 = if 2 ^ 64 ≤ a.toNat + b.toNat then 1 else 0 := by
  intro s w
  apply UInt64.toNat_inj.mp
  rw [pop_shr64_63_toNat]
  have hw : w.toNat.testBit 63 =
      ((a.toNat.testBit 63 && b.toNat.testBit 63) ||
       ((a.toNat.testBit 63 || b.toNat.testBit 63) && !s.toNat.testBit 63)) := by
    simp only [w, UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and,
      pop_xor_allOnes_testBit63]
  rw [hw, pop_testBit63_eq_decide a, pop_testBit63_eq_decide b, pop_testBit63_eq_decide s]
  have hs : s.toNat = if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - 2 ^ 64 :=
    pop_u64_add_toNat a b
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hnotlt : ¬ (a.toNat + b.toNat < 2 ^ 64) := by omega
    rw [ite_eq_right hnotlt] at hs
    rw [ite_eq_left hge]
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · rw [decide_eq_true ha63, decide_eq_true hb63]; rfl
    · have hs63 : ¬ (2 ^ 63 ≤ s.toNat) := by omega
      rw [decide_eq_true ha63, decide_eq_false hb63, decide_eq_false hs63]; rfl
    · have hs63 : ¬ (2 ^ 63 ≤ s.toNat) := by omega
      rw [decide_eq_false ha63, decide_eq_true hb63, decide_eq_false hs63]; rfl
    · omega
  · have hlt : a.toNat + b.toNat < 2 ^ 64 := by omega
    rw [ite_eq_left hlt] at hs
    rw [ite_eq_right hge]
    by_cases ha63 : 2 ^ 63 ≤ a.toNat <;> by_cases hb63 : 2 ^ 63 ≤ b.toNat
    · omega
    · have hs63 : 2 ^ 63 ≤ s.toNat := by omega
      rw [decide_eq_true ha63, decide_eq_false hb63, decide_eq_true hs63]; rfl
    · have hs63 : 2 ^ 63 ≤ s.toNat := by omega
      rw [decide_eq_false ha63, decide_eq_true hb63, decide_eq_true hs63]; rfl
    · rw [decide_eq_false ha63, decide_eq_false hb63]; rfl

/-- Pure lane-wise model of `popAvxSubWithBorrow`. -/
def popLaneSubWithBorrow (a b : UInt64) : UInt64 :=
  let out := a - b
  let t0 := a ^^^ popAllOnes64
  let t1 := (t0 &&& b) ||| ((t0 ||| b) &&& out)
  out - shr64Lane t1 63 * goldilocksEps

/-- Pure lane-wise model of `popAvxAddWithCarry`. -/
def popLaneAddWithCarry (a b : UInt64) : UInt64 :=
  let out := a + b
  let t0 := (a &&& b) ||| ((a ||| b) &&& (out ^^^ popAllOnes64))
  out + shr64Lane t0 63 * goldilocksEps

/-- Pure lane-wise model of `popAvxCanon`. -/
def popLaneCanon (x : UInt64) : UInt64 :=
  let t0 := x - goldilocksP
  let t1 := x ^^^ popAllOnes64
  let b := shr64Lane ((t1 &&& goldilocksP) ||| ((t1 ||| goldilocksP) &&& t0)) 63
  let mask := (0 : UInt64) - b
  t0 ^^^ ((x ^^^ t0) &&& mask)

private theorem popLaneSubWithBorrow_eq (a b : UInt64) :
    popLaneSubWithBorrow a b =
      if a.toNat < b.toNat then (a - b) - goldilocksEps else a - b := by
  unfold popLaneSubWithBorrow; dsimp only
  rw [pop_sub_borrow_bit63 a b]
  split <;> simp

private theorem popLaneAddWithCarry_eq (a b : UInt64) :
    popLaneAddWithCarry a b =
      if 2 ^ 64 ≤ a.toNat + b.toNat then (a + b) + goldilocksEps else a + b := by
  unfold popLaneAddWithCarry; dsimp only
  rw [pop_add_carry_bit63 a b]
  split <;> simp

private theorem popLaneCanon_eq (x : UInt64) :
    popLaneCanon x = if x.toNat < goldilocksP.toNat then x else x - goldilocksP := by
  unfold popLaneCanon; dsimp only
  rw [pop_sub_borrow_bit63 x goldilocksP]
  by_cases hlt : x.toNat < goldilocksP.toNat
  · simp only [hlt, ↓reduceIte]
    have hmask : (0 : UInt64) - 1 = popAllOnes64 := rfl
    rw [hmask]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 : popAllOnes64.toBitVec.getLsbD i = true := by
      have h0 : popAllOnes64.toBitVec = BitVec.allOnes 64 := rfl
      rw [h0, BitVec.getLsbD_allOnes]; simp [hi]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and, h1, Bool.and_true]
    cases x.toBitVec.getLsbD i <;> cases (x - goldilocksP).toBitVec.getLsbD i <;> rfl
  · simp only [hlt, ↓reduceIte]
    have hmask : (0 : UInt64) - 0 = 0 := rfl
    rw [hmask]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp

private theorem popLaneCanon_toNat (x : UInt64) :
    (popLaneCanon x).toNat = x.toNat % goldilocksP.toNat ∧
    (popLaneCanon x).toNat < goldilocksP.toNat := by
  rw [popLaneCanon_eq]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hp : goldilocksP.toNat = 18446744069414584321 := rfl
  by_cases hlt : x.toNat < goldilocksP.toNat
  · rw [ite_eq_left hlt]
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · rw [ite_eq_right hlt, pop_u64_sub_toNat]
    have hle : goldilocksP.toNat ≤ x.toNat := by omega
    rw [ite_eq_left hle]
    have hmod : x.toNat % goldilocksP.toNat = x.toNat - goldilocksP.toNat := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hmod.symm, by omega⟩

private theorem popLaneCanon_eq_goldilocks (x : UInt64) :
    popLaneCanon x = (IxMP.Field.Goldilocks.canonicalize ⟨x⟩).val := by
  apply UInt64.toNat_inj.mp
  have h1 := popLaneCanon_toNat x
  have h2 := IxMP.Field.Goldilocks.toNat_canonicalize ⟨x⟩
  have h3 := IxMP.Field.Goldilocks.toNat_eq_val_of_canonical (IxMP.Field.Goldilocks.canonical_canonicalize ⟨x⟩)
  have hmod : goldilocksP.toNat = IxMP.Field.Goldilocks.modulus := rfl
  rw [h1.1, hmod, ← h3, h2]
  rfl

private theorem popLaneSub_exact (a b : UInt64)
    (ha : a.toNat < goldilocksP.toNat) (hb : b.toNat < goldilocksP.toNat) :
    (popLaneSubWithBorrow a b).toNat < goldilocksP.toNat ∧
    (popLaneSubWithBorrow a b).toNat = (a.toNat + goldilocksP.toNat - b.toNat) % goldilocksP.toNat ∧
    popLaneSubWithBorrow a b = (IxMP.Field.Goldilocks.sub ⟨a⟩ ⟨b⟩).val := by
  have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have heps : goldilocksEps.toNat = 2 ^ 32 - 1 := rfl
  have hboth : (popLaneSubWithBorrow a b).toNat < goldilocksP.toNat ∧
      (popLaneSubWithBorrow a b).toNat = (a.toNat + goldilocksP.toNat - b.toNat) % goldilocksP.toNat := by
    rw [popLaneSubWithBorrow_eq]
    by_cases hlt : a.toNat < b.toNat
    · simp only [hlt, ↓reduceIte, pop_u64_sub_toNat]
      have hnotle : ¬ (b.toNat ≤ a.toNat) := by omega
      simp only [hnotle, ↓reduceIte]
      have hge_eps : goldilocksEps.toNat ≤ 2 ^ 64 + a.toNat - b.toNat := by omega
      simp only [hge_eps, ↓reduceIte]
      have hval : 2 ^ 64 + a.toNat - b.toNat - goldilocksEps.toNat = a.toNat + goldilocksP.toNat - b.toNat := by omega
      rw [hval]
      have hlt_p : a.toNat + goldilocksP.toNat - b.toNat < goldilocksP.toNat := by omega
      exact ⟨hlt_p, (Nat.mod_eq_of_lt hlt_p).symm⟩
    · simp only [hlt, ↓reduceIte, pop_u64_sub_toNat]
      have hle : b.toNat ≤ a.toNat := by omega
      simp only [hle, ↓reduceIte]
      have hlt_p : a.toNat - b.toNat < goldilocksP.toNat := by omega
      have hadd_p : a.toNat + goldilocksP.toNat - b.toNat = (a.toNat - b.toNat) + goldilocksP.toNat := by omega
      rw [hadd_p, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_p]
      exact ⟨hlt_p, rfl⟩
  refine ⟨hboth.1, hboth.2, ?_⟩
  apply UInt64.toNat_inj.mp
  have hsubCan := IxMP.Field.Goldilocks.canonical_sub ⟨a⟩ ⟨b⟩
  have hsubVal := IxMP.Field.Goldilocks.toNat_eq_val_of_canonical hsubCan
  have hsubNat := IxMP.Field.Goldilocks.toNat_sub ⟨a⟩ ⟨b⟩
  have haN : (IxMP.Field.Goldilocks.mk a).toNat = a.toNat :=
    IxMP.Field.Goldilocks.toNat_eq_val_of_canonical ha
  have hbN : (IxMP.Field.Goldilocks.mk b).toNat = b.toNat :=
    IxMP.Field.Goldilocks.toNat_eq_val_of_canonical hb
  have hmod : goldilocksP.toNat = IxMP.Field.Goldilocks.modulus := rfl
  rw [hboth.2, ← hsubVal, hsubNat, haN, hbN, hmod]

private theorem popLaneAddWithCarry_toNat (a b : UInt64)
    (ha : a.toNat < goldilocksP.toNat) (hb : b.toNat < goldilocksP.toNat) :
    (popLaneAddWithCarry a b).toNat =
      if a.toNat + b.toNat < 2 ^ 64 then a.toNat + b.toNat else a.toNat + b.toNat - goldilocksP.toNat := by
  have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have heps : goldilocksEps.toNat = 2 ^ 32 - 1 := rfl
  rw [popLaneAddWithCarry_eq]
  by_cases hge : 2 ^ 64 ≤ a.toNat + b.toNat
  · have hnotlt : ¬ (a.toNat + b.toNat < 2 ^ 64) := by omega
    simp only [hge, hnotlt, ↓reduceIte, pop_u64_add_toNat]
    have hlt2 : a.toNat + b.toNat - 2 ^ 64 + goldilocksEps.toNat < 2 ^ 64 := by omega
    simp only [hlt2, ↓reduceIte]
    omega
  · have hlt : a.toNat + b.toNat < 2 ^ 64 := by omega
    simp only [hge, hlt, ↓reduceIte, pop_u64_add_toNat]

private theorem popLaneAddCanon_exact (a b : UInt64)
    (ha : a.toNat < goldilocksP.toNat) (hb : b.toNat < goldilocksP.toNat) :
    (popLaneCanon (popLaneAddWithCarry a b)).toNat < goldilocksP.toNat ∧
    (popLaneCanon (popLaneAddWithCarry a b)).toNat = (a.toNat + b.toNat) % goldilocksP.toNat ∧
    popLaneCanon (popLaneAddWithCarry a b) = (IxMP.Field.Goldilocks.add ⟨a⟩ ⟨b⟩).val := by
  have hcan := popLaneCanon_toNat (popLaneAddWithCarry a b)
  have hadd := popLaneAddWithCarry_toNat a b ha hb
  have hmodEq : (popLaneCanon (popLaneAddWithCarry a b)).toNat = (a.toNat + b.toNat) % goldilocksP.toNat := by
    rw [hcan.1, hadd]
    by_cases hlt : a.toNat + b.toNat < 2 ^ 64
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt]
      have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
      have hge_p : goldilocksP.toNat ≤ a.toNat + b.toNat := by omega
      have hsub_lt : a.toNat + b.toNat - goldilocksP.toNat < goldilocksP.toNat := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hsub_lt]
  refine ⟨hcan.2, hmodEq, ?_⟩
  apply UInt64.toNat_inj.mp
  have haddCan := IxMP.Field.Goldilocks.canonical_add ⟨a⟩ ⟨b⟩
  have haddVal := IxMP.Field.Goldilocks.toNat_eq_val_of_canonical haddCan
  have haddNat := IxMP.Field.Goldilocks.toNat_add ⟨a⟩ ⟨b⟩
  have haN : (IxMP.Field.Goldilocks.mk a).toNat = a.toNat :=
    IxMP.Field.Goldilocks.toNat_eq_val_of_canonical ha
  have hbN : (IxMP.Field.Goldilocks.mk b).toNat = b.toNat :=
    IxMP.Field.Goldilocks.toNat_eq_val_of_canonical hb
  have hmod : goldilocksP.toNat = IxMP.Field.Goldilocks.modulus := rfl
  rw [hmodEq, ← haddVal, haddNat, haN, hbN, hmod]

private def popLaneMul128 (v w : UInt64) : UInt64 × UInt64 :=
  let v0 := v &&& goldilocksEps
  let v1 := shr64Lane v 32
  let w0 := w &&& goldilocksEps
  let w1 := shr64Lane w 32
  let p00 := v0 * w0
  let p01 := v0 * w1
  let p10 := v1 * w0
  let p11 := v1 * w1
  let m0 := shr64Lane p00 32 + (p01 &&& goldilocksEps) + (p10 &&& goldilocksEps)
  let lo := (p00 &&& goldilocksEps) ||| shl64Lane m0 32
  let hi := p11 + shr64Lane p01 32 + shr64Lane p10 32 + shr64Lane m0 32
  (lo, hi)

private theorem popLaneMul128_exact (v w : UInt64) :
    (popLaneMul128 v w).1.toNat + 2 ^ 64 * (popLaneMul128 v w).2.toNat = v.toNat * w.toNat := by
  unfold popLaneMul128; dsimp only
  have hv : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have hw : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hv0 : (v &&& goldilocksEps).toNat = v.toNat % 2 ^ 32 := pop_and_eps_toNat v
  have hv1 : (shr64Lane v 32).toNat = v.toNat / 2 ^ 32 := pop_shr64_32_toNat v
  have hw0 : (w &&& goldilocksEps).toNat = w.toNat % 2 ^ 32 := pop_and_eps_toNat w
  have hw1 : (shr64Lane w 32).toNat = w.toNat / 2 ^ 32 := pop_shr64_32_toNat w
  let v0n := v.toNat % 2 ^ 32; let v1n := v.toNat / 2 ^ 32
  let w0n := w.toNat % 2 ^ 32; let w1n := w.toNat / 2 ^ 32
  have hv0_lt : v0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv1_lt : v1n < 2 ^ 32 := by omega
  have hw0_lt : w0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hw1_lt : w1n < 2 ^ 32 := by omega
  have hmul_lt : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 → a * b < 2 ^ 64 := by
    intro a b ha hb
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)
  have hp00 : ((v &&& goldilocksEps) * (w &&& goldilocksEps)).toNat = v0n * w0n := by
    rw [UInt64.toNat_mul, hv0, hw0]; exact Nat.mod_eq_of_lt (hmul_lt v0n w0n hv0_lt hw0_lt)
  have hp01 : ((v &&& goldilocksEps) * shr64Lane w 32).toNat = v0n * w1n := by
    rw [UInt64.toNat_mul, hv0, hw1]; exact Nat.mod_eq_of_lt (hmul_lt v0n w1n hv0_lt hw1_lt)
  have hp10 : (shr64Lane v 32 * (w &&& goldilocksEps)).toNat = v1n * w0n := by
    rw [UInt64.toNat_mul, hv1, hw0]; exact Nat.mod_eq_of_lt (hmul_lt v1n w0n hv1_lt hw0_lt)
  have hp11 : (shr64Lane v 32 * shr64Lane w 32).toNat = v1n * w1n := by
    rw [UInt64.toNat_mul, hv1, hw1]; exact Nat.mod_eq_of_lt (hmul_lt v1n w1n hv1_lt hw1_lt)
  have hdiv_lt : ∀ x : Nat, x < 2 ^ 64 → x / 2 ^ 32 < 2 ^ 32 := fun x hx => by omega
  have hm0_nat :
      (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
        (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
        ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)).toNat =
      (v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32 + (v1n * w0n) % 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, pop_shr64_32_toNat, pop_and_eps_toNat, pop_and_eps_toNat,
        hp00, hp01, hp10]
    have h1 : (v0n * w0n) / 2 ^ 32 < 2 ^ 32 := hdiv_lt _ (hmul_lt v0n w0n hv0_lt hw0_lt)
    have h2 : (v0n * w1n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : (v1n * w0n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    change (((v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32) % 2 ^ 64 + (v1n * w0n) % 2 ^ 32) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  let m0n := (v0n * w0n) / 2 ^ 32 + (v0n * w1n) % 2 ^ 32 + (v1n * w0n) % 2 ^ 32
  have hm0_lt : m0n < 3 * 2 ^ 32 := by
    have h1 : (v0n * w0n) / 2 ^ 32 < 2 ^ 32 := hdiv_lt _ (hmul_lt v0n w0n hv0_lt hw0_lt)
    have h2 : (v0n * w1n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : (v1n * w0n) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hlo :
      ((((v &&& goldilocksEps) * (w &&& goldilocksEps)) &&& goldilocksEps) |||
        shl64Lane (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
          (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
          ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)) 32).toNat =
      (v0n * w0n) % 2 ^ 32 + (m0n % 2 ^ 32) * 2 ^ 32 := by
    rw [pop_or_disjoint32_toNat _ _ (by rw [pop_and_eps_toNat]; exact Nat.mod_lt _ (by decide)),
        pop_and_eps_toNat, hp00, hm0_nat]
  have hhi :
      (shr64Lane v 32 * shr64Lane w 32 +
        shr64Lane ((v &&& goldilocksEps) * shr64Lane w 32) 32 +
        shr64Lane (shr64Lane v 32 * (w &&& goldilocksEps)) 32 +
        shr64Lane (shr64Lane ((v &&& goldilocksEps) * (w &&& goldilocksEps)) 32 +
          (((v &&& goldilocksEps) * shr64Lane w 32) &&& goldilocksEps) +
          ((shr64Lane v 32 * (w &&& goldilocksEps)) &&& goldilocksEps)) 32).toNat =
      v1n * w1n + (v0n * w1n) / 2 ^ 32 + (v1n * w0n) / 2 ^ 32 + m0n / 2 ^ 32 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        pop_shr64_32_toNat, pop_shr64_32_toNat, pop_shr64_32_toNat,
        hp11, hp01, hp10, hm0_nat]
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    have h11 : v1n * w1n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h01m : v0n * w1n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h10m : v1n * w0n ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h01d : (v0n * w1n) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have h10d : (v1n * w0n) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hm0d : m0n / 2 ^ 32 ≤ 2 := by omega
    have hbound : v1n * w1n + (v0n * w1n) / 2 ^ 32 + (v1n * w0n) / 2 ^ 32 + m0n / 2 ^ 32 < 2 ^ 64 := by omega
    change (((v1n * w1n + (v0n * w1n) / 2 ^ 32) % 2 ^ 64 + (v1n * w0n) / 2 ^ 32) % 2 ^ 64 + m0n / 2 ^ 32) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hlo, hhi]
  have hv_eq : v.toNat = v0n + v1n * 2 ^ 32 := by omega
  have hw_eq : w.toNat = w0n + w1n * 2 ^ 32 := by omega
  have hdm0 : v0n * w0n = (v0n * w0n) % 2 ^ 32 + ((v0n * w0n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdm1 : v0n * w1n = (v0n * w1n) % 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdm2 : v1n * w0n = (v1n * w0n) % 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 32 := by omega
  have hdmm : m0n = m0n % 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 32 := by omega
  have h2_64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
  rw [hv_eq, hw_eq]
  have hexp : (v0n + v1n * 2 ^ 32) * (w0n + w1n * 2 ^ 32) =
      v0n * w0n + (v0n * w1n + v1n * w0n) * 2 ^ 32 + (v1n * w1n) * 2 ^ 64 := by
    rw [h2_64]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have hc1 : v1n * (2 ^ 32 * w0n) = v1n * (w0n * 2 ^ 32) := by rw [Nat.mul_comm (2 ^ 32) w0n]
    have hc2 : v1n * (2 ^ 32 * (w1n * 2 ^ 32)) = v1n * (w1n * (2 ^ 32 * 2 ^ 32)) := by
      rw [← Nat.mul_assoc (2 ^ 32) w1n (2 ^ 32), Nat.mul_comm (2 ^ 32) w1n, Nat.mul_assoc]
    rw [hc1, hc2]; omega
  rw [hexp]
  have hmul_m0 : m0n * 2 ^ 32 = (m0n % 2 ^ 32) * 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 64 := by
    calc m0n * 2 ^ 32
      _ = (m0n % 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdmm
      _ = (m0n % 2 ^ 32) * 2 ^ 32 + (m0n / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul_01 : (v0n * w1n) * 2 ^ 32 = ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 64 := by
    calc (v0n * w1n) * 2 ^ 32
      _ = ((v0n * w1n) % 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdm1
      _ = ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hmul_10 : (v1n * w0n) * 2 ^ 32 = ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 64 := by
    calc (v1n * w0n) * 2 ^ 32
      _ = ((v1n * w0n) % 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 32) * 2 ^ 32 := congrArg (· * 2 ^ 32) hdm2
      _ = ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) / 2 ^ 32) * 2 ^ 64 := by rw [Nat.add_mul, Nat.mul_assoc, ← h2_64]
  have hm0_times :
      ((v0n * w0n) / 2 ^ 32) * 2 ^ 32 + ((v0n * w1n) % 2 ^ 32) * 2 ^ 32 + ((v1n * w0n) % 2 ^ 32) * 2 ^ 32 =
      m0n * 2 ^ 32 := by
    simp only [m0n, Nat.add_mul]
  rw [Nat.add_mul (v0n * w1n) (v1n * w0n), hmul_01, hmul_10, Nat.mul_comm (2 ^ 64)]
  simp only [Nat.add_mul]
  omega

private def popLaneReduce128 (lo hi : UInt64) : UInt64 :=
  let hi0 := hi &&& goldilocksEps
  let hi1 := shr64Lane hi 32
  let t0 := popLaneSubWithBorrow lo hi1
  let t1 := hi0 * goldilocksEps
  let s := popLaneAddWithCarry t0 t1
  popLaneCanon s

private theorem popLaneReduce128_exact (lo hi : UInt64) :
    (popLaneReduce128 lo hi).toNat = (lo.toNat + 2 ^ 64 * hi.toNat) % goldilocksP.toNat ∧
    (popLaneReduce128 lo hi).toNat < goldilocksP.toNat := by
  unfold popLaneReduce128; dsimp only
  have hlo : lo.toNat < 2 ^ 64 := lo.toBitVec.isLt
  have hhi : hi.toNat < 2 ^ 64 := hi.toBitVec.isLt
  have hp : goldilocksP.toNat = 2 ^ 64 - 2 ^ 32 + 1 := rfl
  have heps : goldilocksEps.toNat = 2 ^ 32 - 1 := rfl
  have hhi0 : (hi &&& goldilocksEps).toNat = hi.toNat % 2 ^ 32 := pop_and_eps_toNat hi
  have hhi1 : (shr64Lane hi 32).toNat = hi.toNat / 2 ^ 32 := pop_shr64_32_toNat hi
  let hi0n := hi.toNat % 2 ^ 32
  let hi1n := hi.toNat / 2 ^ 32
  have hhi0_lt : hi0n < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hhi1_lt : hi1n < 2 ^ 32 := by omega
  let t0 := popLaneSubWithBorrow lo (shr64Lane hi 32)
  have ht0_eq : (t0.toNat + hi1n = lo.toNat) ∨ (t0.toNat + hi1n = lo.toNat + goldilocksP.toNat) := by
    dsimp only [t0]
    rw [popLaneSubWithBorrow_eq, hhi1]
    by_cases hlt : lo.toNat < hi1n
    · right
      rw [ite_eq_left hlt, pop_u64_sub_toNat, pop_u64_sub_toNat, hhi1]
      have hnotle : ¬ (hi1n ≤ lo.toNat) := by omega
      rw [ite_eq_right hnotle]
      have hge_eps : goldilocksEps.toNat ≤ 2 ^ 64 + lo.toNat - hi1n := by omega
      rw [ite_eq_left hge_eps]; omega
    · left
      rw [ite_eq_right hlt, pop_u64_sub_toNat, hhi1]
      have hle : hi1n ≤ lo.toNat := by omega
      rw [ite_eq_left hle]; omega
  let t1 := (hi &&& goldilocksEps) * goldilocksEps
  have ht1_nat : t1.toNat = hi0n * goldilocksEps.toNat := by
    dsimp only [t1]
    rw [UInt64.toNat_mul, hhi0]
    have hmul_le : hi0n * goldilocksEps.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    exact Nat.mod_eq_of_lt (by dsimp only [hi0n] at hmul_le; omega)
  have ht1_le : t1.toNat ≤ 2 ^ 64 - 2 ^ 33 + 1 := by
    rw [ht1_nat]
    have hmul_le : hi0n * goldilocksEps.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (2 ^ 32 - 1) * (2 ^ 32 - 1) = 2 ^ 64 - 2 ^ 33 + 1 := by decide
    omega
  let s := popLaneAddWithCarry t0 t1
  have ht0_lt : t0.toNat < 2 ^ 64 := t0.toBitVec.isLt
  have hs_eq : (s.toNat = t0.toNat + t1.toNat) ∨ (s.toNat + goldilocksP.toNat = t0.toNat + t1.toNat) := by
    simp only [s, popLaneAddWithCarry_eq]
    by_cases hge : 2 ^ 64 ≤ t0.toNat + t1.toNat
    · right
      simp only [hge, ↓reduceIte, pop_u64_add_toNat]
      have hnotlt : ¬ (t0.toNat + t1.toNat < 2 ^ 64) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hlt2 : t0.toNat + t1.toNat - 2 ^ 64 + goldilocksEps.toNat < 2 ^ 64 := by omega
      simp only [hlt2, ↓reduceIte]; omega
    · left
      simp only [hge, ↓reduceIte, pop_u64_add_toNat]
      have hlt : t0.toNat + t1.toNat < 2 ^ 64 := by omega
      simp only [hlt, ↓reduceIte]
  have hid : lo.toNat + 2 ^ 64 * hi.toNat + hi1n =
      lo.toNat + hi0n * goldilocksEps.toNat + (hi0n + (2 ^ 32 + 1) * hi1n) * goldilocksP.toNat := by
    have hhi_eq : hi.toNat = hi0n + 2 ^ 32 * hi1n := by omega
    have h64 : (2 ^ 64 : Nat) = goldilocksP.toNat + goldilocksEps.toNat := by decide
    have h96 : (2 ^ 64 : Nat) * 2 ^ 32 + 1 = (2 ^ 32 + 1) * goldilocksP.toNat := by decide
    rw [hhi_eq, Nat.mul_add, ← Nat.mul_assoc (2 ^ 64) (2 ^ 32) hi1n]
    have hterm0 : 2 ^ 64 * hi0n = hi0n * goldilocksP.toNat + hi0n * goldilocksEps.toNat := by
      rw [h64, Nat.mul_comm _ hi0n, Nat.mul_add]
    have hterm1 : 2 ^ 64 * 2 ^ 32 * hi1n + hi1n = (2 ^ 32 + 1) * hi1n * goldilocksP.toNat := by
      have hfac : 2 ^ 64 * 2 ^ 32 * hi1n + hi1n = (2 ^ 64 * 2 ^ 32 + 1) * hi1n := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hfac, h96, Nat.mul_assoc (2 ^ 32 + 1), Nat.mul_comm goldilocksP.toNat hi1n, ← Nat.mul_assoc]
    rw [Nat.add_mul hi0n ((2 ^ 32 + 1) * hi1n) goldilocksP.toNat]
    omega
  have hs_mod : s.toNat % goldilocksP.toNat = (lo.toNat + 2 ^ 64 * hi.toNat) % goldilocksP.toNat := by
    have hmod_add : ∀ a b k : Nat, a + k * goldilocksP.toNat = b → a % goldilocksP.toNat = b % goldilocksP.toNat := by
      intro a b k h; rw [← h, Nat.add_mul_mod_self_right]
    have hmod_cancel : ∀ a b c : Nat, (a + c) % goldilocksP.toNat = (b + c) % goldilocksP.toNat →
        a % goldilocksP.toNat = b % goldilocksP.toNat := by
      intro a b c h
      have hpPos : 0 < goldilocksP.toNat := by decide
      have ha_lt := Nat.mod_lt a hpPos
      have hb_lt := Nat.mod_lt b hpPos
      have hc_lt := Nat.mod_lt c hpPos
      rw [Nat.add_mod a c, Nat.add_mod b c] at h
      have hmodSub : ∀ x : Nat, goldilocksP.toNat ≤ x → x < 2 * goldilocksP.toNat →
          x % goldilocksP.toNat = x - goldilocksP.toNat := fun x h1 h2 => by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      by_cases h1 : a % goldilocksP.toNat + c % goldilocksP.toNat < goldilocksP.toNat <;>
      by_cases h2 : b % goldilocksP.toNat + c % goldilocksP.toNat < goldilocksP.toNat
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
      · have h2' := hmodSub (b % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [Nat.mod_eq_of_lt h1, h2'] at h; omega
      · have h1' := hmodSub (a % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [h1', Nat.mod_eq_of_lt h2] at h; omega
      · have h1' := hmodSub (a % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        have h2' := hmodSub (b % goldilocksP.toNat + c % goldilocksP.toNat) (by omega) (by omega)
        rw [h1', h2'] at h; omega
    apply hmod_cancel s.toNat (lo.toNat + 2 ^ 64 * hi.toNat) hi1n
    rw [hid, Nat.add_mul_mod_self_right]
    rcases ht0_eq with ht0 | ht0 <;> rcases hs_eq with hs | hs
    · have : s.toNat + hi1n = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      rw [this]
    · have : s.toNat + hi1n + 1 * goldilocksP.toNat = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      exact hmod_add _ _ 1 this
    · have : lo.toNat + hi0n * goldilocksEps.toNat + 1 * goldilocksP.toNat = s.toNat + hi1n := by omega
      exact (hmod_add _ _ 1 this).symm
    · have : s.toNat + hi1n = lo.toNat + hi0n * goldilocksEps.toNat := by omega
      rw [this]
  have hcan := popLaneCanon_toNat s
  exact ⟨hcan.1.trans hs_mod, hcan.2⟩

private theorem pop_zmm_ne {a b : Zmm} (h : (a.code == b.code) = false) : a ≠ b :=
  fun heq => by subst heq; simp at h

private theorem pop_setZmm_read_eq (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).readZmm r = v := by
  simp [Avx512State.readZmm, Avx512State.setZmm]

private theorem pop_setZmm_read_ne (s : Avx512State) {r₁ r₂ : Zmm} (hne : r₂ ≠ r₁) (v : Vec512) :
    (s.setZmm r₁ v).readZmm r₂ = s.readZmm r₂ := by
  simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ hne]

private theorem pop_setZmm_reg (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).core.registers = s.core.registers := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem pop_setZmm_mem (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).core.memory = s.core.memory := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem pop_setZmm_flags (s : Avx512State) (r : Zmm) (v : Vec512) :
    (s.setZmm r v).flags = s.flags := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

private theorem exec_popAvxSubWithBorrow_core {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_eps : t0 ≠ zEps)
    (h_t1_b : t1 ≠ b) (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxSubWithBorrow out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k =
        popLaneSubWithBorrow (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  refine ⟨_, rfl, by simp only [pop_setZmm_reg], by simp only [pop_setZmm_mem], by simp only [pop_setZmm_flags],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 => ?_⟩
  · simp only [pop_setZmm_read_eq, pop_setZmm_read_ne _ h_out_a.symm, pop_setZmm_read_ne _ h_out_b.symm,
      pop_setZmm_read_ne _ h_out_t0, pop_setZmm_read_ne _ h_out_t1, pop_setZmm_read_ne _ h_out_t2,
      pop_setZmm_read_ne _ h_out_eps.symm, pop_setZmm_read_ne _ h_out_ones.symm,
      pop_setZmm_read_ne _ h_t0_b.symm, pop_setZmm_read_ne _ h_t0_t1, pop_setZmm_read_ne _ h_t0_eps.symm,
      pop_setZmm_read_ne _ h_t1_b.symm, pop_setZmm_read_ne _ h_t1_t2, pop_setZmm_read_ne _ h_t1_eps.symm,
      pop_setZmm_read_ne _ h_t2_eps.symm,
      Avx512.lane64_vpsubq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, Avx512.lane64_vpmullq, hEps, hOnes, popLaneSubWithBorrow]
  · simp only [pop_setZmm_read_ne _ hro, pop_setZmm_read_ne _ hrt0,
      pop_setZmm_read_ne _ hrt1, pop_setZmm_read_ne _ hrt2]

/-- **Lane-Wise Functional Soundness of `popAvxSubWithBorrow` (`P1-3`):**
Executes deterministically under `execAvx512List`, preserves all GPRs, memory, flags, and
untouched ZMM registers, computes `popLaneSubWithBorrow` across all 8 lanes, and on canonical
inputs `< p` produces the exact canonical `Goldilocks.sub` result `< p`! -/
theorem popAvxSubWithBorrow_sound {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_eps : t0 ≠ zEps)
    (h_t1_b : t1 ≠ b) (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxSubWithBorrow out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let av := lane64_512 (st.readZmm a) k
        let bv := lane64_512 (st.readZmm b) k
        let rv := lane64_512 (st'.readZmm out) k
        rv = popLaneSubWithBorrow av bv ∧
        (av.toNat < goldilocksP.toNat → bv.toNat < goldilocksP.toNat →
          rv.toNat < goldilocksP.toNat ∧
          rv.toNat = (av.toNat + goldilocksP.toNat - bv.toNat) % goldilocksP.toNat ∧
          rv = (IxMP.Field.Goldilocks.sub ⟨av⟩ ⟨bv⟩).val)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  obtain ⟨st', hex, hreg, hmem, hfl, hlane, hkeep⟩ :=
    exec_popAvxSubWithBorrow_core h_out_a h_out_b h_out_t0 h_out_t1 h_out_t2 h_out_eps h_out_ones
      h_t0_b h_t0_t1 h_t0_eps h_t1_b h_t1_t2 h_t1_eps h_t2_eps st hEps hOnes
  exact ⟨st', hex, hreg, hmem, hfl, fun k => ⟨hlane k, fun ha hb => by rw [hlane k]; exact popLaneSub_exact _ _ ha hb⟩, hkeep⟩

private theorem exec_popAvxAddWithCarry_core {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_a : t0 ≠ a) (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2)
    (h_t0_eps : t0 ≠ zEps) (h_t0_ones : t0 ≠ zOnes)
    (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t1_ones : t1 ≠ zOnes) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxAddWithCarry out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k =
        popLaneAddWithCarry (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  refine ⟨_, rfl, by simp only [pop_setZmm_reg], by simp only [pop_setZmm_mem], by simp only [pop_setZmm_flags],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 => ?_⟩
  · simp only [pop_setZmm_read_eq, pop_setZmm_read_ne _ h_out_a.symm, pop_setZmm_read_ne _ h_out_b.symm,
      pop_setZmm_read_ne _ h_out_t0, pop_setZmm_read_ne _ h_out_t1, pop_setZmm_read_ne _ h_out_t2,
      pop_setZmm_read_ne _ h_out_eps.symm, pop_setZmm_read_ne _ h_out_ones.symm,
      pop_setZmm_read_ne _ h_t0_a.symm, pop_setZmm_read_ne _ h_t0_b.symm,
      pop_setZmm_read_ne _ h_t0_t1, pop_setZmm_read_ne _ h_t0_t2,
      pop_setZmm_read_ne _ h_t0_eps.symm, pop_setZmm_read_ne _ h_t0_ones.symm,
      pop_setZmm_read_ne _ h_t1_t2, pop_setZmm_read_ne _ h_t1_eps.symm, pop_setZmm_read_ne _ h_t1_ones.symm,
      pop_setZmm_read_ne _ h_t2_eps.symm,
      Avx512.lane64_vpaddq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, Avx512.lane64_vpmullq, hEps, hOnes, popLaneAddWithCarry]
  · simp only [pop_setZmm_read_ne _ hro, pop_setZmm_read_ne _ hrt0,
      pop_setZmm_read_ne _ hrt1, pop_setZmm_read_ne _ hrt2]

/-- **Lane-Wise Functional Soundness of `popAvxAddWithCarry` (`P1-3`):**
Executes deterministically under `execAvx512List`, preserves all GPRs, memory, flags, and
untouched ZMM registers, and computes `popLaneAddWithCarry` across all 8 lanes (exact modulo `p`
for canonical inputs `< p`)! -/
theorem popAvxAddWithCarry_sound {out a b t0 t1 t2 zEps zOnes : Zmm}
    (h_out_a : out ≠ a) (h_out_b : out ≠ b) (h_out_t0 : out ≠ t0) (h_out_t1 : out ≠ t1) (h_out_t2 : out ≠ t2)
    (h_out_eps : out ≠ zEps) (h_out_ones : out ≠ zOnes)
    (h_t0_a : t0 ≠ a) (h_t0_b : t0 ≠ b) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2)
    (h_t0_eps : t0 ≠ zEps) (h_t0_ones : t0 ≠ zOnes)
    (h_t1_t2 : t1 ≠ t2) (h_t1_eps : t1 ≠ zEps) (h_t1_ones : t1 ≠ zOnes) (h_t2_eps : t2 ≠ zEps)
    (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm zEps) k = goldilocksEps)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxAddWithCarry out a b t0 t1 t2 zEps zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let av := lane64_512 (st.readZmm a) k
        let bv := lane64_512 (st.readZmm b) k
        let rv := lane64_512 (st'.readZmm out) k
        rv = popLaneAddWithCarry av bv ∧
        (av.toNat < goldilocksP.toNat → bv.toNat < goldilocksP.toNat →
          rv.toNat % goldilocksP.toNat = (av.toNat + bv.toNat) % goldilocksP.toNat)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → st'.readZmm r = st.readZmm r) := by
  obtain ⟨st', hex, hreg, hmem, hfl, hlane, hkeep⟩ :=
    exec_popAvxAddWithCarry_core h_out_a h_out_b h_out_t0 h_out_t1 h_out_t2 h_out_eps h_out_ones
      h_t0_a h_t0_b h_t0_t1 h_t0_t2 h_t0_eps h_t0_ones h_t1_t2 h_t1_eps h_t1_ones h_t2_eps st hEps hOnes
  refine ⟨st', hex, hreg, hmem, hfl, fun k => ⟨hlane k, fun ha hb => ?_⟩, hkeep⟩
  rw [hlane k]
  have h1 := popLaneCanon_toNat (popLaneAddWithCarry (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k))
  have h2 := popLaneAddCanon_exact (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k) ha hb
  omega

private theorem exec_popAvxCanon_core {out x t0 t1 t2 t3 zZero zP zOnes : Zmm}
    (h_t0_x : t0 ≠ x) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2) (h_t0_t3 : t0 ≠ t3)
    (h_t0_z : t0 ≠ zZero) (h_t0_p : t0 ≠ zP) (h_t0_o : t0 ≠ zOnes)
    (h_t1_x : t1 ≠ x) (h_t1_t2 : t1 ≠ t2) (h_t1_z : t1 ≠ zZero) (h_t1_p : t1 ≠ zP)
    (h_t2_x : t2 ≠ x) (h_t2_t3 : t2 ≠ t3) (h_t2_z : t2 ≠ zZero) (h_t2_p : t2 ≠ zP)
    (h_t3_x : t3 ≠ x) (h_t3_z : t3 ≠ zZero)
    (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm zZero) k = 0)
    (hP : ∀ k : Fin 8, lane64_512 (st.readZmm zP) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxCanon out x t0 t1 t2 t3 zZero zP zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm out) k = popLaneCanon (lane64_512 (st.readZmm x) k)) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → st'.readZmm r = st.readZmm r) := by
  refine ⟨_, rfl, by simp only [pop_setZmm_reg], by simp only [pop_setZmm_mem], by simp only [pop_setZmm_flags],
    fun k => ?_, fun r hro hrt0 hrt1 hrt2 hrt3 => ?_⟩
  · simp only [pop_setZmm_read_eq, pop_setZmm_read_ne _ h_t0_x.symm, pop_setZmm_read_ne _ h_t0_t1,
      pop_setZmm_read_ne _ h_t0_t2, pop_setZmm_read_ne _ h_t0_t3,
      pop_setZmm_read_ne _ h_t0_z.symm, pop_setZmm_read_ne _ h_t0_p.symm, pop_setZmm_read_ne _ h_t0_o.symm,
      pop_setZmm_read_ne _ h_t1_x.symm, pop_setZmm_read_ne _ h_t1_t2,
      pop_setZmm_read_ne _ h_t1_z.symm, pop_setZmm_read_ne _ h_t1_p.symm,
      pop_setZmm_read_ne _ h_t2_x.symm, pop_setZmm_read_ne _ h_t2_t3,
      pop_setZmm_read_ne _ h_t2_z.symm, pop_setZmm_read_ne _ h_t2_p.symm,
      pop_setZmm_read_ne _ h_t3_x.symm, pop_setZmm_read_ne _ h_t3_z.symm,
      Avx512.lane64_vpsubq, Avx512.lane64_vpxorq, Avx512.lane64_vpandq, Avx512.lane64_vporq,
      Avx512.lane64_vpsrlq, hZero, hP, hOnes, popLaneCanon]
  · simp only [pop_setZmm_read_ne _ hro, pop_setZmm_read_ne _ hrt0,
      pop_setZmm_read_ne _ hrt1, pop_setZmm_read_ne _ hrt2, pop_setZmm_read_ne _ hrt3]

/-- **Lane-Wise Functional Soundness of `popAvxCanon` (`P1-3`):**
Executes deterministically under `execAvx512List`, preserves all GPRs, memory, flags, and
untouched ZMM registers, and reduces every lane `k : Fin 8` to exact canonical `Goldilocks.canonicalize` (`< p`)! -/
theorem popAvxCanon_sound {out x t0 t1 t2 t3 zZero zP zOnes : Zmm}
    (h_t0_x : t0 ≠ x) (h_t0_t1 : t0 ≠ t1) (h_t0_t2 : t0 ≠ t2) (h_t0_t3 : t0 ≠ t3)
    (h_t0_z : t0 ≠ zZero) (h_t0_p : t0 ≠ zP) (h_t0_o : t0 ≠ zOnes)
    (h_t1_x : t1 ≠ x) (h_t1_t2 : t1 ≠ t2) (h_t1_z : t1 ≠ zZero) (h_t1_p : t1 ≠ zP)
    (h_t2_x : t2 ≠ x) (h_t2_t3 : t2 ≠ t3) (h_t2_z : t2 ≠ zZero) (h_t2_p : t2 ≠ zP)
    (h_t3_x : t3 ≠ x) (h_t3_z : t3 ≠ zZero)
    (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm zZero) k = 0)
    (hP : ∀ k : Fin 8, lane64_512 (st.readZmm zP) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm zOnes) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List (popAvxCanon out x t0 t1 t2 t3 zZero zP zOnes) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let xv := lane64_512 (st.readZmm x) k
        let rv := lane64_512 (st'.readZmm out) k
        rv = popLaneCanon xv ∧
        rv.toNat < goldilocksP.toNat ∧
        rv.toNat = xv.toNat % goldilocksP.toNat ∧
        rv = (IxMP.Field.Goldilocks.canonicalize ⟨xv⟩).val) ∧
      (∀ r : Zmm, r ≠ out → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → st'.readZmm r = st.readZmm r) := by
  obtain ⟨st', hex, hreg, hmem, hfl, hlane, hkeep⟩ :=
    exec_popAvxCanon_core h_t0_x h_t0_t1 h_t0_t2 h_t0_t3 h_t0_z h_t0_p h_t0_o
      h_t1_x h_t1_t2 h_t1_z h_t1_p h_t2_x h_t2_t3 h_t2_z h_t2_p h_t3_x h_t3_z st hZero hP hOnes
  refine ⟨st', hex, hreg, hmem, hfl, fun k => ?_, hkeep⟩
  have hc := popLaneCanon_toNat (lane64_512 (st.readZmm x) k)
  exact ⟨hlane k, by rw [hlane k]; exact hc.2, by rw [hlane k]; exact hc.1, by rw [hlane k]; exact popLaneCanon_eq_goldilocks _⟩

/-- **Lane-Wise Functional Soundness of `goldilocks_add_64row_zmm` Core (`popAvxAddWithCarry ++ popAvxCanon`, `P1-3`):**
For canonical 8-lane inputs `a, b < p` in `(zmm0, zmm1)` and constants `(0, eps, p, ~0)` in
`(zmm28..zmm31)`, executing the `goldilocks_add_64row_zmm` register core yields exact canonical
`Goldilocks.add` `< p` in `zmm6` across all 8 lanes! -/
theorem popAvxAddCanon_sound (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = 0)
    (hEps  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm29) k = goldilocksEps)
    (hP    : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm30) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm31) k = popAllOnes64)
    (hCan  : ∀ k : Fin 8,
      (lane64_512 (st.readZmm .zmm0) k).toNat < goldilocksP.toNat ∧
      (lane64_512 (st.readZmm .zmm1) k).toNat < goldilocksP.toNat) :
    ∃ st' : Avx512State,
      execAvx512List
        (popAvxAddWithCarry .zmm2 .zmm0 .zmm1 .zmm3 .zmm4 .zmm5 .zmm29 .zmm31 ++
         popAvxCanon .zmm6 .zmm2 .zmm3 .zmm4 .zmm5 .zmm7 .zmm28 .zmm30 .zmm31) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let av := lane64_512 (st.readZmm .zmm0) k
        let bv := lane64_512 (st.readZmm .zmm1) k
        let rv := lane64_512 (st'.readZmm .zmm6) k
        rv.toNat < goldilocksP.toNat ∧
        rv.toNat = (av.toNat + bv.toNat) % goldilocksP.toNat ∧
        rv = (IxMP.Field.Goldilocks.add ⟨av⟩ ⟨bv⟩).val) := by
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, hadd1, hkeep1⟩ :=
    popAvxAddWithCarry_sound (out := .zmm2) (a := .zmm0) (b := .zmm1)
      (t0 := .zmm3) (t1 := .zmm4) (t2 := .zmm5) (zEps := .zmm29) (zOnes := .zmm31)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) st hEps hOnes
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, hcan2, _⟩ :=
    popAvxCanon_sound (out := .zmm6) (x := .zmm2)
      (t0 := .zmm3) (t1 := .zmm4) (t2 := .zmm5) (t3 := .zmm7)
      (zZero := .zmm28) (zP := .zmm30) (zOnes := .zmm31)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) s1
      (fun k => by rw [hkeep1 .zmm28 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]; exact hZero k)
      (fun k => by rw [hkeep1 .zmm30 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]; exact hP k)
      (fun k => by rw [hkeep1 .zmm31 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]; exact hOnes k)
  refine ⟨s2, popExecAvx512List_append_ok hs1 hs2,
    by rw [hreg2, hreg1], by rw [hmem2, hmem1], by rw [hfl2, hfl1], fun k => ?_⟩
  rw [(hcan2 k).1, (hadd1 k).1]
  exact popLaneAddCanon_exact _ _ (hCan k).1 (hCan k).2

private def popAvxMul128Part : List Avx512Instr :=
  [ .vpandq .zmm3 .zmm1 .zmm29,
    .vpsrlqImm .zmm4 .zmm1 32,
    .vpandq .zmm5 .zmm2 .zmm29,
    .vpsrlqImm .zmm6 .zmm2 32,
    .vpmullq .zmm7  .zmm3 .zmm5,
    .vpmullq .zmm8  .zmm3 .zmm6,
    .vpmullq .zmm9  .zmm4 .zmm5,
    .vpmullq .zmm11 .zmm4 .zmm6,
    .vpsrlqImm .zmm12 .zmm7 32,
    .vpandq .zmm13 .zmm8 .zmm29,
    .vpandq .zmm14 .zmm9 .zmm29,
    .vpaddq .zmm12 .zmm12 .zmm13,
    .vpaddq .zmm12 .zmm12 .zmm14,
    .vpandq .zmm13 .zmm7 .zmm29,
    .vpsllqImm .zmm14 .zmm12 32,
    .vporq .zmm10 .zmm13 .zmm14,
    .vpsrlqImm .zmm13 .zmm8 32,
    .vpsrlqImm .zmm14 .zmm9 32,
    .vpsrlqImm .zmm15 .zmm12 32,
    .vpaddq .zmm11 .zmm11 .zmm13,
    .vpaddq .zmm11 .zmm11 .zmm14,
    .vpaddq .zmm11 .zmm11 .zmm15 ]

private def popAvxReduce128Part : List Avx512Instr :=
  [ .vpandq .zmm12 .zmm11 .zmm29,
    .vpsrlqImm .zmm13 .zmm11 32 ] ++
  popAvxSubWithBorrow .zmm14 .zmm10 .zmm13 .zmm15 .zmm16 .zmm17 .zmm29 .zmm31 ++
  [ .vpmullq .zmm12 .zmm12 .zmm29 ] ++
  popAvxAddWithCarry .zmm15 .zmm14 .zmm12 .zmm16 .zmm17 .zmm18 .zmm29 .zmm31 ++
  popAvxCanon .zmm1 .zmm15 .zmm16 .zmm17 .zmm18 .zmm19 .zmm28 .zmm30 .zmm31

private theorem popAvxMulCore_eq_split :
    popAvxMulCore = popAvxMul128Part ++ popAvxReduce128Part := rfl

private theorem exec_popAvxMul128Part (st : Avx512State)
    (hEps : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm29) k = goldilocksEps) :
    ∃ st' : Avx512State,
      execAvx512List popAvxMul128Part st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        lane64_512 (st'.readZmm .zmm10) k =
          (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).1 ∧
        lane64_512 (st'.readZmm .zmm11) k =
          (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).2) ∧
      (st'.readZmm .zmm28 = st.readZmm .zmm28 ∧
       st'.readZmm .zmm29 = st.readZmm .zmm29 ∧
       st'.readZmm .zmm30 = st.readZmm .zmm30 ∧
       st'.readZmm .zmm31 = st.readZmm .zmm31) := by
  have hEps' : ∀ k : Fin 8, lane64_512 (st.zmms .zmm29) k = goldilocksEps := hEps
  refine ⟨_, rfl, by simp only [pop_setZmm_reg], by simp only [pop_setZmm_mem], by simp only [pop_setZmm_flags],
    fun k => ?_, ?_⟩
  · constructor <;>
      simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set,
        Avx512.lane64_vpandq, Avx512.lane64_vporq, Avx512.lane64_vpaddq, Avx512.lane64_vpmullq,
        Avx512.lane64_vpsrlq, Avx512.lane64_vpsllq, hEps', popLaneMul128]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read, ZmmRegisters.set]

/-- **Lane-Wise Functional Soundness of `popAvxMulCore` (`P1-3`):**
For ANY 8-lane 64-bit inputs in `(zmm1, zmm2)` and Goldilocks constants `(0, eps, p, ~0)` in
`(zmm28..zmm31)`, executing `popAvxMulCore` succeeds deterministically under `execAvx512List`,
preserves all GPRs, memory, flags, and `(zmm28..zmm31)`, and writes exact canonical
`(zmm1[k] * zmm2[k]) mod p = (Goldilocks.mul ⟨zmm1[k]⟩ ⟨zmm2[k]⟩).val < p` into `zmm1` across all 8 lanes! -/
theorem popAvxMulCore_sound (st : Avx512State)
    (hZero : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = 0)
    (hEps  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm29) k = goldilocksEps)
    (hP    : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm30) k = goldilocksP)
    (hOnes : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm31) k = popAllOnes64) :
    ∃ st' : Avx512State,
      execAvx512List popAvxMulCore st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8,
        let av := lane64_512 (st.readZmm .zmm1) k
        let bv := lane64_512 (st.readZmm .zmm2) k
        let rv := lane64_512 (st'.readZmm .zmm1) k
        rv.toNat < goldilocksP.toNat ∧
        rv.toNat = (av.toNat * bv.toNat) % goldilocksP.toNat ∧
        rv = (IxMP.Field.Goldilocks.mul ⟨av⟩ ⟨bv⟩).val) ∧
      (st'.readZmm .zmm28 = st.readZmm .zmm28 ∧
       st'.readZmm .zmm29 = st.readZmm .zmm29 ∧
       st'.readZmm .zmm30 = st.readZmm .zmm30 ∧
       st'.readZmm .zmm31 = st.readZmm .zmm31) := by
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, hmul1, hkeep1⟩ := exec_popAvxMul128Part st hEps
  let s2a := s1.setZmm .zmm12 (vec512And (s1.readZmm .zmm11) (s1.readZmm .zmm29))
  let s2 := s2a.setZmm .zmm13 (vec512Shr64 (s2a.readZmm .zmm11) 32)
  have hs2_ne : ∀ r : Zmm, r ≠ .zmm12 → r ≠ .zmm13 → s2.readZmm r = s1.readZmm r := fun r h12 h13 => by
    rw [pop_setZmm_read_ne _ h13, pop_setZmm_read_ne _ h12]
  have hs2_eps : ∀ k, lane64_512 (s2.readZmm .zmm29) k = goldilocksEps := fun k => by
    rw [hs2_ne .zmm29 (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.1]; exact hEps k
  have hs2_ones : ∀ k, lane64_512 (s2.readZmm .zmm31) k = popAllOnes64 := fun k => by
    rw [hs2_ne .zmm31 (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.2.2]; exact hOnes k
  obtain ⟨s3, hs3, hreg3, hmem3, hfl3, hsub3, hkeep3⟩ :=
    popAvxSubWithBorrow_sound (out := .zmm14) (a := .zmm10) (b := .zmm13)
      (t0 := .zmm15) (t1 := .zmm16) (t2 := .zmm17) (zEps := .zmm29) (zOnes := .zmm31)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      s2 hs2_eps hs2_ones
  let s4 := s3.setZmm .zmm12 (vec512Mul64 (s3.readZmm .zmm12) (s3.readZmm .zmm29))
  have hs4_eps : ∀ k, lane64_512 (s4.readZmm .zmm29) k = goldilocksEps := fun k => by
    rw [pop_setZmm_read_ne _ (pop_zmm_ne rfl),
        hkeep3 .zmm29 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]
    exact hs2_eps k
  have hs4_ones : ∀ k, lane64_512 (s4.readZmm .zmm31) k = popAllOnes64 := fun k => by
    rw [pop_setZmm_read_ne _ (pop_zmm_ne rfl),
        hkeep3 .zmm31 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]
    exact hs2_ones k
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hadd5, hkeep5⟩ :=
    popAvxAddWithCarry_sound (out := .zmm15) (a := .zmm14) (b := .zmm12)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (zEps := .zmm29) (zOnes := .zmm31)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) s4 hs4_eps hs4_ones
  have hs5_zero : ∀ k, lane64_512 (s5.readZmm .zmm28) k = 0 := fun k => by
    rw [hkeep5 .zmm28 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        pop_setZmm_read_ne _ (pop_zmm_ne rfl),
        hkeep3 .zmm28 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        hs2_ne .zmm28 (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.1]; exact hZero k
  have hs5_p : ∀ k, lane64_512 (s5.readZmm .zmm30) k = goldilocksP := fun k => by
    rw [hkeep5 .zmm30 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        pop_setZmm_read_ne _ (pop_zmm_ne rfl),
        hkeep3 .zmm30 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        hs2_ne .zmm30 (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.2.1]; exact hP k
  have hs5_ones : ∀ k, lane64_512 (s5.readZmm .zmm31) k = popAllOnes64 := fun k => by
    rw [hkeep5 .zmm31 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)]
    exact hs4_ones k
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hcan6, hkeep6⟩ :=
    popAvxCanon_sound (out := .zmm1) (x := .zmm15)
      (t0 := .zmm16) (t1 := .zmm17) (t2 := .zmm18) (t3 := .zmm19)
      (zZero := .zmm28) (zP := .zmm30) (zOnes := .zmm31)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl)
      (pop_zmm_ne rfl) (pop_zmm_ne rfl) s5 hs5_zero hs5_p hs5_ones
  have hs2_exec : execAvx512List [.vpandq .zmm12 .zmm11 .zmm29, .vpsrlqImm .zmm13 .zmm11 32] s1 = .ok s2 := rfl
  have hs4_exec : execAvx512List [.vpmullq .zmm12 .zmm12 .zmm29] s3 = .ok s4 := rfl
  have hredExec : execAvx512List popAvxReduce128Part s1 = .ok s6 :=
    popExecAvx512List_append_ok
      (popExecAvx512List_append_ok
        (popExecAvx512List_append_ok
          (popExecAvx512List_append_ok hs2_exec hs3)
          hs4_exec)
        hs5)
      hs6
  have hexec : execAvx512List popAvxMulCore st = .ok s6 := by
    rw [popAvxMulCore_eq_split]
    exact popExecAvx512List_append_ok hs1 hredExec
  have hkeepAll : ∀ r : Zmm, r ≠ .zmm1 → r ≠ .zmm12 → r ≠ .zmm13 → r ≠ .zmm14 →
      r ≠ .zmm15 → r ≠ .zmm16 → r ≠ .zmm17 → r ≠ .zmm18 → r ≠ .zmm19 →
      s6.readZmm r = s1.readZmm r := fun r h1 h12 h13 h14 h15 h16 h17 h18 h19 => by
    rw [hkeep6 r h1 h16 h17 h18 h19, hkeep5 r h15 h16 h17 h18, pop_setZmm_read_ne _ h12,
        hkeep3 r h14 h15 h16 h17, hs2_ne r h12 h13]
  refine ⟨s6, hexec,
    by rw [hreg6, hreg5, pop_setZmm_reg, hreg3, pop_setZmm_reg, pop_setZmm_reg, hreg1],
    by rw [hmem6, hmem5, pop_setZmm_mem, hmem3, pop_setZmm_mem, pop_setZmm_mem, hmem1],
    by rw [hfl6, hfl5, pop_setZmm_flags, hfl3, pop_setZmm_flags, pop_setZmm_flags, hfl1],
    fun k => ?_,
    ⟨by rw [hkeepAll .zmm28 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.1],
     by rw [hkeepAll .zmm29 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.1],
     by rw [hkeepAll .zmm30 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.2.1],
     by rw [hkeepAll .zmm31 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl), hkeep1.2.2.2]⟩⟩
  have h14 : lane64_512 (s4.readZmm .zmm14) k =
      popLaneSubWithBorrow (lane64_512 (s1.readZmm .zmm10) k) (shr64Lane (lane64_512 (s1.readZmm .zmm11) k) 32) := by
    rw [pop_setZmm_read_ne _ (pop_zmm_ne rfl), (hsub3 k).1,
        hs2_ne .zmm10 (pop_zmm_ne rfl) (pop_zmm_ne rfl)]
    have h13 : s2.readZmm .zmm13 = vec512Shr64 (s1.readZmm .zmm11) 32 := by
      rw [pop_setZmm_read_eq, pop_setZmm_read_ne _ (pop_zmm_ne rfl)]
    rw [h13, Avx512.lane64_vpsrlq]
  have h12 : lane64_512 (s4.readZmm .zmm12) k =
      (lane64_512 (s1.readZmm .zmm11) k &&& goldilocksEps) * goldilocksEps := by
    rw [pop_setZmm_read_eq, Avx512.lane64_vpmullq,
        hkeep3 .zmm12 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        hkeep3 .zmm29 (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl) (pop_zmm_ne rfl),
        hs2_eps k, pop_setZmm_read_ne _ (pop_zmm_ne rfl), pop_setZmm_read_eq,
        Avx512.lane64_vpandq, hkeep1.2.1, hEps k]
  have hlaneEq : lane64_512 (s6.readZmm .zmm1) k =
      popLaneReduce128
        (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).1
        (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).2 := by
    rw [(hcan6 k).1, (hadd5 k).1, h14, h12, (hmul1 k).1, (hmul1 k).2]; rfl
  have hmulEx := popLaneMul128_exact (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)
  have hredEx := popLaneReduce128_exact
    (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).1
    (popLaneMul128 (lane64_512 (st.readZmm .zmm1) k) (lane64_512 (st.readZmm .zmm2) k)).2
  have htoNat : (lane64_512 (s6.readZmm .zmm1) k).toNat =
      ((lane64_512 (st.readZmm .zmm1) k).toNat * (lane64_512 (st.readZmm .zmm2) k).toNat) % goldilocksP.toNat := by
    rw [hlaneEq, hredEx.1, hmulEx]
  have hlt : (lane64_512 (s6.readZmm .zmm1) k).toNat < goldilocksP.toNat := by
    rw [hlaneEq]; exact hredEx.2
  refine ⟨hlt, htoNat, ?_⟩
  apply UInt64.toNat_inj.mp
  have hglCan := IxMP.Field.Goldilocks.canonical_mul
    ⟨lane64_512 (st.readZmm .zmm1) k⟩ ⟨lane64_512 (st.readZmm .zmm2) k⟩
  have hglVal := IxMP.Field.Goldilocks.toNat_eq_val_of_canonical hglCan
  have hglMul := IxMP.Field.Goldilocks.toNat_mul
    ⟨lane64_512 (st.readZmm .zmm1) k⟩ ⟨lane64_512 (st.readZmm .zmm2) k⟩
  have hmod : goldilocksP.toNat = IxMP.Field.Goldilocks.modulus := rfl
  rw [htoNat, ← hglVal, hglMul, hmod]
  simp only [IxMP.Field.Goldilocks.toNat, Nat.mul_mod, Nat.mod_mod]

end IxCCAiurNative
