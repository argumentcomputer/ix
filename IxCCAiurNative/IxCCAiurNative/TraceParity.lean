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
        cols := cols.set! mc (colArr.set! r (inp.rowMults[r]?.getD 1))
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
plus `PF_R` `.rodata`), enforcing every hardened `.ix.cert` v1 invariant (`0xCC` RX/file tail sled,
page-aligned non-alloc `.ix.cert`, exact `.shstrtab`, zero padding, flush EOF 3-entry SHT). -/
def extractPopulateTrailer (image : ByteArray) : Except String (Nat × ByteArray) := do
  let some v := ThreadShell.parseMultiPhdr image
    | throw "unreadable multi-PHDR ELF64 header or program headers"
  let h := v.header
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

/-- Negative-control tamper rejection test for Stage-1 Populate `ELF64 || E9 09` binaries:
1. ACCEPTS the authentic binary;
2. REJECTS a 1-bit flip in `.text` (B2M16 core digest mismatch);
3. REJECTS a 1-bit flip in the `0xCC` RX page-tail trap sled;
4. REJECTS a 1-bit flip in the `E9 09` trailer payload! -/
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

end IxCCAiurNative
