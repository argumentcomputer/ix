import IxCC.Exe.Bytes.RcExe
import IxCC.X86.Exe.Cert.TrailerProof
import IxCC.Exe.Cells.SafeStepBranch

/-! # Standard-Input Executable `Kept` (Tier 2) and Shipped-File Trailer Transfer

Proves memory safety (`Kept`), `Unspecified` exclusion, and shipped-file `.ix.cert`
trailer transfer for standard-input (`--stdin`) executables (`X86.Exe.Bytes.shell`),
mirroring `IxCC.Exe.Plain.Kept` across ALL four certified replay paths:

1. **Safe `read` syscall transfer** (`SafeReadStep`, `read_headerEquiv_transfer`,
   `safeRun_through_read`): extends `TrailerProof`'s execution-transfer engine to
   Linux `read(0, buf, count)` whenever `[buf .. buf + count)` lies inside `segs`
   (the input buffer inside `region`).
2. **Bytes shell master safe-run, `Kept`, and trailer transfer** (`byte_shell_kept_safe`,
   `byte_shell_kept`, `byte_shell_trailer_sound`, `byte_shell_trailer_unspecified`):
   for every fetch image `img` with `ExecAgree ce.bytes img` and every `HeaderEquiv`
   loader state `s_img`, every finite run preserves all bytes outside
   `input.layout.segments`, avoids `Unspecified img`, and transfers every finite trace
   directly to `ByteShows` — unless the run has passed a `.stuck` `callBytes`.
3. **All four certified `--stdin` replay paths** (zero-RC/immortal, plain-RC,
   zero-RC `--opt`, and plain-RC `--opt`, both cons-list and native-array layouts):
   `byte_exe_trailer_soundT`, `byte_exe_keptT`, `byte_exe_trailer_unspecifiedT`,
   and their `Rc`, `Opt`, `RcOpt` counterparts, plus `verifyExeBytesStdin_trailer_sound`. -/

set_option autoImplicit false

namespace IxCC.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Bytes
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)
open BBk

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-! ## Section 1: Safe `read` Syscall Transfer (`SafeReadStep`) -/

/-- Safe `read` syscall at `s_core`: fetches `0F 05` inside `[64 .. core.size - 1)`,
`rax = 0`, and every byte of `[rsi .. rsi + rdx)` lies inside `segs` (so `readInto`
modifies no byte outside `segs` and preserves `HeaderEquiv`). -/
def SafeReadStep (core : ByteArray) (segs : List (Nat × Nat)) (s_core : ByteEval.State) : Prop :=
  64 ≤ (s_core.rip - fetchBase).toNat ∧
  (s_core.rip - fetchBase).toNat + 1 < core.size ∧
  syscallAt core s_core.rip ∧
  s_core.core.readReg .rax = 0 ∧
  ∀ a : Word, (a - s_core.core.readReg .rsi).toNat < (s_core.core.readReg .rdx).toNat →
    ¬ OutsideSegments segs a

theorem SafeReadStep.not_unspecified {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {s_core s_img : ByteEval.State}
    (hrd : SafeReadStep core segs s_core) (heq : HeaderEquiv s_core s_img) :
    ¬ Unspecified img s_img := by
  have hsysImg : syscallAt img s_img.rip := by
    rw [← heq.rip]; exact syscallAt_transfer hag hrd.1 hrd.2.1 hrd.2.2.1
  have hnone : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsysImg
  rintro (⟨-, hns⟩ | ⟨c, hundef⟩)
  · exact hns hsysImg
  · unfold ByteEval.step at hundef; rw [hnone] at hundef; cases hundef

theorem read_headerEquiv_transfer {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {s_core s_img : ByteEval.State}
    (hrd : SafeReadStep core segs s_core) (heq : HeaderEquiv s_core s_img)
    {e : Option Sys} {after : Option ByteEval.State} (hstep : Step img s_img e after) :
    ∃ ev u_img u_core, e = some ev ∧ after = some u_img ∧
      Step core s_core (some ev) (some u_core) ∧
      HeaderEquiv u_core u_img ∧
      (∀ a, OutsideSegments segs a → u_img.core.memory.bytes a = s_img.core.memory.bytes a) := by
  have hsysImg : syscallAt img s_img.rip := by
    rw [← heq.rip]; exact syscallAt_transfer hag hrd.1 hrd.2.1 hrd.2.2.1
  have hnoneImg : Decode.decodeAt img (s_img.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hsysImg
  have hnoneCore : Decode.decodeAt core (s_core.rip - fetchBase).toNat = none :=
    decodeAt_syscall_none hrd.2.2.1
  cases hstep with
  | byte hb =>
    unfold ByteEval.step at hb; rw [hnoneImg] at hb; cases hb
  | unknown hu =>
    exact absurd hu (hrd.not_unspecified hag heq)
  | sys _ _ hsc =>
    have hreg : ∀ r, s_core.core.readReg r = s_img.core.readReg r := fun r => by
      simp [Core.readReg, heq.regs]
    cases hsc with
    | prctl hax _ =>
      have := (hreg .rax).trans hax; rw [hrd.2.2.2.1] at this; cases this
    | seccomp hax _ _ =>
      have := (hreg .rax).trans hax; rw [hrd.2.2.2.1] at this; cases this
    | write hax _ =>
      have := (hreg .rax).trans hax; rw [hrd.2.2.2.1] at this; cases this
    | exit hax =>
      have := (hreg .rax).trans hax; rw [hrd.2.2.2.1] at this; cases this
    | other _ hne =>
      exact absurd ((hreg .rax).symm.trans hrd.2.2.2.1) hne
    | @read result rcx r11 fl data fill hax hcnt herr =>
      refine ⟨_, _, returnedRead s_core result rcx r11 fl data fill, rfl, rfl,
        .sys hnoneCore hrd.2.2.1 ?_, ?_, ?_⟩
      · rw [← hreg .rdi]
        exact .read hrd.2.2.2.1 (by rw [hreg .rdx]; exact hcnt) herr
      · refine ⟨by simp [returnedRead, heq.rip], rfl,
          by simp [returnedRead, Core.setReg, heq.regs],
          by simp [returnedRead, Core.setReg, heq.xmms], fun a ha => ?_⟩
        simp only [returnedRead, readInto, hreg .rsi, hreg .rdx]
        split
        · rfl
        · exact heq.bytes a ha
      · intro a ha
        simp only [returnedRead, readInto]
        have hnot : ¬ (a - s_img.core.readReg .rsi).toNat < (s_img.core.readReg .rdx).toNat := by
          rw [← hreg .rsi, ← hreg .rdx]
          exact fun hlt => hrd.2.2.2.2 a hlt ha
        simp only [hnot, ↓reduceIte]

/-- Compositional continuation through a `SafeReadStep`. -/
theorem safeRun_through_read {core img : ByteArray} {segs : List (Nat × Nat)}
    (hag : ExecAgree core img) {k : Nat} {s_core s_img t_img : ByteEval.State} {σ : List Sys}
    (hrd : SafeReadStep core segs s_core) (heq : HeaderEquiv s_core s_img)
    (hr : Cert.RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ k' ev σ' u_core u_img, k = k' + 1 → σ = ev :: σ' →
      Step core (s_core.withPerms noHeaderR (inSegsW segs)) (some ev) (some u_core) →
      HeaderEquiv u_core u_img →
      (∀ a, OutsideSegments segs a → u_img.core.memory.bytes a = s_img.core.memory.bytes a) →
      Cert.RunN img k' u_img σ' t_img →
      SafeRunResult core img segs u_core u_img t_img σ' ∨ P) :
    SafeRunResult core img segs s_core s_img t_img σ ∨ P := by
  have hrdS : SafeReadStep core segs (s_core.withPerms noHeaderR (inSegsW segs)) := hrd
  have heqS : HeaderEquiv (s_core.withPerms noHeaderR (inSegsW segs)) s_img := heq.withPerms_left _ _
  cases hr with
  | refl =>
    refine .inl ⟨⟨s_core.withPerms noHeaderR (inSegsW segs), .refl _, heqS, fun ev hterm => ?_⟩,
      hrdS.not_unspecified hag heqS, fun _ _ => rfl⟩
    obtain ⟨_, _, _, _, hnone, _⟩ := read_headerEquiv_transfer hag hrdS heqS hterm
    cases hnone
  | @step k' _ u_img _ e σ' hs r =>
    obtain ⟨ev, u_img', u_core, rfl, hsu, hsc, heqU, hkeptU⟩ :=
      read_headerEquiv_transfer hag hrdS heqS hs
    cases hsu
    have huPerms : u_core.withPerms noHeaderR (inSegsW segs) = u_core := by
      cases hsc with
      | unknown hu =>
        exact absurd hu (hrdS.not_unspecified (ExecAgree.refl core) (HeaderEquiv.refl _))
      | sys _ _ hsy =>
        cases hsy with
        | prctl h _ => change s_core.core.readReg .rax = 157 at h; rw [hrd.2.2.2.1] at h; cases h
        | seccomp h _ _ => change s_core.core.readReg .rax = 317 at h; rw [hrd.2.2.2.1] at h; cases h
        | write h _ => change s_core.core.readReg .rax = 1 at h; rw [hrd.2.2.2.1] at h; cases h
        | other _ hne => exact absurd hrd.2.2.2.1 hne
        | read _ _ _ => rfl
    rcases hcont k' ev σ' u_core u_img rfl rfl hsc heqU hkeptU r with
      ⟨⟨t_core, hrc, heqT, hexitT⟩, hnu, hk2⟩ | hp
    · rw [huPerms] at hrc
      exact .inl ⟨⟨t_core, .step hsc hrc, heqT, hexitT⟩, hnu,
        fun a ha => (hk2 a ha).trans (hkeptU a ha)⟩
    · exact .inr hp

/-! ## Section 2: Parameterized Bytes-Shell Context & Safe-Step Wrappers -/

/-- Abstract view of a standard-input shell (`Bytes.shell` or `CellsBytes.shell`) sharing all 48
blocks `b < 49, b ≠ 12` with `Bytes.shell`. -/
structure BytesShellCtx (input : X86.Exe.Input) where
  P : X86.Exe.Cells.ShellAt
  plan : Plan
  originEq : P.origin = plan.placement.shellOffset
  exEq : P.ex = exportAt input.object plan.placement
  offsets64 : 64 ≤ plan.placement.textOffset ∧ 64 ≤ plan.placement.dataOffset ∧
    64 ≤ plan.placement.shellOffset
  size : P.image.size = plan.placement.fileSize
  below : fileBase + plan.placement.fileSize ≤ dataBase
  dataEnd : plan.placement.dataOffset + plan.placement.dataSize ≤ plan.placement.shellOffset
  dataSlice : (X86.Exe.Bytes.dataBytes (fileBase + plan.placement.dataOffset)).size =
      plan.placement.dataSize ∧
    ∀ i < plan.placement.dataSize,
      P.image[plan.placement.dataOffset + i]? =
        (X86.Exe.Bytes.dataBytes (fileBase + plan.placement.dataOffset))[i]?
  calls : ∀ c ∈ plan.calls,
    fileBase + plan.placement.textOffset + plan.placement.textSize ≤ c.ret ∧ c.ret < dataBase
  progSize : 49 ≤ P.prog.blocks.size
  blockEq : ∀ {b : Nat}, b < 49 → b ≠ 12 →
    blockAt P.prog b = blockAt (X86.Exe.Bytes.shell
      { result := input.result, root := input.root, layout := input.layout,
        data := fileBase + plan.placement.dataOffset }) b
  layoutNums :
    let L := input.layout
    256 ≤ L.stackArea ∧
    L.stack + 256 ≤ L.stackArea ∧
    L.stackTop = dataBase + L.stackArea - 256 ∧
    L.shellTop = dataBase + L.stackArea ∧
    L.regionStart = dataBase + L.stackArea + 0x1000 ∧
    L.region ≤ L.regionArea ∧
    L.regionStart + L.regionArea ≤ 2 ^ 47 ∧
    8192 ≤ L.stack ∧ 4096 ≤ L.region ∧ 64 ≤ L.budget ∧ L.budget = L.stack - 4096
  bufNums :
    let L := input.layout
    dataBase < inputBase L ∧
    inputBase L + inputCap L = L.regionStart + L.region ∧
    L.regionStart + L.region ≤ 2 ^ 47 ∧
    4096 ≤ heap L ∧
    heapEnd L = inputBase L ∧
    inputBase L = L.regionStart + heap L ∧
    fileBase + P.image.size ≤ dataBase
  fileText :
    ∃ text, ELFRead.text? input.object = some text ∧
      (∀ i < text.size, P.image[plan.placement.textOffset + i]? = text[i]?) ∧
      plan.placement.textOffset + text.size ≤ 2 ^ 64
  initDriver : ByteEval.State → Driver
  rootSite : ByteEval.State → ByteEval.Flags → XMMRegisters → Driver.Site
  initDriver_eq : ∀ s₀, initDriver s₀ =
    { bytesDriverAt input.layout plan.placement.textOffset
        (fileBase + (P.origin + Shell.blockOffset P.prog 8 +
          Shell.instrOffset (blockAt P.prog 8) 10))
        s₀.core.memory.bytes s₀.flags s₀.core.registers with
      otherXmm := s₀.core.xmms }
  rootSite_eq : ∀ s₀ fl xmms, rootSite s₀ fl xmms =
    ⟨UInt64.ofNat (fileBase + (P.origin + Shell.blockOffset P.prog 10 +
        Shell.instrOffset (blockAt P.prog 10) 11)),
      fl, ((s₀.core.registers.set .rax 0).set .r10 0).set .r11 0, xmms⟩
  initDriver_ok : ∀ s₀, (initDriver s₀).Ok plan.placement.textSize
  rootDriver_ok : ∀ s₀ fl xmms, ((initDriver s₀).withSite (rootSite s₀ fl xmms)).Ok plan.placement.textSize
  sp_add8 : ∀ s₀, (initDriver s₀).sp + 8 = UInt64.ofNat input.layout.stackTop
  ctx_sub48 : ∀ s₀, (initDriver s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16
  driver_unmapped : ∀ s₀ {a : Word},
    (a.toNat < dataBase ∨ inputBase input.layout ≤ a.toNat) → (initDriver s₀).mapped a = false

abbrev BytesShellCtx.bytes {input : X86.Exe.Input} (ce : BytesShellCtx input) : ByteArray :=
  ce.P.image

abbrev BytesShellCtx.spec {input : X86.Exe.Input} (ce : BytesShellCtx input) : X86.Exe.Bytes.Spec :=
  { result := input.result, root := input.root, layout := input.layout,
    data := fileBase + ce.plan.placement.dataOffset }

abbrev BytesShellCtx.addr {input : X86.Exe.Input} (ce : BytesShellCtx input) (b j : Nat) : Word :=
  ce.P.addr b j

theorem BytesShellCtx.origin_ge64 {input : X86.Exe.Input} (ce : BytesShellCtx input) :
    64 ≤ ce.P.origin := by rw [ce.originEq]; exact ce.offsets64.2.2

theorem BytesShellCtx.blk_lt {input : X86.Exe.Input} (ce : BytesShellCtx input) {b : Nat}
    (hb : b < 49) : b < ce.P.prog.blocks.size :=
  Nat.lt_of_lt_of_le hb ce.progSize

/-- Continuation contract for block 12 (`B.result`) in `bytes_ctx_kept_safe`. -/
abbrev CtxResultHook {input : X86.Exe.Input} (ce : BytesShellCtx input) (img : ByteArray) : Prop :=
  ∀ {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys},
    core.readReg .rbp = UInt64.ofNat input.layout.stackTop →
    core.readReg .rsp = UInt64.ofNat input.layout.shellTop →
    HeaderEquiv ⟨core, ce.P.addr 12 0, fl⟩ s_img →
    Cert.RunN img k s_img σ t_img →
    SafeRunResult ce.bytes img input.layout.segments ⟨core, ce.P.addr 12 0, fl⟩ s_img t_img σ

section Helpers
variable {input : X86.Exe.Input} (ce : BytesShellCtx input)

private abbrev bSegs (input : X86.Exe.Input) : List (Nat × Nat) := input.layout.segments
private abbrev byteSpec (ce : BytesShellCtx input) : X86.Exe.Bytes.Spec := ce.spec
private abbrev byteShellOf (ce : BytesShellCtx input) : Shell.Program := X86.Exe.Bytes.shell ce.spec
private abbrev byteAddr (ce : BytesShellCtx input) (b j : Nat) : Nat :=
  fileBase + (ce.P.origin + Shell.blockOffset ce.P.prog b + Shell.instrOffset (blockAt ce.P.prog b) j)
private abbrev baddr (ce : BytesShellCtx input) (b j : Nat) : Word := ce.P.addr b j
private abbrev byteInitDriver (ce : BytesShellCtx input) := ce.initDriver
private abbrev byteRootSite (ce : BytesShellCtx input) := ce.rootSite
private theorem b_offsets_ge64 :
    64 ≤ ce.plan.placement.textOffset ∧ 64 ≤ ce.plan.placement.dataOffset ∧
    64 ≤ ce.plan.placement.shellOffset := ce.offsets64
private theorem byte_file_fit : fileBase + ce.bytes.size < 2 ^ 64 := ce.P.fit
private abbrev byteLayout_numbers (ce : BytesShellCtx input) := ce.layoutNums
private abbrev byteBuffer_numbers (ce : BytesShellCtx input) := ce.bufNums
private abbrev byte_file_text (ce : BytesShellCtx input) := ce.fileText
private abbrev byteInitDriver_ok (ce : BytesShellCtx input) (s₀ : ByteEval.State) := ce.initDriver_ok s₀
private abbrev byteRootDriver_ok (ce : BytesShellCtx input) (s₀ : ByteEval.State) (fl : ByteEval.Flags)
    (xmms : XMMRegisters) := ce.rootDriver_ok s₀ fl xmms
private abbrev byte_sp_add8 (ce : BytesShellCtx input) (s₀ : ByteEval.State) := ce.sp_add8 s₀
private abbrev byteInitDriver_ctx_sub48 (ce : BytesShellCtx input) (s₀ : ByteEval.State) := ce.ctx_sub48 s₀
private abbrev byteDriver_unmapped (ce : BytesShellCtx input) (s₀ : ByteEval.State) {a : Word}
    (h : a.toNat < dataBase ∨ inputBase input.layout ≤ a.toNat) := ce.driver_unmapped s₀ h
private theorem byte_entry_addr :
    UInt64.ofNat (fileBase + ce.plan.placement.shellOffset) = baddr ce 0 0 := by
  show UInt64.ofNat (fileBase + ce.plan.placement.shellOffset) = ce.P.addr 0 0
  rw [← ce.originEq, X86.Exe.Cells.ShellAt.addr_zero]
  simp [Shell.blockOffset]
private theorem byteAddr_term_in {b : Nat} (hb : b < 49) :
    byteAddr ce b (blockAt ce.P.prog b).instructions.size < fileBase + ce.bytes.size :=
  IxCC.Exe.Cells.shell_term_lt (ce.blk_lt hb)
private theorem bcallsTo {b j : Nat} (hb : b < 49) {sym : String}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.callExport sym))
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) (h12 : b ≠ 12 := by decide) :
    ∃ off, ELF.symbol? input.object sym = some off ∧
      CallsTo ce.bytes s (UInt64.ofNat (fileBase + ce.plan.placement.textOffset) + UInt64.ofNat off) := by
  have hi' : (blockAt ce.P.prog b).instructions[j]? = some (.callExport sym) := by
    rw [ce.blockEq hb h12]; exact hi
  obtain ⟨v, hv, hct⟩ := X86.Exe.Cells.ShellAt.callsTo (ce.blk_lt hb) hi' hrip
  rw [ce.exEq] at hv
  unfold exportAt at hv
  cases hs : ELF.symbol? input.object sym with
  | none => simp [hs] at hv
  | some off =>
    simp only [hs, Option.map_some, Option.some.injEq] at hv
    exact ⟨off, rfl, by
      rw [← hv, ← Nat.add_assoc, UInt64.ofNat_add] at hct
      exact hct⟩
private theorem bsyscall_at {b j : Nat} (hb : b < 49)
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j) (h12 : b ≠ 12 := by decide) :
    Decode.decodeAt ce.bytes (s.rip - fetchBase).toNat = none ∧
    syscallAt ce.bytes s.rip ∧
    s.rip + 2 = baddr ce b (j + 1) :=
  X86.Exe.Cells.ShellAt.syscall_at (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) hrip
private structure CtxFileFacts (ce : BytesShellCtx input) : Prop where
  size : ce.bytes.size = ce.plan.placement.fileSize
  dataEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.plan.placement.shellOffset
  data : (X86.Exe.Bytes.dataBytes (fileBase + ce.plan.placement.dataOffset)).size =
      ce.plan.placement.dataSize ∧
    ∀ i < ce.plan.placement.dataSize,
      ce.bytes[ce.plan.placement.dataOffset + i]? =
        (X86.Exe.Bytes.dataBytes (fileBase + ce.plan.placement.dataOffset))[i]?
private theorem byteFileFacts : CtxFileFacts ce := ⟨ce.size, ce.dataEnd, ce.dataSlice⟩

private abbrev slink {core : ByteArray} {segs : List (Nat × Nat)}
    {n m : Nat} {s₁ : ByteEval.State} {c₂ : Core} {rip₂ : Word} {fl₂ : ByteEval.Flags} {s₃ : ByteEval.State}
    (h₁ : SafeByteRun core segs n s₁ ⟨c₂.withPerms noHeaderR (inSegsW segs), rip₂, fl₂⟩)
    (h₂ : SafeByteRun core segs m ⟨c₂, rip₂, fl₂⟩ s₃) :
    SafeByteRun core segs (n + m) s₁ s₃ :=
  IxCC.Exe.Cells.slink h₁ h₂

private theorem b_addr_ge64 {b j : Nat} (hlt : byteAddr ce b j < fileBase + ce.bytes.size) :
    64 ≤ (baddr ce b j - fetchBase).toNat :=
  IxCC.Exe.Cells.shell_addr_ge64 ce.origin_ge64 hlt

private theorem b_notHeader_of_ge_dataBase {a : Word} (h : dataBase ≤ a.toNat) : ¬ HeaderAddr a := by
  intro hh
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have := hh.2
  omega

private theorem b_inStack_of_bounds {a : Word}
    (hlo : dataBase ≤ a.toNat) (hhi : a.toNat < dataBase + input.layout.stackArea) :
    ¬ OutsideSegments (bSegs input) a := by
  intro hout
  have := hout (dataBase, input.layout.stackArea) List.mem_cons_self
  omega

private theorem b_inRegion_of_bounds {a : Word}
    (hlo : input.layout.regionStart ≤ a.toNat)
    (hhi : a.toNat < input.layout.regionStart + alignUp input.layout.region 0x1000) :
    ¬ OutsideSegments (bSegs input) a := by
  intro hout
  have := hout (input.layout.regionStart, alignUp input.layout.region 0x1000)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  omega

include ce in
private theorem b_scratch_bounds {k : Nat} (hk : k < 256) :
    (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat = input.layout.stackTop + k ∧
    dataBase ≤ (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat ∧
    (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat < dataBase + input.layout.stackArea := by
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hto : (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat = input.layout.stackTop + k := by
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  exact ⟨hto, by omega, by omega⟩

include ce in
private theorem b_scratch_inStack {k : Nat} (hk : k < 256) :
    ¬ OutsideSegments (bSegs input) (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, h2⟩ := b_scratch_bounds ce hk
  b_inStack_of_bounds h1 h2

include ce in
private theorem b_scratch_notHeader {k : Nat} (hk : k < 256) :
    ¬ HeaderAddr (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, _⟩ := b_scratch_bounds ce hk
  b_notHeader_of_ge_dataBase h1

include ce in
private theorem b_shellTop_sub8_eq :
    UInt64.ofNat input.layout.shellTop - 8 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 248 := by
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat input.layout.shellTop).toNat = input.layout.shellTop := toNat_small (by omega)
  have h2 : (8 : Word).toNat = 8 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
  rw [← UInt64.ofNat_add, toNat_small (by omega)]
  omega

include ce in
theorem b_shellTop_sub8_inStack {j : Nat} (hj : j < 8) :
    ¬ OutsideSegments (bSegs input) (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [b_shellTop_sub8_eq ce, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact b_scratch_inStack ce (by omega)

include ce in
private theorem b_shellTop_sub8_notHeader {j : Nat} (hj : j < 8) :
    ¬ HeaderAddr (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [b_shellTop_sub8_eq ce, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact b_scratch_notHeader ce (by omega)

include ce in
private theorem b_regionOff_inRegion {off j : Nat} (hsum : off + j < 4096) :
    ¬ OutsideSegments (bSegs input) (UInt64.ofNat input.layout.regionStart + UInt64.ofNat off + UInt64.ofNat j) := by
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have hto : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat off + UInt64.ofNat j).toNat =
      input.layout.regionStart + off + j := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add, toNat_small (by omega)]; omega
  exact b_inRegion_of_bounds (by omega) (by omega)

include ce in
private theorem b_regionOff_notHeader {off j : Nat} (hsum : off + j < 4096) :
    ¬ HeaderAddr (UInt64.ofNat input.layout.regionStart + UInt64.ofNat off + UInt64.ofNat j) := by
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hto : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat off + UInt64.ofNat j).toNat =
      input.layout.regionStart + off + j := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add, toNat_small (by omega)]; omega
  exact b_notHeader_of_ge_dataBase (by omega)

private theorem b_driver_mapped_safe (s₀ : ByteEval.State)
    {a : Word} (hm : (byteInitDriver ce s₀).mapped a = true) :
    noHeaderR a = true ∧ inSegsW (bSegs input) a = true := by
  have hL := byteLayout_numbers ce
  have hn := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have h1 : (UInt64.ofNat input.layout.regionStart).toNat = input.layout.regionStart := toNat_small (by omega)
  have h2 : (UInt64.ofNat (heap input.layout)).toNat = heap input.layout := toNat_small (by omega)
  have h3 : (UInt64.ofNat (input.layout.stackTop - 8)).toNat = input.layout.stackTop - 8 := toNat_small (by omega)
  have h4 : (UInt64.ofNat input.layout.budget).toNat = input.layout.budget := toNat_small (by omega)
  rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq s₀] at hm
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, bytesDriverAt, Layout.driverAt,
    h1, h2, h3, h4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact ⟨noHeaderR_true_iff.mpr (b_notHeader_of_ge_dataBase (by omega)),
      inSegsW_true_iff.mpr (b_inRegion_of_bounds hlo (by omega))⟩
  · exact ⟨noHeaderR_true_iff.mpr (b_notHeader_of_ge_dataBase (by omega)),
      inSegsW_true_iff.mpr (b_inStack_of_bounds (by omega) (by omega))⟩

private theorem b_signExtend32_ofNat {d : Nat} (hd : d < 2 ^ 31) :
    signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
  have hd32 : (UInt32.ofNat d).toNat = d := UInt32.toNat_ofNat_of_lt' (by show d < 4294967296; omega)
  have hlt32 : UInt32.ofNat d < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hd32]; show d < 2147483648; omega
  simp only [signExtend32, hlt32, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, hd32, toNat_small (by omega)]

private theorem b_eval_at (c : Core) (r : GPR) {d : Nat} (hd : d < 2 ^ 31) :
    (SB.at_ r d).eval c = c.readReg r + UInt64.ofNat d := by
  show c.readReg r + 0 + signExtend32 (UInt32.ofNat d) = _
  rw [b_signExtend32_ofNat hd, UInt64.add_zero]

private theorem b_strict_read? {m : Memory} {w : Width} {a : Word}
    (h : ∀ j < w.bytes, ¬ HeaderAddr (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW (bSegs input))).read? w a = .ok (m.read w a) := by
  unfold Memory.read?
  have hra : Memory.rangeAllowed noHeaderR a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => noHeaderR_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hra, ↓reduceIte]
  unfold Memory.read
  change Except.ok ((m.withPerms noHeaderR (inSegsW (bSegs input))).readLittle a w.bytes) = _
  rw [ByteAgree.readLittle_withPerms]

private theorem b_strict_write? {m : Memory} {w : Width} {a v : Word}
    (h : ∀ j < w.bytes, ¬ OutsideSegments (bSegs input) (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW (bSegs input))).write? w a v =
      .ok ((m.write w a v).withPerms noHeaderR (inSegsW (bSegs input))) := by
  unfold Memory.write?
  have hwa : Memory.rangeAllowed (inSegsW (bSegs input)) a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => inSegsW_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hwa, ↓reduceIte]
  unfold Memory.write
  change Except.ok ((m.withPerms noHeaderR (inSegsW (bSegs input))).writeLittle a v w.bytes) = _
  rw [ByteAgree.writeLittle_withPerms]; rfl

private theorem b_safe_movI {b j : Nat} (hb : b < 49) {r : GPR} {v : Nat}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.mI r v))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r (UInt64.ofNat v)).withPerms noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_movI ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl

private theorem b_safe_movW {b j : Nat} (hb : b < 49) {r : GPR} {v : Word}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (mW r v))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r v).withPerms noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ := by
  have hi' : (blockAt ce.P.prog b).instructions[j]? = some (.instr (Instr.mov .w64 r (.imm v))) := by
    rw [ce.blockEq hb h12]; exact hi
  have hlt := (X86.Exe.Cells.ShellAt.addr_in (ce.blk_lt hb) hi' (fun _ h => by cases h)).2
  have hst := X86.Exe.Cells.ShellAt.step_ok (ce.blk_lt hb) hi' (fun _ h => by cases h)
    (s := ⟨core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce b j, fl⟩) rfl (exec_mov _ _ _ _)
  exact SafeByteRun.one ⟨IxCC.Exe.Cells.shell_addr_ge64 ce.origin_ge64 hlt, hst⟩

private theorem b_safe_movR {b j : Nat} (hb : b < 49) {d s : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.mR d s))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg d (core.readReg s)).withPerms noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_movR ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl

private theorem b_safe_lea {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (Instr.lea r a)))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r (a.eval core)).withPerms noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_lea ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl

private theorem b_safe_alu {b j : Nat} (hb : b < 49) {op : AluOp} {w : Width} {r : GPR} {src : AluSource}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (Instr.alu op w r src)))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.writeReg w r (op.eval (core.readReg r) (src.eval core))).withPerms noHeaderR (inSegsW (bSegs input)),
       baddr ce b (j + 1), fl'⟩ :=
  IxCC.Exe.Cells.safe_alu ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl

private theorem b_safe_shr {b j : Nat} (hb : b < 49) {r : GPR} {v : Nat}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? =
      some (.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)])))
    (core : Core) (fl : ByteEval.Flags) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r ⟨(ShiftOp.shr.apply .w64 (core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl'⟩ :=
  IxCC.Exe.Cells.safe_shr ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl

private theorem b_safe_div64 {b j : Nat} (hb : b < 49) {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags)
    (hhi : core.readReg .rdx = 0) (hd : 0 < (core.readReg r).toNat) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨((core.setReg .rax (UInt64.ofNat ((core.readReg .rax).toNat / (core.readReg r).toNat))).setReg
        .rdx (UInt64.ofNat ((core.readReg .rax).toNat % (core.readReg r).toNat))).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl'⟩ :=
  IxCC.Exe.Cells.safe_div64 ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl hhi hd

private theorem b_safe_load64 {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.ld r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (a.eval core + UInt64.ofNat k)) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r (core.memory.read64 (a.eval core))).withPerms noHeaderR (inSegsW (bSegs input)),
       baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_load64 ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl hnh

private theorem b_safe_load8 {b j : Nat} (hb : b < 49) {r : GPR} {a : MemAddr}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.ld8 r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ¬ HeaderAddr (a.eval core)) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg r (Width.w8.truncate (core.memory.read .w8 (a.eval core)))).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_load8 ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl hnh

private theorem b_safe_store64 {b j : Nat} (hb : b < 49) {a : MemAddr} {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.st a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments (bSegs input) (a.eval core + UInt64.ofNat k))
    (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w64 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_store64 ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl hseg

private theorem b_safe_store8 {b j : Nat} (hb : b < 49) {a : MemAddr} {r : GPR}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (SB.st8 a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ¬ OutsideSegments (bSegs input) (a.eval core)) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w8 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce b (j + 1), fl⟩ :=
  IxCC.Exe.Cells.safe_store8 ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi) core fl hseg

private theorem b_safe_jump {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {t : Nat} (hterm : (blockAt (byteShellOf ce) b).terminator = SB.jmp t)
    (core : Core) (fl : ByteEval.Flags) (ht : t < 49 := by decide) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce t 0, fl⟩ :=
  IxCC.Exe.Cells.safe_jump ce.origin_ge64 (ce.blk_lt hb)
    (by rw [ce.blockEq hb h12]; exact hsz) (by rw [ce.blockEq hb h12]; exact hterm) core fl
    (by show t < 4294967296; omega)

private theorem b_safe_call {b j : Nat} (hb : b < 49) {t : Nat}
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments (bSegs input) (core.readReg .rsp - 8 + UInt64.ofNat k))
    (ht : t < 49 := by decide) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨({ core.setReg .rsp (core.readReg .rsp - 8) with
          memory := core.memory.write .w64 (core.readReg .rsp - 8) (baddr ce b (j + 1)) }).withPerms
        noHeaderR (inSegsW (bSegs input)), baddr ce t 0, fl⟩ :=
  IxCC.Exe.Cells.safe_call ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi)
    core fl hseg (by show t < 4294967296; omega)

private theorem b_safe_ret {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    (hterm : (blockAt (byteShellOf ce) b).terminator = .ret)
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (core.readReg .rsp + UInt64.ofNat k)) (h12 : b ≠ 12 := by decide) :
    SafeByteRun ce.bytes (bSegs input) 1 ⟨core, baddr ce b j, fl⟩
      ⟨(core.setReg .rsp (core.readReg .rsp + 8)).withPerms noHeaderR (inSegsW (bSegs input)),
       core.memory.read64 (core.readReg .rsp), fl⟩ :=
  IxCC.Exe.Cells.safe_ret ce.origin_ge64 (ce.blk_lt hb)
    (by rw [ce.blockEq hb h12]; exact hsz) (by rw [ce.blockEq hb h12]; exact hterm) core fl hnh

private theorem b_safe_ifNz {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce (if taken then t else f) 0, fl'⟩ :=
  IxCC.Exe.Cells.safe_ifNz ce.origin_ge64 (ce.blk_lt hb)
    (by rw [ce.blockEq hb h12]; exact hsz) (by rw [ce.blockEq hb h12]; exact hterm)
    core fl htk (by show t < 4294967296; omega) (by show f < 4294967296; omega)

private theorem b_safe_cmpI {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce (if taken then t else f) 0, fl'⟩ :=
  IxCC.Exe.Cells.safe_cmpI ce.origin_ge64 (ce.blk_lt hb)
    (by rw [ce.blockEq hb h12]; exact hsz) (by rw [ce.blockEq hb h12]; exact hterm)
    core fl htk (by show t < 4294967296; omega) (by show f < 4294967296; omega)

private theorem b_safe_cmpR {b j : Nat} (hb : b < 49)
    (hsz : (blockAt (byteShellOf ce) b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt (byteShellOf ce) b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 49 := by decide) (hf : f < 49 := by decide) (h12 : b ≠ 12 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (bSegs input) (if taken then 2 else 3) ⟨core, baddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce (if taken then t else f) 0, fl'⟩ :=
  IxCC.Exe.Cells.safe_cmpR ce.origin_ge64 (ce.blk_lt hb)
    (by rw [ce.blockEq hb h12]; exact hsz) (by rw [ce.blockEq hb h12]; exact hterm)
    core fl htk (by show t < 4294967296; omega) (by show f < 4294967296; omega)

private theorem b_safe_sys {b j : Nat} (hb : b < 49)
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j)
    (hdoc : Documented s)
    (hbuf : s.core.readReg .rax = 1 →
      ∀ i < (s.core.readReg .rdx).toNat, ¬ HeaderAddr (s.core.readReg .rsi + UInt64.ofNat i))
    (h12 : b ≠ 12 := by decide) :
    SafeSysStep ce.bytes s :=
  IxCC.Exe.Cells.safe_sys ce.origin_ge64 (ce.blk_lt hb) (by rw [ce.blockEq hb h12]; exact hi)
    hrip hdoc hbuf

private theorem b_safe_read {b j : Nat} (hb : b < 49)
    (hi : (blockAt (byteShellOf ce) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = baddr ce b j)
    (hax : s.core.readReg .rax = 0)
    (hbuf : ∀ a : Word, (a - s.core.readReg .rsi).toNat < (s.core.readReg .rdx).toNat →
      ¬ OutsideSegments (bSegs input) a)
    (h12 : b ≠ 12 := by decide) :
    SafeReadStep ce.bytes (bSegs input) s := by
  have hi' : (blockAt ce.P.prog b).instructions[j]? = some .syscall := by
    rw [ce.blockEq hb h12]; exact hi
  obtain ⟨-, hsys, -⟩ := X86.Exe.Cells.ShellAt.syscall_at (ce.blk_lt hb) hi' hrip
  have hlt1 : (s.rip - fetchBase).toNat + 1 < ce.bytes.size := by
    by_cases h : (s.rip - fetchBase).toNat + 1 < ce.bytes.size
    · exact h
    · exfalso; have hnone := getElem?_neg ce.bytes ((s.rip - fetchBase).toNat + 1) h
      unfold syscallAt at hsys; rw [hnone] at hsys; cases hsys.2
  have hlt0 : byteAddr ce b j < fileBase + ce.bytes.size := by
    have hm := ce.P.valid.instr b _ (ce.P.get (ce.blk_lt hb)) j _ hi'
    simp only [Shell.instrMatches, Bool.and_eq_true, beq_iff_eq] at hm
    let off := ce.P.origin + Shell.blockOffset ce.P.prog b +
      Shell.instrOffset (blockAt ce.P.prog b) j
    have hlt_off : off < ce.bytes.size := by
      by_cases hlt' : off < ce.bytes.size
      · exact hlt'
      · exfalso; have hnone := getElem?_neg ce.bytes off hlt'
        have h1 : ce.bytes[off]? = some 15 := hm.1.2; rw [hnone] at h1; cases h1
    unfold byteAddr; omega
  exact ⟨by rw [hrip]; exact b_addr_ge64 ce hlt0, hlt1, hsys, hax, hbuf⟩

/-! ## Section 3: Safe Simulation of Exit, Write Loop, Report, Fail, Render, and Result -/

theorem b_safe_exit {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, baddr ce 17 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 17 0, fl⟩ s_img t_img σ := by
  have e0 := b_safe_movI ce (b := 17) (j := 0) (by decide) (r := .rax) (v := 60)
    (by rw [BBk.block_exit]; rfl) core fl
  have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 17 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag e0 heq hr fun s_img1 heq1 _ _ hr1 => by
      have hsys : SafeSysStep ce.bytes
          ⟨(core.setReg .rax 60).withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 17 1, fl⟩ :=
        b_safe_sys ce (b := 17) (j := 1) (by decide) (by rw [BBk.block_exit]; rfl) rfl
          (.inr (.inr (.inr rfl))) (fun h => by change (60 : Word) = 1 at h; cases h)
      exact .inl (safeRun_at_exit hag hsys rfl heq1 hr1)
  exact hres.elim id False.elim

theorem b_safe_write_loop {img : ByteArray} (hag : ExecAgree ce.bytes img) :
    ∀ (k : Nat) {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
      {retAddr : Word},
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr →
      (∀ i < (core.readReg .rdx).toNat, ¬ HeaderAddr (core.readReg .rsi + UInt64.ofNat i)) →
      HeaderEquiv ⟨core, baddr ce 18 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      (∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State} {σ' : List Sys},
        c'.readReg .rsp = UInt64.ofNat input.layout.shellTop →
        c'.readReg .r15 = core.readReg .r15 →
        c'.memory.bytes = core.memory.bytes →
        HeaderEquiv ⟨c', retAddr, fl'⟩ si' →
        Cert.RunN img k' si' σ' t_img →
        SafeRunResult ce.bytes img (bSegs input) ⟨c', retAddr, fl'⟩ si' t_img σ') →
      SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 18 0, fl⟩ s_img t_img σ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro core fl s_img t_img σ retAddr hrsp hret hbuf heq hr hcont
    by_cases hdx0 : core.readReg .rdx = 0
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [hdx0]; decide
      obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 18) (j := 0) (by decide) (by rw [BBk.block_write]; rfl)
        (by rw [BBk.block_write]) core fl hc18
      have e2 := b_safe_ret ce (b := 21) (j := 0) (by decide) (by rw [BBk.block_writeRet]; rfl)
        (by rw [BBk.block_writeRet]) core f1
        (fun j hj => by rw [hrsp]; exact b_shellTop_sub8_notHeader ce hj)
      have hsp8 : core.readReg .rsp + 8 = UInt64.ofNat input.layout.shellTop := by
        rw [hrsp]; exact UInt64.sub_add_cancel _ _
      have hret' : core.memory.read64 (core.readReg .rsp) = retAddr := by rw [hrsp]; exact hret
      rw [hsp8, hret'] at e2
      have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img' heq' _ _ hr' =>
          .inl (hcont rfl rfl rfl heq' hr')
      exact hres.elim id False.elim
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, bholds_eq]; simpa using hdx0
      obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 18) (j := 0) (by decide) (by rw [BBk.block_write]; rfl)
        (by rw [BBk.block_write]) core fl hc18
      have e2 := b_safe_movI ce (b := 19) (j := 0) (by decide) (r := .rax) (v := 1)
        (by rw [BBk.block_writeSys]; rfl) core f1
      let c1 := core.setReg .rax 1
      have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img1 heq1 _ hle1 hr1 => by
          have hsys : SafeSysStep ce.bytes
              ⟨c1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 19 1, f1⟩ :=
            b_safe_sys ce (b := 19) (j := 1) (by decide) (by rw [BBk.block_writeSys]; rfl) rfl
              (.inr (.inr (.inl rfl))) (fun _ => hbuf)
          exact safeRun_through_sys hag hsys heq1 hr1 fun k' ev σ' u_core u_img hk' hσ' hsc heqU hbytesU hrU => by
            obtain ⟨-, -, hnext19⟩ := bsyscall_at ce (b := 19) (j := 1) (by decide)
              (by rw [BBk.block_writeSys]; rfl) (s := ⟨c1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 19 1, f1⟩) rfl
            cases hsc with
            | unknown hu =>
              exact absurd hu (hsys.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
            | sys _ _ hsy =>
              cases hsy with
              | prctl h _ => change (1 : Word) = 157 at h; cases h
              | seccomp h _ _ => change (1 : Word) = 317 at h; cases h
              | read h _ _ => change (1 : Word) = 0 at h; cases h
              | other hnd => exact absurd hsys.2.2.2.1 hnd
              | @write r rcx r11 flW _ _ =>
                let uC := (returned ⟨c1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 19 1, f1⟩ r rcx r11 flW).core
                have huEq : returned ((⟨c1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 19 1, f1⟩ : ByteEval.State).withPerms
                    noHeaderR (inSegsW (bSegs input))) r rcx r11 flW =
                    ⟨uC, baddr ce 19 2, flW⟩ := by
                  show ByteEval.State.mk uC (baddr ce 19 1 + 2) flW = ⟨uC, baddr ce 19 2, flW⟩
                  rw [show baddr ce 19 1 + 2 = baddr ce 19 2 from hnext19]
                rw [huEq] at heqU ⊢
                have haxU : uC.readReg .rax = r := rfl
                have hdxU : uC.readReg .rdx = core.readReg .rdx := rfl
                have hrspU : uC.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 := hrsp
                have hretU : uC.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr := by
                  change (core.memory.withPerms noHeaderR (inSegsW (bSegs input))).read64 _ = _
                  unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret
                cases hle0 : Condition.holds .signedLe .w64 (uC.readReg .rax) (signExtend32 (UInt32.ofNat 0)) with
                | true =>
                  obtain ⟨f2, e3⟩ := b_safe_cmpI ce (b := 19) (j := 2) (by decide)
                    (by rw [BBk.block_writeSys]; rfl) (by rw [BBk.block_writeSys]) uC flW hle0
                  have e4 := b_safe_movI ce (b := 22) (j := 0) (by decide) (r := .rdi) (v := writeFailed)
                    (by rw [BBk.block_writeErr]; rfl) uC f2
                  have e5 := b_safe_jump ce (b := 22) (j := 1) (by decide) (by rw [BBk.block_writeErr]; rfl)
                    (by rw [BBk.block_writeErr]) (uC.setReg .rdi (UInt64.ofNat writeFailed)) f2
                  exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ e5)) heqU hrU fun s2 heq2 _ _ hr2 =>
                    .inl (b_safe_exit ce hag heq2 hr2)
                | false =>
                  obtain ⟨f2, e3⟩ := b_safe_cmpI ce (b := 19) (j := 2) (by decide)
                    (by rw [BBk.block_writeSys]; rfl) (by rw [BBk.block_writeSys]) uC flW hle0
                  cases hgt : Condition.holds .unsignedGt .w64 (uC.readReg .rax) (uC.readReg .rdx) with
                  | true =>
                    obtain ⟨f3, e4⟩ := b_safe_cmpR ce (b := 20) (j := 0) (by decide)
                      (by rw [BBk.block_writeAdv]; rfl) (by rw [BBk.block_writeAdv]) uC f2 hgt
                    have e5 := b_safe_movI ce (b := 22) (j := 0) (by decide) (r := .rdi) (v := writeFailed)
                      (by rw [BBk.block_writeErr]; rfl) uC f3
                    have e6 := b_safe_jump ce (b := 22) (j := 1) (by decide) (by rw [BBk.block_writeErr]; rfl)
                      (by rw [BBk.block_writeErr]) (uC.setReg .rdi (UInt64.ofNat writeFailed)) f3
                    exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))) heqU hrU fun s2 heq2 _ _ hr2 =>
                      .inl (b_safe_exit ce hag heq2 hr2)
                  | false =>
                    obtain ⟨f3, e4⟩ := b_safe_cmpR ce (b := 20) (j := 0) (by decide)
                      (by rw [BBk.block_writeAdv]; rfl) (by rw [BBk.block_writeAdv]) uC f2 hgt
                    obtain ⟨f4, e5⟩ := b_safe_alu ce (b := 48) (j := 0) (by decide)
                      (by rw [BBk.block_writeStep]; rfl) uC f3
                    let uC1 := uC.writeReg .w64 .rsi (AluOp.add.eval (uC.readReg .rsi) (uC.readReg .rax))
                    obtain ⟨f5, e6⟩ := b_safe_alu ce (b := 48) (j := 1) (by decide)
                      (by rw [BBk.block_writeStep]; rfl) uC1 f4
                    let uC2 := uC1.writeReg .w64 .rdx (AluOp.sub.eval (uC1.readReg .rdx) (uC1.readReg .rax))
                    have e7 := b_safe_jump ce (b := 48) (j := 2) (by decide)
                      (by rw [BBk.block_writeStep]; rfl) (by rw [BBk.block_writeStep]) uC2 f5
                    have hleRdx : r.toNat ≤ (core.readReg .rdx).toNat := by
                      rw [bholds_unsignedGt, haxU, hdxU, decide_eq_false_iff_not] at hgt; omega
                    have hbuf2 : ∀ i < (uC2.readReg .rdx).toNat, ¬ HeaderAddr (uC2.readReg .rsi + UInt64.ofNat i) := by
                      intro i hi
                      have hdx2 : (uC2.readReg .rdx).toNat = (core.readReg .rdx).toNat - r.toNat := by
                        show (core.readReg .rdx - r).toNat = _
                        exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hleRdx)
                      have hsi2 : uC2.readReg .rsi = core.readReg .rsi + r := rfl
                      rw [hsi2, UInt64.add_assoc, show r + UInt64.ofNat i = UInt64.ofNat (r.toNat + i) by
                        rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
                      exact hbuf (r.toNat + i) (by omega)
                    exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ e7)))) heqU hrU
                      fun sNext heqN _ hleN hrN =>
                        .inl (ih (k' - (3 + (3 + (1 + (1 + 1))))) (by omega)
                          (core := uC2.withPerms noHeaderR (inSegsW (bSegs input))) (fl := f5)
                          hrspU
                          (by
                            change (uC2.memory.withPerms noHeaderR (inSegsW (bSegs input))).read64 _ = _
                            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hretU)
                          hbuf2 heqN hrN
                          (fun hsp' hr15' hmem' heqR hrR => hcont hsp' hr15' hmem' heqR hrR))
      exact hres.elim id False.elim

theorem b_safe_report (m : X86.Exe.Bytes.Message) {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, baddr ce (X86.Exe.Bytes.B.message m) 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce (X86.Exe.Bytes.B.message m) 0, fl⟩ s_img t_img σ := by
  have hb := BBk.message_lt m
  have h12 : X86.Exe.Bytes.B.message m ≠ 12 := by cases m <;> decide
  have hblk := BBk.block_message (byteSpec ce) m
  let p := X86.Exe.Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m
  have e0 := b_safe_movI ce hb (j := 0) (r := .rsi) (v := p.1) (by rw [hblk]; rfl) core fl h12
  let c0 := core.setReg .rsi (UInt64.ofNat p.1)
  have e1 := b_safe_movI ce hb (j := 1) (r := .rdx) (v := p.2) (by rw [hblk]; rfl) c0 fl h12
  let c1 := c0.setReg .rdx (UInt64.ofNat p.2)
  have e2 := b_safe_movI ce hb (j := 2) (r := .r15) (v := m.status) (by rw [hblk]; rfl) c1 fl h12
  let c2 := c1.setReg .r15 (UInt64.ofNat m.status)
  have e3 := b_safe_jump ce hb (j := 3) (by rw [hblk]; rfl) (by rw [hblk]) c2 fl (h12 := h12)
  -- block 37: report
  have e4 := b_safe_movI ce (b := 37) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [BBk.block_report]; rfl) c2 fl
  let c3 := c2.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have e5 := b_safe_movI ce (b := 37) (j := 1) (by decide) (r := .rdi) (v := 2)
    (by rw [BBk.block_report]; rfl) c3 fl
  let c4 := c3.setReg .rdi 2
  have e6 := b_safe_call ce (b := 37) (j := 2) (by decide) (t := 18)
    (by rw [BBk.block_report]; rfl) c4 fl
    (fun j hj => b_shellTop_sub8_inStack ce hj)
  let c5 : Core := { c4.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with
    memory := c4.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) (baddr ce 37 3) }
  have hbuf : ∀ i < (c5.readReg .rdx).toNat, ¬ HeaderAddr (c5.readReg .rsi + UInt64.ofNat i) := by
    intro i hi
    have hff := byteFileFacts ce
    have hdo := (b_offsets_ge64 ce).2.1
    have hfit := byte_file_fit ce
    have hfst := byte_messageAt_fst (fileBase + ce.plan.placement.dataOffset) m
    have hend := byte_message_end_le (fileBase + ce.plan.placement.dataOffset) m
    have hdSz : (X86.Exe.Bytes.dataBytes (fileBase + ce.plan.placement.dataOffset)).size = ce.plan.placement.dataSize :=
      hff.data.1
    have hfileEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.bytes.size := by
      have := hff.dataEnd
      have := hff.size
      have hsh : ce.plan.placement.shellOffset + ce.plan.placement.shellSize = ce.plan.placement.fileSize := rfl
      omega
    have hp1Eq : p.1 = (X86.Exe.Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).1 := rfl
    have hp2Eq : p.2 = (X86.Exe.Bytes.messageAt (fileBase + ce.plan.placement.dataOffset) m).2 := rfl
    have hp2Lt : p.2 < 2 ^ 64 := by omega
    have hi' : i < p.2 := by
      change i < (UInt64.ofNat p.2).toNat at hi
      rw [toNat_small hp2Lt] at hi; exact hi
    have hto : (c5.readReg .rsi + UInt64.ofNat i).toNat = p.1 + i := by
      change (UInt64.ofNat p.1 + UInt64.ofNat i).toNat = _
      rw [← UInt64.ofNat_add, toNat_small (by omega)]
    intro hh; have := hh.2; omega
  have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce (X86.Exe.Bytes.B.message m) 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6)))))) heq hr
      fun s1 heq1 _ _ hr1 =>
        .inl (b_safe_write_loop ce hag _ (core := c5.withPerms noHeaderR (inSegsW (bSegs input))) (fl := fl)
          (retAddr := baddr ce 37 3) rfl
          (by
            change (c5.memory.withPerms noHeaderR (inSegsW (bSegs input))).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]
            exact write_read64_same _ _ _)
          hbuf heq1 hr1
          (fun {_ c' fl' si' σ'} _ _ _ heqR hrR => by
            have e7 := b_safe_movR ce (b := 37) (j := 3) (by decide) (d := .rdi) (s := .r15)
              (by rw [BBk.block_report]; rfl) c' fl'
            have e8 := b_safe_jump ce (b := 37) (j := 4) (by decide) (by rw [BBk.block_report]; rfl)
              (by rw [BBk.block_report]) (c'.setReg .rdi (c'.readReg .r15)) fl'
            have hres2 : SafeRunResult ce.bytes img (bSegs input) ⟨c', baddr ce 37 3, fl'⟩ si' t_img σ' ∨ False :=
              safeRun_through_bytes hag (e7 ⟫ e8) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (b_safe_exit ce hag heq2 hr2)
            exact hres2.elim id False.elim))
  exact hres.elim id False.elim

private theorem b_safe_fail {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, baddr ce 33 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 33 0, fl⟩ s_img t_img σ := by
  have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 33 0, fl⟩ s_img t_img σ ∨ False := by
    cases h1 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 1)) with
    | true =>
      obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 33) (j := 0) (by decide) (by rw [BBk.block_fail]; rfl)
        (by rw [BBk.block_fail]) core fl h1
      exact safeRun_through_bytes hag e1 heq hr fun s1 heq1 _ _ hr1 => .inl (b_safe_report ce .heap hag heq1 hr1)
    | false =>
      obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 33) (j := 0) (by decide) (by rw [BBk.block_fail]; rfl)
        (by rw [BBk.block_fail]) core fl h1
      cases h2 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 2)) with
      | true =>
        obtain ⟨f2, e2⟩ := b_safe_cmpI ce (b := 34) (j := 0) (by decide) (by rw [BBk.block_fail2]; rfl)
          (by rw [BBk.block_fail2]) core f1 h2
        exact safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (b_safe_report ce .stack hag heq1 hr1)
      | false =>
        obtain ⟨f2, e2⟩ := b_safe_cmpI ce (b := 34) (j := 0) (by decide) (by rw [BBk.block_fail2]; rfl)
          (by rw [BBk.block_fail2]) core f1 h2
        cases h3 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 3)) with
        | true =>
          obtain ⟨f3, e3⟩ := b_safe_cmpI ce (b := 35) (j := 0) (by decide) (by rw [BBk.block_fail3]; rfl)
            (by rw [BBk.block_fail3]) core f2 h3
          exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
            .inl (b_safe_report ce .natOverflow hag heq1 hr1)
        | false =>
          obtain ⟨f3, e3⟩ := b_safe_cmpI ce (b := 35) (j := 0) (by decide) (by rw [BBk.block_fail3]; rfl)
            (by rw [BBk.block_fail3]) core f2 h3
          cases h4 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 4)) with
          | true =>
            obtain ⟨f4, e4⟩ := b_safe_cmpI ce (b := 36) (j := 0) (by decide) (by rw [BBk.block_fail4]; rfl)
              (by rw [BBk.block_fail4]) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (b_safe_report ce .trap hag heq1 hr1)
          | false =>
            obtain ⟨f4, e4⟩ := b_safe_cmpI ce (b := 36) (j := 0) (by decide) (by rw [BBk.block_fail4]; rfl)
              (by rw [BBk.block_fail4]) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (b_safe_report ce .abi hag heq1 hr1)
  exact hres.elim id False.elim

private theorem b_safe_digit_loop :
    ∀ (d : Nat) {core : Core} {fl : ByteEval.Flags} {pos : Nat},
      core.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      core.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos →
      42 + d ≤ pos → pos ≤ 103 →
      (core.readReg .rax).toNat < 10 ^ (d + 1) →
      ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags) (pos' : Nat),
        SafeByteRun ce.bytes (bSegs input) m ⟨core, baddr ce 15 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 16 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        core'.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos' ∧
        41 ≤ pos' ∧ pos' ≤ 102 := by
  intro d
  induction d with
  | zero =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have e0 := b_safe_movI ce (b := 15) (j := 0) (by decide) (r := .rdx) (v := 0) (by rw [BBk.block_digit]; rfl) core fl
    let c0 := core.setReg .rdx 0
    have e1 := b_safe_movI ce (b := 15) (j := 1) (by decide) (r := .rcx) (v := 10) (by rw [BBk.block_digit]; rfl) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := b_safe_div64 ce (b := 15) (j := 2) (by decide) (r := .rcx)
      (by rw [BBk.block_digit]; rfl) c1 fl rfl (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := b_safe_alu ce (b := 15) (j := 3) (by decide) (by rw [BBk.block_digit]; rfl) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := b_safe_alu ce (b := 15) (j := 4) (by decide) (by rw [BBk.block_digit]; rfl) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, b_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (b_scratch_bounds ce (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (b_scratch_bounds ce (k := pos - 1) (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e5 := b_safe_store8 ce (b := 15) (j := 5) (by decide) (by rw [BBk.block_digit]; rfl) c4 f4
      (by
        rw [b_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact b_scratch_inStack ce (by omega))
    let c5 : Core := { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hax0 : c5.readReg .rax = 0 := by
      show UInt64.ofNat ((core.readReg .rax).toNat / 10) = 0
      have : (core.readReg .rax).toNat / 10 = 0 := Nat.div_eq_of_lt (by simpa using haxLt)
      rw [this]; rfl
    obtain ⟨f6, e6⟩ := b_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [BBk.block_digit]; rfl)
      (by rw [BBk.block_digit]) c5 f4 (taken := false) (by rw [hax0]; rfl)
    exact ⟨_, _, f6, pos - 1, e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))),
      hrbp, hrsp, hsi4, by omega, by omega⟩
  | succ d ih =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have e0 := b_safe_movI ce (b := 15) (j := 0) (by decide) (r := .rdx) (v := 0) (by rw [BBk.block_digit]; rfl) core fl
    let c0 := core.setReg .rdx 0
    have e1 := b_safe_movI ce (b := 15) (j := 1) (by decide) (r := .rcx) (v := 10) (by rw [BBk.block_digit]; rfl) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := b_safe_div64 ce (b := 15) (j := 2) (by decide) (r := .rcx)
      (by rw [BBk.block_digit]; rfl) c1 fl rfl (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := b_safe_alu ce (b := 15) (j := 3) (by decide) (by rw [BBk.block_digit]; rfl) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := b_safe_alu ce (b := 15) (j := 4) (by decide) (by rw [BBk.block_digit]; rfl) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, b_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (b_scratch_bounds ce (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (b_scratch_bounds ce (k := pos - 1) (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e5 := b_safe_store8 ce (b := 15) (j := 5) (by decide) (by rw [BBk.block_digit]; rfl) c4 f4
      (by
        rw [b_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact b_scratch_inStack ce (by omega))
    let c5 : Core := { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))
    by_cases hq0 : c5.readReg .rax = 0
    · obtain ⟨f6, e6⟩ := b_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [BBk.block_digit]; rfl)
        (by rw [BBk.block_digit]) c5 f4 (taken := false) (by rw [hq0]; rfl)
      exact ⟨_, _, f6, pos - 1, hpre ⟫ e6, hrbp, hrsp, hsi4, by omega, by omega⟩
    · obtain ⟨f6, e6⟩ := b_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [BBk.block_digit]; rfl)
        (by rw [BBk.block_digit]) c5 f4 (taken := true) (by simpa using hq0)
      have haxNext : (c5.readReg .rax).toNat < 10 ^ (d + 1) := by
        have hlt64 : (core.readReg .rax).toNat / 10 < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (core.readReg .rax).toBitVec.isLt
        show (UInt64.ofNat ((core.readReg .rax).toNat / 10)).toNat < 10 ^ (d + 1)
        rw [toNat_small hlt64]
        have hpow : 10 ^ (d + 1 + 1) = 10 ^ (d + 1) * 10 := Nat.pow_succ _ _
        rw [hpow] at haxLt
        exact Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨m', core', fl', pos', hrest, hrbp', hrsp', hsi', hlo', hhi'⟩ :=
        ih (core := c5) (fl := f6) (pos := pos - 1)
          hrbp hrsp hsi4 (by omega) (by omega) haxNext
      exact ⟨_, core', fl', pos', (hpre ⟫ e6) ⟫ hrest, hrbp', hrsp', hsi', hlo', hhi'⟩

private theorem b_safe_output {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k pos : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos)
    (hlo : 41 ≤ pos) (hhi : pos ≤ 102)
    (heq : HeaderEquiv ⟨core, baddr ce 16 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 16 0, fl⟩ s_img t_img σ := by
  have runTail : ∀ {j0 pos' : Nat} {c : Core} {fl' : ByteEval.Flags} {k' : Nat} {si' : ByteEval.State} {σ' : List Sys},
      (blockAt (byteShellOf ce) 16).instructions[j0]? = some (.instr (Instr.lea .rdx (SB.at_ .rbp 104))) →
      (blockAt (byteShellOf ce) 16).instructions[j0 + 1]? = some (subR .rdx .rsi) →
      (blockAt (byteShellOf ce) 16).instructions[j0 + 2]? = some (SB.mI .rdi 1) →
      (blockAt (byteShellOf ce) 16).instructions[j0 + 3]? = some (.instr (.call (UInt32.ofNat 18))) →
      (blockAt (byteShellOf ce) 16).instructions[j0 + 4]? = some (SB.mI .rdi 0) →
      (blockAt (byteShellOf ce) 16).instructions.size = j0 + 5 →
      (blockAt (byteShellOf ce) 16).terminator = SB.jmp 17 →
      c.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      c.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      c.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos' →
      40 ≤ pos' → pos' ≤ 102 →
      HeaderEquiv ⟨c, baddr ce 16 j0, fl'⟩ si' →
      Cert.RunN img k' si' σ' t_img →
      SafeRunResult ce.bytes img (bSegs input) ⟨c, baddr ce 16 j0, fl'⟩ si' t_img σ' := by
    intro j0 pos' c fl' k' si' σ' hi0 hi1 hi2 hi3 hi4 hsz htm hrbp' hrsp' hsi' hlo' hhi' heq' hr'
    have e0 := b_safe_lea ce (b := 16) (j := j0) (by decide) hi0 c fl'
    let c0 := c.setReg .rdx ((SB.at_ .rbp 104).eval c)
    obtain ⟨f1, e1⟩ := b_safe_alu ce (b := 16) (j := j0 + 1) (by decide) hi1 c0 fl'
    let c1 := c0.writeReg .w64 .rdx (AluOp.sub.eval (c0.readReg .rdx) (c0.readReg .rsi))
    have e2 := b_safe_movI ce (b := 16) (j := j0 + 2) (by decide) hi2 c1 f1
    let c2 := c1.setReg .rdi 1
    have e3 := b_safe_call ce (b := 16) (j := j0 + 3) (by decide) hi3 c2 f1
      (fun j hj => by rw [show c2.readReg .rsp = UInt64.ofNat input.layout.shellTop from hrsp']; exact b_shellTop_sub8_inStack ce hj)
    let c3 : Core := { c2.setReg .rsp (c2.readReg .rsp - 8) with
      memory := c2.memory.write .w64 (c2.readReg .rsp - 8) (baddr ce 16 (j0 + 4)) }
    have hdx3 : (c3.readReg .rdx).toNat = 104 - pos' := by
      show ((SB.at_ .rbp 104).eval c - c.readReg .rsi).toNat = 104 - pos'
      rw [b_eval_at c .rbp (by decide), hrbp', hsi']
      have h1 := (b_scratch_bounds ce (k := 104) (by decide)).1
      have h2 := (b_scratch_bounds ce (k := pos') (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
      omega
    have hbuf3 : ∀ i < (c3.readReg .rdx).toNat, ¬ HeaderAddr (c3.readReg .rsi + UInt64.ofNat i) := by
      intro i hi
      rw [hdx3] at hi
      change ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat i)
      rw [hsi', UInt64.add_assoc, ← UInt64.ofNat_add]
      exact b_scratch_notHeader ce (by omega)
    have hsp3 : c3.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 := by
      show c.readReg .rsp - 8 = _; rw [hrsp']
    have hret3 : c3.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = baddr ce 16 (j0 + 4) := by
      have hspC2 : c2.readReg .rsp - 8 = UInt64.ofNat input.layout.shellTop - 8 := by
        show c.readReg .rsp - 8 = _; rw [hrsp']
      change (c2.memory.write .w64 (c2.readReg .rsp - 8) (baddr ce 16 (j0 + 4))).read64 _ = _
      rw [hspC2]; exact write_read64_same _ _ _
    have hres : SafeRunResult ce.bytes img (bSegs input) ⟨c, baddr ce 16 j0, fl'⟩ si' t_img σ' ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq' hr' fun s1 heq1 _ _ hr1 =>
        .inl (b_safe_write_loop ce hag _ (core := c3.withPerms noHeaderR (inSegsW (bSegs input))) (fl := f1)
          (retAddr := baddr ce 16 (j0 + 4)) hsp3
          (by
            change (c3.memory.withPerms noHeaderR (inSegsW (bSegs input))).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret3)
          hbuf3 heq1 hr1
          (fun {_ cR flR siR σR} _ _ _ heqR hrR => by
            have e4 := b_safe_movI ce (b := 16) (j := j0 + 4) (by decide) hi4 cR flR
            have e5 := b_safe_jump ce (b := 16) (j := j0 + 5) (by decide) hsz htm (cR.setReg .rdi 0) flR
            have hres2 : SafeRunResult ce.bytes img (bSegs input) ⟨cR, baddr ce 16 (j0 + 4), flR⟩ siR t_img σR ∨ False :=
              safeRun_through_bytes hag (e4 ⟫ e5) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (b_safe_exit ce hag heq2 hr2)
            exact hres2.elim id False.elim))
    exact hres.elim id False.elim
  cases hkind : input.result with
  | nat =>
    have hblk := BBk.block_output_nat (byteSpec ce) hkind
    exact runTail (j0 := 0) (pos' := pos) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
      (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk])
      hrbp hrsp hsi (by omega) hhi heq hr
  | enum n =>
    have hblk := BBk.block_output_enum (byteSpec ce) n hkind
    have e0 := b_safe_movI ce (b := 16) (j := 0) (by decide) (r := .rdx) (v := 35) (by rw [hblk]; rfl) core fl
    let c0 := core.setReg .rdx 35
    obtain ⟨f1, e1⟩ := b_safe_alu ce (b := 16) (j := 1) (by decide) (by rw [hblk]; rfl) c0 fl
    let c1 := c0.writeReg .w64 .rsi (AluOp.sub.eval (c0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi1 : c1.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, b_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (b_scratch_bounds ce (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (b_scratch_bounds ce (k := pos - 1) (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e2 := b_safe_store8 ce (b := 16) (j := 2) (by decide) (by rw [hblk]; rfl) c1 f1
      (by
        rw [b_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi1]
        exact b_scratch_inStack ce (by omega))
    let c2 : Core := { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .rdx) }
    have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 16 0, fl⟩ s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ e2)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (runTail (j0 := 3) (pos' := pos - 1) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
          (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk])
          hrbp hrsp hsi1 (by omega) (by omega) heq1 hr1)
    exact hres.elim id False.elim

theorem b_safe_render {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heq : HeaderEquiv ⟨core, baddr ce 14 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 14 0, fl⟩ s_img t_img σ := by
  have e0 := b_safe_lea ce (b := 14) (j := 0) (by decide) (by rw [BBk.block_render]; rfl) core fl
  let c0 := core.setReg .rsi ((SB.at_ .rbp 103).eval core)
  have hsi0 : c0.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 103 := by
    show (SB.at_ .rbp 103).eval core = _; rw [b_eval_at core .rbp (by decide), hrbp]
  have e1 := b_safe_movI ce (b := 14) (j := 1) (by decide) (r := .r8) (v := 10) (by rw [BBk.block_render]; rfl) c0 fl
  let c1 := c0.setReg .r8 10
  have e2 := b_safe_store8 ce (b := 14) (j := 2) (by decide) (by rw [BBk.block_render]; rfl) c1 fl
    (by
      rw [b_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change ¬ OutsideSegments (bSegs input) (c0.readReg .rsi)
      rw [hsi0]; exact b_scratch_inStack ce (by decide))
  let c2 : Core := { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .r8) }
  have e3 := b_safe_jump ce (b := 14) (j := 3) (by decide) (by rw [BBk.block_render]; rfl) (by rw [BBk.block_render]) c2 fl
  have haxLt : (c2.readReg .rax).toNat < 10 ^ (20 + 1) := by
    have h1 : (c2.readReg .rax).toNat < 2 ^ 64 := (c2.readReg .rax).toBitVec.isLt
    have h2 : 2 ^ 64 < 10 ^ 21 := by decide
    omega
  obtain ⟨mD, cD, flD, posD, hdig, hrbpD, hrspD, hsiD, hloD, hhiD⟩ :=
    b_safe_digit_loop ce 20 (core := c2) (fl := fl) (pos := 103) hrbp hrsp hsi0 (by decide) (by decide) haxLt
  have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 14 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag ((e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) ⟫ hdig) heq hr fun s1 heq1 _ _ hr1 =>
      .inl (b_safe_output ce hag hrbpD hrspD hsiD hloD hhiD heq1 hr1)
  exact hres.elim id False.elim

theorem b_safe_tag {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heq : HeaderEquiv ⟨core, ce.P.addr 13 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img input.layout.segments ⟨core, ce.P.addr 13 0, fl⟩ s_img t_img σ := by
  have hres : SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 13 0, fl⟩ s_img t_img σ ∨ False := by
    cases hkind : input.result with
    | nat =>
      obtain ⟨f4, e4⟩ := b_safe_shr ce (b := 13) (j := 0) (by decide) (by rw [BBk.block_tag_nat _ hkind]; rfl) core fl
      let c3 := core.setReg .rax ⟨(ShiftOp.shr.apply .w64 (core.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      have e5 := b_safe_jump ce (b := 13) (j := 1) (by decide) (by rw [BBk.block_tag_nat _ hkind]; rfl)
        (by rw [BBk.block_tag_nat _ hkind]) c3 f4
      exact safeRun_through_bytes hag (e4 ⟫ e5) heq hr
        fun s1 heq1 _ _ hr1 => .inl (b_safe_render ce hag hrbp hrsp heq1 hr1)
    | enum n =>
      obtain ⟨f4, e4⟩ := b_safe_shr ce (b := 13) (j := 0) (by decide) (by rw [BBk.block_tag_enum _ n hkind]; rfl) core fl
      let c3 := core.setReg .rax ⟨(ShiftOp.shr.apply .w64 (core.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
      cases hge : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat n)) with
      | true =>
        obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 13) (j := 1) (by decide) (by rw [BBk.block_tag_enum _ n hkind]; rfl)
          (by rw [BBk.block_tag_enum _ n hkind]) c3 f4 hge
        exact safeRun_through_bytes hag (e4 ⟫ e5) heq hr
          fun s1 heq1 _ _ hr1 => .inl (b_safe_report ce .notValue hag heq1 hr1)
      | false =>
        obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 13) (j := 1) (by decide) (by rw [BBk.block_tag_enum _ n hkind]; rfl)
          (by rw [BBk.block_tag_enum _ n hkind]) c3 f4 hge
        exact safeRun_through_bytes hag (e4 ⟫ e5) heq hr
          fun s1 heq1 _ _ hr1 => .inl (b_safe_render ce hag hrbp hrsp heq1 hr1)
  exact hres.elim id False.elim

/-! ## Section 4: Safe Cell Builder (`b_safe_build_loop`, `b_safe_build`, Blocks 23–32) -/

private theorem b_holds_unsignedLt (a b : Word) :
    Condition.holds .unsignedLt .w64 a b = decide (a.toNat < b.toNat) := by
  simp [Condition.holds, UInt64.lt_iff_toNat_lt]

private theorem b_and7_toNat (v : Word) : (v &&& 7).toNat = v.toNat % 8 := by
  rw [UInt64.toNat_and, show (UInt64.toNat 7) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem b_safe_build_loop {m₀ : Word → UInt8} {bump : Word} {bs : List UInt8} {c₀ : Core}
    (hctx : LoopCtx input m₀ bump bs)
    (hbLo : input.layout.regionStart + 640 ≤ bump.toNat)
    (hbHi : bump.toNat + 24 * bs.length ≤ input.layout.regionStart + heap input.layout) :
    ∀ (i : Nat) {c : Core} {fl : ByteEval.Flags}, i ≤ bs.length → LoopAt input m₀ bump bs c₀ c i →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
        SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 29 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 32 0, fl'⟩ ∧
        LoopAt input m₀ bump bs c₀ c' 0
  | 0, c, fl, _, hat => by
    obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 29) (j := 0) (by decide) (by rw [BBk.block_loopHead]; rfl)
      (by rw [BBk.block_loopHead]) c fl (taken := true) (by rw [bholds_eq, hat.rcx]; rfl)
    exact ⟨_, c, f1, e1, hat⟩
  | i + 1, c, fl, hi, hat => by
    have hL := byteLayout_numbers ce
    have hnum := byteBuffer_numbers ce
    have hn := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
    have hd : dataBase = 268435456 := rfl
    have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
    have hfit := hctx.fit
    obtain ⟨f1, e1⟩ := b_safe_cmpI ce (b := 29) (j := 0) (by decide) (by rw [BBk.block_loopHead]; rfl)
      (by rw [BBk.block_loopHead]) c fl (taken := false) (by
        rw [bholds_eq, hat.rcx, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg UInt64.toNat h
        rw [toNat_small (by omega)] at this
        cases this)
    -- block 30: rcx -= 1
    obtain ⟨f2, e2⟩ := b_safe_alu ce (b := 30) (j := 0) (by decide) (op := .sub) (w := .w64) (r := .rcx)
      (src := .imm (UInt32.ofNat 1)) (by rw [BBk.block_loopBody]; rfl) c f1
    let c1 := c.setReg .rcx (UInt64.ofNat i)
    have hc1 : c.writeReg .w64 .rcx (AluOp.sub.eval (c.readReg .rcx) ((AluSource.imm (UInt32.ofNat 1)).eval c)) = c1 := by
      show c.setReg .rcx (c.readReg .rcx - signExtend32 (UInt32.ofNat 1)) = _
      rw [hat.rcx, show signExtend32 (UInt32.ofNat 1) = 1 by decide]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega)]; show 1 ≤ i + 1; omega),
        toNat_small (by omega), toNat_small (by omega)]
      rfl
    rw [hc1] at e2
    have haddr : (atIdx .r12 0 .rcx .one).eval c1 = UInt64.ofNat (inputBase input.layout + i) := by
      have h12 : c1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hat.r12
      have hcx : c1.readReg .rcx = UInt64.ofNat i := rfl
      simp only [MemAddr.eval, h12, IndexReg.gpr, hcx, Scale.word]
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero,
        ← UInt64.ofNat_add]
    have e3 := b_safe_load8 ce (b := 30) (j := 1) (by decide) (r := .rax) (a := atIdx .r12 0 .rcx .one)
      (by rw [BBk.block_loopBody]; rfl) c1 f2
      (by rw [haddr]; exact b_notHeader_of_ge_dataBase (by rw [toNat_small (by omega)]; omega))
    let W := writeCells m₀ bump nilWord (bs.reverse.take (bs.length - (i + 1)))
    have hWaddr : W.2.1 = bump + UInt64.ofNat (24 * (bs.length - (i + 1))) := by
      rw [writeCells_addr, List.length_take, List.length_reverse, Nat.min_eq_left (by omega)]
    have hbyte : c1.memory.bytes (UInt64.ofNat (inputBase input.layout + i)) = bs[i]! := by
      show c.memory.bytes _ = _
      rw [hat.mem, writeCells_outside]
      · exact hctx.buf i (by omega)
      · intro j hjl heq
        rw [List.length_take, List.length_reverse, Nat.min_eq_left (by omega)] at hjl
        have h1 := congrArg UInt64.toNat heq
        rw [toNat_small (by omega), UInt64.toNat_add, toNat_small (by omega)] at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        have := hctx.clear
        omega
    let v := c1.memory.read .w8 ((atIdx .r12 0 .rcx .one).eval c1)
    have hvb : (Width.w8.truncate v).toNat = bs[i]!.toNat := by
      rw [load8_toNat, haddr, hbyte]
    let c2 := c1.setReg .rax (Width.w8.truncate v)
    have e4 := b_safe_lea ce (b := 30) (j := 2) (by decide) (r := .rax) (a := atIdx .rax 1 .rax .one)
      (by rw [BBk.block_loopBody]; rfl) c2 f2
    have hword : (atIdx .rax 1 .rax .one).eval c2 = byteWord bs[i]! := by
      have hax : c2.readReg .rax = Width.w8.truncate v := rfl
      simp only [MemAddr.eval, hax, IndexReg.gpr, Scale.word]
      rw [show signExtend32 (UInt32.ofNat 1) = 1 by decide, UInt64.mul_one]
      apply UInt64.toNat_inj.mp
      have hb := bs[i]!.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_add, hvb, show (1 : Word).toNat = 1 from rfl]
      unfold byteWord
      rw [toNat_small (by omega)]
      omega
    rw [hword] at e4
    let c3 := c2.setReg .rax (byteWord bs[i]!)
    have hr8 : c3.readReg .r8 = W.2.1 := hat.r8
    have hrdx3 : c3.readReg .rdx = W.2.2 := hat.rdx
    have hr10 : c3.readReg .r10 = consHeader := hat.r10
    have hcellSeg : ∀ (off k : Nat), off ≤ 16 → k < 8 →
        ¬ OutsideSegments (bSegs input) (W.2.1 + UInt64.ofNat off + UInt64.ofNat k) := by
      intro off k hoff hk
      have hto : (W.2.1 + UInt64.ofNat off + UInt64.ofNat k).toNat =
          bump.toNat + 24 * (bs.length - (i + 1)) + off + k := by
        rw [hWaddr, UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
          UInt64.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      exact b_inRegion_of_bounds (by omega) (by omega)
    have hA : (SB.at_ .r8).eval c3 = W.2.1 := by
      rw [b_eval_at c3 .r8 (by decide)]; simp [hr8]
    have e5 := b_safe_store64 ce (b := 30) (j := 3) (by decide) (a := SB.at_ .r8) (r := .r10)
      (by rw [BBk.block_loopBody]; rfl) c3 f2
      (fun k hk => by rw [hA]; simpa using hcellSeg 0 k (by decide) hk)
    let mA := c3.memory.write .w64 ((SB.at_ .r8).eval c3) (c3.readReg .r10)
    let c4 : Core := { c3 with memory := mA }
    have hB : (SB.at_ .r8 8).eval c4 = W.2.1 + UInt64.ofNat 8 := by
      rw [b_eval_at c4 .r8 (by decide)]; exact congrArg (· + _) hr8
    have e6 := b_safe_store64 ce (b := 30) (j := 4) (by decide) (a := SB.at_ .r8 8) (r := .rax)
      (by rw [BBk.block_loopBody]; rfl) c4 f2
      (fun k hk => by rw [hB]; exact hcellSeg 8 k (by decide) hk)
    let mB := c4.memory.write .w64 ((SB.at_ .r8 8).eval c4) (c4.readReg .rax)
    let c5 : Core := { c4 with memory := mB }
    have hC : (SB.at_ .r8 16).eval c5 = W.2.1 + UInt64.ofNat 16 := by
      rw [b_eval_at c5 .r8 (by decide)]; exact congrArg (· + _) hr8
    have e7 := b_safe_store64 ce (b := 30) (j := 5) (by decide) (a := SB.at_ .r8 16) (r := .rdx)
      (by rw [BBk.block_loopBody]; rfl) c5 f2
      (fun k hk => by rw [hC]; exact hcellSeg 16 k (by decide) hk)
    let mC := c5.memory.write .w64 ((SB.at_ .r8 16).eval c5) (c5.readReg .rdx)
    let c6 : Core := { c5 with memory := mC }
    have e8 := b_safe_jump ce (b := 30) (j := 6) (by decide) (by rw [BBk.block_loopBody]; rfl)
      (by rw [BBk.block_loopBody]) c6 f2
    have e9 := b_safe_movR ce (b := 31) (j := 0) (by decide) (d := .rdx) (s := .r8)
      (by rw [BBk.block_loopNext]; rfl) c6 f2
    let c7 := c6.setReg .rdx (c6.readReg .r8)
    obtain ⟨f3, e10⟩ := b_safe_alu ce (b := 31) (j := 1) (by decide) (op := .add) (w := .w64) (r := .r8)
      (src := .imm (UInt32.ofNat 24)) (by rw [BBk.block_loopNext]; rfl) c7 f2
    let c8 := c7.writeReg .w64 .r8 (AluOp.add.eval (c7.readReg .r8) ((AluSource.imm (UInt32.ofNat 24)).eval c7))
    have e11 := b_safe_jump ce (b := 31) (j := 2) (by decide) (by rw [BBk.block_loopNext]; rfl)
      (by rw [BBk.block_loopNext]) c8 f3
    have htake : bs.reverse.take (bs.length - i) = bs.reverse.take (bs.length - (i + 1)) ++ [bs[i]!] := by
      rw [show bs.length - i = bs.length - (i + 1) + 1 by omega, List.take_add_one,
        List.getElem?_reverse (by omega), show bs.length - 1 - (bs.length - (i + 1)) = i by omega,
        List.getElem?_eq_getElem (by omega), getElem!_pos bs i (by omega)]
      rfl
    have hsnoc := writeCells_snoc (bs.reverse.take (bs.length - (i + 1))) m₀ bump nilWord bs[i]!
    have hmemC : mC.bytes = cellBytes W.1 W.2.1 W.2.2 bs[i]! := by
      show (((c3.memory.write .w64 ((SB.at_ .r8).eval c3) (c3.readReg .r10)).write .w64
        ((SB.at_ .r8 8).eval c4) (c4.readReg .rax)).write .w64 ((SB.at_ .r8 16).eval c5) (c5.readReg .rdx)).bytes = _
      rw [hA, hB, hC, show c3.readReg .r10 = consHeader from hr10,
        show c4.readReg .rax = byteWord bs[i]! from rfl, show c5.readReg .rdx = W.2.2 from hrdx3]
      unfold cellBytes
      exact write3_bytes (hat.mem) _ _ _ _ _ _
    have hat' : LoopAt input m₀ bump bs c₀ c8 i := by
      refine ⟨rfl, ?_, ?_, ?_, hat.r10, hat.r12, ?_⟩
      · show mC.bytes = _; rw [htake, hsnoc]; exact hmemC
      · show c7.readReg .r8 + signExtend32 (UInt32.ofNat 24) = _
        rw [htake, hsnoc, show signExtend32 (UInt32.ofNat 24) = 24 by decide]
        exact congrArg (· + 24) hr8
      · show c6.readReg .r8 = _; rw [htake, hsnoc]; exact hr8
      · intro r h1 h2 h3 h4
        rw [← hat.kept r h1 h2 h3 h4]
        cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
          exact absurd rfl h4 | rfl
    obtain ⟨m', c', fl', hrest, hat''⟩ := b_safe_build_loop hctx hbLo hbHi i (by omega) (fl := f3) hat'
    have hstep := e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ (e7 ⟫ (e8 ⟫ (e9 ⟫ (e10 ⟫ e11)))))))))
    exact ⟨_, c', fl', hstep ⟫ hrest, hat''⟩

private theorem b_safe_build {D : Driver} (hDreg : D.region = UInt64.ofNat input.layout.regionStart)
    (hDsize : D.size = UInt64.ofNat (heap input.layout))
    {bs : List UInt8} (hlen : bs.length < inputCap input.layout)
    {c : Core} {fl : ByteEval.Flags}
    (hr12 : c.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : c.readReg .r15 = UInt64.ofNat bs.length)
    (hbuf : ∀ k < bs.length, c.memory.bytes (UInt64.ofNat (inputBase input.layout + k)) = bs[k]!) :
    (layList D c.memory.bytes bs = none →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags), SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 23 0, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 40 0, fl'⟩) ∧
    (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
      ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags), SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 23 0, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 10 0, fl'⟩ ∧
        c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
        ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r) := by
  have hL := byteLayout_numbers ce
  have hn := byteInput_numbers input.layout hL.2.2.2.2.2.2.2.2.1
  have hd : dataBase = 268435456 := rfl
  have hR : input.layout.regionStart + input.layout.region ≤ 2 ^ 47 := by omega
  have hRn : D.region.toNat = input.layout.regionStart := by rw [hDreg, toNat_small (by omega)]
  have hHn : D.size.toNat = heap input.layout := by rw [hDsize, toNat_small (by omega)]
  -- block 23: ld r8, [r14+24]; ld r9, [r14+32]; mov rax, r8; and rax, 7
  have e0 := b_safe_load64 ce (b := 23) (j := 0) (by decide) (r := .r8) (a := SB.at_ .r14 24)
    (by rw [BBk.block_build0]; rfl) c fl
    (fun k hk => by rw [b_eval_at c .r14 (by decide), hr14]; exact b_regionOff_notHeader ce (by omega))
  let vB := c.memory.read64 ((SB.at_ .r14 24).eval c)
  have hvB' : vB = c.memory.read64 (D.region + 24) := by
    show c.memory.read64 ((SB.at_ .r14 24).eval c) = _
    rw [b_eval_at c .r14 (by decide), hr14, hDreg]; rfl
  let c1 := c.setReg .r8 vB
  have e1 := b_safe_load64 ce (b := 23) (j := 1) (by decide) (r := .r9) (a := SB.at_ .r14 32)
    (by rw [BBk.block_build0]; rfl) c1 fl
    (fun k hk => by
      rw [b_eval_at c1 .r14 (by decide), show c1.readReg .r14 = c.readReg .r14 from rfl, hr14]
      exact b_regionOff_notHeader ce (by omega))
  let vL := c1.memory.read64 ((SB.at_ .r14 32).eval c1)
  have hvL' : vL = c.memory.read64 (D.region + 32) := by
    show c.memory.read64 ((SB.at_ .r14 32).eval c1) = _
    rw [b_eval_at c1 .r14 (by decide), show c1.readReg .r14 = c.readReg .r14 from rfl, hr14, hDreg]; rfl
  let c2 := c1.setReg .r9 vL
  have e2 := b_safe_movR ce (b := 23) (j := 2) (by decide) (d := .rax) (s := .r8)
    (by rw [BBk.block_build0]; rfl) c2 fl
  let c3 := c2.setReg .rax vB
  obtain ⟨f4, e3⟩ := b_safe_alu ce (b := 23) (j := 3) (by decide) (op := .and) (w := .w64) (r := .rax)
    (src := .imm (UInt32.ofNat 7)) (by rw [BBk.block_build0]; rfl) c3 fl
  let c4 := c3.setReg .rax (vB &&& 7)
  have hc4 : c3.writeReg .w64 .rax (AluOp.and.eval (c3.readReg .rax) ((AluSource.imm (UInt32.ofNat 7)).eval c3)) = c4 := by
    show c3.setReg .rax (c2.readReg .r8 &&& signExtend32 (UInt32.ofNat 7)) = _
    rw [show signExtend32 (UInt32.ofNat 7) = 7 by decide]; rfl
  rw [hc4] at e3
  have hrun4 := e0 ⟫ (e1 ⟫ (e2 ⟫ e3))
  let cond := vB.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ vB.toNat ∧
    vL.toNat ≤ input.layout.regionStart + heap input.layout ∧ vB.toNat ≤ vL.toNat ∧
    24 * bs.length ≤ vL.toNat - vB.toNat
  have hmem : ∀ a, (⟨c.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 a = c.memory.read64 a := fun _ => rfl
  have hlayN : ¬ cond → layList D c.memory.bytes bs = none := by
    intro hc; dsimp only [cond] at hc; unfold layList; simp only [hmem, ← hvB', ← hvL', hRn, hHn]
    split
    · exact absurd ‹_› hc
    · rfl
  have hlayS : cond → layList D c.memory.bytes bs =
      some (((⟨(writeCells c.memory.bytes vB nilWord bs.reverse).1, fun _ => true, fun _ => true⟩ : Memory).write
        .w64 (D.region + 24) (writeCells c.memory.bytes vB nilWord bs.reverse).2.1).bytes,
        (writeCells c.memory.bytes vB nilWord bs.reverse).2.2) := by
    intro hc; dsimp only [cond] at hc; unfold layList; simp only [hmem, ← hvB', ← hvL', hRn, hHn]
    split
    · rfl
    · exact absurd hc ‹_›
  have toHeap : ∀ {k : Nat} {c' : Core} {fl' : ByteEval.Flags},
      SafeByteRun ce.bytes (bSegs input) k ⟨c, baddr ce 23 0, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 40 0, fl'⟩ →
      ¬ cond → _ := fun hr hc =>
    (⟨fun _ => ⟨_, _, _, hr⟩, fun _ _ hs => absurd (hs.symm.trans (hlayN hc)) (by simp)⟩ :
      (layList D c.memory.bytes bs = none →
        ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags), SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 23 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 40 0, fl'⟩) ∧
      (∀ bytes' w, layList D c.memory.bytes bs = some (bytes', w) →
        ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags), SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 23 0, fl⟩
          ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 10 0, fl'⟩ ∧
          c'.memory.bytes = bytes' ∧ c'.readReg .rdx = w ∧
          ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → c'.readReg r = c.readReg r))
  -- check 1
  by_cases h1 : vB.toNat % 8 = 0
  case neg =>
    obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 23) (j := 4) (by decide) (by rw [BBk.block_build0]; rfl)
      (by rw [BBk.block_build0]) c4 f4 (taken := true) (by
        rw [bholds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
        simp only [bne_iff_ne, ne_eq]
        intro h; apply h1; rw [← b_and7_toNat, h]; rfl)
    exact toHeap (hrun4 ⟫ e5) (fun hc => h1 hc.1)
  obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 23) (j := 4) (by decide) (by rw [BBk.block_build0]; rfl)
    (by rw [BBk.block_build0]) c4 f4 (taken := false) (by
      rw [bholds_ne, show c4.readReg .rax = vB &&& 7 from rfl, show signExtend32 (UInt32.ofNat 0) = 0 by decide]
      simp only [bne_eq_false_iff_eq]
      apply UInt64.toNat_inj.mp; rw [b_and7_toNat, h1]; rfl)
  -- check 2 (block 24)
  have e6 := b_safe_lea ce (b := 24) (j := 0) (by decide) (r := .rax) (a := SB.at_ .r14 640)
    (by rw [BBk.block_build1]; rfl) c4 f5
  have h640 : (SB.at_ .r14 640).eval c4 = UInt64.ofNat (input.layout.regionStart + 640) := by
    rw [b_eval_at c4 .r14 (by decide), show c4.readReg .r14 = c.readReg .r14 from rfl, hr14, ← UInt64.ofNat_add]
  rw [h640] at e6
  let c6 := c4.setReg .rax (UInt64.ofNat (input.layout.regionStart + 640))
  have hrun6 := hrun4 ⟫ (e5 ⟫ e6)
  by_cases h2 : input.layout.regionStart + 640 ≤ vB.toNat
  case neg =>
    obtain ⟨f7, e7⟩ := b_safe_cmpR ce (b := 24) (j := 1) (by decide) (by rw [BBk.block_build1]; rfl)
      (by rw [BBk.block_build1]) c6 f5 (taken := true) (by
        rw [b_holds_unsignedLt, show c6.readReg .r8 = vB from rfl,
          show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (hrun6 ⟫ e7) (fun hc => h2 hc.2.1)
  obtain ⟨f7, e7⟩ := b_safe_cmpR ce (b := 24) (j := 1) (by decide) (by rw [BBk.block_build1]; rfl)
    (by rw [BBk.block_build1]) c6 f5 (taken := false) (by
      rw [b_holds_unsignedLt, show c6.readReg .r8 = vB from rfl,
        show c6.readReg .rax = UInt64.ofNat (input.layout.regionStart + 640) from rfl, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  -- check 3 (block 25)
  have e8 := b_safe_movI ce (b := 25) (j := 0) (by decide) (r := .rax) (v := heapEnd input.layout)
    (by rw [BBk.block_build2]; rfl) c6 f7
  let c8 := c6.setReg .rax (UInt64.ofNat (heapEnd input.layout))
  have hrun8 := hrun6 ⟫ (e7 ⟫ e8)
  have hhe : heapEnd input.layout = input.layout.regionStart + heap input.layout := by
    rw [hn.2.2.2.2.2, hn.2.2.2.2.1]
  by_cases h3 : vL.toNat ≤ input.layout.regionStart + heap input.layout
  case neg =>
    obtain ⟨f9, e9⟩ := b_safe_cmpR ce (b := 25) (j := 1) (by decide) (by rw [BBk.block_build2]; rfl)
      (by rw [BBk.block_build2]) c8 f7 (taken := true) (by
        rw [bholds_unsignedGt, show c8.readReg .r9 = vL from rfl,
          show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl, toNat_small (by omega), hhe]
        exact decide_eq_true (by omega))
    exact toHeap (hrun8 ⟫ e9) (fun hc => h3 hc.2.2.1)
  obtain ⟨f9, e9⟩ := b_safe_cmpR ce (b := 25) (j := 1) (by decide) (by rw [BBk.block_build2]; rfl)
    (by rw [BBk.block_build2]) c8 f7 (taken := false) (by
      rw [bholds_unsignedGt, show c8.readReg .r9 = vL from rfl,
        show c8.readReg .rax = UInt64.ofNat (heapEnd input.layout) from rfl, toNat_small (by omega), hhe]
      exact decide_eq_false (by omega))
  -- check 4 (block 26)
  by_cases h4 : vB.toNat ≤ vL.toNat
  case neg =>
    obtain ⟨f10, e10⟩ := b_safe_cmpR ce (b := 26) (j := 0) (by decide) (by rw [BBk.block_build3]; rfl)
      (by rw [BBk.block_build3]) c8 f9 (taken := true) (by
        rw [bholds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
        exact decide_eq_true (by omega))
    exact toHeap (hrun8 ⟫ (e9 ⟫ e10)) (fun hc => h4 hc.2.2.2.1)
  obtain ⟨f10, e10⟩ := b_safe_cmpR ce (b := 26) (j := 0) (by decide) (by rw [BBk.block_build3]; rfl)
    (by rw [BBk.block_build3]) c8 f9 (taken := false) (by
      rw [bholds_unsignedGt, show c8.readReg .r8 = vB from rfl, show c8.readReg .r9 = vL from rfl]
      exact decide_eq_false (by omega))
  -- check 5 (block 27)
  have e11 := b_safe_movR ce (b := 27) (j := 0) (by decide) (d := .rax) (s := .r9)
    (by rw [BBk.block_build4]; rfl) c8 f10
  let c11 := c8.setReg .rax vL
  obtain ⟨f12, e12⟩ := b_safe_alu ce (b := 27) (j := 1) (by decide) (op := .sub) (w := .w64) (r := .rax)
    (src := .reg .r8) (by rw [BBk.block_build4]; rfl) c11 f10
  let c12 := c11.setReg .rax (vL - vB)
  rw [show c11.writeReg .w64 .rax (AluOp.sub.eval (c11.readReg .rax) ((AluSource.reg .r8).eval c11)) = c12
    from rfl] at e12
  have e13 := b_safe_lea ce (b := 27) (j := 2) (by decide) (r := .rcx) (a := atIdx .r15 0 .r15 .two)
    (by rw [BBk.block_build4]; rfl) c12 f12
  have h3n : (atIdx .r15 0 .r15 .two).eval c12 = UInt64.ofNat (3 * bs.length) := by
    have h15 : c12.readReg .r15 = UInt64.ofNat bs.length := hr15
    simp only [MemAddr.eval, h15, IndexReg.gpr, Scale.word]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero, show (2 : Word) = UInt64.ofNat 2 from rfl,
      ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    congr 1; omega
  rw [h3n] at e13
  let c13 := c12.setReg .rcx (UInt64.ofNat (3 * bs.length))
  obtain ⟨f14, e14⟩ := b_safe_alu ce (b := 27) (j := 3) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c13 f12
  have hdbl : ∀ (k : Nat), k < 2 ^ 63 → UInt64.ofNat k + UInt64.ofNat k = UInt64.ofNat (2 * k) := by
    intro k hk; rw [← UInt64.ofNat_add]; congr 1; omega
  let c14 := c13.setReg .rcx (UInt64.ofNat (6 * bs.length))
  rw [show c13.writeReg .w64 .rcx (AluOp.add.eval (c13.readReg .rcx) ((AluSource.reg .rcx).eval c13)) = c14 by
    show c13.setReg .rcx (UInt64.ofNat (3 * bs.length) + UInt64.ofNat (3 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e14
  obtain ⟨f15, e15⟩ := b_safe_alu ce (b := 27) (j := 4) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c14 f14
  let c15 := c14.setReg .rcx (UInt64.ofNat (12 * bs.length))
  rw [show c14.writeReg .w64 .rcx (AluOp.add.eval (c14.readReg .rcx) ((AluSource.reg .rcx).eval c14)) = c15 by
    show c14.setReg .rcx (UInt64.ofNat (6 * bs.length) + UInt64.ofNat (6 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e15
  obtain ⟨f16, e16⟩ := b_safe_alu ce (b := 27) (j := 5) (by decide) (op := .add) (w := .w64) (r := .rcx)
    (src := .reg .rcx) (by rw [BBk.block_build4]; rfl) c15 f15
  let c16 := c15.setReg .rcx (UInt64.ofNat (24 * bs.length))
  rw [show c15.writeReg .w64 .rcx (AluOp.add.eval (c15.readReg .rcx) ((AluSource.reg .rcx).eval c15)) = c16 by
    show c15.setReg .rcx (UInt64.ofNat (12 * bs.length) + UInt64.ofNat (12 * bs.length)) = _
    rw [hdbl _ (by omega)]; congr 2; omega] at e16
  have hrun16 := hrun8 ⟫ (e9 ⟫ (e10 ⟫ (e11 ⟫ (e12 ⟫ (e13 ⟫ (e14 ⟫ (e15 ⟫ e16)))))))
  have hroom : (vL - vB).toNat = vL.toNat - vB.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h4)
  by_cases h5 : 24 * bs.length ≤ vL.toNat - vB.toNat
  case neg =>
    obtain ⟨f17, e17⟩ := b_safe_cmpR ce (b := 27) (j := 6) (by decide) (by rw [BBk.block_build4]; rfl)
      (by rw [BBk.block_build4]) c16 f16 (taken := true) (by
        rw [bholds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
          show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
        exact decide_eq_true (by omega))
    exact toHeap (hrun16 ⟫ e17) (fun hc => h5 hc.2.2.2.2)
  obtain ⟨f17, e17⟩ := b_safe_cmpR ce (b := 27) (j := 6) (by decide) (by rw [BBk.block_build4]; rfl)
    (by rw [BBk.block_build4]) c16 f16 (taken := false) (by
      rw [bholds_unsignedGt, show c16.readReg .rcx = UInt64.ofNat (24 * bs.length) from rfl,
        show c16.readReg .rax = vL - vB from rfl, hroom, toNat_small (by omega)]
      exact decide_eq_false (by omega))
  have hc : cond := ⟨h1, h2, h3, h4, h5⟩
  refine ⟨fun hN => absurd ((hlayS hc).symm.trans hN) (by simp), fun bytes' w hS => ?_⟩
  rw [hlayS hc] at hS
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hS)
  -- build5 (block 28)
  have e18 := b_safe_movI ce (b := 28) (j := 0) (by decide) (r := .rdx) (v := 1)
    (by rw [BBk.block_build5]; rfl) c16 f17
  let c18 := c16.setReg .rdx (UInt64.ofNat 1)
  have e19 := b_safe_movR ce (b := 28) (j := 1) (by decide) (d := .rcx) (s := .r15)
    (by rw [BBk.block_build5]; rfl) c18 f17
  let c19 := c18.setReg .rcx (c18.readReg .r15)
  have e20 := b_safe_movW ce (b := 28) (j := 2) (by decide) (r := .r10) (v := consHeader)
    (by rw [BBk.block_build5]; rfl) c19 f17
  let c20 := c19.setReg .r10 consHeader
  have e21 := b_safe_jump ce (b := 28) (j := 3) (by decide) (by rw [BBk.block_build5]; rfl)
    (by rw [BBk.block_build5]) c20 f17
  have hrun21 := hrun16 ⟫ (e17 ⟫ (e18 ⟫ (e19 ⟫ (e20 ⟫ e21))))
  have hctx : LoopCtx input c.memory.bytes vB bs :=
    ⟨hbuf, by have := hn.2.2.2.2.1; omega, by omega⟩
  have hat0 : LoopAt input c.memory.bytes vB bs c20 c20 bs.length := by
    refine ⟨hr15, ?_, ?_, ?_, rfl, hr12, fun _ _ _ _ _ => rfl⟩ <;> (rw [Nat.sub_self, List.take_zero]; rfl)
  obtain ⟨mL, c', fl', hr', hat'⟩ := b_safe_build_loop ce hctx h2 (by omega) bs.length (Nat.le_refl _) (fl := f17) hat0
  have hfull : bs.reverse.take (bs.length - 0) = bs.reverse :=
    List.take_of_length_le (by rw [List.length_reverse]; omega)
  have h14' : c'.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
    rw [hat'.kept .r14 (by decide) (by decide) (by decide) (by decide)]; exact hr14
  -- done (block 32)
  have e22 := b_safe_store64 ce (b := 32) (j := 0) (by decide) (a := SB.at_ .r14 24) (r := .r8)
    (by rw [BBk.block_done]; rfl) c' fl'
    (fun k hk => by rw [b_eval_at c' .r14 (by decide), h14']; exact b_regionOff_inRegion ce (by omega))
  let mD := c'.memory.write .w64 ((SB.at_ .r14 24).eval c') (c'.readReg .r8)
  let cD : Core := { c' with memory := mD }
  have e23 := b_safe_jump ce (b := 32) (j := 1) (by decide) (by rw [BBk.block_done]; rfl)
    (by rw [BBk.block_done]) cD fl'
  refine ⟨_, cD, fl', hrun21 ⟫ (hr' ⟫ (e22 ⟫ e23)), ?_, ?_, ?_⟩
  · show mD.bytes = _
    show (c'.memory.write .w64 ((SB.at_ .r14 24).eval c') (c'.readReg .r8)).bytes = _
    rw [b_eval_at c' .r14 (by decide), h14', hat'.r8, hfull, ← hDreg,
      show (UInt64.ofNat 24 : Word) = 24 from rfl]
    exact write_bytes_congr (by rw [hat'.mem, hfull]) _ _ _
  · show c'.readReg .rdx = _; rw [hat'.rdx, hfull]
  · intro r h1 h2 h3 h4 h5 h6
    show c'.readReg r = _
    rw [hat'.kept r h1 h2 h3 h4]
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 |
      exact absurd rfl h5 | exact absurd rfl h6 | rfl

/-! ## Section 5: Safe Simulation of `callInit`, `callRoot`, `confine`, `read_loop`, and Master `Kept` -/

private theorem b_safe_back_fail {b j next : Nat}
    (hb : b = 8 ∧ j = 10 ∧ next = 9 ∨ b = 10 ∧ j = 11 ∧ next = 11)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {s : ByteEval.State} {status : Nat} (hst : status ≠ 0) (hstLt : status < 2 ^ 64)
    (hrip : s.rip = baddr ce b j)
    (hsp : s.core.readReg .rsp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hax : s.core.readReg .rax = UInt64.ofNat status)
    {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv s s_img) (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) s s_img t_img σ := by
  have hcEq : Condition.holds .ne .w64 (s.core.readReg .rsp) (s.core.readReg .r13) = false := by
    rw [hsp, hr13]; simp [Condition.holds]
  have haxNe : (s.core.readReg .rax != 0) = true := by
    rw [hax]
    have : UInt64.ofNat status ≠ 0 := fun h => hst (by
      have := congrArg UInt64.toNat h; rwa [toNat_small hstLt] at this)
    simpa using this
  have hs : s = ⟨s.core, baddr ce b j, s.flags⟩ := by rw [← hrip]
  rw [hs] at heq ⊢
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨f1, e1⟩ := b_safe_cmpR ce (b := 8) (j := 10) (by decide) (by rw [BBk.block_callInit]; rfl)
      (by rw [BBk.block_callInit]) s.core s.flags hcEq
    have e2 := b_safe_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [BBk.block_initBack]; rfl) s.core f1
    obtain ⟨f3, e3⟩ := b_safe_ifNz ce (b := 9) (j := 1) (by decide) (by rw [BBk.block_initBack]; rfl)
      (by rw [BBk.block_initBack]) (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    have hres : SafeRunResult ce.bytes img (bSegs input) ⟨s.core, baddr ce 8 10, s.flags⟩ s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (b_safe_fail ce hag heq1 hr1)
    exact hres.elim id False.elim
  · obtain ⟨f1, e1⟩ := b_safe_cmpR ce (b := 10) (j := 11) (by decide) (by rw [BBk.block_callRoot]; rfl)
      (by rw [BBk.block_callRoot]) s.core s.flags hcEq
    have e2 := b_safe_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [BBk.block_rootBack]; rfl) s.core f1
    obtain ⟨f3, e3⟩ := b_safe_ifNz ce (b := 11) (j := 1) (by decide) (by rw [BBk.block_rootBack]; rfl)
      (by rw [BBk.block_rootBack]) (s.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)) f1
      (by change (s.core.readReg .rax != 0) = true; exact haxNe)
    have hres : SafeRunResult ce.bytes img (bSegs input) ⟨s.core, baddr ce 10 11, s.flags⟩ s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (b_safe_fail ce hag heq1 hr1)
    exact hres.elim id False.elim

private theorem b_safe_root_setup {s₀ : ByteEval.State}
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    {w : Word} {bytes' : Word → UInt8}
    {c : Core} {fl : ByteEval.Flags}
    (hmem : c.memory.bytes = bytes') (hrdx : c.readReg .rdx = w)
    (hsaved : ∀ g ∈ SysV.calleeSaved, c.readReg g = s₀.core.registers g) :
    ∃ (m : Nat) (sCall : ByteEval.State),
      SafeByteRun ce.bytes (bSegs input) m ⟨c, baddr ce 10 0, fl⟩ sCall ∧
      sCall.rip = baddr ce 10 10 ∧
      sCall.flags = fl ∧
      sCall.core.memory.bytes = bytes' ∧
      64 ≤ (sCall.rip - fetchBase).toNat ∧
      (∃ off, ELF.symbol? input.object input.root = some off ∧
        CallsTo ce.bytes sCall (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).base + UInt64.ofNat off)) ∧
      ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).ret = sCall.rip + 5 ∧
      (∀ g, g ≠ .rsp → sCall.core.readReg g =
        (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).core [w] bytes').readReg g) ∧
      sCall.core.readReg .rsp = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).sp + 8 ∧
      sCall.core.xmms = c.xmms := by
  have hc14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (hsaved .r14 (by simp [SysV.calleeSaved])).trans hr14
  have hc13 : c.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved .r13 (by simp [SysV.calleeSaved])).trans hr13
  have e0 := b_safe_movR ce (b := 10) (j := 0) (by decide) (d := .rdi) (s := .r14) (by rw [BBk.block_callRoot]; rfl) c fl
  let k0 := c.setReg .rdi (c.readReg .r14)
  have e1 := b_safe_movR ce (b := 10) (j := 1) (by decide) (d := .rsi) (s := .rdx) (by rw [BBk.block_callRoot]; rfl) k0 fl
  let k1 := k0.setReg .rsi (k0.readReg .rdx)
  have e2 := b_safe_movI ce (b := 10) (j := 2) (by decide) (r := .rdx) (v := 0) (by rw [BBk.block_callRoot]; rfl) k1 fl
  let k2 := k1.setReg .rdx 0
  have e3 := b_safe_movI ce (b := 10) (j := 3) (by decide) (r := .rcx) (v := 0) (by rw [BBk.block_callRoot]; rfl) k2 fl
  let k3 := k2.setReg .rcx 0
  have e4 := b_safe_movI ce (b := 10) (j := 4) (by decide) (r := .r8) (v := 0) (by rw [BBk.block_callRoot]; rfl) k3 fl
  let k4 := k3.setReg .r8 0
  have e5 := b_safe_movI ce (b := 10) (j := 5) (by decide) (r := .r9) (v := 0) (by rw [BBk.block_callRoot]; rfl) k4 fl
  let k5 := k4.setReg .r9 0
  have e6 := b_safe_movI ce (b := 10) (j := 6) (by decide) (r := .r10) (v := 0) (by rw [BBk.block_callRoot]; rfl) k5 fl
  let k6 := k5.setReg .r10 0
  have e7 := b_safe_movI ce (b := 10) (j := 7) (by decide) (r := .r11) (v := 0) (by rw [BBk.block_callRoot]; rfl) k6 fl
  let k7 := k6.setReg .r11 0
  have e8 := b_safe_movI ce (b := 10) (j := 8) (by decide) (r := .rax) (v := 0) (by rw [BBk.block_callRoot]; rfl) k7 fl
  let k8 := k7.setReg .rax 0
  have e9 := b_safe_movR ce (b := 10) (j := 9) (by decide) (d := .rsp) (s := .r13) (by rw [BBk.block_callRoot]; rfl) k8 fl
  let k9 := k8.setReg .rsp (k8.readReg .r13)
  have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ (e7 ⟫ (e8 ⟫ e9))))))))
  let sCall : ByteEval.State := ⟨k9.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 10 10, fl⟩
  obtain ⟨off, hoff, hcalls⟩ := bcallsTo ce (b := 10) (j := 10) (by decide)
    (by rw [BBk.block_callRoot]; rfl) (s := sCall) rfl
  have hcalls' : ∃ off, ELF.symbol? input.object input.root = some off ∧
      CallsTo ce.bytes sCall (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).base + UInt64.ofNat off) := by
    refine ⟨off, hoff, ?_⟩
    simp only [byteInitDriver, ce.initDriver_eq, Driver.withSite]; exact hcalls
  have h64Call : 64 ≤ (sCall.rip - fetchBase).toNat := by
    have hlt : byteAddr ce 10 10 < fileBase + ce.bytes.size := by
      have hterm := byteAddr_term_in ce (b := 10) (by decide)
      unfold byteAddr at hterm ⊢
      have hsz10 : (blockAt ce.P.prog 10).instructions.size = 11 := by
        rw [ce.blockEq (by decide) (by decide), BBk.block_callRoot]; rfl
      have hsucc := instrOffset_succ (blk := blockAt ce.P.prog 10) (j := 10)
        (i := .callExport input.root) (by rw [ce.blockEq (by decide) (by decide), BBk.block_callRoot]; rfl)
      rw [hsz10] at hterm; rw [show (10 + 1 : Nat) = 11 from rfl] at hsucc; omega
    exact b_addr_ge64 ce hlt
  have hret10 : ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).ret = sCall.rip + 5 := by
    simp only [Driver.withSite, byteRootSite, ce.rootSite_eq]
    exact (next_addr (p := ce.P.prog) (origin := ce.P.origin) (b := 10)
      (j := 10) (i := .callExport input.root) (by rw [ce.blockEq (by decide) (by decide), BBk.block_callRoot]; rfl)).symm
  have hrbx := hsaved .rbx (by simp [SysV.calleeSaved])
  have hrbp' := hsaved .rbp (by simp [SysV.calleeSaved])
  have hr12' := hsaved .r12 (by simp [SysV.calleeSaved])
  have hr13' := hsaved .r13 (by simp [SysV.calleeSaved])
  have hr14' := hsaved .r14 (by simp [SysV.calleeSaved])
  have hr15' := hsaved .r15 (by simp [SysV.calleeSaved])
  have hregs10 : ∀ g, g ≠ .rsp → sCall.core.readReg g =
      (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).core [w] bytes').readReg g := by
    intro g hg
    simp only [byteInitDriver, byteRootSite, ce.initDriver_eq, ce.rootSite_eq]
    cases g with
    | rsp => exact absurd rfl hg
    | rdi =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs, bytesDriverAt, Layout.driverAt]
      exact hc14
    | rsi =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs, List.getD]
      exact hrdx
    | rdx =>
      simp [sCall, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | rcx =>
      simp [sCall, k9, k8, k7, k6, k5, k4, k3, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | r8 =>
      simp [sCall, k9, k8, k7, k6, k5, k4, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | r9 =>
      simp [sCall, k9, k8, k7, k6, k5, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | r10 =>
      simp [sCall, k9, k8, k7, k6, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | r11 =>
      simp [sCall, k9, k8, k7, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | rax =>
      simp [sCall, k9, k8, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
    | rbx =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hrbx
    | rbp =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hrbp'
    | r12 =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hr12'
    | r13 =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hr13'
    | r14 =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hr14'
    | r15 =>
      simp only [sCall, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0, Core.withPerms, Core.readReg, Core.setReg,
        Registers.set, Driver.withSite, Driver.core, Driver.regs]
      exact hr15'
  have hrsp10 : sCall.core.readReg .rsp = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).sp + 8 := by
    have hsp : sCall.core.readReg .rsp = c.readReg .r13 := rfl
    rw [hsp, hc13]; exact (byte_sp_add8 ce s₀).symm
  exact ⟨_, sCall, hpre, rfl, rfl, hmem, h64Call, hcalls', hret10, hregs10, hrsp10, rfl⟩

private theorem b_safe_root_ok {img : ByteArray} (hag : ExecAgree ce.bytes img)
    (hRes : CtxResultHook ce img)
    {s' : ByteEval.State} {k : Nat} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrip : s'.rip = baddr ce 10 11)
    (hsp : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hrbp : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrax : s'.core.readReg .rax = 0)
    (heq : HeaderEquiv s' s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) s' s_img t_img σ := by
  have hc10 : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
    rw [hsp, hr13]; simp [Condition.holds]
  obtain ⟨f10, e10⟩ := b_safe_cmpR ce (b := 10) (j := 11) (by decide) (by rw [BBk.block_callRoot]; rfl)
    (by rw [BBk.block_callRoot]) s'.core s'.flags hc10
  have e10' : SafeByteRun ce.bytes (bSegs input) 3 s'
      ⟨s'.core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 11 0, f10⟩ := by
    rw [show s' = ⟨s'.core, baddr ce 10 11, s'.flags⟩ from by rw [← hrip]]; exact e10
  have e11 := b_safe_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [BBk.block_rootBack]; rfl) s'.core f10
  let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c11.readReg .rax != 0) = false := by
    change (s'.core.readReg .rax != 0) = false; rw [hrax]; rfl
  obtain ⟨f12, e12⟩ := b_safe_ifNz ce (b := 11) (j := 1) (by decide) (by rw [BBk.block_rootBack]; rfl)
    (by rw [BBk.block_rootBack]) c11 f10 hax0
  have hres : SafeRunResult ce.bytes img (bSegs input) s' s_img t_img σ ∨ False :=
    safeRun_through_bytes hag (e10' ⟫ (e11 ⟫ e12)) heq hr fun s2 heq2 _ _ hr2 =>
      .inl (hRes hrbp rfl heq2 hr2)
  exact hres.elim id False.elim

private theorem withSite_base (D : Driver) (s : Driver.Site) : (D.withSite s).base = D.base := rfl
private theorem withSite_sp (D : Driver) (s : Driver.Site) : (D.withSite s).sp = D.sp := rfl
private theorem withSite_ret (D : Driver) (s : Driver.Site) : (D.withSite s).ret = s.ret := rfl
private theorem withSite_other (D : Driver) (s : Driver.Site) : (D.withSite s).other = s.other := rfl
private theorem withSite_flags (D : Driver) (s : Driver.Site) : (D.withSite s).flags = s.flags := rfl

private theorem b_safe_root_call {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) (hRes : CtxResultHook ce img) {bs : List UInt8} {k : Nat}
    {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    {w : Word} {bytes' : Word → UInt8}
    (hcb : ∀ fl xmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) r bs k =
      (rootCallWords (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) r [w] bytes' k).map
        fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)).linked.observe r v'.1 v'.2)
    {c : Core} {fl : ByteEval.Flags}
    (hmem : c.memory.bytes = bytes') (hrdx : c.readReg .rdx = w)
    (hsaved : ∀ g ∈ SysV.calleeSaved, c.readReg g = s₀.core.registers g)
    {n : Nat} (hn : n ≤ k) {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨c, baddr ce 10 0, fl⟩ s_img)
    (hr : Cert.RunN img n s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨c, baddr ce 10 0, fl⟩ s_img t_img σ ∨
    objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck := by
  have hD1 := byteInitDriver_ok ce s₀
  have hD2 := byteRootDriver_ok ce s₀ fl c.xmms
  obtain ⟨text, htext, htw, hfit⟩ := byte_file_text ce
  obtain ⟨mPre, sCall, hpre, _, hflCall, hmemCall, h64Call, ⟨off, hoff, hcalls⟩, hret10, hregs10, hrsp10, hxCall⟩ :=
    b_safe_root_setup ce (fl := fl) hr13 hr14 hmem hrdx hsaved
  refine safeRun_through_bytes hag hpre heq hr fun s1 heq1 _ hle1 hr1 => ?_
  have hMapR : ∀ a, ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).mapped a = true → noHeaderR a = true :=
    fun a ha => (b_driver_mapped_safe ce s₀ (by rw [Driver.withSite_mapped] at ha; exact ha)).1
  have hMapW : ∀ a, ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).mapped a = true → inSegsW (bSegs input) a = true :=
    fun a ha => (b_driver_mapped_safe ce s₀ (by rw [Driver.withSite_mapped] at ha; exact ha)).2
  have hbase2 : ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).base =
      UInt64.ofNat (fileBase + ce.plan.placement.textOffset) := by
    rw [withSite_base, show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; rfl
  have hfl2 : sCall.flags = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).flags := by
    rw [withSite_flags, show byteRootSite ce = ce.rootSite from rfl, ce.rootSite_eq]; exact hflCall
  have hx2 : sCall.core.xmms = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).otherXmm := by
    show sCall.core.xmms = (ce.rootSite s₀ fl c.xmms).otherXmm
    rw [ce.rootSite_eq]; exact hxCall
  have hoffR : ELF.symbol? input.object r.symbol = some off := by rw [hrm.1]; exact hoff
  have hli := call_lifts_safe (segs := bSegs input) (b_offsets_ge64 ce).1 htext htw hfit
    hoffR hD2 hMapR hMapW hbase2 h64Call hcalls hret10 hregs10 hrsp10 hmemCall hfl2 hx2 k
  have hcallEq : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms)) r bs k =
      (ObjectEval.call input.object r.symbol ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).base
        (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).core [w] bytes')
        ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).flags k).map
        fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl c.xmms)).linked.observe r v'.1 v'.2 :=
    hcb fl c.xmms
  have hsavedR : ∀ {s' : ByteEval.State} {g : GPR}, g ∈ SysV.calleeSaved →
      s'.core.readReg g = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).other g →
      s'.core.readReg g = s₀.core.readReg g := by
    intro s' g hg h
    rw [withSite_other, show byteRootSite ce = ce.rootSite from rfl, ce.rootSite_eq] at h
    have hoth : (((s₀.core.registers.set .rax 0).set .r10 0).set .r11 0) g = s₀.core.registers g := by
      simp [SysV.calleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Registers.set]
    exact h.trans hoth
  have hripR : ∀ {s' : ByteEval.State},
      s'.rip = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).ret →
      s'.rip = baddr ce 10 11 := fun h => by
    rw [withSite_ret, show byteRootSite ce = ce.rootSite from rfl, ce.rootSite_eq] at h; exact h
  have hspR : ∀ {s' : ByteEval.State},
      s'.core.readReg .rsp = ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).sp + 8 →
      s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := fun h => by
    rw [withSite_sp] at h; exact h.trans (byte_sp_add8 ce s₀)
  cases hres : ObjectEval.call input.object r.symbol ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).base
      (((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).core [w] bytes')
      ((byteInitDriver ce s₀).withSite (byteRootSite ce s₀ fl c.xmms)).flags k with
  | timeout =>
    rw [hres] at hli
    obtain ⟨s', hr'⟩ := hli
    exact safeRun_through_bytes hag hr' heq1 hr1 fun _ _ _ hle' _ => by omega
  | stuck =>
    rw [hres] at hcallEq
    exact .inr ⟨byteInitDriver ce s₀, byteRootSite ce s₀ fl c.xmms, r, k, hroot0, hD1, hD2, hcallEq⟩
  | trap =>
    rw [hres] at hli
    obtain ⟨m', s', -, hr', hret⟩ := hli
    exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
      .inl (b_safe_back_fail ce (.inr ⟨rfl, rfl, rfl⟩) hag (status := 4) (by omega) (by omega)
        (hripR hret.rip) (hspR hret.rsp)
        ((hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13)
        hret.rax heq2 hr2)
  | resource f =>
    rw [hres] at hli
    obtain ⟨m', s', -, hr', hret⟩ := hli
    have hsp' := hspR hret.rsp
    have hr13' := (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13
    cases f with
    | heap =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inr ⟨rfl, rfl, rfl⟩) hag (status := 1) (by omega) (by omega)
          (hripR hret.rip) hsp' hr13' hret.rax heq2 hr2)
    | stack =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inr ⟨rfl, rfl, rfl⟩) hag (status := 2) (by omega) (by omega)
          (hripR hret.rip) hsp' hr13' hret.rax heq2 hr2)
    | natOverflow =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inr ⟨rfl, rfl, rfl⟩) hag (status := 3) (by omega) (by omega)
          (hripR hret.rip) hsp' hr13' hret.rax heq2 hr2)
  | ok v =>
    obtain ⟨w', mem'⟩ := v
    rw [hres] at hli
    obtain ⟨m', s', -, hr', hret, -, -⟩ := hli
    have hrbp' : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
      (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .rbp (by simp [SysV.calleeSaved]))).trans hrbp
    have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
      (hsavedR (by simp [SysV.calleeSaved]) (hret.saved .r13 (by simp [SysV.calleeSaved]))).trans hr13
    exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
      .inl (b_safe_root_ok ce hag hRes (hripR hret.rip) (hspR hret.rsp) hr13' hrbp' hret.rax heq2 hr2)

private theorem b_safe_after_init {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) (hRes : CtxResultHook ce img) {bs : List UInt8}
    (hlen : bs.length < inputCap input.layout) {k : Nat} {s₀ : ByteEval.State}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr12 : s₀.core.readReg .r12 = UInt64.ofNat (inputBase input.layout))
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hr15 : s₀.core.readReg .r15 = UInt64.ofNat bs.length)
    (hinitBytesEq : (byteInitDriver ce s₀).initBytes = s₀.core.memory.bytes)
    (hbuf0 : BufferHolds input s₀.core.memory bs)
    {mem0 : Word → UInt8}
    (hcb : ∀ fl xmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) r bs k =
      afterInit (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) (byteInitDriver ce s₀)
        r bs k mem0)
    {s₁ : ByteEval.State}
    (hret : Returned (byteInitDriver ce s₀) (byteInitDriver ce s₀).initBytes 0 s₁)
    (hbytes : s₁.core.memory.bytes = mem0)
    {n : Nat} (hn : n ≤ k) {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv s₁ s_img) (hr : Cert.RunN img n s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) s₁ s_img t_img σ ∨
    objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -⟩ := byteLayout_numbers ce
  obtain ⟨-, -, hB3, -, -, -, -⟩ := byteBuffer_numbers ce
  have hsaved1 : ∀ g ∈ SysV.calleeSaved, s₁.core.readReg g = s₀.core.registers g := fun g hg => by
    have h := hret.saved g hg; rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq] at h; exact h
  have hsp1 : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hret.rsp.trans (byte_sp_add8 ce s₀)
  have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved1 .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
    rw [hsp1, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := b_safe_cmpR ce (b := 8) (j := 10) (by decide) (by rw [BBk.block_callInit]; rfl)
    (by rw [BBk.block_callInit]) s₁.core s₁.flags hc8
  have hrip1 : s₁.rip = baddr ce 8 10 := by have h := hret.rip; rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq] at h; exact h
  have e1' : SafeByteRun ce.bytes (bSegs input) 3 s₁
      ⟨s₁.core.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 9 0, f1⟩ := by
    rw [show s₁ = ⟨s₁.core, baddr ce 8 10, s₁.flags⟩ from by rw [← hrip1]]; exact e1
  have e2 := b_safe_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [BBk.block_initBack]; rfl) s₁.core f1
  let c9 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hax0 : (c9.readReg .rax != 0) = false := by
    change (s₁.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
  obtain ⟨f2, e3⟩ := b_safe_ifNz ce (b := 9) (j := 1) (by decide) (by rw [BBk.block_initBack]; rfl)
    (by rw [BBk.block_initBack]) c9 f1 hax0
  have hpre := e1' ⟫ (e2 ⟫ e3)
  have hr12' : c9.readReg .r12 = UInt64.ofNat (inputBase input.layout) :=
    (show c9.readReg .r12 = s₁.core.readReg .r12 from rfl).trans
      ((hsaved1 .r12 (by simp [SysV.calleeSaved])).trans hr12)
  have hr14' : c9.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (show c9.readReg .r14 = s₁.core.readReg .r14 from rfl).trans
      ((hsaved1 .r14 (by simp [SysV.calleeSaved])).trans hr14)
  have hr15' : c9.readReg .r15 = UInt64.ofNat bs.length :=
    (show c9.readReg .r15 = s₁.core.readReg .r15 from rfl).trans
      ((hsaved1 .r15 (by simp [SysV.calleeSaved])).trans hr15)
  have hbuf9 : ∀ j < bs.length, c9.memory.bytes (UInt64.ofNat (inputBase input.layout + j)) = bs[j]! := by
    intro j hj
    show s₁.core.memory.bytes _ = _
    have hnum := byteBuffer_numbers ce
    rw [hret.frame (UInt64.ofNat (inputBase input.layout + j)) (byteDriver_unmapped ce s₀ (.inr (by rw [toNat_small (by omega)]; omega))),
      hinitBytesEq]
    exact hbuf0 j hj
  have hbuild := b_safe_build ce (D := byteInitDriver ce s₀)
    (by rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; rfl) (by rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; rfl) hlen (c := c9) (fl := f2)
    hr12' hr14' hr15' hbuf9
  have hc9mem : c9.memory.bytes = mem0 := hbytes
  rw [hc9mem] at hbuild
  cases hlay : layList (byteInitDriver ce s₀) mem0 bs with
  | none =>
    obtain ⟨m, c', fl', hbr⟩ := hbuild.1 hlay
    exact safeRun_through_bytes hag (hpre ⟫ hbr) heq hr fun s2 heq2 _ _ hr2 =>
      .inl (b_safe_report ce .heap hag heq2 hr2)
  | some p =>
    obtain ⟨bytes', w⟩ := p
    obtain ⟨m, c', fl', hbr, hmem', hrdx', hkept⟩ := hbuild.2 bytes' w hlay
    have hcb' : ∀ fl xmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) r bs k =
        (rootCallWords (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)) r [w] bytes' k).map
          fun v' => (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl xmms)).linked.observe r v'.1 v'.2 :=
      fun fl xmms => by rw [hcb]; exact afterInit_some hlay
    have hsaved' : ∀ g ∈ SysV.calleeSaved, c'.readReg g = s₀.core.registers g := by
      intro g hg
      have hgs := hsaved1 g hg
      simp [SysV.calleeSaved] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hkept .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      · exact (hkept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      · exact (hkept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      · exact (hkept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      · exact (hkept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
      · exact (hkept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hgs
    exact safeRun_through_bytes hag (hpre ⟫ hbr) heq hr fun s2 heq2 _ _ hr2 =>
      b_safe_root_call ce hroot0 hrm hag hRes hrbp hr13 hr14 hcb' (c := c'.withPerms noHeaderR (inSegsW (bSegs input)))
        hmem' hrdx' hsaved' (by omega) heq2 hr2

private theorem b_safe_from_callInit {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) (hRes : CtxResultHook ce img) {bs : List UInt8}
    {k : Nat} {core : Core} {fl : ByteEval.Flags}
    (hregs : ReadRegs input core bs.length) (hbuf : BufferHolds input core.memory bs)
    (hlen : bs.length < inputCap input.layout)
    {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, baddr ce 8 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 8 0, fl⟩ s_img t_img σ ∨
    objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck := by
  have hL := byteLayout_numbers ce
  have hnum := byteBuffer_numbers ce
  have hd : dataBase = 268435456 := rfl
  have e0 := b_safe_movI ce (b := 8) (j := 0) (by decide) (r := .rax) (v := input.layout.budget)
    (by rw [BBk.block_callInit]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat input.layout.budget)
  have heval16 : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 := by
    rw [b_eval_at c0 .r14 (by decide)]; exact congrArg (· + _) hregs.r14
  have e1 := b_safe_store64 ce (b := 8) (j := 1) (by decide) (by rw [BBk.block_callInit]; rfl) c0 fl
    (fun j hj => by rw [heval16]; exact b_regionOff_inRegion ce (by omega))
  let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)
  let c1 : Core := { c0 with memory := mem1 }
  have e1' : SafeByteRun ce.bytes (bSegs input) 1 ⟨c0, baddr ce 8 1, fl⟩
      ⟨c1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 8 2, fl⟩ := by
    have h1 : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + 16 := heval16
    have hax0 : c0.readReg .rax = UInt64.ofNat input.layout.budget := rfl
    have hmem0 : c0.memory = core.memory := rfl
    simpa [c1, mem1, h1, hax0, hmem0] using e1
  have e2 := b_safe_movR ce (b := 8) (j := 2) (by decide) (d := .rdi) (s := .r14)
    (by rw [BBk.block_callInit]; rfl) c1 fl
  rw [show c1.readReg .r14 = UInt64.ofNat input.layout.regionStart from hregs.r14] at e2
  let c2 := c1.setReg .rdi (UInt64.ofNat input.layout.regionStart)
  have e3 := b_safe_movI ce (b := 8) (j := 3) (by decide) (r := .rsi) (v := heap input.layout)
    (by rw [BBk.block_callInit]; rfl) c2 fl
  let c3 := c2.setReg .rsi (UInt64.ofNat (heap input.layout))
  have e4 := b_safe_movI ce (b := 8) (j := 4) (by decide) (r := .rdx) (v := input.layout.budget)
    (by rw [BBk.block_callInit]; rfl) c3 fl
  let c4 := c3.setReg .rdx (UInt64.ofNat input.layout.budget)
  have e5 := b_safe_movI ce (b := 8) (j := 5) (by decide) (r := .rcx) (v := 0)
    (by rw [BBk.block_callInit]; rfl) c4 fl
  let c5 := c4.setReg .rcx 0
  have e6 := b_safe_movI ce (b := 8) (j := 6) (by decide) (r := .r8) (v := 0)
    (by rw [BBk.block_callInit]; rfl) c5 fl
  let c6 := c5.setReg .r8 0
  have e7 := b_safe_movI ce (b := 8) (j := 7) (by decide) (r := .r9) (v := 0)
    (by rw [BBk.block_callInit]; rfl) c6 fl
  let c7 := c6.setReg .r9 0
  have e8 := b_safe_movR ce (b := 8) (j := 8) (by decide) (d := .rsp) (s := .r13)
    (by rw [BBk.block_callInit]; rfl) c7 fl
  rw [show c7.readReg .r13 = UInt64.ofNat input.layout.stackTop from hregs.r13] at e8
  let c8 := c7.setReg .rsp (UInt64.ofNat input.layout.stackTop)
  have hpre := e0 ⟫ (e1' ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ (e7 ⟫ e8)))))))
  refine safeRun_through_bytes hag hpre heq hr fun s1 heq1 _ hle1 hr1 => ?_
  let s₀ : ByteEval.State := ⟨c8.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 8 9, fl⟩
  have hinitBytesEq : (byteInitDriver ce s₀).initBytes = s₀.core.memory.bytes := by
    unfold Driver.initBytes
    rw [byteInitDriver_ctx_sub48 ce s₀]
    funext a
    have hbud : (byteInitDriver ce s₀).budget = UInt64.ofNat input.layout.budget := by rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; rfl
    have hinit : (byteInitDriver ce s₀).init = mem1.bytes := by rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; rfl
    change _ = mem1.bytes a
    rw [hbud, hinit]
    exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
      (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
  have hbuf0 : BufferHolds input s₀.core.memory bs := by
    intro j hj
    change mem1.bytes _ = _
    rw [write_bytes_apart]
    · exact hbuf j hj
    · intro l hl heq'
      simp [Width.bytes] at hl
      have h1 := congrArg UInt64.toNat heq'
      rw [show (16 : Word) = UInt64.ofNat 16 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, toNat_small (by omega), toNat_small (by omega)] at h1
      omega
  obtain ⟨text, htext, htw, hfit⟩ := byte_file_text ce
  obtain ⟨offInit, hoffInit, hcallsInit⟩ := bcallsTo ce (b := 8) (j := 9) (by decide)
    (by rw [BBk.block_callInit]; rfl) (s := s₀) rfl
  have h64Init : 64 ≤ (s₀.rip - fetchBase).toNat := by
    have hlt : byteAddr ce 8 9 < fileBase + ce.bytes.size := by
      have hterm := byteAddr_term_in ce (b := 8) (by decide)
      unfold byteAddr at hterm ⊢
      have hsz8 : (blockAt ce.P.prog 8).instructions.size = 10 := by
        rw [ce.blockEq (by decide) (by decide), BBk.block_callInit]; rfl
      have hsucc := instrOffset_succ (blk := blockAt ce.P.prog 8) (j := 9)
        (i := .callExport initSymbol) (by rw [ce.blockEq (by decide) (by decide), BBk.block_callInit]; rfl)
      rw [hsz8] at hterm; rw [show (9 + 1 : Nat) = 10 from rfl] at hsucc; omega
    exact b_addr_ge64 ce hlt
  have hD1 := byteInitDriver_ok ce s₀
  have hMapR : ∀ a, (byteInitDriver ce s₀).mapped a = true → noHeaderR a = true :=
    fun a ha => (b_driver_mapped_safe ce s₀ ha).1
  have hMapW : ∀ a, (byteInitDriver ce s₀).mapped a = true → inSegsW (bSegs input) a = true :=
    fun a ha => (b_driver_mapped_safe ce s₀ ha).2
  have hret8 : (byteInitDriver ce s₀).ret = s₀.rip + 5 := by
    rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]
    exact (next_addr (p := ce.P.prog) (origin := ce.P.origin) (b := 8)
      (j := 9) (i := .callExport initSymbol) (by rw [ce.blockEq (by decide) (by decide), BBk.block_callInit]; rfl)).symm
  have hregs8 : ∀ reg, reg ≠ .rsp → s₀.core.readReg reg =
      ((byteInitDriver ce s₀).core [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget]
        (byteInitDriver ce s₀).initBytes).readReg reg := by
    intro reg hreg
    rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]
    cases reg <;> simp [Driver.core, Driver.regs, bytesDriverAt, Layout.driverAt, s₀,
      c8, c7, c6, c5, c4, c3, c2, c1, c0, Core.withPerms, Core.readReg, Core.setReg, Registers.set] at hreg ⊢
  have hrsp8 : s₀.core.readReg .rsp = (byteInitDriver ce s₀).sp + 8 := by
    show UInt64.ofNat input.layout.stackTop = (byteInitDriver ce s₀).sp + 8
    exact (byte_sp_add8 ce s₀).symm
  let kRem := k - (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))
  have hcallsInit' : CallsTo ce.bytes s₀ ((byteInitDriver ce s₀).base + UInt64.ofNat offInit) := by
    rw [show byteInitDriver ce = ce.initDriver from rfl, ce.initDriver_eq]; exact hcallsInit
  have hli := call_lifts_safe (segs := bSegs input) (b_offsets_ge64 ce).1 htext htw hfit
    hoffInit hD1 hMapR hMapW (by simp only [ce.initDriver_eq]; rfl) h64Init hcallsInit' hret8 hregs8 hrsp8
    hinitBytesEq.symm (by simp only [ce.initDriver_eq]; rfl)
      (by simp only [ce.initDriver_eq]) kRem
  have hcb : ∀ fl' xmms, callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl' xmms)) r bs kRem =
      (ObjectEval.call input.object initSymbol (byteInitDriver ce s₀).base
        ((byteInitDriver ce s₀).core [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget]
          (byteInitDriver ce s₀).initBytes) (byteInitDriver ce s₀).flags kRem).bind
        fun v => afterInit (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ fl' xmms))
          (byteInitDriver ce s₀) r bs kRem v.2.bytes :=
    fun _ _ => rfl
  cases hi : ObjectEval.call input.object initSymbol (byteInitDriver ce s₀).base
      ((byteInitDriver ce s₀).core [(byteInitDriver ce s₀).size, (byteInitDriver ce s₀).budget]
        (byteInitDriver ce s₀).initBytes) (byteInitDriver ce s₀).flags kRem with
  | timeout =>
    rw [hi] at hli
    obtain ⟨s', hr'⟩ := hli
    exact safeRun_through_bytes hag hr' heq1 hr1 fun _ _ _ hle' _ => by omega
  | stuck =>
    have hcall : callBytes (linkedOf input.object roots (byteInitDriver ce s₀) (byteRootSite ce s₀ s₀.flags s₀.core.xmms))
        r bs kRem = .stuck := by rw [hcb, hi] <;> rfl
    exact .inr ⟨byteInitDriver ce s₀, byteRootSite ce s₀ s₀.flags s₀.core.xmms, r, kRem, hroot0, hD1,
      byteRootDriver_ok ce s₀ s₀.flags s₀.core.xmms, hcall⟩
  | trap =>
    rw [hi] at hli
    obtain ⟨m', s', -, hr', hret⟩ := hli
    exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
      .inl (b_safe_back_fail ce (.inl ⟨rfl, rfl, rfl⟩) hag (status := 4) (by decide) (by decide)
        (by have h := hret.rip; simp only [ce.initDriver_eq] at h; exact h)
        (hret.rsp.trans (byte_sp_add8 ce s₀))
        (by have h := hret.saved .r13 (by simp [SysV.calleeSaved]); simp only [ce.initDriver_eq] at h; exact h.trans hregs.r13)
        hret.rax heq2 hr2)
  | resource f =>
    rw [hi] at hli
    obtain ⟨m', s', -, hr', hret⟩ := hli
    have hrip' : s'.rip = baddr ce 8 10 := by have h := hret.rip; simp only [ce.initDriver_eq] at h; exact h
    have hsp' := hret.rsp.trans (byte_sp_add8 ce s₀)
    have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
      have h := hret.saved .r13 (by simp [SysV.calleeSaved])
      simp only [ce.initDriver_eq] at h
      exact h.trans hregs.r13
    cases f with
    | heap =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inl ⟨rfl, rfl, rfl⟩) hag (status := 1) (by decide) (by decide)
          hrip' hsp' hr13' hret.rax heq2 hr2)
    | stack =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inl ⟨rfl, rfl, rfl⟩) hag (status := 2) (by decide) (by decide)
          hrip' hsp' hr13' hret.rax heq2 hr2)
    | natOverflow =>
      exact safeRun_through_bytes hag hr' heq1 hr1 fun s2 heq2 _ _ hr2 =>
        .inl (b_safe_back_fail ce (.inl ⟨rfl, rfl, rfl⟩) hag (status := 3) (by decide) (by decide)
          hrip' hsp' hr13' hret.rax heq2 hr2)
  | ok v =>
    obtain ⟨w0, mem0⟩ := v
    rw [hi] at hli
    obtain ⟨m₁, s₁, -, hr₁, hret₁, -, hb₁, -⟩ := hli
    exact safeRun_through_bytes hag hr₁ heq1 hr1 fun s2 heq2 _ _ hr2 =>
      b_safe_after_init ce hroot0 hrm hag hRes hlen (k := kRem) hregs.rbp hregs.r12 hregs.r13 hregs.r14 hregs.r15
        hinitBytesEq hbuf0 (mem0 := mem0.bytes) (fun fl' xmms => by rw [hcb fl' xmms, hi] <;> rfl)
        hret₁ hb₁ (Nat.sub_le _ _) heq2 hr2

private theorem b_safe_confine {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, baddr ce 0 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ k' core2 fl2 s2 σ2, σ = startedB (fileBase + ce.plan.placement.dataOffset) ++ σ2 →
      core2.memory.bytes = core.memory.bytes → core2.readReg .rsp = core.readReg .rsp →
      HeaderEquiv ⟨core2, baddr ce 2 0, fl2⟩ s2 →
      (∀ a, OutsideSegments (bSegs input) a → s2.core.memory.bytes a = s_img.core.memory.bytes a) →
      Cert.RunN img k' s2 σ2 t_img →
      SafeRunResult ce.bytes img (bSegs input) ⟨core2, baddr ce 2 0, fl2⟩ s2 t_img σ2 ∨ P) :
    SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 0 0, fl⟩ s_img t_img σ ∨ P := by
  let D := fileBase + ce.plan.placement.dataOffset
  have e1 := b_safe_movI ce (b := 0) (j := 0) (by decide) (r := .rax) (v := 157) (by rw [BBk.block_start]; rfl) core fl
  let k1 := core.setReg .rax 157
  have e2 := b_safe_movI ce (b := 0) (j := 1) (by decide) (r := .rdi) (v := 38) (by rw [BBk.block_start]; rfl) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := b_safe_movI ce (b := 0) (j := 2) (by decide) (r := .rsi) (v := 1) (by rw [BBk.block_start]; rfl) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := b_safe_movI ce (b := 0) (j := 3) (by decide) (r := .rdx) (v := 0) (by rw [BBk.block_start]; rfl) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := b_safe_movI ce (b := 0) (j := 4) (by decide) (r := .r10) (v := 0) (by rw [BBk.block_start]; rfl) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := b_safe_movI ce (b := 0) (j := 5) (by decide) (r := .r8) (v := 0) (by rw [BBk.block_start]; rfl) k5 fl
  let k6 := k5.setReg .r8 0
  have hsys0 := b_safe_sys ce (b := 0) (j := 6) (by decide) (by rw [BBk.block_start]; rfl)
    (s := ⟨k6.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 0 6, fl⟩) rfl
    (Or.inl ⟨rfl, rfl⟩) (fun h => by change (157 : Word) = 1 at h; cases h)
  have hnext0 := (bsyscall_at ce (b := 0) (j := 6) (by decide) (by rw [BBk.block_start]; rfl)
    (s := ⟨k6.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 0 6, fl⟩) rfl).2.2
  refine safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))) heq hr
    fun s1 heq1 hk1 _ hr1 =>
    safeRun_through_sys hag hsys0 heq1 hr1 fun k1' ev1 σ1 u1 u1_img _ hσ1 hsc1 heqU1 hbytesU1 hrU1 => ?_
  cases hsc1 with
  | unknown hu => exact absurd hu (hsys0.not_unspecified (ExecAgree.refl ce.bytes) ((HeaderEquiv.refl _).withPerms_right _ _))
  | sys _ _ hsy1 =>
    cases hsy1 with
    | seccomp h _ _ => change (157 : Word) = 317 at h; cases h
    | write h _ => change (157 : Word) = 1 at h; cases h
    | read h _ _ => change (157 : Word) = 0 at h; cases h
    | other hnd => exact absurd hsys0.2.2.2.1 hnd
    | @prctl r1 rcx1 r11_1 fl1 _ _ =>
      let cU1 := (returned ⟨k6.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1).core
      have hu1Eq : returned ((⟨k6.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 0 6, fl⟩ : ByteEval.State).withPerms
          noHeaderR (inSegsW (bSegs input))) r1 rcx1 r11_1 fl1 =
          ⟨cU1, baddr ce 0 7, fl1⟩ := by
        show ByteEval.State.mk cU1 (baddr ce 0 6 + 2) fl1 = ⟨cU1, baddr ce 0 7, fl1⟩
        rw [show baddr ce 0 6 + 2 = baddr ce 0 7 from hnext0]
      rw [hu1Eq] at heqU1 ⊢
      by_cases hr1z : r1 = 0
      · subst hr1z
        obtain ⟨f3, e7⟩ := b_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [BBk.block_start]; rfl)
          (by rw [BBk.block_start]) cU1 fl1 (taken := false) rfl
        have g1 := b_safe_movI ce (b := 1) (j := 0) (by decide) (r := .rax) (v := 317) (by rw [BBk.block_seccomp]; rfl) cU1 f3
        let m1 := cU1.setReg .rax 317
        have g2 := b_safe_movI ce (b := 1) (j := 1) (by decide) (r := .rdi) (v := 1) (by rw [BBk.block_seccomp]; rfl) m1 f3
        let m2 := m1.setReg .rdi 1
        have g3 := b_safe_movI ce (b := 1) (j := 2) (by decide) (r := .rsi) (v := 0) (by rw [BBk.block_seccomp]; rfl) m2 f3
        let m3 := m2.setReg .rsi 0
        have g4 := b_safe_movI ce (b := 1) (j := 3) (by decide) (r := .rdx) (v := X86.Exe.Bytes.fprogAddr D) (by rw [BBk.block_seccomp]; rfl) m3 f3
        let m4 := m3.setReg .rdx (UInt64.ofNat (X86.Exe.Bytes.fprogAddr D))
        have hsys1 := b_safe_sys ce (b := 1) (j := 4) (by decide) (by rw [BBk.block_seccomp]; rfl)
          (s := ⟨m4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 1 4, f3⟩) rfl
          (Or.inr (.inl ⟨rfl, rfl, rfl⟩)) (fun h => by change (317 : Word) = 1 at h; cases h)
        have hnext1 := (bsyscall_at ce (b := 1) (j := 4) (by decide) (by rw [BBk.block_seccomp]; rfl)
          (s := ⟨m4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 1 4, f3⟩) rfl).2.2
        refine safeRun_through_bytes hag (e7 ⟫ (g1 ⟫ (g2 ⟫ (g3 ⟫ g4)))) heqU1 hrU1
          fun s2 heq2 hk2 _ hr2 =>
          safeRun_through_sys hag hsys1 heq2 hr2 fun k2' ev2 σ2 u2 u2_img _ hσ2 hsc2 heqU2 hbytesU2 hrU2 => ?_
        cases hsc2 with
        | unknown hu => exact absurd hu (hsys1.not_unspecified (ExecAgree.refl ce.bytes) ((HeaderEquiv.refl _).withPerms_right _ _))
        | sys _ _ hsy2 =>
          cases hsy2 with
          | prctl h _ => change (317 : Word) = 157 at h; cases h
          | write h _ => change (317 : Word) = 1 at h; cases h
          | read h _ _ => change (317 : Word) = 0 at h; cases h
          | other hnd => exact absurd hsys1.2.2.2.1 hnd
          | @seccomp r2 rcx2 r11_2 fl2 _ _ _ =>
            let cU2 := (returned ⟨m4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2).core
            have hu2Eq : returned ((⟨m4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 1 4, f3⟩ : ByteEval.State).withPerms
                noHeaderR (inSegsW (bSegs input))) r2 rcx2 r11_2 fl2 =
                ⟨cU2, baddr ce 1 5, fl2⟩ := by
              show ByteEval.State.mk cU2 (baddr ce 1 4 + 2) fl2 = ⟨cU2, baddr ce 1 5, fl2⟩
              rw [show baddr ce 1 4 + 2 = baddr ce 1 5 from hnext1]
            rw [hu2Eq] at heqU2 ⊢
            by_cases hr2z : r2 = 0
            · subst hr2z
              obtain ⟨f4, e8⟩ := b_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [BBk.block_seccomp]; rfl)
                (by rw [BBk.block_seccomp]) cU2 fl2 (taken := false) rfl
              refine safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 hk3 _ hr3 => ?_
              have hσEq : σ = startedB D ++ σ2 := by rw [hσ1, hσ2]; rfl
              have hkeptAll : ∀ a, OutsideSegments (bSegs input) a → s3.core.memory.bytes a = s_img.core.memory.bytes a :=
                fun a ha => (hk3 a ha).trans ((congrFun hbytesU2 a).trans ((hk2 a ha).trans ((congrFun hbytesU1 a).trans (hk1 a ha))))
              exact hcont _ (cU2.withPerms noHeaderR (inSegsW (bSegs input))) f4 s3 σ2 hσEq rfl rfl heq3 hkeptAll hr3
            · have hne2 : (cU2.readReg .rax != 0) = true := by change (r2 != 0) = true; simpa using hr2z
              obtain ⟨f4, e8⟩ := b_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [BBk.block_seccomp]; rfl)
                (by rw [BBk.block_seccomp]) cU2 fl2 hne2
              exact safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 _ _ hr3 =>
                .inl (b_safe_report ce .confine hag heq3 hr3)
      · have hne1 : (cU1.readReg .rax != 0) = true := by change (r1 != 0) = true; simpa using hr1z
        obtain ⟨f3, e7⟩ := b_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [BBk.block_start]; rfl)
          (by rw [BBk.block_start]) cU1 fl1 hne1
        exact safeRun_through_bytes hag e7 heqU1 hrU1 fun s2 heq2 _ _ hr2 =>
          .inl (b_safe_report ce .confine hag heq2 hr2)

private theorem b_safe_read_full {acc : List UInt8} {core : Core} {fl : ByteEval.Flags}
    (hregs : ReadRegs input core acc.length) (hcap : acc.length ≤ inputCap input.layout)
    (hfull : inputCap input.layout ≤ acc.length) :
    ∃ (m : Nat) (c' : Core) (fl' : ByteEval.Flags),
      SafeByteRun ce.bytes (bSegs input) m ⟨core, baddr ce 3 0, fl⟩
        ⟨c'.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce (X86.Exe.Bytes.B.message .tooLarge) 0, fl'⟩ := by
  have hnum := byteBuffer_numbers ce
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have hcapLt : inputCap input.layout < 2 ^ 47 := by omega
  have e0 := b_safe_movI ce (b := 3) (j := 0) (by decide) (r := .rax) (v := inputCap input.layout)
    (by rw [BBk.block_readHead]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat (inputCap input.layout))
  have hge : Condition.holds .unsignedGe .w64 (c0.readReg .r15) (c0.readReg .rax) = true := by
    rw [bholds_unsignedGe]
    show decide ((UInt64.ofNat (inputCap input.layout)).toNat ≤ (core.readReg .r15).toNat) = true
    rw [hregs.r15, toNat_small (by omega), toNat_small (by omega)]
    exact decide_eq_true hfull
  obtain ⟨f1, e1⟩ := b_safe_cmpR ce (b := 3) (j := 1) (by decide) (by rw [BBk.block_readHead]; rfl)
    (by rw [BBk.block_readHead]) c0 fl (taken := true) hge
  exact ⟨_, c0, f1, e0 ⟫ e1⟩

private theorem b_safe_read_prep {acc : List UInt8} {core : Core} {fl : ByteEval.Flags}
    (hregs : ReadRegs input core acc.length) (hroom : acc.length < inputCap input.layout) :
    ∃ (m : Nat) (d4 : Core) (f4 : ByteEval.Flags),
      SafeByteRun ce.bytes (bSegs input) m ⟨core, baddr ce 3 0, fl⟩
        ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ ∧
      SafeReadStep ce.bytes (bSegs input)
        ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ ∧
      d4.readReg .rdi = 0 ∧
      d4.readReg .rsi = UInt64.ofNat (inputBase input.layout + acc.length) ∧
      d4.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length) ∧
      d4.memory.bytes = core.memory.bytes ∧
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → d4.readReg r = core.readReg r) := by
  have hnum := byteBuffer_numbers ce
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have hcapLt : inputCap input.layout < 2 ^ 47 := by omega
  have e0 := b_safe_movI ce (b := 3) (j := 0) (by decide) (r := .rax) (v := inputCap input.layout)
    (by rw [BBk.block_readHead]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat (inputCap input.layout))
  have hge : Condition.holds .unsignedGe .w64 (c0.readReg .r15) (c0.readReg .rax) = false := by
    rw [bholds_unsignedGe]
    show decide ((UInt64.ofNat (inputCap input.layout)).toNat ≤ (core.readReg .r15).toNat) = false
    rw [hregs.r15, toNat_small (by omega), toNat_small (by omega)]
    exact decide_eq_false (by omega)
  obtain ⟨f1, e1⟩ := b_safe_cmpR ce (b := 3) (j := 1) (by decide) (by rw [BBk.block_readHead]; rfl)
    (by rw [BBk.block_readHead]) c0 fl (taken := false) hge
  have g0 := b_safe_movI ce (b := 4) (j := 0) (by decide) (r := .rax) (v := 0)
    (by rw [BBk.block_readSys]; rfl) c0 f1
  let d0 := c0.setReg .rax 0
  have g1 := b_safe_movI ce (b := 4) (j := 1) (by decide) (r := .rdi) (v := 0)
    (by rw [BBk.block_readSys]; rfl) d0 f1
  let d1 := d0.setReg .rdi 0
  have g2 := b_safe_lea ce (b := 4) (j := 2) (by decide) (r := .rsi) (a := atIdx .r12 0 .r15 .one)
    (by rw [BBk.block_readSys]; rfl) d1 f1
  have hbuf0 : (atIdx .r12 0 .r15 .one).eval d1 = UInt64.ofNat (inputBase input.layout + acc.length) := by
    have h12 : d1.readReg .r12 = UInt64.ofNat (inputBase input.layout) := hregs.r12
    have h15 : d1.readReg .r15 = UInt64.ofNat acc.length := hregs.r15
    simp only [MemAddr.eval, h12, IndexReg.gpr, h15, Scale.word]
    rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.mul_one, UInt64.add_zero, ← UInt64.ofNat_add]
  let d2 := d1.setReg .rsi (UInt64.ofNat (inputBase input.layout + acc.length))
  rw [hbuf0] at g2
  have g3 := b_safe_movI ce (b := 4) (j := 3) (by decide) (r := .rdx) (v := inputCap input.layout)
    (by rw [BBk.block_readSys]; rfl) d2 f1
  let d3 := d2.setReg .rdx (UInt64.ofNat (inputCap input.layout))
  obtain ⟨f4, g4⟩ := b_safe_alu ce (b := 4) (j := 4) (by decide) (op := .sub) (w := .w64) (r := .rdx)
    (src := .reg .r15) (by rw [BBk.block_readSys]; rfl) d3 f1
  have hcount : AluOp.sub.eval (d3.readReg .rdx) ((AluSource.reg .r15).eval d3) =
      UInt64.ofNat (inputCap input.layout - acc.length) := by
    show UInt64.ofNat (inputCap input.layout) - d3.readReg .r15 = _
    rw [show d3.readReg .r15 = UInt64.ofNat acc.length from hregs.r15]
    have hle : UInt64.ofNat acc.length ≤ UInt64.ofNat (inputCap input.layout) := by
      rw [UInt64.le_iff_toNat_le, toNat_small (by omega), toNat_small (by omega)]; omega
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hle, toNat_small (by omega), toNat_small (by omega), toNat_small (by omega)]
  let d4 := d3.setReg .rdx (UInt64.ofNat (inputCap input.layout - acc.length))
  have g4' : SafeByteRun ce.bytes (bSegs input) 1 ⟨d3, baddr ce 4 4, f1⟩
      ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ := by
    have hwr : d3.writeReg .w64 .rdx (UInt64.ofNat (inputCap input.layout - acc.length)) = d4 := rfl
    simpa [hcount, hwr] using g4
  have hrdStep : SafeReadStep ce.bytes (bSegs input)
      ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ := by
    refine b_safe_read ce (b := 4) (j := 5) (by decide) (by rw [BBk.block_readSys]; rfl) rfl rfl ?_
    intro a ha
    change (a - UInt64.ofNat (inputBase input.layout + acc.length)).toNat <
      (UInt64.ofNat (inputCap input.layout - acc.length)).toNat at ha
    rw [toNat_small (by omega)] at ha
    have haEq : UInt64.ofNat (inputBase input.layout + acc.length) +
        (a - UInt64.ofNat (inputBase input.layout + acc.length)) = a := by
      rw [UInt64.add_comm]; exact UInt64.sub_add_cancel a _
    have hto : a.toNat = inputBase input.layout + acc.length +
        (a - UInt64.ofNat (inputBase input.layout + acc.length)).toNat := by
      have hsum := congrArg UInt64.toNat haEq
      rw [UInt64.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
      exact hsum.symm
    exact b_inRegion_of_bounds (by omega) (by omega)
  refine ⟨_, d4, f4, e0 ⟫ (e1 ⟫ (g0 ⟫ (g1 ⟫ (g2 ⟫ (g3 ⟫ g4'))))), hrdStep, rfl, rfl, rfl, rfl, ?_⟩
  intro r h1 h2 h3 h4
  cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | rfl

private theorem b_safe_read_step {acc data : List UInt8} {res : Word} {fill : Word → UInt8}
    {core cR : Core} {fl3 : ByteEval.Flags}
    (hregs : ReadRegs input core acc.length)
    (hbuf : BufferHolds input core.memory acc)
    (hroom : acc.length < inputCap input.layout)
    (hneg : ¬ 2 ^ 63 ≤ res.toNat) (hz : res ≠ 0)
    (hdlen : data.length = res.toNat) (hdle : res.toNat ≤ inputCap input.layout - acc.length)
    (hrax : cR.readReg .rax = res)
    (hrdx : cR.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length))
    (hkept : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r11 → cR.readReg r = core.readReg r)
    (hmemR : cR.memory.bytes = (readInto core.memory (UInt64.ofNat (inputBase input.layout + acc.length))
      (UInt64.ofNat (inputCap input.layout - acc.length)) data fill).bytes) :
    ∃ (m : Nat) (c8 : Core) (f8 : ByteEval.Flags),
      SafeByteRun ce.bytes (bSegs input) m ⟨cR, baddr ce 4 6, fl3⟩
        ⟨c8.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 3 0, f8⟩ ∧
      ReadRegs input (c8.withPerms noHeaderR (inSegsW (bSegs input))) (acc ++ data).length ∧
      BufferHolds input (c8.withPerms noHeaderR (inSegsW (bSegs input))).memory (acc ++ data) := by
  have hnum := byteBuffer_numbers ce
  have hL := byteLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have hcapLt : inputCap input.layout < 2 ^ 47 := by omega
  have hlt := signedLt_zero res
  obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 4) (j := 6) (by decide) (by rw [BBk.block_readSys]; rfl)
    (by rw [BBk.block_readSys]) cR fl3 (taken := false) (by rw [hrax, hlt]; exact decide_eq_false hneg)
  obtain ⟨f6, e6⟩ := b_safe_cmpI ce (b := 5) (j := 0) (by decide) (by rw [BBk.block_readGot]; rfl)
    (by rw [BBk.block_readGot]) cR f5 (taken := false) (by rw [bholds_eq, hrax]; simpa using hz)
  have hgt : Condition.holds .unsignedGt .w64 (cR.readReg .rax) (cR.readReg .rdx) = false := by
    rw [bholds_unsignedGt, hrax, hrdx, toNat_small (by omega)]
    exact decide_eq_false (by omega)
  obtain ⟨f7, e7⟩ := b_safe_cmpR ce (b := 6) (j := 0) (by decide) (by rw [BBk.block_readAdv]; rfl)
    (by rw [BBk.block_readAdv]) cR f6 (taken := false) hgt
  obtain ⟨f8, e8⟩ := b_safe_alu ce (b := 7) (j := 0) (by decide) (op := .add) (w := .w64) (r := .r15)
    (src := .reg .rax) (by rw [BBk.block_readStep]; rfl) cR f7
  let c8 := cR.setReg .r15 (UInt64.ofNat (acc.length + res.toNat))
  have h15 : cR.readReg .r15 = UInt64.ofNat acc.length :=
    (hkept .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.r15
  have hadd : cR.writeReg .w64 .r15 (AluOp.add.eval (cR.readReg .r15) ((AluSource.reg .rax).eval cR)) = c8 := by
    have hsum : UInt64.ofNat acc.length + res = UInt64.ofNat (acc.length + res.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, toNat_small (by omega), toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Core.writeReg, AluOp.eval, AluSource.eval, h15, hrax, hsum] <;> rfl
  rw [hadd] at e8
  have e9 := b_safe_jump ce (b := 7) (j := 1) (by decide) (by rw [BBk.block_readStep]; rfl)
    (by rw [BBk.block_readStep]) c8 f8
  have hlen' : (acc ++ data).length = acc.length + res.toNat := by simp [hdlen]
  have hregs' : ReadRegs input (c8.withPerms noHeaderR (inSegsW (bSegs input))) (acc ++ data).length :=
    ⟨by show cR.readReg .rsp = _; rw [hkept .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hregs.rsp,
     by show cR.readReg .rbp = _; rw [hkept .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hregs.rbp,
     by show cR.readReg .r12 = _; rw [hkept .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hregs.r12,
     by show cR.readReg .r13 = _; rw [hkept .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hregs.r13,
     by show cR.readReg .r14 = _; rw [hkept .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hregs.r14,
     by rw [hlen']; rfl⟩
  have hbuf' : BufferHolds input (c8.withPerms noHeaderR (inSegsW (bSegs input))).memory (acc ++ data) := by
    intro j hj
    show cR.memory.bytes _ = _
    rw [getElem!_pos (acc ++ data) j hj]
    by_cases hja : j < acc.length
    · rw [hmemR, readInto_apart (by rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]; omega)]
      rw [hbuf j hja, getElem!_pos acc j hja, List.getElem_append_left hja]
    · have hjd : j - acc.length < data.length := by simp at hj; omega
      rw [show UInt64.ofNat (inputBase input.layout + j) =
        UInt64.ofNat (inputBase input.layout + acc.length) + UInt64.ofNat (j - acc.length) by
        rw [← UInt64.ofNat_add]; congr 1; omega]
      rw [hmemR, readInto_data hjd (by rw [toNat_small (by omega)]; omega) (by rw [toNat_small (by omega)]; omega)]
      rw [List.getElem_append_right (by omega)]
  exact ⟨_, c8, f8, e5 ⟫ (e6 ⟫ (e7 ⟫ (e8 ⟫ e9))), hregs', hbuf'⟩

private theorem b_safe_read_loop {img : ByteArray} (hag : ExecAgree ce.bytes img) :
    ∀ (fuel : Nat) (acc : List UInt8) {k : Nat} {core : Core} {fl : ByteEval.Flags}
      {s_img t_img : ByteEval.State} {σ : List Sys},
      inputCap input.layout - acc.length < fuel →
      ReadRegs input core acc.length →
      BufferHolds input core.memory acc →
      acc.length ≤ inputCap input.layout →
      HeaderEquiv ⟨core, baddr ce 3 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      {P : Prop} →
      (∀ k' core' fl' s' bs ρr σ',
        σ = ρr ++ σ' →
        ReadsTo (inputCap input.layout) acc (.eof bs) ρr →
        ReadRegs input core' bs.length →
        BufferHolds input core'.memory bs →
        bs.length < inputCap input.layout →
        HeaderEquiv ⟨core', baddr ce 8 0, fl'⟩ s' →
        (∀ a, OutsideSegments (bSegs input) a → s'.core.memory.bytes a = s_img.core.memory.bytes a) →
        Cert.RunN img k' s' σ' t_img →
        SafeRunResult ce.bytes img (bSegs input) ⟨core', baddr ce 8 0, fl'⟩ s' t_img σ' ∨ P) →
      SafeRunResult ce.bytes img (bSegs input) ⟨core, baddr ce 3 0, fl⟩ s_img t_img σ ∨ P
  | 0, _, _, _, _, _, _, _, hfuel, _, _, _, _, _, _, _ => absurd hfuel (Nat.not_lt_zero _)
  | fuel + 1, acc, k, core, fl, s_img, t_img, σ, hfuel, hregs, hbuf, hcap, heq, hr, P, hcont => by
    have hnum := byteBuffer_numbers ce
    have hL := byteLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
    have hcapLt : inputCap input.layout < 2 ^ 47 := by omega
    by_cases hfull : inputCap input.layout ≤ acc.length
    · obtain ⟨mF, cF, fF, hrF⟩ := b_safe_read_full ce hregs hcap hfull
      exact safeRun_through_bytes hag hrF heq hr fun s1 heq1 _ _ hr1 =>
        .inl (b_safe_report ce .tooLarge hag heq1 hr1)
    have hroom : acc.length < inputCap input.layout := by omega
    obtain ⟨mP, d4, f4, hpreR, hrdStep, hd4rdi, hd4rsi, hd4rdx, hd4mem, hd4regs⟩ := b_safe_read_prep ce hregs hroom
    have hnextS := (bsyscall_at ce (b := 4) (j := 5) (by decide) (by rw [BBk.block_readSys]; rfl)
      (s := ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩) rfl).2.2
    refine safeRun_through_bytes hag hpreR heq hr fun s1 heq1 hk1 _ hr1 =>
      safeRun_through_read hag hrdStep heq1 hr1 fun k' ev σ' u_core u_img _ hσ' hsc heqU hkU hrU => ?_
    cases hsc with
    | unknown hu =>
      exact absurd hu (hrdStep.not_unspecified (ExecAgree.refl _) ((HeaderEquiv.refl _).withPerms_right _ _))
    | sys _ _ hsy =>
      cases hsy with
      | prctl h _ => exact absurd (hrdStep.2.2.2.1.symm.trans h) (by decide)
      | seccomp h _ _ => exact absurd (hrdStep.2.2.2.1.symm.trans h) (by decide)
      | write h _ => exact absurd (hrdStep.2.2.2.1.symm.trans h) (by decide)
      | other _ hne => exact absurd hrdStep.2.2.2.1 hne
      | @read res rcx r11 fl3 data fill _ hcnt herr =>
        let cR := (returnedRead ⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ res rcx r11 fl3 data fill).core
        have hsR : returnedRead ((⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ : ByteEval.State).withPerms
            noHeaderR (inSegsW (bSegs input))) res rcx r11 fl3 data fill = ⟨cR, baddr ce 4 6, fl3⟩ := by
          show ByteEval.State.mk cR (baddr ce 4 5 + 2) fl3 = ⟨cR, baddr ce 4 6, fl3⟩
          rw [show baddr ce 4 5 + 2 = baddr ce 4 6 from hnextS]
        rw [hsR] at heqU ⊢
        have hrax : cR.readReg .rax = res := rfl
        have hrdx : cR.readReg .rdx = UInt64.ofNat (inputCap input.layout - acc.length) := hd4rdx
        have hkeptR : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .r11 →
            cR.readReg r = core.readReg r := by
          intro r h1 h2 h3 h4 h5 h6
          have hcR : cR.readReg r = d4.readReg r := by
            cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h6 | rfl
          exact hcR.trans (hd4regs r h1 h3 h4 h5)
        have hmemR : cR.memory.bytes = (readInto core.memory (UInt64.ofNat (inputBase input.layout + acc.length))
            (UInt64.ofNat (inputCap input.layout - acc.length)) data fill).bytes := by
          funext a
          show (readInto (d4.memory.withPerms noHeaderR (inSegsW (bSegs input))) (d4.readReg .rsi) (d4.readReg .rdx) data fill).bytes a = _
          simp only [readInto, hd4rsi, hd4rdx]
          split
          · rfl
          · exact congrFun hd4mem a
        have hlt := signedLt_zero res
        by_cases hneg : 2 ^ 63 ≤ res.toNat
        · obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 4) (j := 6) (by decide) (by rw [BBk.block_readSys]; rfl)
            (by rw [BBk.block_readSys]) cR fl3 (taken := true) (by rw [hrax, hlt]; exact decide_eq_true hneg)
          exact safeRun_through_bytes hag e5 heqU hrU fun s2 heq2 _ _ hr2 =>
            .inl (b_safe_report ce .readFail hag heq2 hr2)
        have hres63 : res.toNat < 2 ^ 63 := by omega
        obtain ⟨hdlen, hdle⟩ := hcnt hres63
        have hdxVal : ((⟨d4.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 4 5, f4⟩ : ByteEval.State).withPerms
            noHeaderR (inSegsW (bSegs input))).core.readReg .rdx =
            UInt64.ofNat (inputCap input.layout - acc.length) := hd4rdx
        rw [hdxVal, toNat_small (by omega)] at hdle
        by_cases hz : res = 0
        · subst hz
          have hdnil : data = [] := List.length_eq_zero_iff.mp (by rw [hdlen]; rfl)
          subst hdnil
          obtain ⟨f5, e5⟩ := b_safe_cmpI ce (b := 4) (j := 6) (by decide) (by rw [BBk.block_readSys]; rfl)
            (by rw [BBk.block_readSys]) cR fl3 (taken := false) (by rw [hrax, hlt]; exact decide_eq_false hneg)
          obtain ⟨f6, e6⟩ := b_safe_cmpI ce (b := 5) (j := 0) (by decide) (by rw [BBk.block_readGot]; rfl)
            (by rw [BBk.block_readGot]) cR f5 (taken := true) (by rw [bholds_eq, hrax]; rfl)
          have hregs8 : ReadRegs input (cR.withPerms noHeaderR (inSegsW (bSegs input))) acc.length :=
            ⟨(hkeptR .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.rsp,
             (hkeptR .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.rbp,
             (hkeptR .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.r12,
             (hkeptR .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.r13,
             (hkeptR .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.r14,
             (hkeptR .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregs.r15⟩
          have hbufR : BufferHolds input (cR.withPerms noHeaderR (inSegsW (bSegs input))).memory acc := by
            intro j hj
            show cR.memory.bytes _ = _
            rw [hmemR, readInto_apart (by rw [sub_toNat_wrap (by omega) (by omega) (by omega), toNat_small (by omega)]; omega)]
            exact hbuf j hj
          exact safeRun_through_bytes hag (e5 ⟫ e6) heqU hrU fun s2 heq2 hk2 _ hr2 =>
            hcont _ (cR.withPerms noHeaderR (inSegsW (bSegs input))) f6 s2 acc [.read 0 [] 0] σ'
              (by rw [hσ']; exact congrArg (· :: σ') (congrArg (fun f => Sys.read f [] 0) hd4rdi))
              (.eof hroom) hregs8 hbufR hroom heq2
              (fun a ha => (hk2 a ha).trans ((hkU a ha).trans (hk1 a ha))) hr2
        · have hpos : 0 < res.toNat := by
            rcases Nat.eq_zero_or_pos res.toNat with h | h
            · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) hz
            · exact h
          obtain ⟨mS, c8, f8, hstep, hregs', hbuf'⟩ :=
            b_safe_read_step ce hregs hbuf hroom hneg hz hdlen hdle hrax hrdx hkeptR hmemR
          have hlen' : (acc ++ data).length = acc.length + res.toNat := by simp [hdlen]
          exact safeRun_through_bytes hag hstep heqU hrU fun s2 heq2 hk2 _ hr2 =>
            b_safe_read_loop hag fuel (acc ++ data) (by rw [hlen']; omega) hregs' hbuf' (by rw [hlen']; omega) heq2 hr2
              (fun k'' core'' fl'' s'' bs ρr' σ'' hσ'' hrd' hregs'' hbuf'' hlen'' heq'' hk'' hr'' =>
                hcont k'' core'' fl'' s'' bs (.read 0 data res :: ρr') σ''
                  (by rw [hσ', hσ'']; exact congrArg (· :: (ρr' ++ σ'')) (congrArg (fun f => Sys.read f data res) hd4rdi))
                  (.more hroom hpos hdle hdlen hrd')
                  hregs'' hbuf'' hlen'' heq''
                  (fun a ha => (hk'' a ha).trans ((hk2 a ha).trans ((hkU a ha).trans (hk1 a ha)))) hr'')

private theorem b_argBlock_preserve {m₁ m₂ : Memory} {sp : Word} {args : List (List Nat)}
    (hab : ArgBlock m₁ sp args (fun a => OutsideSegments (bSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : ∀ a, OutsideSegments (bSegs input) a → m₂.bytes a = m₁.bytes a) :
    ArgBlock m₂ sp args (fun a => OutsideSegments (bSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  have hr_eq : ∀ s, (∀ b < 8, OutsideSegments (bSegs input) (s + UInt64.ofNat b)) →
      m₂.read64 s = m₁.read64 s := fun s hs => read64_congr heq hs
  have hslot_add : ∀ (a b : Nat), sp + UInt64.ofNat a + UInt64.ofNat b = sp + UInt64.ofNat (a + b) :=
    fun a b => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  have hslot_eq : ∀ idx a, args[idx]? = some a →
      m₂.read64 (sp + UInt64.ofNat (8 * (idx + 2))) = m₁.read64 (sp + UInt64.ofNat (8 * (idx + 2))) := by
    intro idx a ha
    apply hr_eq; intro b hb; rw [hslot_add]
    have hlt' : idx < args.length := (List.getElem?_eq_some_iff.mp ha).1
    rcases h3 with ⟨rfl, rfl⟩ | rfl
    · simp at hlt'
    · exact (h6 (idx + 2) (by omega) b hb).1
  refine ⟨argc, h1, ?_, h3, ?_, ?_, h6, ?_⟩
  · rw [hr_eq _ (fun b hb => by simpa using (h6 0 (by omega) b hb).1)]; exact h2
  · rw [hr_eq _ (fun b hb => by rw [hslot_add]; exact (h6 (argc + 1) (Nat.le_refl _) b hb).1)]; exact h4
  · intro idx a ha
    have hslot := hslot_eq idx a ha
    obtain ⟨hp, hbs, hnl⟩ := h5 idx a ha
    refine ⟨by rw [hslot]; exact hp, fun j hj => ?_, ?_⟩
    · rw [hslot, heq _ (h7 idx a ha j (by omega)).1]; exact hbs j hj
    · rw [hslot, heq _ (h7 idx a ha a.length (Nat.le_refl _)).1]; exact hnl
  · intro idx a ha j hj
    rw [hslot_eq idx a ha]; exact h7 idx a ha j hj

/-- **Master standard-input shell safe-run theorem**: for any fetch image `img`
satisfying `ExecAgree ce.bytes img` (both the core `ce.bytes` and any shipped
`.ix.cert` executable's `execImage`), any `HeaderEquiv` loader state `s_img` with
`ArgBlock` disjoint from the 64-byte ELF header, and any finite `Run img s_img σ t_img`,
either `SafeRunResult` holds (yielding exact `Run ce.bytes` transfer, `¬ Unspecified`,
and `OutsideSegments` preservation `Kept`) OR the run has passed a `.stuck` `callBytes`. -/
theorem bytes_ctx_kept_safe {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) (hRes : CtxResultHook ce img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hrip0 : s_core.rip = UInt64.ofNat (fileBase + ce.plan.placement.shellOffset))
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    SafeRunResult ce.bytes img input.layout.segments s_core s_img t_img σ ∨
    (args = [] ∧
     ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
       objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck ∧
       startedB (fileBase + ce.plan.placement.dataOffset) ++ ρr <+: σ) := by
  obtain ⟨k, hrN⟩ := Cert.Run.toRunN hr
  have hrip0' : s_core.rip = baddr ce 0 0 := hrip0.trans (byte_entry_addr ce)
  have hsEq : s_core = ⟨s_core.core, baddr ce 0 0, s_core.flags⟩ := by cases s_core; cases hrip0'; rfl
  rw [hsEq] at heq ⊢
  refine b_safe_confine ce hag heq hrN fun k2 core2 fl2 s2 σ2 hσ2 hmem2 hrsp2 heq2 _ hr2 => ?_
  let sp0 := s_core.core.readReg .rsp
  have hab2 : ArgBlock core2.memory sp0 args
      (fun a => OutsideSegments (bSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) :=
    b_argBlock_preserve habNH (fun a _ => congrFun hmem2 a)
  have hargcNH : ∀ j < 8, ¬ HeaderAddr ((SB.at_ .rsp).eval core2 + UInt64.ofNat j) := by
    intro j hj
    rw [b_eval_at core2 .rsp (by decide), hrsp2, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    obtain ⟨argc, _, _, _, _, _, h6, _⟩ := hab2
    simpa using (h6 0 (Nat.zero_le _) j hj).2.2
  have e0 := b_safe_load64 ce (b := 2) (j := 0) (by decide) (by rw [BBk.block_args]; rfl) core2 fl2 hargcNH
  let argcW := core2.memory.read64 sp0
  let a1 := core2.setReg .rbx argcW
  have e0' : SafeByteRun ce.bytes (bSegs input) 1 ⟨core2, baddr ce 2 0, fl2⟩
      ⟨a1.withPerms noHeaderR (inSegsW (bSegs input)), baddr ce 2 1, fl2⟩ := by
    have hev : (SB.at_ .rsp).eval core2 = sp0 := by
      rw [b_eval_at core2 .rsp (by decide), hrsp2, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    simpa [a1, argcW, hev] using e0
  have e1 := b_safe_movI ce (b := 2) (j := 1) (by decide) (r := .rsp) (v := input.layout.shellTop) (by rw [BBk.block_args]; rfl) a1 fl2
  let a2 := a1.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have e2 := b_safe_movI ce (b := 2) (j := 2) (by decide) (r := .rbp) (v := input.layout.stackTop) (by rw [BBk.block_args]; rfl) a2 fl2
  let a3 := a2.setReg .rbp (UInt64.ofNat input.layout.stackTop)
  have e3 := b_safe_movI ce (b := 2) (j := 3) (by decide) (r := .r14) (v := input.layout.regionStart) (by rw [BBk.block_args]; rfl) a3 fl2
  let a4 := a3.setReg .r14 (UInt64.ofNat input.layout.regionStart)
  have e4 := b_safe_movI ce (b := 2) (j := 4) (by decide) (r := .r13) (v := input.layout.stackTop) (by rw [BBk.block_args]; rfl) a4 fl2
  let a5 := a4.setReg .r13 (UInt64.ofNat input.layout.stackTop)
  have e5 := b_safe_movI ce (b := 2) (j := 5) (by decide) (r := .r12) (v := inputBase input.layout) (by rw [BBk.block_args]; rfl) a5 fl2
  let a6 := a5.setReg .r12 (UInt64.ofNat (inputBase input.layout))
  have e6 := b_safe_movI ce (b := 2) (j := 6) (by decide) (r := .r15) (v := 0) (by rw [BBk.block_args]; rfl) a6 fl2
  let a7 := a6.setReg .r15 0
  have hpre2 := e0' ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6)))))
  obtain ⟨argc, hargc61, hargcRd, hcase, -⟩ := hab2
  have hrbx : a7.readReg .rbx = UInt64.ofNat argc := by show argcW = _; exact hargcRd
  by_cases h1 : argc = 1
  · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = false := by
      rw [bholds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide, hrbx, h1]; rfl
    obtain ⟨f3, e7⟩ := b_safe_cmpI ce (b := 2) (j := 7) (by decide) (by rw [BBk.block_args]; rfl)
      (by rw [BBk.block_args]) a7 fl2 hc
    have hargs : args = [] := by
      rcases hcase with ⟨h0, _⟩ | h
      · omega
      · rw [h1] at h; exact List.length_eq_zero_iff.mp (by omega)
    refine safeRun_through_bytes hag (hpre2 ⟫ e7) heq2 hr2 fun s3 heq3 _ _ hr3 =>
      b_safe_read_loop ce hag (inputCap input.layout + 1) [] (by simp)
        (core := a7.withPerms noHeaderR (inSegsW (bSegs input))) (fl := f3)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun j hj => absurd hj (by simp)) (Nat.zero_le _) heq3 hr3
        (fun k8 c8 fl8 s8 bs ρr σ8 hσ8 hrd hregs8 hbuf8 hlen8 heq8 _ hr8 => by
          rcases b_safe_from_callInit ce hroot0 hrm hag hRes hregs8 hbuf8 hlen8 heq8 hr8 with hres | hst
          · exact .inl hres
          · exact .inr ⟨hargs, bs, ρr, hrd, hst, ⟨σ8, by rw [hσ2, hσ8, List.append_assoc]⟩⟩)
  · have hc : Condition.holds .ne .w64 (a7.readReg .rbx) (signExtend32 (UInt32.ofNat 1)) = true := by
      rw [hrbx]
      have hne : UInt64.ofNat argc ≠ 1 := by
        intro h
        have := congrArg UInt64.toNat h
        rw [toNat_small (by omega)] at this
        exact h1 this
      rw [bholds_ne, show signExtend32 (UInt32.ofNat 1) = 1 by decide]
      simpa using hne
    obtain ⟨f3, e7⟩ := b_safe_cmpI ce (b := 2) (j := 7) (by decide) (by rw [BBk.block_args]; rfl)
      (by rw [BBk.block_args]) a7 fl2 hc
    exact safeRun_through_bytes hag (hpre2 ⟫ e7) heq2 hr2 fun s3 heq3 _ _ hr3 =>
      .inl (b_safe_report ce .count hag heq3 hr3)

end Helpers

/-- The `ShellAt` view of a plain standard-input `Bytes.Certified` executable. -/
private def bytesAt {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input) :
    X86.Exe.Cells.ShellAt where
  prog := X86.Exe.Bytes.byteShellOf ce
  image := ce.bytes
  origin := ce.plan.placement.shellOffset
  ex := exportAt input.object ce.plan.placement
  valid := ce.shell
  fit := X86.Exe.Bytes.byte_file_fit ce

/-- Construct a `BytesShellCtx` for a plain standard-input `Bytes.Certified` executable. -/
def BytesShellCtx.ofBytes {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input) :
    BytesShellCtx input where
  P := bytesAt ce
  plan := ce.plan
  originEq := rfl
  exEq := rfl
  offsets64 := checked_offsets_ge64 ce.checked
  size := (X86.Exe.Bytes.byteFileFacts ce).size
  below := (X86.Exe.Bytes.byteFileFacts ce).below
  dataEnd := (X86.Exe.Bytes.byteFileFacts ce).dataEnd
  dataSlice := (X86.Exe.Bytes.byteFileFacts ce).data
  calls := ce.calls
  progSize := by
    change 49 ≤ (X86.Exe.Bytes.shell (X86.Exe.Bytes.byteSpec ce)).blocks.size
    rw [X86.Exe.Bytes.byteShell_size]; exact Nat.le_refl _
  blockEq _ _ := rfl
  layoutNums := X86.Exe.Bytes.byteLayout_numbers ce
  bufNums := X86.Exe.Bytes.byteBuffer_numbers ce
  fileText := X86.Exe.Bytes.byte_file_text ce
  initDriver := X86.Exe.Bytes.byteInitDriver ce
  rootSite := fun s₀ fl xmms => X86.Exe.Bytes.byteRootSite ce s₀ fl xmms
  initDriver_eq _ := rfl
  rootSite_eq _ _ _ := rfl
  initDriver_ok := X86.Exe.Bytes.byteInitDriver_ok ce
  rootDriver_ok := fun s₀ fl xmms => X86.Exe.Bytes.byteRootDriver_ok ce s₀ fl xmms
  sp_add8 := X86.Exe.Bytes.byte_sp_add8 ce
  ctx_sub48 := X86.Exe.Bytes.byteInitDriver_ctx_sub48 ce
  driver_unmapped := X86.Exe.Bytes.byteDriver_unmapped ce

private theorem byte_ctx_result {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input)
    {img : ByteArray} (hag : ExecAgree ce.bytes img) :
    CtxResultHook (BytesShellCtx.ofBytes ce) img := by
  intro k core fl s_img t_img σ hrbp hrsp heq hr
  let ctx := BytesShellCtx.ofBytes ce
  have h64 := ctx.origin_ge64
  have hb12 : 12 < ctx.P.prog.blocks.size := ctx.blk_lt (by decide)
  have hk12 : blockAt ctx.P.prog 12 = blockAt (X86.Exe.Bytes.shell (X86.Exe.Bytes.byteSpec ce)) 12 := rfl
  have e0 := IxCC.Exe.Cells.safe_movR h64 (segs := input.layout.segments) hb12 (j := 0) (d := .rax)
    (s := .rdx) (by rw [hk12, BBk.block_result]; rfl) core fl
  let c0 := core.setReg .rax (core.readReg .rdx)
  have e1 := IxCC.Exe.Cells.safe_movR h64 (segs := input.layout.segments) hb12 (j := 1) (d := .rcx)
    (s := .rdx) (by rw [hk12, BBk.block_result]; rfl) c0 fl
  let c1 := c0.setReg .rcx (c0.readReg .rdx)
  obtain ⟨f2, e2⟩ := IxCC.Exe.Cells.safe_alu h64 (segs := input.layout.segments) hb12 (j := 2)
    (by rw [hk12, BBk.block_result]; rfl) c1 fl
  let c2 := c1.writeReg .w32 .rcx (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
  have hres : SafeRunResult ctx.bytes img input.layout.segments ⟨core, ctx.P.addr 12 0, fl⟩ s_img t_img σ ∨ False := by
    cases hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) with
    | true =>
      obtain ⟨f3, e3⟩ := IxCC.Exe.Cells.safe_cmpI h64 (segs := input.layout.segments) hb12 (j := 3)
        (by rw [hk12, BBk.block_result]; rfl) (by rw [hk12, BBk.block_result]) c2 f2 hcond
      exact safeRun_through_bytes hag (IxCC.Exe.Cells.slink e0 (IxCC.Exe.Cells.slink e1 (IxCC.Exe.Cells.slink e2 e3)))
        heq hr fun s1 heq1 _ _ hr1 => .inl (b_safe_report ctx .notValue hag heq1 hr1)
    | false =>
      obtain ⟨f3, e3⟩ := IxCC.Exe.Cells.safe_cmpI h64 (segs := input.layout.segments) hb12 (j := 3)
        (by rw [hk12, BBk.block_result]; rfl) (by rw [hk12, BBk.block_result]) c2 f2 hcond
      exact safeRun_through_bytes hag (IxCC.Exe.Cells.slink e0 (IxCC.Exe.Cells.slink e1 (IxCC.Exe.Cells.slink e2 e3)))
        heq hr fun s1 heq1 _ _ hr1 => .inl (b_safe_tag ctx hag hrbp hrsp heq1 hr1)
  exact hres.elim id False.elim

/-- Master standard-input shell safe-run theorem: for any `ExecAgree` image, `HeaderEquiv` loader
state, and finite run, either `SafeRunResult` holds or the run has passed a `.stuck` `callBytes`. -/
theorem byte_shell_kept_safe {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    SafeRunResult ce.bytes img input.layout.segments s_core s_img t_img σ ∨
    (args = [] ∧
     ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
       objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck ∧
       startedB (fileBase + ce.plan.placement.dataOffset) ++ ρr <+: σ) :=
  bytes_ctx_kept_safe (BytesShellCtx.ofBytes ce) hroot0 hrm hag (byte_ctx_result ce hag) hload.1 habNH heq hr

/-- **Standard-input shell memory-safety (`Kept`) theorem** (works on both core and shipped images). -/
theorem byte_shell_kept {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ a, OutsideSegments input.layout.segments a → t_img.core.memory.bytes a = s_img.core.memory.bytes a) ∨
    (args = [] ∧
     ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
       objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck ∧
       startedB (fileBase + ce.plan.placement.dataOffset) ++ ρr <+: σ) :=
  (byte_shell_kept_safe ce hroot0 hrm hag hload habNH heq hr).elim (fun h => .inl h.2.2) .inr

/-- **Standard-input shell `Unspecified` exclusion** (works on both core and shipped images). -/
theorem byte_shell_trailer_unspecified {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img)
    (hu : Unspecified img t_img) :
    args = [] ∧
    ∃ bs ρr, ReadsTo (inputCap input.layout) [] (.eof bs) ρr ∧
      objByteCall (linkedOf input.object roots) ce.plan.placement.textSize input.result bs .stuck ∧
      startedB (fileBase + ce.plan.placement.dataOffset) ++ ρr <+: σ :=
  (byte_shell_kept_safe ce hroot0 hrm hag hload habNH heq hr).elim (fun h => absurd hu h.2.1) id

/-- **Standard-input shell trailer trace transfer theorem**: every finite trace on an
`ExecAgree`-equivalent image (such as a shipped `.ix.cert` file) satisfies the exact
same `ByteShows` specification as the core executable. -/
theorem byte_shell_trailer_sound {input : X86.Exe.Input} (ce : X86.Exe.Bytes.Certified input)
    {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : Plain.PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)}
    {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (ht : Trace img s_img σ) :
    ByteShows (linkedOf input.object roots) ce.plan.placement.textSize input.result
      (fileBase + ce.plan.placement.dataOffset) (inputCap input.layout) args σ := by
  have htr := SafeRunResult.toTrace
    (hup := fun {σ₀ σ'} hst hpre =>
      ⟨hst.1, let ⟨bs, ρr, hrd, ho, hp⟩ := hst.2; ⟨bs, ρr, hrd, ho, hp.trans hpre⟩⟩)
    (fun hr => byte_shell_kept_safe ce hroot0 hrm hag hload habNH heq hr) ht
  rcases htr with hcore | ⟨hargs, bs, ρr, hrd, hst, ⟨ρ', hρ'⟩⟩
  · exact byte_shell_sound ce hroot0 hrm (Loaded.withPerms hload _ _) hcore
  · exact .inr (.inr ⟨ρr ++ ρ', by rw [← hρ', List.append_assoc],
      .inr ⟨hargs, .inr ⟨.eof bs, ρr, ρ', hrd, rfl, .inr (.inr (.inr (.inr hst)))⟩⟩⟩)

/-! ## Section 6: End-to-End Trailer Soundness, `Kept`, and `¬ Unspecified` (All 4 Replay Paths) -/

private theorem behaviour_ne_diverges_invK {α : Type} {c : Nat → Result α} (hc : ClockMono c)
    {b : Behaviour α} (hb : behaviour c = b) (hne : b ≠ .diverges) :
    ∃ k, c k ≠ .timeout ∧ (c k).toBehaviour = b := by
  have hex : ∃ k, c k ≠ .timeout := Classical.byContradiction fun h => by
    have hall : ∀ k, c k = .timeout := fun k => Classical.byContradiction fun hk => h ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hall] at hb
    exact hne hb.symm
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, ?_⟩
  rw [← Sem.behaviour_of_ne_timeout hc hk, hb]

private theorem refines_backward_tripleK
    {c₁ c₂ : Nat → Result (Option Obs)} (h₁ : ClockMono c₁) (h₂ : ClockMono c₂)
    (href : Behaviour.Refines Eq (behaviour c₁) (behaviour c₂)) :
    (∀ k o, c₂ k = .ok o → (∃ k', c₁ k' = .ok o) ∨ (∃ k', c₁ k' = .stuck)) ∧
    (∀ k, c₂ k = .stuck → ∃ k', c₁ k' = .stuck) ∧
    (∀ k, c₂ k = .trap → (∃ k', c₁ k' = .trap) ∨ (∃ k', c₁ k' = .stuck)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k o hk
    have hb₂ : behaviour c₂ = .terminates o := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | terminates o' =>
      rw [h₁b] at href
      cases href with
      | terminates heq =>
        subst heq
        obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invK h₁ h₁b (by simp)
        cases hck : c₁ k' with
        | ok o'' => rw [hck] at hk'; cases hk'; exact .inl ⟨k', hck⟩
        | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invK h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | diverges => rw [h₁b] at href; cases href
    | trap => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .stuck := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invK h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ => rw [h₁b] at href; cases href
    | diverges => rw [h₁b] at href; cases href
    | trap => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href
  · intro k hk
    have hb₂ : behaviour c₂ = .trap := by
      rw [Sem.behaviour_of_ne_timeout h₂ (k := k) (by rw [hk]; simp), hk]; rfl
    rw [hb₂] at href
    cases h₁b : behaviour c₁ with
    | trap =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invK h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | trap => exact .inl ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | stuck =>
      obtain ⟨k', -, hk'⟩ := behaviour_ne_diverges_invK h₁ h₁b (by simp)
      cases hck : c₁ k' with
      | stuck => exact .inr ⟨k', hck⟩
      | _ => rw [hck] at hk'; cases hk'
    | terminates _ => rw [h₁b] at href; cases href
    | diverges => rw [h₁b] at href; cases href
    | resource _ => rw [h₁b] at href; cases href

private theorem callBytes_mono_linkedK (obj : ByteArray) (roots : List Linked.Root)
    (D : Driver) (site : Driver.Site) (r0 : Linked.Root) (bs : List UInt8) :
    ClockMono (callBytes (linkedOf obj roots D site) r0 bs) := by
  refine ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun v₀ => ?_
  cases X86.Exe.Bytes.layList (linkedOf obj roots D site).linked.driver v₀.2.bytes bs with
  | none => exact ClockMono.const _
  | some _ => exact ClockMono.bind (X86.ObjectEval.call_mono _ _ _ _ _) fun _ => ClockMono.const _

/-- Shared trailer driver turning per-call `Behaviour.Refines Eq` into simultaneously:
1. `ByteExeOutcomeT` on any `ExecAgree`-equivalent image `img`;
2. `OutsideSegments` preservation (`Kept`) on `img` (or `ByteSourceStuck`);
3. `Unspecified img` exclusion (only possible past `ByteSourceStuck`). -/
private theorem byte_exe_trailer_allT_of_ref
    {src : Src.Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {obj : ByteArray} {roots : List Linked.Root} {r0 : Linked.Root}
    {textSize : Nat} {ids : Exe.ByteArrayIds} {pArr pList : Src.Slot}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hobj : inp.object = obj)
    (hts : ce.checked.plan.placement.textSize = textSize)
    (hroot0 : roots[0]? = some r0)
    (hrm : Plain.PlainRootMatches inp r0)
    (hRef : ∀ (bs : List UInt8) (D : Driver) (site : Driver.Site),
      D.Ok textSize → (D.withSite site).Ok textSize →
      ∃ root vBa,
        (src.roots[0]?.map Prod.snd) = some root ∧
        Recheck.srcByteArray? src ids pArr pList bs = some vBa ∧
        Behaviour.Refines Eq
          (behaviour fun k => (Src.run src k root [vBa]).bind fun v =>
            Sem.viewResult view 0 (srcObsOf src checked v))
          (behaviour fun k => callBytes (linkedOf obj roots D site) r0 bs k))
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF src checked view ids pArr pList)
        (ByteSourceTraps src checked view ids pArr pList)
        (ByteSourceStuck src checked view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck src checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck src checked view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  have hStuckBack : ∀ {bs : List UInt8},
      objByteCall (linkedOf inp.object roots) ce.plan.placement.textSize inp.result bs .stuck →
      ByteSourceStuck src checked view ids pArr pList bs := by
    intro bs hst
    rw [hobj, hts] at hst
    obtain ⟨D, site, r', k, hr0, hD, hR, hcm⟩ := hst
    have hrEq : r' = r0 := Option.some.inj (hr0.symm.trans hroot0)
    subst r'
    obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
    have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
        Sem.viewResult view 0 (srcObsOf src checked v) :=
      ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
    obtain ⟨k', hstS⟩ := (refines_backward_tripleK hm1 (callBytes_mono_linkedK obj roots D site r0 bs) href).2.1 k hcm
    exact ⟨root, vBa, k', hroot, hvBa, hstS⟩
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    have hs := byte_shell_trailer_sound ce hroot0 hrm hag hload habNH heq hσ
    rw [hobj, hts] at hs
    refine ByteShows.refines_exeT hroot0 ?_ ?_ ?_ hs
    · intro bs D site k o hD hR hcall
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      rcases (refines_backward_tripleK hm1 (callBytes_mono_linkedK obj roots D site r0 bs) href).1
          k o hcall with ⟨k', hk'⟩ | ⟨k', hst⟩
      · left
        cases hr : Src.run src k' root [vBa] with
        | ok v =>
          rw [hr, Result.bind_ok] at hk'
          exact ⟨root, vBa, k', v, hroot, hvBa, hr, Sem.viewResult_eq_ok.1 hk'⟩
        | timeout | stuck | trap | resource _ => rw [hr] at hk'; cases hk'
      · right; exact ⟨root, vBa, k', hroot, hvBa, hst⟩
    · intro bs D site k hD hR hstC
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      obtain ⟨k', hst⟩ := (refines_backward_tripleK hm1 (callBytes_mono_linkedK obj roots D site r0 bs) href).2.1 k hstC
      exact ⟨root, vBa, k', hroot, hvBa, hst⟩
    · intro bs D site k hD hR htrC
      obtain ⟨root, vBa, hroot, hvBa, href⟩ := hRef bs D site hD hR
      have hm1 : ClockMono fun k => (Src.run src k root [vBa]).bind fun v =>
          Sem.viewResult view 0 (srcObsOf src checked v) :=
        ClockMono.bind (Src.run_mono src root [vBa]) fun _ => ClockMono.const _
      rcases (refines_backward_tripleK hm1 (callBytes_mono_linkedK obj roots D site r0 bs) href).2.2
          k htrC with ⟨k', htr⟩ | ⟨k', hst⟩
      · exact .inl ⟨root, vBa, k', hroot, hvBa, htr⟩
      · exact .inr ⟨root, vBa, k', hroot, hvBa, hst⟩
  · intro σ t_img hr
    rcases byte_shell_kept ce hroot0 hrm hag hload habNH heq hr with hkept | ⟨hargs, bs, ρr, hrd, hst, hpre⟩
    · exact .inl hkept
    · exact .inr ⟨hargs, bs, ρr, hrd, hStuckBack hst, hpre⟩
  · intro σ t_img hr hu
    obtain ⟨hargs, bs, ρr, hrd, hst, hpre⟩ := byte_shell_trailer_unspecified ce hroot0 hrm hag hload habNH heq hr hu
    exact ⟨hargs, bs, ρr, hrd, hStuckBack hst, hpre⟩

private theorem head_root_ty_eqK {cfg : Recheck.Config} {src : Src.Program}
    {cfgP : Cfg.Program} {lowered : Rt.Lowered} {roots : List Recheck.Root} {r : Recheck.Root}
    (hroots : roots = Recheck.rootsOf cfg src cfgP lowered
      ((List.range src.roots.length).zip (src.roots.zip (cfgP.exports.zip lowered.roots))))
    (hhead : roots.head? = some r) :
    (src.roots[0]?).bind (fun p => Recheck.rootTy src cfgP p.2) = r.ty := by
  rw [hroots, List.head?_eq_getElem?] at hhead
  cases hsrL : src.roots with
  | nil => simp [hsrL, Recheck.rootsOf] at hhead
  | cons x xs =>
    cases hceL : cfgP.exports with
    | nil => simp [hsrL, hceL, Recheck.rootsOf] at hhead
    | cons e es =>
      cases hlrL : lowered.roots with
      | nil => simp [hsrL, hceL, hlrL, Recheck.rootsOf] at hhead
      | cons y ys =>
        simp only [hsrL, hceL, hlrL, List.length_cons, List.range_succ_eq_map,
          List.zip_cons_cons, Recheck.rootsOf, List.getElem?_cons_zero, Option.some.injEq] at hhead
        rw [← hhead]; rfl

/-! ### 1. Zero-RC / Immortal `--stdin` trailer transfer & `Kept` -/

theorem byte_exe_trailer_allT {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.runBytes cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a layout = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.src a.checked a.front.view ids pArr pList)
        (ByteSourceTraps a.src a.checked a.front.view ids pArr pList)
        (ByteSourceStuck a.src a.checked a.front.view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.src a.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
  obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.runBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨f, -, hsrcF, -, -, -, -, -, hcfgF, hlowF, hroots⟩ := Recheck.runBytes_runLir h
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.runBytes_parts h
  have htyEq : (Recheck.rootOf a 0 fn sym).ty = r.ty := by
    show (a.front.src.roots[0]?).bind (fun p => Recheck.rootTy a.front.src a.front.cfg p.2) = r.ty
    rw [show a.front.src = a.src from rfl, show a.front.cfg = a.cfg from rfl, hsrcF, hcfgF]
    exact head_root_ty_eqK hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.rootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.cfg fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  exact byte_exe_trailer_allT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.sound_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.rootOf a 0 fn' sym' = Recheck.rootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hag hload habNH heq

/-! ### 2. Plain-RC `--stdin` trailer transfer & `Kept` -/

namespace Rc

theorem byte_exe_trailer_allT {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {ll : Rt.Rc.Array.ListLayout}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnifiedBytes cfg P c ll = .ok a)
    {art : Recheck.Artifact}
    (hsrcEq : art.src = a.front.src) (hchEq : art.checked = a.front.checked)
    (hcfgEq : art.cfg = a.front.cfg.base) (hrootsEq : art.roots = a.roots)
    (hobjEq : art.object = a.backend.object)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : (if a.front.fir.hasArrPrim then Exe.buildBytesArr art layout
      else Exe.buildBytes art layout) = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  have ⟨hinp, hlay', htySpec⟩ :
      inp = { object := art.object, root := r.symbol, arity := 1, result := inp.result, layout } ∧
      (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk art ids else Exe.byteListLayoutOk art ids) = true ∧
      match (generalizing := false) inp.result with
      | .nat => ∃ sig, r.ty = some (sig, .nat)
      | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
          sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
    cases harr : a.front.fir.hasArrPrim with
    | true =>
      simp only [harr, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytesArr_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytesArr_spec hf
      rw [hrootsEq] at hhead'
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      rw [hsrcEq] at hids'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
    | false =>
      simp only [harr, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
      rw [hrootsEq] at hhead'
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      rw [hsrcEq] at hids'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.RcReplay.runUnifiedBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, _, _, _, _, -, -, -, hemit, -⟩ := Recheck.RcReplay.runUnifiedBytes_parts h
  have htyEq : (Recheck.RcReplay.rootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eqK (Recheck.RcReplay.runUnifiedBytes_roots h) hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.RcReplay.rootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg.base fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp, hobjEq]) ce
  exact byte_exe_trailer_allT_of_ref (by rw [hinp, hobjEq]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.RcReplay.soundUnified_bytes_at h hhead hids hsrcEq hchEq hcfgEq hlay' hD hR pArr pList bs
      have hreq : Recheck.RcReplay.rootOf a 0 fn' sym' = Recheck.RcReplay.rootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hag hload habNH heq

end Rc

/-! ### 3. Zero-RC / Immortal `--opt --stdin` trailer transfer & `Kept` -/

namespace Opt

theorem byte_exe_trailer_allT {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOptBytes cfg P cert = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : Exe.buildBytes a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
  obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
  have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
  have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.OptReplay.runOptBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, -, -, -, hemit, -, hroots⟩ := Recheck.OptReplay.runOptBytes_parts h
  have htyEq : (Recheck.OptReplay.optBytesRootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eqK hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.OptReplay.optBytesRootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  exact byte_exe_trailer_allT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.OptReplay.soundOpt_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.OptReplay.optBytesRootOf a 0 fn' sym' =
          Recheck.OptReplay.optBytesRootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hag hload habNH heq

end Opt

/-! ### 4. Plain-RC `--opt --stdin` trailer transfer & `Kept` -/

namespace RcOpt

theorem byte_exe_trailer_allT {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRcBytes cfg P cert = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : (if a.front.fir.hasArrPrim then Exe.buildBytesArr a.toRecheckArtifact layout
      else Exe.buildBytes a.toRecheckArtifact layout) = .ok ⟨inp, ce⟩)
    {r : Recheck.Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.front.src r = some ids)
    (pArr pList : Src.Slot)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} {s_core s_img : ByteEval.State}
    (hload : Loaded ce.checked args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img) :
    (∀ {σ : List Sys}, Trace img s_img σ →
      ByteExeOutcomeT (srcByteEvalF a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceTraps a.front.src a.front.checked a.front.view ids pArr pList)
        (ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList)
        inp.result (fileBase + ce.checked.plan.placement.dataOffset) (inputCap inp.layout) args σ) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
      (∀ addr, OutsideSegments inp.layout.segments addr →
        t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
      (args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
    (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img → Unspecified img t_img →
      args = [] ∧ ∃ bs ρr, ReadsTo (inputCap inp.layout) [] (.eof bs) ρr ∧
        ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs ∧
        startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ) := by
  have ⟨hinp, hlay', htySpec⟩ :
      inp = { object := a.backend.object, root := r.symbol, arity := 1, result := inp.result, layout } ∧
      (if a.front.fir.hasArrPrim then Exe.byteArrLayoutOk a.toRecheckArtifact ids
        else Exe.byteListLayoutOk a.toRecheckArtifact ids) = true ∧
      match (generalizing := false) inp.result with
      | .nat => ∃ sig, r.ty = some (sig, .nat)
      | .enum n => ∃ sig idx ctors, r.ty = some (sig, .ind idx) ∧
          sig.inds[idx]? = some ctors ∧ ctors.length = n ∧ ctors.all List.isEmpty = true := by
    cases harr : a.front.fir.hasArrPrim with
    | true =>
      simp only [harr, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytesArr_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytesArr_spec hf
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
    | false =>
      simp only [harr, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      obtain ⟨r', hf, hinp⟩ := buildBytes_spec hb
      obtain ⟨hhead', ⟨ids', hids', hlay'⟩, htySpec⟩ := fragmentBytes_spec hf
      have hrEq : r' = r := Option.some.inj (hhead'.symm.trans hhead); subst r'
      have hidsEq : ids' = ids := Option.some.inj (hids'.symm.trans hids); subst ids'
      exact ⟨hinp, hlay', htySpec⟩
  obtain ⟨fn, sym, -, -, -, -, -, hparams, hsym, hlinked0⟩ := Recheck.OptReplay.runOptRcBytes_head_root h hhead
  obtain ⟨hrp1, -⟩ := Recheck.rootByteArrayIds?_spec hids
  obtain ⟨-, _, _, -, -, -, -, hemit, -, hroots⟩ := Recheck.OptReplay.runOptRcBytes_parts h
  have htyEq : (Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym).ty = r.ty :=
    head_root_ty_eqK hroots hhead
  have hrm : Plain.PlainRootMatches inp (Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym) :=
    ⟨by show sym = inp.root; rw [← hsym, hinp],
     by show Recheck.cfgParams a.front.cfg.base fn = inp.arity; rw [← hparams, hrp1, hinp],
     by rw [htyEq]; exact htySpec⟩
  have hts := byte_textSize_of_emit hemit (by rw [hinp]) ce
  exact byte_exe_trailer_allT_of_ref (by rw [hinp]) hts hlinked0 hrm
    (fun bs D site hD hR => by
      obtain ⟨fn', sym', vBa, hsrc0', hvBa, -, hlinked0', href⟩ :=
        Recheck.OptReplay.soundOptRc_bytes_at h hhead hids hlay' hD hR pArr pList bs
      have hreq : Recheck.OptReplay.rcOptBytesRootOf a 0 fn' sym' =
          Recheck.OptReplay.rcOptBytesRootOf a 0 fn sym :=
        Option.some.inj (hlinked0'.symm.trans hlinked0)
      rw [hreq] at href
      exact ⟨r.const, vBa, by simp [hsrc0'], hvBa, href⟩)
    hag hload habNH heq

end RcOpt

end IxCC.Exe.Bytes
