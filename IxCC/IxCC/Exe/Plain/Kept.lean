import IxCC.Exe.Plain.Exe
import IxCC.X86.Exe.Cert.TrailerProof

/-! # Plain Standalone Executable `Kept` (Tier 2) and Shipped-File Trailer Transfer

Proves two major properties of standalone shells (`X86.Exe.Code.shell` and
`X86.Exe.Machine.Code.shell`) and their verified `.ix.cert` executables:

1. **`Tier2` `Kept` for Plain executables:**
   For every finite run `Run ce.bytes s₀ σ t` (and more generally `Run img s_img σ t`
   for any fetch image `img` satisfying `ExecAgree ce.bytes img`), no byte outside
   `input.layout.segments` (`stackArea` and `region`) is ever modified unless the
   run has passed a `.stuck` object call (`plain_shell_kept`, `plain_exe_kept`,
   `Rc.plain_exe_kept`).
2. **Shipped-file trailer transfer for Plain and Machine executables:**
   For any shipped `.ix.cert` v1 trailered file passing `checkTrailer ce.bytes payload shipped = true`,
   every finite trace `Trace (shipped.extract 0 (alignUp ce.bytes.size 4096)) s_img σ`
   from any `HeaderEquiv` loader state satisfies the exact same `PlainExeOutcome`
   (`plain_shell_trailer_sound`, `plain_exe_trailer_sound`, `Rc.plain_exe_trailer_sound`)
   and `Unspecified` exclusion (`plain_exe_trailer_unspecified`, `Rc.plain_exe_trailer_unspecified`),
   composing directly with `Exe.Cert.verifyExeBytes_sound` (`verifyExeBytes_plain_trailer_sound`
   and `verifyExeBytes_machine_trailer_sound`). -/

set_option autoImplicit false

namespace IxCC.Exe.Plain

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Sem (Result Obs)
open PB

/-! ## Section 1: Plain Shell Address, Segment, and Safe-Step Wrappers -/

section Helpers
variable {input : X86.Exe.Input} (ce : X86.Exe.Certified input)

private abbrev pSegs (input : X86.Exe.Input) : List (Nat × Nat) := input.layout.segments

/-- Compose two `SafeByteRun`s when the first lands in `c₂.withPerms noHeaderR (inSegsW segs)`
and the second begins from `c₂` (since `SafeByteRun` overrides permissions on its start state). -/
private theorem slink {core : ByteArray} {segs : List (Nat × Nat)}
    {n m : Nat} {s₁ : ByteEval.State} {c₂ : Core} {rip₂ : Word} {fl₂ : ByteEval.Flags} {s₃ : ByteEval.State}
    (h₁ : SafeByteRun core segs n s₁ ⟨c₂.withPerms noHeaderR (inSegsW segs), rip₂, fl₂⟩)
    (h₂ : SafeByteRun core segs m ⟨c₂, rip₂, fl₂⟩ s₃) :
    SafeByteRun core segs (n + m) s₁ s₃ :=
  h₁.comp (by cases m with | zero => exact h₂ | succ _ => exact h₂)

local infixr:60 " ⟫ " => slink

private theorem p_offsets_ge64 :
    64 ≤ ce.plan.placement.textOffset ∧
    64 ≤ ce.plan.placement.dataOffset ∧
    64 ≤ ce.plan.placement.shellOffset :=
  checked_offsets_ge64 (Certified.checked ce)

private theorem p_addr_ge64 {b j : Nat} (hlt : plainAddr ce b j < fileBase + ce.bytes.size) :
    64 ≤ (paddr ce b j - fetchBase).toNat := by
  have hfit := plain_file_fit ce
  have hsh := (p_offsets_ge64 ce).2.2
  have heq : paddr ce b j =
      UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
        Shell.blockOffset (plainShellOf ce) b + Shell.instrOffset (blockAt (plainShellOf ce) b) j)) := rfl
  rw [heq, fetch_index (by unfold plainAddr at hlt; omega)]
  omega

private theorem p_notHeader_of_ge_dataBase {a : Word} (h : dataBase ≤ a.toNat) : ¬ HeaderAddr a := by
  intro hh
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have := hh.2
  omega

private theorem p_inStack_of_bounds {a : Word}
    (hlo : dataBase ≤ a.toNat) (hhi : a.toNat < dataBase + input.layout.stackArea) :
    ¬ OutsideSegments (pSegs input) a := by
  intro hout
  have := hout (dataBase, input.layout.stackArea) List.mem_cons_self
  omega

private theorem p_inRegion_of_bounds {a : Word}
    (hlo : input.layout.regionStart ≤ a.toNat)
    (hhi : a.toNat < input.layout.regionStart + alignUp input.layout.region 0x1000) :
    ¬ OutsideSegments (pSegs input) a := by
  intro hout
  have := hout (input.layout.regionStart, alignUp input.layout.region 0x1000)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  omega

include ce in
private theorem p_scratch_bounds {k : Nat} (hk : k < 256) :
    (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat = input.layout.stackTop + k ∧
    dataBase ≤ (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat ∧
    (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat < dataBase + input.layout.stackArea := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hto : (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k).toNat = input.layout.stackTop + k := by
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  exact ⟨hto, by omega, by omega⟩

include ce in
private theorem p_scratch_inStack {k : Nat} (hk : k < 256) :
    ¬ OutsideSegments (pSegs input) (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, h2⟩ := p_scratch_bounds ce hk
  p_inStack_of_bounds h1 h2

include ce in
private theorem p_scratch_notHeader {k : Nat} (hk : k < 256) :
    ¬ HeaderAddr (UInt64.ofNat input.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, _⟩ := p_scratch_bounds ce hk
  p_notHeader_of_ge_dataBase h1

include ce in
private theorem p_shellTop_sub8_eq :
    UInt64.ofNat input.layout.shellTop - 8 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 248 := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat input.layout.shellTop).toNat = input.layout.shellTop := toNat_small (by omega)
  have h2 : (8 : Word).toNat = 8 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
  rw [← UInt64.ofNat_add, toNat_small (by omega)]
  omega

include ce in
private theorem p_shellTop_sub8_inStack {j : Nat} (hj : j < 8) :
    ¬ OutsideSegments (pSegs input) (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [p_shellTop_sub8_eq ce, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact p_scratch_inStack ce (by omega)

include ce in
private theorem p_shellTop_sub8_notHeader {j : Nat} (hj : j < 8) :
    ¬ HeaderAddr (UInt64.ofNat input.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [p_shellTop_sub8_eq ce, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact p_scratch_notHeader ce (by omega)

include ce in
private theorem p_budget_inRegion {j : Nat} (hj : j < 8) :
    ¬ OutsideSegments (pSegs input) (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 + UInt64.ofNat j) := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have hto : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 + UInt64.ofNat j).toNat =
      input.layout.regionStart + 16 + j := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add, toNat_small (by omega)]; omega
  exact p_inRegion_of_bounds (by omega) (by omega)

private theorem p_driver_mapped_safe (ret : Nat) (init : Word → UInt8) (fl : ByteEval.Flags) (other : GPR → Word)
    {a : Word} (hm : (input.layout.driverAt ce.plan.placement.textOffset ret init fl other).mapped a = true) :
    noHeaderR a = true ∧ inSegsW (pSegs input) a = true := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hregAl := le_alignUp input.layout.region 0x1000 (by decide)
  have h1 : (UInt64.ofNat input.layout.regionStart).toNat = input.layout.regionStart := toNat_small (by omega)
  have h2 : (UInt64.ofNat input.layout.region).toNat = input.layout.region := toNat_small (by omega)
  have h3 : (UInt64.ofNat (input.layout.stackTop - 8)).toNat = input.layout.stackTop - 8 := toNat_small (by omega)
  have h4 : (UInt64.ofNat input.layout.budget).toNat = input.layout.budget := toNat_small (by omega)
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, Layout.driverAt, h1, h2, h3, h4,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  rcases hm with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact ⟨noHeaderR_true_iff.mpr (p_notHeader_of_ge_dataBase (by omega)),
      inSegsW_true_iff.mpr (p_inRegion_of_bounds hlo (by omega))⟩
  · exact ⟨noHeaderR_true_iff.mpr (p_notHeader_of_ge_dataBase (by omega)),
      inSegsW_true_iff.mpr (p_inStack_of_bounds (by omega) (by omega))⟩

private theorem p_signExtend32_ofNat {d : Nat} (hd : d < 2 ^ 31) :
    signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
  have hd32 : (UInt32.ofNat d).toNat = d := UInt32.toNat_ofNat_of_lt' (by show d < 4294967296; omega)
  have hlt32 : UInt32.ofNat d < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hd32]; show d < 2147483648; omega
  simp only [signExtend32, hlt32, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, hd32, toNat_small (by omega)]

private theorem p_eval_at (c : Core) (r : GPR) {d : Nat} (hd : d < 2 ^ 31) :
    (SB.at_ r d).eval c = c.readReg r + UInt64.ofNat d := by
  show c.readReg r + 0 + signExtend32 (UInt32.ofNat d) = _
  rw [p_signExtend32_ofNat hd, UInt64.add_zero]

private theorem p_strict_read? {m : Memory} {w : Width} {a : Word}
    (h : ∀ j < w.bytes, ¬ HeaderAddr (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW (pSegs input))).read? w a = .ok (m.read w a) := by
  unfold Memory.read?
  have hra : Memory.rangeAllowed noHeaderR a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => noHeaderR_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hra, ↓reduceIte]
  unfold Memory.read
  change Except.ok ((m.withPerms noHeaderR (inSegsW (pSegs input))).readLittle a w.bytes) = _
  rw [ByteAgree.readLittle_withPerms]

private theorem p_strict_write? {m : Memory} {w : Width} {a v : Word}
    (h : ∀ j < w.bytes, ¬ OutsideSegments (pSegs input) (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW (pSegs input))).write? w a v =
      .ok ((m.write w a v).withPerms noHeaderR (inSegsW (pSegs input))) := by
  unfold Memory.write?
  have hwa : Memory.rangeAllowed (inSegsW (pSegs input)) a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => inSegsW_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hwa, ↓reduceIte]
  unfold Memory.write
  change Except.ok ((m.withPerms noHeaderR (inSegsW (pSegs input))).writeLittle a v w.bytes) = _
  rw [ByteAgree.writeLittle_withPerms]; rfl

private theorem p_safe_movI {b j : Nat} (hb : b < 48) {r : GPR} {v : Nat}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.mI r v))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg r (UInt64.ofNat v)).withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hst := pstep_movI ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_movR {b j : Nat} (hb : b < 48) {d s : GPR}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.mR d s))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg d (core.readReg s)).withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hst := pstep_movR ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_lea {b j : Nat} (hb : b < 48) {r : GPR} {a : MemAddr}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (.instr (Instr.lea r a)))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg r (a.eval core)).withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hst := pstep_lea ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_alu {b j : Nat} (hb : b < 48) {op : AluOp} {w : Width} {r : GPR} {src : AluSource}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (.instr (Instr.alu op w r src)))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.writeReg w r (op.eval (core.readReg r) (src.eval core))).withPerms noHeaderR (inSegsW (pSegs input)),
       paddr ce b (j + 1), fl'⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases src <;> cases h)
  obtain ⟨fl', hst⟩ := pstep_alu ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  rw [ByteAgree.withPerms_writeReg] at hst
  exact ⟨fl', SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩⟩

private theorem p_safe_shr {b j : Nat} (hb : b < 48) {r : GPR} {v : Nat}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? =
      some (.instr (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)])))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg r ⟨(ShiftOp.shr.apply .w64 (core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl'⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  obtain ⟨fl', hst⟩ := pstep_shr ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  exact ⟨fl', SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩⟩

private theorem p_safe_umul64 {b j : Nat} (hb : b < 48) {r : GPR}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (.instr (.op (Op.mulM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags) :
    let prod := (core.readReg r).toNat * (core.readReg .rax).toNat
    ∃ fl', SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨((core.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64))).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl'⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  obtain ⟨fl', hst⟩ := pstep_umul64 ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl
  exact ⟨fl', SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩⟩

private theorem p_safe_div64 {b j : Nat} (hb : b < 48) {r : GPR}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (.instr (.op (Op.divM .w64) [.reg r])))
    (core : Core) (fl : ByteEval.Flags)
    (hhi : core.readReg .rdx = 0) (hd : 0 < (core.readReg r).toNat) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨((core.setReg .rax (UInt64.ofNat ((core.readReg .rax).toNat / (core.readReg r).toNat))).setReg
        .rdx (UInt64.ofNat ((core.readReg .rax).toNat % (core.readReg r).toNat))).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl'⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  obtain ⟨fl', hst⟩ := pstep_div64 ce hb hi (core.withPerms noHeaderR (inSegsW (pSegs input))) fl hhi hd
  exact ⟨fl', SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩⟩

private theorem p_safe_load64 {b j : Nat} (hb : b < 48) {r : GPR} {a : MemAddr}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.ld r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (a.eval core + UInt64.ofNat k)) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg r (core.memory.read64 (a.eval core))).withPerms noHeaderR (inSegsW (pSegs input)),
       paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hr : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64? (a.eval core) =
      .ok (core.memory.read64 (a.eval core)) := p_strict_read? (input := input) hnh
  have hx := exec_load64 ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩ r a
    (Shell.Instr.size (SB.ld r a))
  dsimp only [Core.withPerms] at hx
  have hev : a.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } = a.eval core := rfl
  rw [hev, hr] at hx
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, pstep_ok ce hb hi (fun t h => by cases h) rfl hx⟩

private theorem p_safe_load8 {b j : Nat} (hb : b < 48) {r : GPR} {a : MemAddr}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.ld8 r a))
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ¬ HeaderAddr (a.eval core)) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg r (Width.w8.truncate (core.memory.read .w8 (a.eval core)))).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hr : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).read? .w8 (a.eval core) =
      .ok (core.memory.read .w8 (a.eval core)) :=
    p_strict_read? (input := input) (fun k hk => by
      have hk0 : k = 0 := by simp [Width.bytes] at hk; omega
      subst hk0; simpa using hnh)
  have hx := exec_load8 ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩ r a
    (Shell.Instr.size (SB.ld8 r a))
  dsimp only [Core.withPerms] at hx
  have hev : a.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } = a.eval core := rfl
  rw [hev, hr] at hx
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, pstep_ok ce hb hi (fun t h => by cases h) rfl hx⟩

private theorem p_safe_store64 {b j : Nat} (hb : b < 48) {a : MemAddr} {r : GPR}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.st a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments (pSegs input) (a.eval core + UInt64.ofNat k)) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w64 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hw : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).write64? (a.eval core) (core.readReg r) =
      .ok ((core.memory.write .w64 (a.eval core) (core.readReg r)).withPerms noHeaderR (inSegsW (pSegs input))) :=
    p_strict_write? (input := input) hseg
  have hx := exec_store64 ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩ a r
    (Shell.Instr.size (SB.st a r))
  dsimp only [Core.withPerms] at hx
  have hev : a.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } = a.eval core := rfl
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } : Core).readReg r = core.readReg r := rfl
  rw [hev, hrr, hw] at hx
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, pstep_ok ce hb hi (fun t h => by cases h) rfl hx⟩

private theorem p_safe_store8 {b j : Nat} (hb : b < 48) {a : MemAddr} {r : GPR}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (SB.st8 a r))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ¬ OutsideSegments (pSegs input) (a.eval core)) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨({ core with memory := core.memory.write .w8 (a.eval core) (core.readReg r) }).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce b (j + 1), fl⟩ := by
  have hlt := plainAddr_in ce hb hi (fun t h => by cases h)
  have hw : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).write? .w8 (a.eval core) (core.readReg r) =
      .ok ((core.memory.write .w8 (a.eval core) (core.readReg r)).withPerms noHeaderR (inSegsW (pSegs input))) :=
    p_strict_write? (input := input) (fun k hk => by
      have hk0 : k = 0 := by simp [Width.bytes] at hk; omega
      subst hk0; simpa using hseg)
  have hx := exec_store8 ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩ a r
    (Shell.Instr.size (SB.st8 a r))
  dsimp only [Core.withPerms] at hx
  have hev : a.eval { registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } = a.eval core := rfl
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } : Core).readReg r = core.readReg r := rfl
  rw [hev, hrr, hw] at hx
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, pstep_ok ce hb hi (fun t h => by cases h) rfl hx⟩

private theorem p_safe_jump {b j : Nat} (hb : b < 48)
    (hsz : (blockAt (plainShellOf ce) b).instructions.size = j)
    {t : Nat} (hterm : (blockAt (plainShellOf ce) b).terminator = SB.jmp t)
    (core : Core) (fl : ByteEval.Flags) (ht : t < 48 := by decide) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce t 0, fl⟩ := by
  have hlt : plainAddr ce b j < fileBase + ce.bytes.size := hsz ▸ plainAddr_term_in ce hb
  have hst := pstep_jump ce hb hterm (s := ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩) (by rw [hsz])
  rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at hst
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_call {b j : Nat} (hb : b < 48) {t : Nat}
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some (.instr (.call (UInt32.ofNat t))))
    (core : Core) (fl : ByteEval.Flags)
    (hseg : ∀ k < 8, ¬ OutsideSegments (pSegs input) (core.readReg .rsp - 8 + UInt64.ofNat k))
    (ht : t < 48 := by decide) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨({ core.setReg .rsp (core.readReg .rsp - 8) with
          memory := core.memory.write .w64 (core.readReg .rsp - 8) (paddr ce b (j + 1)) }).withPerms
        noHeaderR (inSegsW (pSegs input)), paddr ce t 0, fl⟩ := by
  have hlt : plainAddr ce b j < fileBase + ce.bytes.size := by
    have hm := ce.shell.instr b _ (plainShell_get ce hb) j _ hi
    simp only [Shell.instrMatches, Shell.targets, Bool.and_eq_true] at hm
    have hd := decodeAt_lt (decodes_some hm.2)
    have hbo : Shell.blockOffset (plainShellOf ce) b =
        Shell.blockOffset (input.frame.code (fileBase + ce.plan.placement.dataOffset)) b := rfl
    unfold plainAddr; omega
  have hst := pstep_call ce hb hi (s := ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩) rfl
  have hw : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).write64?
      (core.readReg .rsp - 8) (paddr ce b (j + 1)) =
      .ok ((core.memory.write .w64 (core.readReg .rsp - 8) (paddr ce b (j + 1))).withPerms
        noHeaderR (inSegsW (pSegs input))) := p_strict_write? (input := input) hseg
  rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at hst
  dsimp only [Core.withPerms] at hst
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } : Core).readReg .rsp = core.readReg .rsp := rfl
  rw [hrr, hw] at hst
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_ret {b j : Nat} (hb : b < 48)
    (hsz : (blockAt (plainShellOf ce) b).instructions.size = j)
    (hterm : (blockAt (plainShellOf ce) b).terminator = .ret)
    (core : Core) (fl : ByteEval.Flags)
    (hnh : ∀ k < 8, ¬ HeaderAddr (core.readReg .rsp + UInt64.ofNat k)) :
    SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce b j, fl⟩
      ⟨(core.setReg .rsp (core.readReg .rsp + 8)).withPerms noHeaderR (inSegsW (pSegs input)),
       core.memory.read64 (core.readReg .rsp), fl⟩ := by
  have hlt : plainAddr ce b j < fileBase + ce.bytes.size := hsz ▸ plainAddr_term_in ce hb
  have hst := pstep_ret ce hb hterm (s := ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce b j, fl⟩) (by rw [hsz])
  have hr : (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64? (core.readReg .rsp) =
      .ok (core.memory.read64 (core.readReg .rsp)) := p_strict_read? (input := input) hnh
  dsimp only [Core.withPerms] at hst
  have hrr : ({ registers := core.registers, memory := core.memory.withPerms noHeaderR (inSegsW (pSegs input)), xmms := core.xmms } : Core).readReg .rsp = core.readReg .rsp := rfl
  rw [hrr, hr] at hst
  exact SafeByteRun.one ⟨p_addr_ge64 ce hlt, hst⟩

private theorem p_safe_ifNz {b j : Nat} (hb : b < 48)
    (hsz : (blockAt (plainShellOf ce) b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt (plainShellOf ce) b).terminator = SB.ifNz r t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : (core.readReg r != 0) = taken)
    (ht : t < 48 := by decide) (hf : f < 48 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) (if taken then 2 else 3) ⟨core, paddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (if taken then t else f) 0, fl'⟩ := by
  have hex := exec_test ((⟨core, paddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input))) r r
    (Encode.encodeOp { mn := .test, w := .w64, form := .MR } [.reg r, .reg r]).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := pSegs input) ce.shell (p_offsets_ge64 ce).2.2 (plain_file_fit ce) (plainShell_get ce hb)
    hterm (s := ⟨core, paddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r))
    hex (taken := taken) (by rw [test_ne_self, htk])
  cases taken with
  | true =>
    have h' : SafeByteRun ce.bytes (pSegs input) 2 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat t).toNat 0,
         ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r)⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨_, h'⟩
  | false =>
    have h' : SafeByteRun ce.bytes (pSegs input) 3 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat f).toNat 0,
         ByteEval.aluFlags .and .w64 (core.readReg r) (core.readReg r)⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨_, h'⟩

private theorem p_safe_cmpI {b j : Nat} (hb : b < 48)
    (hsz : (blockAt (plainShellOf ce) b).instructions.size = j)
    {r : GPR} {v : Nat} {c : Condition} {t f : Nat}
    (hterm : (blockAt (plainShellOf ce) b).terminator = SB.cmpI r v c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (signExtend32 (UInt32.ofNat v)) = taken)
    (ht : t < 48 := by decide) (hf : f < 48 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) (if taken then 2 else 3) ⟨core, paddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW (pSegs input)))
  have hex := exec_compare cmp ((⟨core, paddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input)))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := pSegs input) ce.shell (p_offsets_ge64 ce).2.2 (plain_file_fit ce) (plainShell_get ce hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, paddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have h' : SafeByteRun ce.bytes (pSegs input) 2 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat t).toNat 0, fl'⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨fl', h'⟩
  | false =>
    have h' : SafeByteRun ce.bytes (pSegs input) 3 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat f).toNat 0, fl'⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨fl', h'⟩

private theorem p_safe_cmpR {b j : Nat} (hb : b < 48)
    (hsz : (blockAt (plainShellOf ce) b).instructions.size = j)
    {r s : GPR} {c : Condition} {t f : Nat}
    (hterm : (blockAt (plainShellOf ce) b).terminator = SB.cmpR r s c t f)
    (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : c.holds .w64 (core.readReg r) (core.readReg s) = taken)
    (ht : t < 48 := by decide) (hf : f < 48 := by decide) :
    ∃ fl', SafeByteRun ce.bytes (pSegs input) (if taken then 2 else 3) ⟨core, paddr ce b j, fl⟩
      ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (if taken then t else f) 0, fl'⟩ := by
  let cmp : Compare := { width := .w64, left := r, right := .reg s }
  let fl' := cmp.flags (core.withPerms noHeaderR (inSegsW (pSegs input)))
  have hex := exec_compare cmp ((⟨core, paddr ce b j, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input)))
    (Encode.encodeOp cmp.row.1 cmp.row.2).size
  dsimp only [ByteEval.State.withPerms] at hex
  have h := safe_run_branch (segs := pSegs input) ce.shell (p_offsets_ge64 ce).2.2 (plain_file_fit ce) (plainShell_get ce hb)
    (o := cmp.row.1) (args := cmp.row.2) (cond := c) (yes := UInt32.ofNat t) (no := UInt32.ofNat f)
    hterm (s := ⟨core, paddr ce b j, fl⟩) (by rw [hsz]; rfl) (core := core)
    (fl := fl') hex (taken := taken) (by rw [compare_test]; exact congrArg some htk)
  cases taken with
  | true =>
    have h' : SafeByteRun ce.bytes (pSegs input) 2 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat t).toNat 0, fl'⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show t < 4294967296; omega)] at h'
    exact ⟨fl', h'⟩
  | false =>
    have h' : SafeByteRun ce.bytes (pSegs input) 3 ⟨core, paddr ce b j, fl⟩
        ⟨core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (UInt32.ofNat f).toNat 0, fl'⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    rw [UInt32.toNat_ofNat_of_lt' (by show f < 4294967296; omega)] at h'
    exact ⟨fl', h'⟩

private theorem p_safe_parseAdd (core : Core) (fl : ByteEval.Flags) {taken : Bool}
    (htk : decide ((core.readReg .rax).toNat + (core.readReg .rcx).toNat ≥ 2 ^ 64) = taken) :
    let core' := core.setReg .rax (core.readReg .rax + core.readReg .rcx)
    let fl' := ByteEval.aluFlags .add .w64 (core.readReg .rax) (core.readReg .rcx)
    SafeByteRun ce.bytes (pSegs input) (if taken then 2 else 3) ⟨core, paddr ce 28 0, fl⟩
      ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce (if taken then 29 else 30) 0, fl'⟩ := by
  intro core' fl'
  have hadd := exec_add64_mr ((⟨core, paddr ce 28 0, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input)))
    .rax .rcx (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx]).size
  have hadd' : ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx],
      (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx]).size⟩
      ((⟨core, paddr ce 28 0, fl⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input))) =
      .ok ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)),
        (⟨core, paddr ce 28 0, fl⟩ : ByteEval.State).rip +
          UInt64.ofNat (Encode.encodeOp { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx]).size,
        fl'⟩ := by
    simpa [ByteEval.State.withPerms, Core.withPerms, Core.setReg, Core.readReg, core', fl'] using hadd
  have htest : fl'.test .unsignedLt = some taken := by
    rw [show fl' = ByteEval.aluFlags .add .w64 (core.readReg .rax) (core.readReg .rcx) from rfl,
      add64_carry_test, htk]
  have hterm : (blockAt (plainShellOf ce) 28).terminator =
      .branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt
        (UInt32.ofNat 29) (UInt32.ofNat 30) .rel32 := by
    rw [PB.block_parseAdd]
  have hsz : (blockAt (plainShellOf ce) 28).instructions.size = 0 := by rw [PB.block_parseAdd]; rfl
  have h := safe_run_branch (segs := pSegs input) ce.shell (p_offsets_ge64 ce).2.2 (plain_file_fit ce)
    (plainShell_get ce (b := 28) (by decide))
    (o := { mn := .add, w := .w64, form := .MR }) (args := [.reg .rax, .reg .rcx])
    (cond := .unsignedLt) (yes := UInt32.ofNat 29) (no := UInt32.ofNat 30)
    hterm (s := ⟨core, paddr ce 28 0, fl⟩) (by rw [hsz]; rfl) (core := core') (fl := fl') hadd' htest
  cases taken with
  | true =>
    have heq : UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
        Shell.blockOffset (plainShellOf ce) (UInt32.ofNat 29).toNat)) = paddr ce 29 0 := by
      rw [show (UInt32.ofNat 29).toNat = 29 from rfl]
      unfold paddr; rw [plainAddr_zero]
    have h' : SafeByteRun ce.bytes (pSegs input) 2 ⟨core, paddr ce 28 0, fl⟩
        ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)),
         UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
           Shell.blockOffset (plainShellOf ce) (UInt32.ofNat 29).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact h'
  | false =>
    have heq : UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
        Shell.blockOffset (plainShellOf ce) (UInt32.ofNat 30).toNat)) = paddr ce 30 0 := by
      rw [show (UInt32.ofNat 30).toNat = 30 from rfl]
      unfold paddr; rw [plainAddr_zero]
    have h' : SafeByteRun ce.bytes (pSegs input) 3 ⟨core, paddr ce 28 0, fl⟩
        ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)),
         UInt64.ofNat (fileBase + (ce.plan.placement.shellOffset +
           Shell.blockOffset (plainShellOf ce) (UInt32.ofNat 30).toNat)), fl'⟩ := h
    rw [heq] at h'
    exact h'

private theorem p_safe_sys {b j : Nat} (hb : b < 48)
    (hi : (blockAt (plainShellOf ce) b).instructions[j]? = some .syscall)
    {s : ByteEval.State} (hrip : s.rip = paddr ce b j)
    (hdoc : Documented s)
    (hbuf : s.core.readReg .rax = 1 →
      ∀ i < (s.core.readReg .rdx).toNat, ¬ HeaderAddr (s.core.readReg .rsi + UInt64.ofNat i)) :
    SafeSysStep ce.bytes s := by
  obtain ⟨-, hsys, -⟩ := psyscall_at ce hb hi hrip
  have hlt1 : (s.rip - fetchBase).toNat + 1 < ce.bytes.size := by
    by_cases h : (s.rip - fetchBase).toNat + 1 < ce.bytes.size
    · exact h
    · exfalso
      have hnone := getElem?_neg ce.bytes ((s.rip - fetchBase).toNat + 1) h
      unfold syscallAt at hsys
      rw [hnone] at hsys
      cases hsys.2
  have hlt0 : plainAddr ce b j < fileBase + ce.bytes.size := by
    have hm := ce.shell.instr b _ (plainShell_get ce hb) j _ hi
    simp only [Shell.instrMatches, Bool.and_eq_true, beq_iff_eq] at hm
    have hbo : Shell.blockOffset (plainShellOf ce) b =
        Shell.blockOffset (input.frame.code (fileBase + ce.plan.placement.dataOffset)) b := rfl
    let off := ce.plan.placement.shellOffset + Shell.blockOffset (plainShellOf ce) b +
        Shell.instrOffset (blockAt (plainShellOf ce) b) j
    have hlt_off : off < ce.bytes.size := by
      by_cases hlt' : off < ce.bytes.size
      · exact hlt'
      · exfalso
        have hnone := getElem?_neg ce.bytes off hlt'
        rw [← hbo] at hm
        have h1 : ce.bytes[off]? = some 15 := hm.1.2
        rw [hnone] at h1
        cases h1
    unfold plainAddr; omega
  exact ⟨by rw [hrip]; exact p_addr_ge64 ce hlt0, hlt1, hsys, hdoc, hbuf⟩

/-! ## Section 2: Safe Simulation of Exit, Write Loop, Report, Fail, Render, and Result -/

private theorem p_safe_exit {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, paddr ce 17 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 17 0, fl⟩ s_img t_img σ := by
  have e0 := p_safe_movI ce (b := 17) (j := 0) (by decide) (r := .rax) (v := 60)
    (by rw [PB.block_exit]; rfl) core fl
  have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 17 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag e0 heq hr fun s_img1 heq1 _ _ hr1 => by
      have hsys : SafeSysStep ce.bytes
          ⟨(core.setReg .rax 60).withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 17 1, fl⟩ :=
        p_safe_sys ce (b := 17) (j := 1) (by decide) (by rw [PB.block_exit]; rfl) rfl
          (.inr (.inr (.inr rfl))) (fun h => by change (60 : Word) = 1 at h; cases h)
      exact .inl (safeRun_at_exit hag hsys rfl heq1 hr1)
  exact hres.elim id False.elim

private theorem p_safe_write_loop {img : ByteArray} (hag : ExecAgree ce.bytes img) :
    ∀ (k : Nat) {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
      {retAddr : Word},
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr →
      (∀ i < (core.readReg .rdx).toNat, ¬ HeaderAddr (core.readReg .rsi + UInt64.ofNat i)) →
      HeaderEquiv ⟨core, paddr ce 18 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      (∀ {k' : Nat} {c' : Core} {fl' : ByteEval.Flags} {si' : ByteEval.State} {σ' : List Sys},
        c'.readReg .rsp = UInt64.ofNat input.layout.shellTop →
        c'.readReg .r15 = core.readReg .r15 →
        c'.memory.bytes = core.memory.bytes →
        HeaderEquiv ⟨c', retAddr, fl'⟩ si' →
        Cert.RunN img k' si' σ' t_img →
        SafeRunResult ce.bytes img (pSegs input) ⟨c', retAddr, fl'⟩ si' t_img σ') →
      SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 18 0, fl⟩ s_img t_img σ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro core fl s_img t_img σ retAddr hrsp hret hbuf heq hr hcont
    by_cases hdx0 : core.readReg .rdx = 0
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
        rw [hdx0]; decide
      obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 18) (j := 0) (by decide) (by rw [PB.block_write]; rfl)
        (by rw [PB.block_write]) core fl hc18
      have e2 := p_safe_ret ce (b := 21) (j := 0) (by decide) (by rw [PB.block_writeRet]; rfl)
        (by rw [PB.block_writeRet]) core f1
        (fun j hj => by rw [hrsp]; exact p_shellTop_sub8_notHeader ce hj)
      have hsp8 : core.readReg .rsp + 8 = UInt64.ofNat input.layout.shellTop := by
        rw [hrsp]; exact UInt64.sub_add_cancel _ _
      have hret' : core.memory.read64 (core.readReg .rsp) = retAddr := by rw [hrsp]; exact hret
      rw [hsp8, hret'] at e2
      have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img' heq' _ _ hr' =>
          .inl (hcont rfl rfl rfl heq' hr')
      exact hres.elim id False.elim
    · have hc18 : Condition.holds .eq .w64 (core.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, pholds_eq]; simpa using hdx0
      obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 18) (j := 0) (by decide) (by rw [PB.block_write]; rfl)
        (by rw [PB.block_write]) core fl hc18
      have e2 := p_safe_movI ce (b := 19) (j := 0) (by decide) (r := .rax) (v := 1)
        (by rw [PB.block_writeSys]; rfl) core f1
      let c1 := core.setReg .rax 1
      have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 18 0, fl⟩ s_img t_img σ ∨ False :=
        safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s_img1 heq1 _ hle1 hr1 => by
          have hsys : SafeSysStep ce.bytes
              ⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 19 1, f1⟩ :=
            p_safe_sys ce (b := 19) (j := 1) (by decide) (by rw [PB.block_writeSys]; rfl) rfl
              (.inr (.inr (.inl rfl))) (fun _ => hbuf)
          exact safeRun_through_sys hag hsys heq1 hr1 fun k' ev σ' u_core u_img hk' hσ' hsc heqU hbytesU hrU => by
            obtain ⟨-, -, hnext19⟩ := psyscall_at ce (b := 19) (j := 1) (by decide)
              (by rw [PB.block_writeSys]; rfl) (s := ⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 19 1, f1⟩) rfl
            -- Extract the `returned` state from `hsc` (must be `.write`)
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
                let uC := (returned ⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 19 1, f1⟩ r rcx r11 flW).core
                have huEq : returned ((⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 19 1, f1⟩ : ByteEval.State).withPerms
                    noHeaderR (inSegsW (pSegs input))) r rcx r11 flW =
                    ⟨uC, paddr ce 19 2, flW⟩ := by
                  show ByteEval.State.mk uC (paddr ce 19 1 + 2) flW = ⟨uC, paddr ce 19 2, flW⟩
                  rw [show paddr ce 19 1 + 2 = paddr ce 19 2 from hnext19]
                rw [huEq] at heqU ⊢
                have haxU : uC.readReg .rax = r := rfl
                have hdxU : uC.readReg .rdx = core.readReg .rdx := rfl
                have hsiU : uC.readReg .rsi = core.readReg .rsi := rfl
                have hrspU : uC.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 := hrsp
                have hretU : uC.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr := by
                  change (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
                  unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret
                cases hle0 : Condition.holds .signedLe .w64 (uC.readReg .rax) (signExtend32 (UInt32.ofNat 0)) with
                | true =>
                  obtain ⟨f2, e3⟩ := p_safe_cmpI ce (b := 19) (j := 2) (by decide)
                    (by rw [PB.block_writeSys]; rfl) (by rw [PB.block_writeSys]) uC flW hle0
                  have e4 := p_safe_movI ce (b := 22) (j := 0) (by decide) (r := .rdi) (v := writeFailed)
                    (by rw [PB.block_writeErr]; rfl) uC f2
                  have e5 := p_safe_jump ce (b := 22) (j := 1) (by decide) (by rw [PB.block_writeErr]; rfl)
                    (by rw [PB.block_writeErr]) (uC.setReg .rdi (UInt64.ofNat writeFailed)) f2
                  exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ e5)) heqU hrU fun s2 heq2 _ _ hr2 =>
                    .inl (p_safe_exit ce hag heq2 hr2)
                | false =>
                  obtain ⟨f2, e3⟩ := p_safe_cmpI ce (b := 19) (j := 2) (by decide)
                    (by rw [PB.block_writeSys]; rfl) (by rw [PB.block_writeSys]) uC flW hle0
                  cases hgt : Condition.holds .unsignedGt .w64 (uC.readReg .rax) (uC.readReg .rdx) with
                  | true =>
                    obtain ⟨f3, e4⟩ := p_safe_cmpR ce (b := 20) (j := 0) (by decide)
                      (by rw [PB.block_writeAdv]; rfl) (by rw [PB.block_writeAdv]) uC f2 hgt
                    have e5 := p_safe_movI ce (b := 22) (j := 0) (by decide) (r := .rdi) (v := writeFailed)
                      (by rw [PB.block_writeErr]; rfl) uC f3
                    have e6 := p_safe_jump ce (b := 22) (j := 1) (by decide) (by rw [PB.block_writeErr]; rfl)
                      (by rw [PB.block_writeErr]) (uC.setReg .rdi (UInt64.ofNat writeFailed)) f3
                    exact safeRun_through_bytes hag (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))) heqU hrU fun s2 heq2 _ _ hr2 =>
                      .inl (p_safe_exit ce hag heq2 hr2)
                  | false =>
                    obtain ⟨f3, e4⟩ := p_safe_cmpR ce (b := 20) (j := 0) (by decide)
                      (by rw [PB.block_writeAdv]; rfl) (by rw [PB.block_writeAdv]) uC f2 hgt
                    obtain ⟨f4, e5⟩ := p_safe_alu ce (b := 47) (j := 0) (by decide)
                      (by rw [PB.block_writeStep]; rfl) uC f3
                    let uC1 := uC.writeReg .w64 .rsi (AluOp.add.eval (uC.readReg .rsi) (uC.readReg .rax))
                    obtain ⟨f5, e6⟩ := p_safe_alu ce (b := 47) (j := 1) (by decide)
                      (by rw [PB.block_writeStep]; rfl) uC1 f4
                    let uC2 := uC1.writeReg .w64 .rdx (AluOp.sub.eval (uC1.readReg .rdx) (uC1.readReg .rax))
                    have e7 := p_safe_jump ce (b := 47) (j := 2) (by decide)
                      (by rw [PB.block_writeStep]; rfl) (by rw [PB.block_writeStep]) uC2 f5
                    have hleRdx : r.toNat ≤ (core.readReg .rdx).toNat := by
                      rw [pholds_unsignedGt, haxU, hdxU, decide_eq_false_iff_not] at hgt; omega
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
                          (core := uC2.withPerms noHeaderR (inSegsW (pSegs input))) (fl := f5)
                          hrspU
                          (by
                            change (uC2.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
                            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hretU)
                          hbuf2 heqN hrN
                          (fun hsp' hr15' hmem' heqR hrR => hcont hsp' hr15' hmem' heqR hrR))
      exact hres.elim id False.elim

private theorem p_safe_report (m : Message) {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, paddr ce (B.message m) 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce (B.message m) 0, fl⟩ s_img t_img σ := by
  have hb := PB.message_lt m
  have hblk := PB.block_message (plainSpec ce) m
  let p := messageAt input.arity (fileBase + ce.plan.placement.dataOffset) m
  have e0 := p_safe_movI ce hb (j := 0) (r := .rsi) (v := p.1) (by rw [hblk]; rfl) core fl
  let c0 := core.setReg .rsi (UInt64.ofNat p.1)
  have e1 := p_safe_movI ce hb (j := 1) (r := .rdx) (v := p.2) (by rw [hblk]; rfl) c0 fl
  let c1 := c0.setReg .rdx (UInt64.ofNat p.2)
  have e2 := p_safe_movI ce hb (j := 2) (r := .r15) (v := m.status) (by rw [hblk]; rfl) c1 fl
  let c2 := c1.setReg .r15 (UInt64.ofNat m.status)
  have e3 := p_safe_jump ce hb (j := 3) (by rw [hblk]; rfl) (by rw [hblk]) c2 fl
  -- block 37: report
  have e4 := p_safe_movI ce (b := 37) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [PB.block_report]; rfl) c2 fl
  let c3 := c2.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have e5 := p_safe_movI ce (b := 37) (j := 1) (by decide) (r := .rdi) (v := 2)
    (by rw [PB.block_report]; rfl) c3 fl
  let c4 := c3.setReg .rdi 2
  have e6 := p_safe_call ce (b := 37) (j := 2) (by decide) (t := 18)
    (by rw [PB.block_report]; rfl) c4 fl
    (fun j hj => p_shellTop_sub8_inStack ce hj)
  let c5 : Core := { c4.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with
    memory := c4.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) (paddr ce 37 3) }
  have hbuf : ∀ i < (c5.readReg .rdx).toNat, ¬ HeaderAddr (c5.readReg .rsi + UInt64.ofNat i) := by
    intro i hi
    have hff := plainFileFacts ce
    have hdo := (p_offsets_ge64 ce).2.1
    have hfit := plain_file_fit ce
    have hfst := plain_messageAt_fst input.arity (fileBase + ce.plan.placement.dataOffset) m
    have hend := plain_message_end_le input.arity (fileBase + ce.plan.placement.dataOffset) m
    have hdSz : (dataBytes input.arity (fileBase + ce.plan.placement.dataOffset)).size = ce.plan.placement.dataSize :=
      hff.data.1
    have hfileEnd : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.bytes.size := by
      have := hff.dataEnd
      have := hff.size
      have hsh : ce.plan.placement.shellOffset + ce.plan.placement.shellSize = ce.plan.placement.fileSize := rfl
      omega
    have hp1Eq : p.1 = (messageAt input.arity (fileBase + ce.plan.placement.dataOffset) m).1 := rfl
    have hp2Eq : p.2 = (messageAt input.arity (fileBase + ce.plan.placement.dataOffset) m).2 := rfl
    have hp2Lt : p.2 < 2 ^ 64 := by omega
    have hi' : i < p.2 := by
      change i < (UInt64.ofNat p.2).toNat at hi
      rw [toNat_small hp2Lt] at hi; exact hi
    have hto : (c5.readReg .rsi + UInt64.ofNat i).toNat = p.1 + i := by
      change (UInt64.ofNat p.1 + UInt64.ofNat i).toNat = _
      rw [← UInt64.ofNat_add, toNat_small (by omega)]
    intro hh; have := hh.2; omega
  have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce (B.message m) 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6)))))) heq hr
      fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_write_loop ce hag _ (core := c5.withPerms noHeaderR (inSegsW (pSegs input))) (fl := fl)
          (retAddr := paddr ce 37 3) rfl
          (by
            change (c5.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]
            exact write_read64_same _ _ _)
          hbuf heq1 hr1
          (fun {_ c' fl' si' σ'} _ _ _ heqR hrR => by
            have e7 := p_safe_movR ce (b := 37) (j := 3) (by decide) (d := .rdi) (s := .r15)
              (by rw [PB.block_report]; rfl) c' fl'
            have e8 := p_safe_jump ce (b := 37) (j := 4) (by decide) (by rw [PB.block_report]; rfl)
              (by rw [PB.block_report]) (c'.setReg .rdi (c'.readReg .r15)) fl'
            have hres2 : SafeRunResult ce.bytes img (pSegs input) ⟨c', paddr ce 37 3, fl'⟩ si' t_img σ' ∨ False :=
              safeRun_through_bytes hag (e7 ⟫ e8) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (p_safe_exit ce hag heq2 hr2)
            exact hres2.elim id False.elim))
  exact hres.elim id False.elim

private theorem p_safe_fail {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, paddr ce 33 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 33 0, fl⟩ s_img t_img σ := by
  have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 33 0, fl⟩ s_img t_img σ ∨ False := by
    cases h1 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 1)) with
    | true =>
      obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 33) (j := 0) (by decide) (by rw [PB.block_fail]; rfl)
        (by rw [PB.block_fail]) core fl h1
      exact safeRun_through_bytes hag e1 heq hr fun s1 heq1 _ _ hr1 => .inl (p_safe_report ce .heap hag heq1 hr1)
    | false =>
      obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 33) (j := 0) (by decide) (by rw [PB.block_fail]; rfl)
        (by rw [PB.block_fail]) core fl h1
      cases h2 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 2)) with
      | true =>
        obtain ⟨f2, e2⟩ := p_safe_cmpI ce (b := 34) (j := 0) (by decide) (by rw [PB.block_fail2]; rfl)
          (by rw [PB.block_fail2]) core f1 h2
        exact safeRun_through_bytes hag (e1 ⟫ e2) heq hr fun s1 heq1 _ _ hr1 =>
          .inl (p_safe_report ce .stack hag heq1 hr1)
      | false =>
        obtain ⟨f2, e2⟩ := p_safe_cmpI ce (b := 34) (j := 0) (by decide) (by rw [PB.block_fail2]; rfl)
          (by rw [PB.block_fail2]) core f1 h2
        cases h3 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 3)) with
        | true =>
          obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 35) (j := 0) (by decide) (by rw [PB.block_fail3]; rfl)
            (by rw [PB.block_fail3]) core f2 h3
          exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
            .inl (p_safe_report ce .natOverflow hag heq1 hr1)
        | false =>
          obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 35) (j := 0) (by decide) (by rw [PB.block_fail3]; rfl)
            (by rw [PB.block_fail3]) core f2 h3
          cases h4 : Condition.holds .eq .w64 (core.readReg .rax) (signExtend32 (UInt32.ofNat 4)) with
          | true =>
            obtain ⟨f4, e4⟩ := p_safe_cmpI ce (b := 36) (j := 0) (by decide) (by rw [PB.block_fail4]; rfl)
              (by rw [PB.block_fail4]) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (p_safe_report ce .trap hag heq1 hr1)
          | false =>
            obtain ⟨f4, e4⟩ := p_safe_cmpI ce (b := 36) (j := 0) (by decide) (by rw [PB.block_fail4]; rfl)
              (by rw [PB.block_fail4]) core f3 h4
            exact safeRun_through_bytes hag (e1 ⟫ (e2 ⟫ (e3 ⟫ e4))) heq hr fun s1 heq1 _ _ hr1 =>
              .inl (p_safe_report ce .abi hag heq1 hr1)
  exact hres.elim id False.elim

/-- Safe decimal-digit loop (`B.digit`, block 15): terminates in at most 20 iterations,
storing every byte strictly inside `[L.stackTop + 42 .. L.stackTop + 103)` ⊆ `stackArea`. -/
private theorem p_safe_digit_loop :
    ∀ (d : Nat) {core : Core} {fl : ByteEval.Flags} {pos : Nat},
      core.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      core.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos →
      42 + d ≤ pos → pos ≤ 103 →
      (core.readReg .rax).toNat < 10 ^ (d + 1) →
      ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags) (pos' : Nat),
        SafeByteRun ce.bytes (pSegs input) m ⟨core, paddr ce 15 0, fl⟩ ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 16 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        core'.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos' ∧
        41 ≤ pos' ∧ pos' ≤ 102 := by
  intro d
  induction d with
  | zero =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have hL := plainLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have e0 := p_safe_movI ce (b := 15) (j := 0) (by decide) (r := .rdx) (v := 0) (by rw [PB.block_digit]; rfl) core fl
    let c0 := core.setReg .rdx 0
    have e1 := p_safe_movI ce (b := 15) (j := 1) (by decide) (r := .rcx) (v := 10) (by rw [PB.block_digit]; rfl) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := p_safe_div64 ce (b := 15) (j := 2) (by decide) (r := .rcx)
      (by rw [PB.block_digit]; rfl) c1 fl rfl (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := p_safe_alu ce (b := 15) (j := 3) (by decide) (by rw [PB.block_digit]; rfl) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := p_safe_alu ce (b := 15) (j := 4) (by decide) (by rw [PB.block_digit]; rfl) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, p_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 : (UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos).toNat = input.layout.stackTop + pos :=
        (p_scratch_bounds ce (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (p_scratch_bounds ce (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e5 := p_safe_store8 ce (b := 15) (j := 5) (by decide) (by rw [PB.block_digit]; rfl) c4 f4
      (by
        rw [p_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact p_scratch_inStack ce (by omega))
    let c5 : Core := { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hax0 : c5.readReg .rax = 0 := by
      show UInt64.ofNat ((core.readReg .rax).toNat / 10) = 0
      have : (core.readReg .rax).toNat / 10 = 0 := Nat.div_eq_of_lt (by simpa using haxLt)
      rw [this]; rfl
    obtain ⟨f6, e6⟩ := p_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [PB.block_digit]; rfl)
      (by rw [PB.block_digit]) c5 f4 (taken := false) (by rw [hax0]; rfl)
    exact ⟨_, _, f6, pos - 1, e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ e6))))),
      hrbp, hrsp, hsi4, by omega, by omega⟩
  | succ d ih =>
    intro core fl pos hrbp hrsp hsi hlo hhi haxLt
    have hL := plainLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have e0 := p_safe_movI ce (b := 15) (j := 0) (by decide) (r := .rdx) (v := 0) (by rw [PB.block_digit]; rfl) core fl
    let c0 := core.setReg .rdx 0
    have e1 := p_safe_movI ce (b := 15) (j := 1) (by decide) (r := .rcx) (v := 10) (by rw [PB.block_digit]; rfl) c0 fl
    let c1 := c0.setReg .rcx 10
    obtain ⟨f2, e2⟩ := p_safe_div64 ce (b := 15) (j := 2) (by decide) (r := .rcx)
      (by rw [PB.block_digit]; rfl) c1 fl rfl (by show 0 < (10 : Word).toNat; decide)
    let c2 := (c1.setReg .rax (UInt64.ofNat ((c1.readReg .rax).toNat / 10))).setReg
      .rdx (UInt64.ofNat ((c1.readReg .rax).toNat % 10))
    obtain ⟨f3, e3⟩ := p_safe_alu ce (b := 15) (j := 3) (by decide) (by rw [PB.block_digit]; rfl) c2 f2
    let c3 := c2.writeReg .w64 .rdx (AluOp.add.eval (c2.readReg .rdx) (signExtend32 (UInt32.ofNat 48)))
    obtain ⟨f4, e4⟩ := p_safe_alu ce (b := 15) (j := 4) (by decide) (by rw [PB.block_digit]; rfl) c3 f3
    let c4 := c3.writeReg .w64 .rsi (AluOp.sub.eval (c3.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi4 : c4.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, p_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 : (UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos).toNat = input.layout.stackTop + pos :=
        (p_scratch_bounds ce (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (p_scratch_bounds ce (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e5 := p_safe_store8 ce (b := 15) (j := 5) (by decide) (by rw [PB.block_digit]; rfl) c4 f4
      (by
        rw [p_eval_at c4 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi4]
        exact p_scratch_inStack ce (by omega))
    let c5 : Core := { c4 with memory := c4.memory.write .w8 ((SB.at_ .rsi).eval c4) (c4.readReg .rdx) }
    have hpre := e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))
    by_cases hq0 : c5.readReg .rax = 0
    · obtain ⟨f6, e6⟩ := p_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [PB.block_digit]; rfl)
        (by rw [PB.block_digit]) c5 f4 (taken := false) (by rw [hq0]; rfl)
      exact ⟨_, _, f6, pos - 1, hpre ⟫ e6, hrbp, hrsp, hsi4, by omega, by omega⟩
    · obtain ⟨f6, e6⟩ := p_safe_ifNz ce (b := 15) (j := 6) (by decide) (by rw [PB.block_digit]; rfl)
        (by rw [PB.block_digit]) c5 f4 (taken := true) (by simpa using hq0)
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

private theorem p_safe_output {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k pos : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (hsi : core.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos)
    (hlo : 41 ≤ pos) (hhi : pos ≤ 102)
    (heq : HeaderEquiv ⟨core, paddr ce 16 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 16 0, fl⟩ s_img t_img σ := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  -- Shared tail from `lea rdx, [rbp + 104]` through `call B.write`, `mov rdi, 0`, `jmp exit`
  have runTail : ∀ {j0 pos' : Nat} {c : Core} {fl' : ByteEval.Flags} {k' : Nat} {si' : ByteEval.State} {σ' : List Sys},
      (blockAt (plainShellOf ce) 16).instructions[j0]? = some (.instr (Instr.lea .rdx (SB.at_ .rbp 104))) →
      (blockAt (plainShellOf ce) 16).instructions[j0 + 1]? = some (subR .rdx .rsi) →
      (blockAt (plainShellOf ce) 16).instructions[j0 + 2]? = some (SB.mI .rdi 1) →
      (blockAt (plainShellOf ce) 16).instructions[j0 + 3]? = some (.instr (.call (UInt32.ofNat 18))) →
      (blockAt (plainShellOf ce) 16).instructions[j0 + 4]? = some (SB.mI .rdi 0) →
      (blockAt (plainShellOf ce) 16).instructions.size = j0 + 5 →
      (blockAt (plainShellOf ce) 16).terminator = SB.jmp 17 →
      c.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      c.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      c.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat pos' →
      40 ≤ pos' → pos' ≤ 102 →
      HeaderEquiv ⟨c, paddr ce 16 j0, fl'⟩ si' →
      Cert.RunN img k' si' σ' t_img →
      SafeRunResult ce.bytes img (pSegs input) ⟨c, paddr ce 16 j0, fl'⟩ si' t_img σ' := by
    intro j0 pos' c fl' k' si' σ' hi0 hi1 hi2 hi3 hi4 hsz htm hrbp' hrsp' hsi' hlo' hhi' heq' hr'
    have e0 := p_safe_lea ce (b := 16) (j := j0) (by decide) hi0 c fl'
    let c0 := c.setReg .rdx ((SB.at_ .rbp 104).eval c)
    obtain ⟨f1, e1⟩ := p_safe_alu ce (b := 16) (j := j0 + 1) (by decide) hi1 c0 fl'
    let c1 := c0.writeReg .w64 .rdx (AluOp.sub.eval (c0.readReg .rdx) (c0.readReg .rsi))
    have e2 := p_safe_movI ce (b := 16) (j := j0 + 2) (by decide) hi2 c1 f1
    let c2 := c1.setReg .rdi 1
    have e3 := p_safe_call ce (b := 16) (j := j0 + 3) (by decide) hi3 c2 f1
      (fun j hj => by rw [show c2.readReg .rsp = UInt64.ofNat input.layout.shellTop from hrsp']; exact p_shellTop_sub8_inStack ce hj)
    let c3 : Core := { c2.setReg .rsp (c2.readReg .rsp - 8) with
      memory := c2.memory.write .w64 (c2.readReg .rsp - 8) (paddr ce 16 (j0 + 4)) }
    have hdx3 : (c3.readReg .rdx).toNat = 104 - pos' := by
      show ((SB.at_ .rbp 104).eval c - c.readReg .rsi).toNat = 104 - pos'
      rw [p_eval_at c .rbp (by decide), hrbp', hsi']
      have h1 := (p_scratch_bounds ce (k := 104) (by decide)).1
      have h2 := (p_scratch_bounds ce (k := pos') (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
      omega
    have hbuf3 : ∀ i < (c3.readReg .rdx).toNat, ¬ HeaderAddr (c3.readReg .rsi + UInt64.ofNat i) := by
      intro i hi
      rw [hdx3] at hi
      change ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat i)
      rw [hsi', UInt64.add_assoc, ← UInt64.ofNat_add]
      exact p_scratch_notHeader ce (by omega)
    have hsp3 : c3.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 := by
      show c.readReg .rsp - 8 = _; rw [hrsp']
    have hret3 : c3.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = paddr ce 16 (j0 + 4) := by
      have hspC2 : c2.readReg .rsp - 8 = UInt64.ofNat input.layout.shellTop - 8 := by
        show c.readReg .rsp - 8 = _; rw [hrsp']
      change (c2.memory.write .w64 (c2.readReg .rsp - 8) (paddr ce 16 (j0 + 4))).read64 _ = _
      rw [hspC2]; exact write_read64_same _ _ _
    have hres : SafeRunResult ce.bytes img (pSegs input) ⟨c, paddr ce 16 j0, fl'⟩ si' t_img σ' ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq' hr' fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_write_loop ce hag _ (core := c3.withPerms noHeaderR (inSegsW (pSegs input))) (fl := f1)
          (retAddr := paddr ce 16 (j0 + 4)) hsp3
          (by
            change (c3.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hret3)
          hbuf3 heq1 hr1
          (fun {_ cR flR siR σR} _ _ _ heqR hrR => by
            have e4 := p_safe_movI ce (b := 16) (j := j0 + 4) (by decide) hi4 cR flR
            have e5 := p_safe_jump ce (b := 16) (j := j0 + 5) (by decide) hsz htm (cR.setReg .rdi 0) flR
            have hres2 : SafeRunResult ce.bytes img (pSegs input) ⟨cR, paddr ce 16 (j0 + 4), flR⟩ siR t_img σR ∨ False :=
              safeRun_through_bytes hag (e4 ⟫ e5) heqR hrR fun s2 heq2 _ _ hr2 =>
                .inl (p_safe_exit ce hag heq2 hr2)
            exact hres2.elim id False.elim))
    exact hres.elim id False.elim
  cases hkind : input.result with
  | nat =>
    have hblk := PB.block_output_nat (plainSpec ce) hkind
    exact runTail (j0 := 0) (pos' := pos) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
      (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk])
      hrbp hrsp hsi (by omega) hhi heq hr
  | enum n =>
    have hblk := PB.block_output_enum (plainSpec ce) n hkind
    have e0 := p_safe_movI ce (b := 16) (j := 0) (by decide) (r := .rdx) (v := 35) (by rw [hblk]; rfl) core fl
    let c0 := core.setReg .rdx 35
    obtain ⟨f1, e1⟩ := p_safe_alu ce (b := 16) (j := 1) (by decide) (by rw [hblk]; rfl) c0 fl
    let c1 := c0.writeReg .w64 .rsi (AluOp.sub.eval (c0.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
    have hsi1 : c1.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (pos - 1) := by
      show core.readReg .rsi - signExtend32 (UInt32.ofNat 1) = _
      rw [hsi, p_signExtend32_ofNat (by decide)]
      apply UInt64.toNat_inj.mp
      have h1 := (p_scratch_bounds ce (k := pos) (by omega)).1
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1]; show 1 ≤ _; omega), h1,
        (p_scratch_bounds ce (k := pos - 1) (by omega)).1]
      show input.layout.stackTop + pos - 1 = input.layout.stackTop + (pos - 1); omega
    have e2 := p_safe_store8 ce (b := 16) (j := 2) (by decide) (by rw [hblk]; rfl) c1 f1
      (by
        rw [p_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi1]
        exact p_scratch_inStack ce (by omega))
    let c2 : Core := { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .rdx) }
    have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 16 0, fl⟩ s_img t_img σ ∨ False :=
      safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ e2)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (runTail (j0 := 3) (pos' := pos - 1) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl)
          (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk]; rfl) (by rw [hblk])
          hrbp hrsp hsi1 (by omega) (by omega) heq1 hr1)
    exact hres.elim id False.elim

private theorem p_safe_render {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heq : HeaderEquiv ⟨core, paddr ce 14 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 14 0, fl⟩ s_img t_img σ := by
  have e0 := p_safe_lea ce (b := 14) (j := 0) (by decide) (by rw [PB.block_render]; rfl) core fl
  let c0 := core.setReg .rsi ((SB.at_ .rbp 103).eval core)
  have hsi0 : c0.readReg .rsi = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 103 := by
    show (SB.at_ .rbp 103).eval core = _; rw [p_eval_at core .rbp (by decide), hrbp]
  have e1 := p_safe_movI ce (b := 14) (j := 1) (by decide) (r := .r8) (v := 10) (by rw [PB.block_render]; rfl) c0 fl
  let c1 := c0.setReg .r8 10
  have e2 := p_safe_store8 ce (b := 14) (j := 2) (by decide) (by rw [PB.block_render]; rfl) c1 fl
    (by
      rw [p_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change ¬ OutsideSegments (pSegs input) (c0.readReg .rsi)
      rw [hsi0]; exact p_scratch_inStack ce (by decide))
  let c2 : Core := { c1 with memory := c1.memory.write .w8 ((SB.at_ .rsi).eval c1) (c1.readReg .r8) }
  have e3 := p_safe_jump ce (b := 14) (j := 3) (by decide) (by rw [PB.block_render]; rfl) (by rw [PB.block_render]) c2 fl
  have haxLt : (c2.readReg .rax).toNat < 10 ^ (20 + 1) := by
    have h1 : (c2.readReg .rax).toNat < 2 ^ 64 := (c2.readReg .rax).toBitVec.isLt
    have h2 : 2 ^ 64 < 10 ^ 21 := by decide
    omega
  obtain ⟨mD, cD, flD, posD, hdig, hrbpD, hrspD, hsiD, hloD, hhiD⟩ :=
    p_safe_digit_loop ce 20 (core := c2) (fl := fl) (pos := 103) hrbp hrsp hsi0 (by decide) (by decide) haxLt
  have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 14 0, fl⟩ s_img t_img σ ∨ False :=
    safeRun_through_bytes hag ((e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) ⟫ hdig) heq hr fun s1 heq1 _ _ hr1 =>
      .inl (p_safe_output ce hag hrbpD hrspD hsiD hloD hhiD heq1 hr1)
  exact hres.elim id False.elim

private theorem p_safe_result {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop)
    (heq : HeaderEquiv ⟨core, paddr ce 12 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 12 0, fl⟩ s_img t_img σ := by
  have e0 := p_safe_movR ce (b := 12) (j := 0) (by decide) (d := .rax) (s := .rdx) (by rw [PB.block_result]; rfl) core fl
  let c0 := core.setReg .rax (core.readReg .rdx)
  have e1 := p_safe_movR ce (b := 12) (j := 1) (by decide) (d := .rcx) (s := .rdx) (by rw [PB.block_result]; rfl) c0 fl
  let c1 := c0.setReg .rcx (c0.readReg .rdx)
  obtain ⟨f2, e2⟩ := p_safe_alu ce (b := 12) (j := 2) (by decide) (by rw [PB.block_result]; rfl) c1 fl
  let c2 := c1.writeReg .w32 .rcx (AluOp.and.eval (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 1)))
  have hres : SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 12 0, fl⟩ s_img t_img σ ∨ False := by
    cases hcond : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) with
    | true =>
      obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 12) (j := 3) (by decide) (by rw [PB.block_result]; rfl)
        (by rw [PB.block_result]) c2 f2 hcond
      exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_report ce .notValue hag heq1 hr1)
    | false =>
      obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 12) (j := 3) (by decide) (by rw [PB.block_result]; rfl)
        (by rw [PB.block_result]) c2 f2 hcond
      cases hkind : input.result with
      | nat =>
        obtain ⟨f4, e4⟩ := p_safe_shr ce (b := 13) (j := 0) (by decide) (by rw [PB.block_tag_nat _ hkind]; rfl) c2 f3
        let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
        have e5 := p_safe_jump ce (b := 13) (j := 1) (by decide) (by rw [PB.block_tag_nat _ hkind]; rfl)
          (by rw [PB.block_tag_nat _ hkind]) c3 f4
        exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
          fun s1 heq1 _ _ hr1 => .inl (p_safe_render ce hag hrbp hrsp heq1 hr1)
      | enum n =>
        obtain ⟨f4, e4⟩ := p_safe_shr ce (b := 13) (j := 0) (by decide) (by rw [PB.block_tag_enum _ n hkind]; rfl) c2 f3
        let c3 := c2.setReg .rax ⟨(ShiftOp.shr.apply .w64 (c2.readReg .rax) (shiftCount .w64 1)).setWidth 64⟩
        cases hge : Condition.holds .unsignedGe .w64 (c3.readReg .rax) (signExtend32 (UInt32.ofNat n)) with
        | true =>
          obtain ⟨f5, e5⟩ := p_safe_cmpI ce (b := 13) (j := 1) (by decide) (by rw [PB.block_tag_enum _ n hkind]; rfl)
            (by rw [PB.block_tag_enum _ n hkind]) c3 f4 hge
          exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
            fun s1 heq1 _ _ hr1 => .inl (p_safe_report ce .notValue hag heq1 hr1)
        | false =>
          obtain ⟨f5, e5⟩ := p_safe_cmpI ce (b := 13) (j := 1) (by decide) (by rw [PB.block_tag_enum _ n hkind]; rfl)
            (by rw [PB.block_tag_enum _ n hkind]) c3 f4 hge
          exact safeRun_through_bytes hag (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5))))) heq hr
            fun s1 heq1 _ _ hr1 => .inl (p_safe_render ce hag hrbp hrsp heq1 hr1)
  exact hres.elim id False.elim

/-! ## Section 3: Safe Simulation of `B.parse` (Blocks 23–32) -/

private theorem p_parse_ovf_iff (acc d : Nat) :
    (2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ 10 * (acc % 2 ^ 64) ∨ 2 ^ 64 ≤ 10 * (acc % 2 ^ 64) % 2 ^ 64 + d) ↔
      2 ^ 64 ≤ acc * 10 + d := by
  by_cases h1 : 2 ^ 64 ≤ acc
  · constructor <;> intro _ <;> omega
  · have hmod : acc % 2 ^ 64 = acc := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    by_cases h2 : 2 ^ 64 ≤ 10 * acc
    · constructor <;> intro _ <;> omega
    · have hmod2 : (10 * acc) % 2 ^ 64 = 10 * acc := Nat.mod_eq_of_lt (by omega)
      rw [hmod2]
      omega

private theorem p_parse_mod_step (acc d : Nat) :
    ((10 * (acc % 2 ^ 64)) % 2 ^ 64 + d) % 2 ^ 64 = (acc * 10 + d) % 2 ^ 64 := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm 10 acc, ← Nat.add_mod]

private theorem p_saved_setReg {c : Core} {r' : GPR} {v : Word}
    (h : r' = .rax ∨ r' = .rcx ∨ r' = .rdx ∨ r' = .rsi ∨ r' = .rdi ∨ r' = .r8 ∨ r' = .r9 ∨ r' = .rsp) :
    ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), (c.setReg r' v).readReg r = c.readReg r := by
  intro r hr
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hr;
     rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

include ce in
private theorem p_shellTop_sub8_add8 :
    (UInt64.ofNat input.layout.shellTop - 8) + 8 = UInt64.ofNat input.layout.shellTop := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_small (by omega), show (8 : Word).toNat = 8 from rfl]; omega),
    toNat_small (by omega), show (8 : Word).toNat = 8 from rfl,
    Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem p_safe_parseLoop {a : List Nat} (ha : ∀ b ∈ a, 0 < b ∧ b < 256)
    {ptr retAddr : Word} (hnh : ∀ i ≤ a.length, ¬ HeaderAddr (ptr + UInt64.ofNat i)) :
    ∀ (rem idx acc : Nat) {core : Core} {fl : ByteEval.Flags},
      idx + rem = a.length →
      (∀ i < a.length, core.memory.bytes (ptr + UInt64.ofNat i) = UInt8.ofNat a[i]!) →
      core.memory.bytes (ptr + UInt64.ofNat a.length) = 0 →
      core.readReg .rsi = ptr + UInt64.ofNat idx →
      core.readReg .rax = UInt64.ofNat (acc % 2 ^ 64) →
      core.readReg .r9 = (if 2 ^ 64 ≤ acc then 1 else 0) →
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 →
      core.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr →
      ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags),
        SafeByteRun ce.bytes (pSegs input) m ⟨core, paddr ce 24 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)), retAddr, fl'⟩ ∧
        core'.memory = core.memory ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), core'.readReg r = core.readReg r) ∧
        match parseDigitsAux acc (a.drop idx) with
        | none => core'.readReg .rdx = 2
        | some total =>
          if total < 2 ^ 64 then core'.readReg .rdx = 0 ∧ core'.readReg .rax = UInt64.ofNat total
          else core'.readReg .rdx = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro idx acc core fl hsum _ hnul hsi hax hr9 hrsp hret
    have hidx : idx = a.length := by omega
    subst hidx
    rw [List.drop_length]
    have e0 := p_safe_load8 ce (b := 24) (j := 0) (by decide) (by rw [PB.block_parseLoop]; rfl) core fl
      (by rw [p_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi]; exact hnh _ (Nat.le_refl _))
    let c0 := core.setReg .rcx (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core)))
    have hcx0 : c0.readReg .rcx = 0 := by
      apply UInt64.toNat_inj.mp
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core))).toNat = 0
      rw [load8_toNat, p_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi, hnul]; rfl
    have hc24 : Condition.holds .eq .w64 (c0.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hcx0]; decide
    obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 24) (j := 1) (by decide) (by rw [PB.block_parseLoop]; rfl)
      (by rw [PB.block_parseLoop]) c0 fl hc24
    have e2 := p_safe_movR ce (b := 31) (j := 0) (by decide) (d := .rdx) (s := .r9)
      (by rw [PB.block_parseDone]; rfl) c0 f1
    let c1 := c0.setReg .rdx (c0.readReg .r9)
    have e3 := p_safe_ret ce (b := 31) (j := 1) (by decide) (by rw [PB.block_parseDone]; rfl)
      (by rw [PB.block_parseDone]) c1 f1
      (fun j hj => by rw [show c1.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp]; exact p_shellTop_sub8_notHeader ce hj)
    rw [show c1.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp,
      show c1.memory = core.memory from rfl, hret] at e3
    let c2 := c1.setReg .rsp ((UInt64.ofNat input.layout.shellTop - 8) + 8)
    refine ⟨_, c2, f1, e0 ⟫ (e1 ⟫ (e2 ⟫ e3)), rfl, p_shellTop_sub8_add8 ce,
      fun r hr' => (p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
        ((p_saved_setReg (.inr (.inr (.inl rfl))) r hr').trans (p_saved_setReg (.inr (.inl rfl)) r hr')), ?_⟩
    simp only [parseDigitsAux]
    by_cases hlt : acc < 2 ^ 64
    · simp only [hlt, ↓reduceIte]
      have hgeF : ¬ 2 ^ 64 ≤ acc := by omega
      exact ⟨by change core.readReg .r9 = 0; rw [hr9, ite_eq_right hgeF],
             by change core.readReg .rax = _; rw [hax, Nat.mod_eq_of_lt hlt]⟩
    · simp only [hlt, ↓reduceIte]
      have hgeT : 2 ^ 64 ≤ acc := by omega
      change core.readReg .r9 = 1; rw [hr9, ite_eq_left hgeT]
  | succ rem ih =>
    intro idx acc core fl hsum hbytes hnul hsi hax hr9 hrsp hret
    have hlt : idx < a.length := by omega
    have hdrop : a.drop idx = a[idx] :: a.drop (idx + 1) := List.drop_eq_getElem_cons hlt
    have e0 := p_safe_load8 ce (b := 24) (j := 0) (by decide) (by rw [PB.block_parseLoop]; rfl) core fl
      (by rw [p_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi]; exact hnh idx (by omega))
    let c0 := core.setReg .rcx (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core)))
    have hmem : a[idx] ∈ a := List.getElem_mem hlt
    have hbPos := (ha _ hmem).1
    have hbLt := (ha _ hmem).2
    have hcxVal : (c0.readReg .rcx).toNat = a[idx] := by
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval core))).toNat = a[idx]
      rw [load8_toNat, p_eval_at core .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, hsi,
        hbytes idx hlt, getElem!_pos a idx hlt]
      exact Nat.mod_eq_of_lt hbLt
    have hc24 : Condition.holds .eq .w64 (c0.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, pholds_eq]
      have hne : c0.readReg .rcx ≠ 0 := ne_of_toNat (by rw [hcxVal]; show a[idx] ≠ 0; omega)
      simpa using hne
    obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 24) (j := 1) (by decide) (by rw [PB.block_parseLoop]; rfl)
      (by rw [PB.block_parseLoop]) c0 fl hc24
    -- block 25: sub rcx, 48; cmp rcx, 9
    obtain ⟨f2, e2⟩ := p_safe_alu ce (b := 25) (j := 0) (by decide) (by rw [PB.block_parseDigit]; rfl) c0 f1
    let c1 := c0.writeReg .w64 .rcx (AluOp.sub.eval (c0.readReg .rcx) (signExtend32 (UInt32.ofNat 48)))
    have hcx1 : c1.readReg .rcx = c0.readReg .rcx - 48 := by
      change c0.readReg .rcx - signExtend32 (UInt32.ofNat 48) = _
      rw [show signExtend32 (UInt32.ofNat 48) = 48 by decide]
    by_cases hdig : 48 ≤ a[idx] ∧ a[idx] ≤ 57
    · have hcx1Nat : (c1.readReg .rcx).toNat = a[idx] - 48 := by
        rw [hcx1, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hcxVal]; exact hdig.1), hcxVal]; rfl
      have hc25 : Condition.holds .unsignedGt .w64 (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 9)) = false := by
        rw [show signExtend32 (UInt32.ofNat 9) = 9 by decide, pholds_unsignedGt, hcx1Nat]
        exact decide_eq_false (by show ¬ (9 : Word).toNat < a[idx] - 48; rw [show (9 : Word).toNat = 9 from rfl]; omega)
      obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 25) (j := 1) (by decide) (by rw [PB.block_parseDigit]; rfl)
        (by rw [PB.block_parseDigit]) c1 f2 hc25
      -- block 26: mul 10
      have e4 := p_safe_movI ce (b := 26) (j := 0) (by decide) (r := .r8) (v := 10) (by rw [PB.block_parseMul]; rfl) c1 f3
      let c2 := c1.setReg .r8 10
      obtain ⟨f5, e5⟩ := p_safe_umul64 ce (b := 26) (j := 1) (by decide) (r := .r8) (by rw [PB.block_parseMul]; rfl) c2 f3
      let prod := 10 * (acc % 2 ^ 64)
      have hprodEq : (c2.readReg .r8).toNat * (c2.readReg .rax).toNat = prod := by
        have hax2 : c2.readReg .rax = UInt64.ofNat (acc % 2 ^ 64) := hax
        rw [hax2, show (c2.readReg .r8).toNat = 10 from rfl, toNat_small (Nat.mod_lt _ (by decide))]
      let c3 := (c2.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64))
      have e5' : SafeByteRun ce.bytes (pSegs input) 1 ⟨c2, paddr ce 26 1, f3⟩
          ⟨c3.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 26 2, f5⟩ := by
        simpa [c3, hprodEq] using e5
      have hcx3 : c3.readReg .rcx = UInt64.ofNat (a[idx] - 48) :=
        UInt64.toNat_inj.mp (by rw [show c3.readReg .rcx = c1.readReg .rcx from rfl, hcx1Nat, toNat_small (by omega)])
      have hdxLt : prod / 2 ^ 64 < 2 ^ 64 := by
        have : acc % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide); omega
      have hto28 : ∃ (m28 : Nat) (c28 : Core) (f28 : ByteEval.Flags),
          SafeByteRun ce.bytes (pSegs input) m28 ⟨c3, paddr ce 26 2, f5⟩
            ⟨c28.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 28 0, f28⟩ ∧
          c28.memory = core.memory ∧ c28.readReg .rsi = ptr + UInt64.ofNat idx ∧
          c28.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 ∧
          c28.readReg .rax = UInt64.ofNat (prod % 2 ^ 64) ∧
          c28.readReg .rcx = UInt64.ofNat (a[idx] - 48) ∧
          c28.readReg .r9 = (if 2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod then 1 else 0) ∧
          (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), c28.readReg r = core.readReg r) := by
        have hsaved3 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), c3.readReg r = core.readReg r := by
          intro r hr'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        by_cases hov1 : 2 ^ 64 ≤ prod
        · have hdxNe : c3.readReg .rdx ≠ 0 := ne_of_toNat (by
            show (UInt64.ofNat (prod / 2 ^ 64)).toNat ≠ 0; rw [toNat_small hdxLt]; omega)
          have hc26 : Condition.holds .ne .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by
            rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, pholds_ne]; simpa using hdxNe
          obtain ⟨f6, e6⟩ := p_safe_cmpI ce (b := 26) (j := 2) (by decide) (by rw [PB.block_parseMul]; rfl)
            (by rw [PB.block_parseMul]) c3 f5 hc26
          have e7 := p_safe_movI ce (b := 27) (j := 0) (by decide) (r := .r9) (v := 1) (by rw [PB.block_parseOvf1]; rfl) c3 f6
          have e8 := p_safe_jump ce (b := 27) (j := 1) (by decide) (by rw [PB.block_parseOvf1]; rfl)
            (by rw [PB.block_parseOvf1]) (c3.setReg .r9 1) f6
          exact ⟨_, c3.setReg .r9 1, f6, e6 ⟫ (e7 ⟫ e8), rfl, hsi, hrsp, rfl, hcx3,
            by simp only [hov1, or_true, ↓reduceIte]; rfl,
            fun r hr' => (p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) r hr').trans (hsaved3 r hr')⟩
        · have hdx0 : c3.readReg .rdx = 0 := UInt64.toNat_inj.mp (by
            show (UInt64.ofNat (prod / 2 ^ 64)).toNat = 0; rw [toNat_small hdxLt]; omega)
          have hc26 : Condition.holds .ne .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by
            rw [hdx0]; decide
          obtain ⟨f6, e6⟩ := p_safe_cmpI ce (b := 26) (j := 2) (by decide) (by rw [PB.block_parseMul]; rfl)
            (by rw [PB.block_parseMul]) c3 f5 hc26
          exact ⟨_, c3, f6, e6, rfl, hsi, hrsp, rfl, hcx3,
            by change core.readReg .r9 = _; simp only [hr9, hov1, or_false], hsaved3⟩
      obtain ⟨m28, c28, f28, h28, hmem28, hsi28, hrsp28, hax28, hcx28, hr9_28, hsaved28⟩ := hto28
      -- block 28: add rax, rcx; branch .unsignedLt -> 29 / 30
      let d := a[idx] - 48
      let nextAcc := acc * 10 + d
      have haddSum : c28.readReg .rax + c28.readReg .rcx = UInt64.ofNat (nextAcc % 2 ^ 64) := by
        rw [hax28, hcx28, ← UInt64.ofNat_add]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
        show (prod % 2 ^ 64 + d) % 2 ^ 64 = (acc * 10 + d) % 2 ^ 64 % 2 ^ 64
        rw [Nat.mod_mod, p_parse_mod_step]
      have hsum28 : (c28.readReg .rax).toNat + (c28.readReg .rcx).toNat = prod % 2 ^ 64 + d := by
        rw [hax28, hcx28, toNat_small (Nat.mod_lt _ (by decide)), toNat_small (by omega)]
      let c28' := c28.setReg .rax (c28.readReg .rax + c28.readReg .rcx)
      let f28' := ByteEval.aluFlags .add .w64 (c28.readReg .rax) (c28.readReg .rcx)
      have hto30 : ∃ (m30 : Nat) (c30 : Core) (f30 : ByteEval.Flags),
          SafeByteRun ce.bytes (pSegs input) m30 ⟨c28, paddr ce 28 0, f28⟩
            ⟨c30.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 30 0, f30⟩ ∧
          c30.memory = core.memory ∧ c30.readReg .rsi = ptr + UInt64.ofNat idx ∧
          c30.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 ∧
          c30.readReg .rax = UInt64.ofNat (nextAcc % 2 ^ 64) ∧
          c30.readReg .r9 = (if 2 ^ 64 ≤ nextAcc then 1 else 0) ∧
          (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), c30.readReg r = core.readReg r) := by
        by_cases hov2 : 2 ^ 64 ≤ prod % 2 ^ 64 + d
        · have hbr28' := p_safe_parseAdd ce c28 f28 (taken := true) (by rw [hsum28]; exact decide_eq_true hov2)
          have e29 := p_safe_movI ce (b := 29) (j := 0) (by decide) (r := .r9) (v := 1) (by rw [PB.block_parseOvf2]; rfl) c28' f28'
          have e29j := p_safe_jump ce (b := 29) (j := 1) (by decide) (by rw [PB.block_parseOvf2]; rfl)
            (by rw [PB.block_parseOvf2]) (c28'.setReg .r9 1) f28'
          have hgeNext : 2 ^ 64 ≤ nextAcc := (p_parse_ovf_iff acc d).mp (.inr (.inr hov2))
          exact ⟨_, c28'.setReg .r9 1, f28', hbr28' ⟫ (e29 ⟫ e29j), hmem28, hsi28, hrsp28,
            haddSum, by simp only [hgeNext, ↓reduceIte]; rfl,
            fun r hr' => (p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) r hr').trans
              ((p_saved_setReg (.inl rfl) r hr').trans (hsaved28 r hr'))⟩
        · have hbr28' := p_safe_parseAdd ce c28 f28 (taken := false) (by rw [hsum28]; exact decide_eq_false hov2)
          have hr9Next : c28'.readReg .r9 = (if 2 ^ 64 ≤ nextAcc then 1 else 0) := by
            change c28.readReg .r9 = _
            rw [hr9_28]
            have hiff : (2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod) ↔ 2 ^ 64 ≤ nextAcc := by
              constructor
              · intro h; exact (p_parse_ovf_iff acc d).mp (h.elim .inl (fun h' => .inr (.inl h')))
              · intro h; rcases (p_parse_ovf_iff acc d).mpr h with h' | h' | h'
                · exact .inl h'
                · exact .inr h'
                · exact absurd h' hov2
            by_cases hp : 2 ^ 64 ≤ acc ∨ 2 ^ 64 ≤ prod
            · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp)]
            · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.mpr h))]
          exact ⟨_, c28', f28', hbr28', hmem28, hsi28, hrsp28, haddSum, hr9Next,
            fun r hr' => (p_saved_setReg (.inl rfl) r hr').trans (hsaved28 r hr')⟩
      obtain ⟨m30, c30, f30, h30, hmem30, hsi30, hrsp30, hax30, hr9_30, hsaved30⟩ := hto30
      -- block 30: add rsi, 1; jmp 24
      obtain ⟨f31, e30⟩ := p_safe_alu ce (b := 30) (j := 0) (by decide) (by rw [PB.block_parseNext]; rfl) c30 f30
      let c31 := c30.writeReg .w64 .rsi (AluOp.add.eval (c30.readReg .rsi) (signExtend32 (UInt32.ofNat 1)))
      have e30j := p_safe_jump ce (b := 30) (j := 1) (by decide) (by rw [PB.block_parseNext]; rfl)
        (by rw [PB.block_parseNext]) c31 f31
      have hsi31 : c31.readReg .rsi = ptr + UInt64.ofNat (idx + 1) := by
        show c30.readReg .rsi + signExtend32 (UInt32.ofNat 1) = _
        rw [hsi30, p_signExtend32_ofNat (by decide), UInt64.add_assoc, ← UInt64.ofNat_add]
      obtain ⟨mR, core', fl', hrest, hmemR, hspR, hsavedR, hresR⟩ :=
        ih (idx + 1) nextAcc (core := c31) (fl := f31) (by omega)
          (by rw [show c31.memory = core.memory from hmem30]; exact hbytes)
          (by rw [show c31.memory = core.memory from hmem30]; exact hnul)
          hsi31 hax30 hr9_30 hrsp30
          (by rw [show c31.memory = core.memory from hmem30]; exact hret)
      refine ⟨_, core', fl',
        (e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5' ⟫ (h28 ⟫ (h30 ⟫ (e30 ⟫ e30j))))))))) ⟫ hrest,
        hmemR.trans hmem30, hspR,
        fun r hr' => (hsavedR r hr').trans
          ((p_saved_setReg (.inr (.inr (.inr (.inl rfl)))) r hr').trans (hsaved30 r hr')), ?_⟩
      rw [hdrop]; simp only [parseDigitsAux, hdig, and_self, ↓reduceIte]; exact hresR
    · -- non-digit: branch to parseBad (block 32)
      have hcx1Gt : 9 < (c1.readReg .rcx).toNat := by
        rw [hcx1]
        have hsub : (c0.readReg .rcx - 48).toNat = (2 ^ 64 - 48 + a[idx]) % 2 ^ 64 := by
          rw [UInt64.toNat_sub, hcxVal]; rfl
        rw [hsub]
        by_cases hlt48 : a[idx] < 48
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show 2 ^ 64 - 48 + a[idx] = 2 ^ 64 + (a[idx] - 48) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      have hc25 : Condition.holds .unsignedGt .w64 (c1.readReg .rcx) (signExtend32 (UInt32.ofNat 9)) = true := by
        rw [show signExtend32 (UInt32.ofNat 9) = 9 by decide, pholds_unsignedGt]
        exact decide_eq_true hcx1Gt
      obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 25) (j := 1) (by decide) (by rw [PB.block_parseDigit]; rfl)
        (by rw [PB.block_parseDigit]) c1 f2 hc25
      have e4 := p_safe_movI ce (b := 32) (j := 0) (by decide) (r := .rdx) (v := 2) (by rw [PB.block_parseBad]; rfl) c1 f3
      let c2 := c1.setReg .rdx 2
      have e5 := p_safe_ret ce (b := 32) (j := 1) (by decide) (by rw [PB.block_parseBad]; rfl)
        (by rw [PB.block_parseBad]) c2 f3
        (fun j hj => by rw [show c2.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp]; exact p_shellTop_sub8_notHeader ce hj)
      rw [show c2.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp,
        show c2.memory = core.memory from rfl, hret] at e5
      let c3 := c2.setReg .rsp ((UInt64.ofNat input.layout.shellTop - 8) + 8)
      refine ⟨_, c3, f3, e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5)))), rfl, p_shellTop_sub8_add8 ce,
        fun r hr' => (p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
          ((p_saved_setReg (.inr (.inr (.inl rfl))) r hr').trans
            ((p_saved_setReg (.inr (.inl rfl)) r hr').trans (p_saved_setReg (.inr (.inl rfl)) r hr'))), ?_⟩
      rw [hdrop]; simp only [parseDigitsAux, hdig, ↓reduceIte]; rfl

private theorem p_safe_parse {a : List Nat} (ha : ∀ b ∈ a, 0 < b ∧ b < 256)
    {ptr retAddr : Word} {core : Core} {fl : ByteEval.Flags}
    (hbytes : ∀ i < a.length, core.memory.bytes (ptr + UInt64.ofNat i) = UInt8.ofNat a[i]!)
    (hnul : core.memory.bytes (ptr + UInt64.ofNat a.length) = 0)
    (hnh : ∀ i ≤ a.length, ¬ HeaderAddr (ptr + UInt64.ofNat i))
    (hsi : core.readReg .rsi = ptr)
    (hrsp : core.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8)
    (hret : core.memory.read64 (UInt64.ofNat input.layout.shellTop - 8) = retAddr) :
    ∃ (m : Nat) (core' : Core) (fl' : ByteEval.Flags),
      SafeByteRun ce.bytes (pSegs input) m ⟨core, paddr ce 23 0, fl⟩
        ⟨core'.withPerms noHeaderR (inSegsW (pSegs input)), retAddr, fl'⟩ ∧
      core'.memory = core.memory ∧
      core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
      (∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), core'.readReg r = core.readReg r) ∧
      match parseArgBytes a with
      | .ok v => core'.readReg .rdx = 0 ∧ core'.readReg .rax = UInt64.ofNat v
      | .overflow => core'.readReg .rdx = 1
      | .bad => core'.readReg .rdx = 2 := by
  have e0 := p_safe_movI ce (b := 23) (j := 0) (by decide) (r := .rax) (v := 0) (by rw [PB.block_parse]; rfl) core fl
  let c0 := core.setReg .rax 0
  have e1 := p_safe_movI ce (b := 23) (j := 1) (by decide) (r := .r9) (v := 0) (by rw [PB.block_parse]; rfl) c0 fl
  let c1 := c0.setReg .r9 0
  have e2 := p_safe_load8 ce (b := 23) (j := 2) (by decide) (by rw [PB.block_parse]; rfl) c1 fl
    (by
      rw [p_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change ¬ HeaderAddr (core.readReg .rsi)
      rw [hsi]; simpa using hnh 0 (Nat.zero_le _))
  let c2 := c1.setReg .rcx (Width.w8.truncate (c1.memory.read .w8 ((SB.at_ .rsi).eval c1)))
  have hsaved2 : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), c2.readReg r = core.readReg r :=
    fun r hr' => (p_saved_setReg (.inr (.inl rfl)) r hr').trans
      ((p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) r hr').trans
        (p_saved_setReg (.inl rfl) r hr'))
  cases a with
  | nil =>
    have hcx0 : c2.readReg .rcx = 0 := by
      apply UInt64.toNat_inj.mp
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval c1))).toNat = 0
      rw [load8_toNat, p_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change (core.memory.bytes (core.readReg .rsi)).toNat = 0
      rw [hsi]; simpa using congrArg UInt8.toNat hnul
    have hc23 : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = true := by
      rw [hcx0]; decide
    obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 23) (j := 3) (by decide) (by rw [PB.block_parse]; rfl)
      (by rw [PB.block_parse]) c2 fl hc23
    have e4 := p_safe_movI ce (b := 32) (j := 0) (by decide) (r := .rdx) (v := 2) (by rw [PB.block_parseBad]; rfl) c2 f3
    let c3 := c2.setReg .rdx 2
    have e5 := p_safe_ret ce (b := 32) (j := 1) (by decide) (by rw [PB.block_parseBad]; rfl)
      (by rw [PB.block_parseBad]) c3 f3
      (fun j hj => by rw [show c3.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp]; exact p_shellTop_sub8_notHeader ce hj)
    rw [show c3.readReg .rsp = UInt64.ofNat input.layout.shellTop - 8 from hrsp,
      show c3.memory = core.memory from rfl, hret] at e5
    let c4 := c3.setReg .rsp ((UInt64.ofNat input.layout.shellTop - 8) + 8)
    exact ⟨_, c4, f3, e0 ⟫ (e1 ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ e5)))), rfl, p_shellTop_sub8_add8 ce,
      fun r hr' => (p_saved_setReg (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) r hr').trans
        ((p_saved_setReg (.inr (.inr (.inl rfl))) r hr').trans (hsaved2 r hr')), rfl⟩
  | cons b bs =>
    have hb0 := ha b List.mem_cons_self
    have hcxVal : (c2.readReg .rcx).toNat = b := by
      show (Width.w8.truncate (core.memory.read .w8 ((SB.at_ .rsi).eval c1))).toNat = b
      rw [load8_toNat, p_eval_at c1 .rsi (by decide), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      change (core.memory.bytes (core.readReg .rsi)).toNat = b
      rw [hsi]
      have h0 := hbytes 0 (Nat.zero_lt_succ _)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
      simp only [List.getElem!_cons_zero] at h0
      rw [h0]; exact Nat.mod_eq_of_lt hb0.2
    have hc23 : Condition.holds .eq .w64 (c2.readReg .rcx) (signExtend32 (UInt32.ofNat 0)) = false := by
      rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, pholds_eq]
      have hne : c2.readReg .rcx ≠ 0 := ne_of_toNat (by rw [hcxVal]; show b ≠ 0; omega)
      simpa using hne
    obtain ⟨f3, e3⟩ := p_safe_cmpI ce (b := 23) (j := 3) (by decide) (by rw [PB.block_parse]; rfl)
      (by rw [PB.block_parse]) c2 fl hc23
    obtain ⟨mL, core', fl', hL, hmemL, hspL, hsavedL, hresL⟩ :=
      p_safe_parseLoop ce ha hnh (b :: bs).length 0 0 (core := c2) (fl := f3)
        (Nat.zero_add _) hbytes hnul
        (by show core.readReg .rsi = ptr + 0; rw [hsi, UInt64.add_zero])
        rfl (by simp; rfl) hrsp hret
    refine ⟨_, core', fl', (e0 ⟫ (e1 ⟫ (e2 ⟫ e3))) ⟫ hL, hmemL, hspL,
      fun r hr' => (hsavedL r hr').trans (hsaved2 r hr'), ?_⟩
    simp only [parseArgBytes]
    rw [List.drop_zero] at hresL
    cases hpd : parseDigitsAux 0 (b :: bs) with
    | none => rw [hpd] at hresL; exact hresL
    | some total =>
      rw [hpd] at hresL
      by_cases hlt : total < 2 ^ 64
      · simp only [hlt, ↓reduceIte] at hresL ⊢; exact hresL
      · simp only [hlt, ↓reduceIte] at hresL ⊢; exact hresL

/-! ## Section 4: Safe Simulation of Confinement, Argument Loop, `cx_init` + `root` Calls -/

include ce in
private theorem p_write_scratch_outside {m : Memory} {off : Nat} {v : Word} (hoff : off ≤ 248) :
    ∀ a, OutsideSegments (pSegs input) a →
      (m.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat off) v).bytes a = m.bytes a := by
  intro a hout
  rw [write_bytes_apart]
  intro j hj heq
  apply p_scratch_inStack ce (k := off + j) (by simp [Width.bytes] at hj; omega)
  rw [UInt64.ofNat_add, ← UInt64.add_assoc, ← heq]
  exact hout

private theorem p_argBlock_preserve {m m' : Memory} {sp0 : Word} {args : List (List Nat)}
    (hab : ArgBlock m sp0 args (fun a => OutsideSegments (pSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (hout : ∀ a, OutsideSegments (pSegs input) a → m'.bytes a = m.bytes a) :
    ArgBlock m' sp0 args (fun a => OutsideSegments (pSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  have hr_eq : ∀ s, (∀ b < 8, OutsideSegments (pSegs input) (s + UInt64.ofNat b)) →
      m'.read64 s = m.read64 s := fun s hs => read64_congr hout hs
  have hslot_add : ∀ (a b : Nat), sp0 + UInt64.ofNat a + UInt64.ofNat b = sp0 + UInt64.ofNat (a + b) :=
    fun a b => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  have hslot_eq : ∀ idx a, args[idx]? = some a →
      m'.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) = m.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) := by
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
    · rw [hslot, hout _ (h7 idx a ha j (by omega)).1]; exact hbs j hj
    · rw [hslot, hout _ (h7 idx a ha a.length (Nat.le_refl _)).1]; exact hnl
  · intro idx a ha j hj
    rw [hslot_eq idx a ha]; exact h7 idx a ha j hj

private theorem p_safe_confine {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (heq : HeaderEquiv ⟨core, paddr ce 0 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) {P : Prop}
    (hcont : ∀ k' core2 fl2 s2 σ2, σ = started (fileBase + ce.plan.placement.dataOffset) ++ σ2 →
      core2.memory.bytes = core.memory.bytes → core2.readReg .rsp = core.readReg .rsp →
      HeaderEquiv ⟨core2, paddr ce 2 0, fl2⟩ s2 →
      (∀ a, OutsideSegments (pSegs input) a → s2.core.memory.bytes a = s_img.core.memory.bytes a) →
      Cert.RunN img k' s2 σ2 t_img →
      SafeRunResult ce.bytes img (pSegs input) ⟨core2, paddr ce 2 0, fl2⟩ s2 t_img σ2 ∨ P) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 0 0, fl⟩ s_img t_img σ ∨ P := by
  let D := fileBase + ce.plan.placement.dataOffset
  have e1 := p_safe_movI ce (b := 0) (j := 0) (by decide) (r := .rax) (v := 157) (by rw [PB.block_start]; rfl) core fl
  let k1 := core.setReg .rax 157
  have e2 := p_safe_movI ce (b := 0) (j := 1) (by decide) (r := .rdi) (v := 38) (by rw [PB.block_start]; rfl) k1 fl
  let k2 := k1.setReg .rdi 38
  have e3 := p_safe_movI ce (b := 0) (j := 2) (by decide) (r := .rsi) (v := 1) (by rw [PB.block_start]; rfl) k2 fl
  let k3 := k2.setReg .rsi 1
  have e4 := p_safe_movI ce (b := 0) (j := 3) (by decide) (r := .rdx) (v := 0) (by rw [PB.block_start]; rfl) k3 fl
  let k4 := k3.setReg .rdx 0
  have e5 := p_safe_movI ce (b := 0) (j := 4) (by decide) (r := .r10) (v := 0) (by rw [PB.block_start]; rfl) k4 fl
  let k5 := k4.setReg .r10 0
  have e6 := p_safe_movI ce (b := 0) (j := 5) (by decide) (r := .r8) (v := 0) (by rw [PB.block_start]; rfl) k5 fl
  let k6 := k5.setReg .r8 0
  have hsys0 := p_safe_sys ce (b := 0) (j := 6) (by decide) (by rw [PB.block_start]; rfl)
    (s := ⟨k6.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 0 6, fl⟩) rfl
    (Or.inl ⟨rfl, rfl⟩) (fun h => by change (157 : Word) = 1 at h; cases h)
  have hnext0 := (psyscall_at ce (b := 0) (j := 6) (by decide) (by rw [PB.block_start]; rfl)
    (s := ⟨k6.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 0 6, fl⟩) rfl).2.2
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
      let cU1 := (returned ⟨k6.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 0 6, fl⟩ r1 rcx1 r11_1 fl1).core
      have hu1Eq : returned ((⟨k6.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 0 6, fl⟩ : ByteEval.State).withPerms
          noHeaderR (inSegsW (pSegs input))) r1 rcx1 r11_1 fl1 =
          ⟨cU1, paddr ce 0 7, fl1⟩ := by
        show ByteEval.State.mk cU1 (paddr ce 0 6 + 2) fl1 = ⟨cU1, paddr ce 0 7, fl1⟩
        rw [show paddr ce 0 6 + 2 = paddr ce 0 7 from hnext0]
      rw [hu1Eq] at heqU1 ⊢
      by_cases hr1z : r1 = 0
      · subst hr1z
        obtain ⟨f3, e7⟩ := p_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [PB.block_start]; rfl)
          (by rw [PB.block_start]) cU1 fl1 (taken := false) rfl
        have g1 := p_safe_movI ce (b := 1) (j := 0) (by decide) (r := .rax) (v := 317) (by rw [PB.block_seccomp]; rfl) cU1 f3
        let m1 := cU1.setReg .rax 317
        have g2 := p_safe_movI ce (b := 1) (j := 1) (by decide) (r := .rdi) (v := 1) (by rw [PB.block_seccomp]; rfl) m1 f3
        let m2 := m1.setReg .rdi 1
        have g3 := p_safe_movI ce (b := 1) (j := 2) (by decide) (r := .rsi) (v := 0) (by rw [PB.block_seccomp]; rfl) m2 f3
        let m3 := m2.setReg .rsi 0
        have g4 := p_safe_movI ce (b := 1) (j := 3) (by decide) (r := .rdx) (v := fprogAddr D) (by rw [PB.block_seccomp]; rfl) m3 f3
        let m4 := m3.setReg .rdx (UInt64.ofNat (fprogAddr D))
        have hsys1 := p_safe_sys ce (b := 1) (j := 4) (by decide) (by rw [PB.block_seccomp]; rfl)
          (s := ⟨m4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 1 4, f3⟩) rfl
          (Or.inr (.inl ⟨rfl, rfl, rfl⟩)) (fun h => by change (317 : Word) = 1 at h; cases h)
        have hnext1 := (psyscall_at ce (b := 1) (j := 4) (by decide) (by rw [PB.block_seccomp]; rfl)
          (s := ⟨m4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 1 4, f3⟩) rfl).2.2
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
            let cU2 := (returned ⟨m4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 1 4, f3⟩ r2 rcx2 r11_2 fl2).core
            have hu2Eq : returned ((⟨m4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 1 4, f3⟩ : ByteEval.State).withPerms
                noHeaderR (inSegsW (pSegs input))) r2 rcx2 r11_2 fl2 =
                ⟨cU2, paddr ce 1 5, fl2⟩ := by
              show ByteEval.State.mk cU2 (paddr ce 1 4 + 2) fl2 = ⟨cU2, paddr ce 1 5, fl2⟩
              rw [show paddr ce 1 4 + 2 = paddr ce 1 5 from hnext1]
            rw [hu2Eq] at heqU2 ⊢
            by_cases hr2z : r2 = 0
            · subst hr2z
              obtain ⟨f4, e8⟩ := p_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [PB.block_seccomp]; rfl)
                (by rw [PB.block_seccomp]) cU2 fl2 (taken := false) rfl
              refine safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 hk3 _ hr3 => ?_
              have hσEq : σ = started D ++ σ2 := by
                rw [hσ1, hσ2]; rfl
              have hkeptAll : ∀ a, OutsideSegments (pSegs input) a → s3.core.memory.bytes a = s_img.core.memory.bytes a :=
                fun a ha => (hk3 a ha).trans ((congrFun hbytesU2 a).trans ((hk2 a ha).trans ((congrFun hbytesU1 a).trans (hk1 a ha))))
              exact hcont _ (cU2.withPerms noHeaderR (inSegsW (pSegs input))) f4 s3 σ2 hσEq rfl rfl heq3 hkeptAll hr3
            · have hne2 : (cU2.readReg .rax != 0) = true := by change (r2 != 0) = true; simpa using hr2z
              obtain ⟨f4, e8⟩ := p_safe_ifNz ce (b := 1) (j := 5) (by decide) (by rw [PB.block_seccomp]; rfl)
                (by rw [PB.block_seccomp]) cU2 fl2 hne2
              exact safeRun_through_bytes hag e8 heqU2 hrU2 fun s3 heq3 _ _ hr3 =>
                .inl (p_safe_report ce .confine hag heq3 hr3)
      · have hne1 : (cU1.readReg .rax != 0) = true := by change (r1 != 0) = true; simpa using hr1z
        obtain ⟨f3, e7⟩ := p_safe_ifNz ce (b := 0) (j := 7) (by decide) (by rw [PB.block_start]; rfl)
          (by rw [PB.block_start]) cU1 fl1 hne1
        exact safeRun_through_bytes hag e7 heqU1 hrU1 fun s2 heq2 _ _ hr2 =>
          .inl (p_safe_report ce .confine hag heq2 hr2)

private theorem p_safe_args_loop {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args) (hlen : args.length = input.arity) {sp0 : Word} :
    ∀ (rem i : Nat) (acc : List Nat) {k : Nat} {core : Core} {fl : ByteEval.Flags}
      {s_img t_img : ByteEval.State} {σ : List Sys} {P : Prop},
      i + rem = input.arity →
      acc.length = i →
      (∀ x ∈ acc, x < 2 ^ 64) →
      ArgBlock core.memory sp0 args (fun a => OutsideSegments (pSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) →
      core.readReg .r12 = sp0 + 8 →
      core.readReg .rbp = UInt64.ofNat input.layout.stackTop →
      core.readReg .r13 = UInt64.ofNat input.layout.stackTop →
      core.readReg .r14 = UInt64.ofNat input.layout.regionStart →
      core.readReg .rsp = UInt64.ofNat input.layout.shellTop →
      core.readReg .r15 = UInt64.ofNat i →
      (∀ idx < 5, core.memory.read64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
        UInt64.ofNat (acc[idx]?.getD 0)) →
      HeaderEquiv ⟨core, paddr ce 4 0, fl⟩ s_img →
      Cert.RunN img k s_img σ t_img →
      (∀ rest, parseArgsList (args.drop i) = .ok rest →
        ∀ k' core' fl' s' ,
          core'.readReg .rbp = UInt64.ofNat input.layout.stackTop →
          core'.readReg .r13 = UInt64.ofNat input.layout.stackTop →
          core'.readReg .r14 = UInt64.ofNat input.layout.regionStart →
          core'.readReg .rsp = UInt64.ofNat input.layout.shellTop →
          (∀ idx < 5, core'.memory.read64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
            UInt64.ofNat ((acc ++ rest)[idx]?.getD 0)) →
          (∀ x ∈ acc ++ rest, x < 2 ^ 64) →
          HeaderEquiv ⟨core', paddr ce 8 0, fl'⟩ s' →
          Cert.RunN img k' s' σ t_img →
          SafeRunResult ce.bytes img (pSegs input) ⟨core', paddr ce 8 0, fl'⟩ s' t_img σ ∨ P) →
      SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 4 0, fl⟩ s_img t_img σ ∨ P := by
  intro rem
  induction rem with
  | zero =>
    intro i acc k core fl s_img t_img σ P hi haccLen haccLt _ _ hrbp hr13 hr14 hrsp hr15 hslots heq hr hcont
    have hieq : i = input.arity := by omega
    subst hieq
    have hdrop : args.drop input.arity = [] := List.drop_eq_nil_of_le (by omega)
    have hff := plainFileFacts ce
    have har : input.arity ≤ 5 := hff.arity
    have hseA : signExtend32 (UInt32.ofNat input.arity) = UInt64.ofNat input.arity := p_signExtend32_ofNat (by omega)
    have hge : Condition.holds .unsignedGe .w64 (core.readReg .r15) (signExtend32 (UInt32.ofNat input.arity)) = true := by
      rw [hr15, hseA, pholds_unsignedGe]; exact decide_eq_true (Nat.le_refl _)
    obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 4) (j := 0) (by decide) (by rw [PB.block_loopHead]; rfl)
      (by rw [PB.block_loopHead]) core fl hge
    exact safeRun_through_bytes hag e1 heq hr fun s1 heq1 _ _ hr1 =>
      hcont [] (by rw [hdrop]; rfl) _ (core.withPerms noHeaderR (inSegsW (pSegs input))) f1 s1
        hrbp hr13 hr14 hrsp
        (fun idx hidx => by
          change (core.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
          unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms, List.append_nil]
          exact hslots idx hidx)
        (by simpa using haccLt) heq1 hr1
  | succ rem ih =>
    intro i acc k core fl s_img t_img σ P hi haccLen haccLt hab hr12 hrbp hr13 hr14 hrsp hr15 hslots heq hr hcont
    have hff := plainFileFacts ce
    have har : input.arity ≤ 5 := hff.arity
    have hL := plainLayout_numbers ce
    have hd : dataBase = 268435456 := rfl
    have hilt : i < args.length := by omega
    have hdrop : args.drop i = args[i] :: args.drop (i + 1) := List.drop_eq_getElem_cons hilt
    have hseA : signExtend32 (UInt32.ofNat input.arity) = UInt64.ofNat input.arity := p_signExtend32_ofNat (by omega)
    have hgeF : Condition.holds .unsignedGe .w64 (core.readReg .r15) (signExtend32 (UInt32.ofNat input.arity)) = false := by
      rw [hr15, hseA, pholds_unsignedGe, toNat_small (by omega), toNat_small (by omega)]
      exact decide_eq_false (by omega)
    obtain ⟨f1, e1⟩ := p_safe_cmpI ce (b := 4) (j := 0) (by decide) (by rw [PB.block_loopHead]; rfl)
      (by rw [PB.block_loopHead]) core fl hgeF
    -- block 5: ld rsi, [r12 + 8 + 8*r15]; call 23
    have hevalSlot : (atIdx .r12 8 .r15 .eight).eval core = sp0 + UInt64.ofNat (8 * (i + 2)) := by
      simp only [MemAddr.eval, hr12, IndexReg.gpr, Scale.word, hr15]
      rw [show signExtend32 (UInt32.ofNat 8) = UInt64.ofNat 8 by decide,
        show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul, UInt64.add_assoc, UInt64.add_assoc,
        ← UInt64.ofNat_add, ← UInt64.ofNat_add]
      congr 1; congr 1; omega
    have hslotNH : ∀ b < 8, ¬ HeaderAddr ((atIdx .r12 8 .r15 .eight).eval core + UInt64.ofNat b) := by
      intro b hb
      rw [hevalSlot, UInt64.add_assoc, ← UInt64.ofNat_add]
      obtain ⟨argc, _, _, h3, _, _, h6, _⟩ := hab
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hilt
      · exact (h6 (i + 2) (by omega) b hb).2.2
    have e2 := p_safe_load64 ce (b := 5) (j := 0) (by decide) (by rw [PB.block_parseArg]; rfl) core f1 hslotNH
    let ptr := core.memory.read64 (sp0 + UInt64.ofNat (8 * (i + 2)))
    let c1 := core.setReg .rsi ptr
    have e2' : SafeByteRun ce.bytes (pSegs input) 1 ⟨core, paddr ce 5 0, f1⟩
        ⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 5 1, f1⟩ := by
      simpa [c1, ptr, hevalSlot] using e2
    have ecall := p_safe_call ce (b := 5) (j := 1) (by decide) (t := 23) (by rw [PB.block_parseArg]; rfl) c1 f1
      (fun j hj => by rw [show c1.readReg .rsp = UInt64.ofNat input.layout.shellTop from hrsp]; exact p_shellTop_sub8_inStack ce hj)
    let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.shellTop - 8) (paddr ce 5 2)
    let c2 : Core := { c1.setReg .rsp (UInt64.ofNat input.layout.shellTop - 8) with memory := mem1 }
    have ecall' : SafeByteRun ce.bytes (pSegs input) 1 ⟨c1, paddr ce 5 1, f1⟩
        ⟨c2.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 23 0, f1⟩ := by
      have hc1sp : c1.readReg .rsp = UInt64.ofNat input.layout.shellTop := hrsp
      have hc1mem : c1.memory = core.memory := rfl
      simpa [c2, mem1, hc1sp, hc1mem] using ecall
    have hmem1Out : ∀ a, OutsideSegments (pSegs input) a → mem1.bytes a = core.memory.bytes a := by
      intro a ha; unfold mem1; rw [p_shellTop_sub8_eq ce]; exact p_write_scratch_outside ce (by decide) a ha
    have hab1 := p_argBlock_preserve hab hmem1Out
    have ⟨_, _, _, _, _, hstr1, _, hapt1⟩ := hab1
    have hptrEq1 : mem1.read64 (sp0 + UInt64.ofNat (8 * (i + 2))) = ptr := by
      apply read64_congr hmem1Out
      intro b hb; rw [UInt64.add_assoc, ← UInt64.ofNat_add]
      obtain ⟨argc, _, _, h3, _, _, h6, _⟩ := hab
      rcases h3 with ⟨rfl, rfl⟩ | rfl
      · simp at hilt
      · exact (h6 (i + 2) (by omega) b hb).1
    obtain ⟨_, hbytes1, hnul1⟩ := hstr1 i args[i] (List.getElem?_eq_getElem hilt)
    have hnh1 : ∀ idx' ≤ args[i].length, ¬ HeaderAddr (ptr + UInt64.ofNat idx') := by
      intro idx' hidx'
      have h := (hapt1 i args[i] (List.getElem?_eq_getElem hilt) idx' hidx').2.2
      rwa [hptrEq1] at h
    rw [hptrEq1] at hbytes1 hnul1
    have haOk : ∀ b ∈ args[i], 0 < b ∧ b < 256 := hargs args[i] (List.getElem_mem hilt)
    obtain ⟨mp, c3, f3, hrunP, hmemP, hspP, hsavedP, hresP⟩ :=
      p_safe_parse ce haOk (ptr := ptr) (retAddr := paddr ce 5 2) (core := c2) (fl := f1)
        hbytes1 hnul1 hnh1 rfl rfl (write_read64_same _ _ _)
    have hrbp3 : c3.readReg .rbp = UInt64.ofNat input.layout.stackTop := (hsavedP .rbp (by simp)).trans hrbp
    have hr12_3 : c3.readReg .r12 = sp0 + 8 := (hsavedP .r12 (by simp)).trans hr12
    have hr13_3 : c3.readReg .r13 = UInt64.ofNat input.layout.stackTop := (hsavedP .r13 (by simp)).trans hr13
    have hr14_3 : c3.readReg .r14 = UInt64.ofNat input.layout.regionStart := (hsavedP .r14 (by simp)).trans hr14
    have hr15_3 : c3.readReg .r15 = UInt64.ofNat i := (hsavedP .r15 (by simp)).trans hr15
    have hpreP := e1 ⟫ (e2' ⟫ (ecall' ⟫ hrunP))
    cases hpa : parseArgBytes args[i] with
    | overflow =>
      rw [hpa] at hresP
      have hc5 : Condition.holds .ne .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by rw [hresP]; decide
      obtain ⟨f4, e4⟩ := p_safe_cmpI ce (b := 5) (j := 2) (by decide) (by rw [PB.block_parseArg]; rfl)
        (by rw [PB.block_parseArg]) c3 f3 hc5
      have hc6 : Condition.holds .eq .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 1)) = true := by rw [hresP]; decide
      obtain ⟨f5, e5⟩ := p_safe_cmpI ce (b := 6) (j := 0) (by decide) (by rw [PB.block_parseErr]; rfl)
        (by rw [PB.block_parseErr]) c3 f4 hc6
      exact safeRun_through_bytes hag (hpreP ⟫ (e4 ⟫ e5)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_report ce .natOverflow hag heq1 hr1)
    | bad =>
      rw [hpa] at hresP
      have hc5 : Condition.holds .ne .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = true := by rw [hresP]; decide
      obtain ⟨f4, e4⟩ := p_safe_cmpI ce (b := 5) (j := 2) (by decide) (by rw [PB.block_parseArg]; rfl)
        (by rw [PB.block_parseArg]) c3 f3 hc5
      have hc6 : Condition.holds .eq .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 1)) = false := by rw [hresP]; decide
      obtain ⟨f5, e5⟩ := p_safe_cmpI ce (b := 6) (j := 0) (by decide) (by rw [PB.block_parseErr]; rfl)
        (by rw [PB.block_parseErr]) c3 f4 hc6
      exact safeRun_through_bytes hag (hpreP ⟫ (e4 ⟫ e5)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_report ce .numeral hag heq1 hr1)
    | ok v =>
      rw [hpa] at hresP
      obtain ⟨hdx0, haxV⟩ := hresP
      have hvLt : v < 2 ^ 64 := by
        cases ha_eq : args[i] with
        | nil => rw [ha_eq] at hpa; simp [parseArgBytes] at hpa
        | cons b bs =>
          rw [ha_eq] at hpa; simp only [parseArgBytes] at hpa
          cases hd' : parseDigitsAux 0 (b :: bs) with
          | none => simp [hd'] at hpa
          | some m => simp only [hd'] at hpa; split at hpa <;> cases hpa; assumption
      have hc5 : Condition.holds .ne .w64 (c3.readReg .rdx) (signExtend32 (UInt32.ofNat 0)) = false := by rw [hdx0]; decide
      obtain ⟨f4, e4⟩ := p_safe_cmpI ce (b := 5) (j := 2) (by decide) (by rw [PB.block_parseArg]; rfl)
        (by rw [PB.block_parseArg]) c3 f3 hc5
      have hevalSt : (atIdx .rbp 0 .r15 .eight).eval c3 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * i) := by
        simp only [MemAddr.eval, hrbp3, IndexReg.gpr, Scale.word, hr15_3]
        rw [show signExtend32 (UInt32.ofNat 0) = 0 by decide, UInt64.add_zero,
          show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul, Nat.mul_comm i 8]
      have e5 := p_safe_store64 ce (b := 7) (j := 0) (by decide) (by rw [PB.block_storeArg]; rfl) c3 f4
        (fun j hj => by rw [hevalSt, UInt64.add_assoc, ← UInt64.ofNat_add]; exact p_scratch_inStack ce (by omega))
      let mem4 := mem1.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * i)) (UInt64.ofNat v)
      let c4 : Core := { c3 with memory := mem4 }
      have e5' : SafeByteRun ce.bytes (pSegs input) 1 ⟨c3, paddr ce 7 0, f4⟩
          ⟨c4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 7 1, f4⟩ := by
        simpa [c4, mem4, hevalSt, haxV, hmemP] using e5
      obtain ⟨f6, e6⟩ := p_safe_alu ce (b := 7) (j := 1) (by decide) (by rw [PB.block_storeArg]; rfl) c4 f4
      let c5 := c4.writeReg .w64 .r15 (AluOp.add.eval (c4.readReg .r15) (signExtend32 (UInt32.ofNat 1)))
      have e7 := p_safe_jump ce (b := 7) (j := 2) (by decide) (by rw [PB.block_storeArg]; rfl)
        (by rw [PB.block_storeArg]) c5 f6
      have hab4 := p_argBlock_preserve hab1 (fun a ha => p_write_scratch_outside ce (off := 8 * i) (v := UInt64.ofNat v) (by omega) a ha)
      have hslots4 : ∀ idx < 5, c5.memory.read64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
          UInt64.ofNat ((acc ++ [v])[idx]?.getD 0) := by
        intro idx hidx
        change mem4.read64 _ = _
        unfold mem4
        by_cases hki : idx = i
        · subst hki
          rw [write_read64_same, List.getElem?_append_right (by omega)]
          simp [haccLen]
        · rw [write_read64_apart]
          · unfold mem1; rw [p_shellTop_sub8_eq ce, write_read64_apart]
            · rw [hslots idx hidx]
              by_cases hlt' : idx < i
              · rw [List.getElem?_append_left (by omega)]
              · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [haccLen]; omega)]
            · intro b1 hb1 b2 hb2 heqB
              have h1 := congrArg UInt64.toNat heqB
              rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                ← UInt64.ofNat_add, ← UInt64.ofNat_add,
                toNat_small (by omega), toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
              simp [Width.bytes] at hb2; omega
          · intro b1 hb1 b2 hb2 heqB
            have h1 := congrArg UInt64.toNat heqB
            rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
              ← UInt64.ofNat_add, ← UInt64.ofNat_add,
              toNat_small (by omega), toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
            simp [Width.bytes] at hb2; omega
      have hr15_5 : c5.readReg .r15 = UInt64.ofNat (i + 1) := by
        simp only [c5, c4, Core.writeReg, Core.readReg, Core.setReg, Registers.set,
          AluOp.eval, BEq.rfl, ↓reduceIte]
        rw [show c3.registers .r15 = UInt64.ofNat i from hr15_3,
          show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat 1 by decide, ← UInt64.ofNat_add]
      refine safeRun_through_bytes hag (hpreP ⟫ (e4 ⟫ (e5' ⟫ (e6 ⟫ e7)))) heq hr
        fun sNext heqN _ _ hrN =>
        ih (i + 1) (acc ++ [v]) (core := c5.withPerms noHeaderR (inSegsW (pSegs input))) (fl := f6)
          (by omega) (by simp [haccLen])
          (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact haccLt x h1
            · simp at h2; subst h2; exact hvLt)
          (ArgBlock.withPerms hab4 _ _) hr12_3 hrbp3 hr13_3 hr14_3 hspP hr15_5
          (fun idx hidx => by
            change (c5.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
            unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hslots4 idx hidx)
          heqN hrN
          (fun rest hrest k' core' fl' s' hrbp' hr13' hr14' hrsp' hslots' hlt' heq' hr' =>
            hcont (v :: rest) (by rw [hdrop]; simp [parseArgsList, hpa, hrest]) k' core' fl' s'
              hrbp' hr13' hr14' hrsp' (by simpa [List.append_assoc] using hslots')
              (by simpa [List.append_assoc] using hlt') heq' hr')

/-! ### Local Driver Helpers & `cx_init` + `root` Safe Lift -/

private def pInitDriver (s₀ : ByteEval.State) : Driver :=
  { input.layout.driverAt ce.plan.placement.textOffset (plainAddr ce 8 10)
      s₀.core.memory.bytes s₀.flags s₀.core.registers with
    otherXmm := s₀.core.xmms }

private def pRootSite (s₀ : ByteEval.State) (xmms : XMMRegisters := s₀.core.xmms) : Driver.Site :=
  ⟨paddr ce 10 10, ByteEval.aluFlags .and .w64 0 0,
    ((s₀.core.registers.set .rax 0).set .r10 0).set .r11 0, xmms⟩

private theorem pInitDriver_ok (s₀ : ByteEval.State) :
    (pInitDriver ce s₀).Ok ce.plan.placement.textSize := by
  have ff := plainFileFacts ce
  have hlo : fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ plainAddr ce 8 10 := by
    unfold plainAddr; have := ff.textEnd; have := ff.dataEnd; omega
  have hhi : plainAddr ce 8 10 < dataBase := plainAddr_below ce (plainAddr_term_in ce (b := 8) (by decide))
  have h := (input.layout.driverAt_canonicalOk ff.layoutCheck hlo hhi s₀.core.memory.bytes s₀.flags s₀.core.registers).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩

private theorem pRootDriver_ok (s₀ : ByteEval.State) (xmms : XMMRegisters := s₀.core.xmms) :
    ((pInitDriver ce s₀).withSite (pRootSite ce s₀ xmms)).Ok ce.plan.placement.textSize := by
  have ff := plainFileFacts ce
  have hlo : fileBase + ce.plan.placement.textOffset + ce.plan.placement.textSize ≤ plainAddr ce 10 10 := by
    unfold plainAddr; have := ff.textEnd; have := ff.dataEnd; omega
  have hhi : plainAddr ce 10 10 < dataBase := plainAddr_below ce (plainAddr_term_in ce (b := 10) (by decide))
  have h := (input.layout.driverAt_canonicalOk ff.layoutCheck hlo hhi s₀.core.memory.bytes
    (pRootSite ce s₀ xmms).flags (pRootSite ce s₀ xmms).other).toOk
  exact ⟨h.aligned, h.minSize, h.below, h.spAlign, h.spTop, h.budgetMin, h.spLow, h.apart, h.retOut⟩

private theorem p_file_text :
    ∃ text, ELFRead.text? input.object = some text ∧
      (∀ i < text.size, ce.bytes[ce.plan.placement.textOffset + i]? = text[i]?) ∧
      ce.plan.placement.textOffset + text.size ≤ 2 ^ 64 := by
  have ff := plainFileFacts ce
  obtain ⟨parsed, hp, hsize, htext⟩ := ff.text
  have hd : dataBase = 268435456 := rfl
  have hfs : ce.plan.placement.fileSize = ce.plan.placement.shellOffset + ce.plan.placement.shellSize := rfl
  have := ff.below; have := ff.textEnd; have := ff.dataEnd
  refine ⟨parsed.text, by simp [ELFRead.text?, hp], fun i hi => htext i (hsize ▸ hi), by omega⟩

private theorem p_sp_add8 (s₀ : ByteEval.State) :
    (pInitDriver ce s₀).sp + 8 = UInt64.ofNat input.layout.stackTop := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  show UInt64.ofNat (input.layout.stackTop - 8) + UInt64.ofNat 8 = UInt64.ofNat input.layout.stackTop
  rw [← UInt64.ofNat_add, Nat.sub_add_cancel (by omega)]

private theorem pInitDriver_ctx_sub48 (s₀ : ByteEval.State) :
    (pInitDriver ce s₀).ctx - 48 = UInt64.ofNat input.layout.regionStart + 16 := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  show ((UInt64.ofNat input.layout.regionStart + 64) - 48).toNat = (UInt64.ofNat input.layout.regionStart + 16).toNat
  have h64 : (UInt64.ofNat input.layout.regionStart + 64).toNat = input.layout.regionStart + 64 := by
    rw [show (64 : Word) = UInt64.ofNat 64 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h64, show (48 : Word).toNat = 48 from rfl]; omega),
    h64, show (48 : Word).toNat = 48 from rfl,
    show (16 : Word) = UInt64.ofNat 16 from rfl, ← UInt64.ofNat_add, toNat_small (by omega)]
  omega

private theorem p_scratch_unmapped (ret : Nat) (init : Word → UInt8) (fl : ByteEval.Flags)
    (other : GPR → Word) {i : Nat} (hi : i < 256) :
    (input.layout.driverAt ce.plan.placement.textOffset ret init fl other).mapped
      (UInt64.ofNat input.layout.stackTop + UInt64.ofNat i) = false := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have ha : (UInt64.ofNat input.layout.stackTop + UInt64.ofNat i).toNat = input.layout.stackTop + i := by
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  simp only [Driver.mapped, Driver.inRegion, Driver.inStack, Layout.driverAt, ha,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rw [toNat_small (show input.layout.regionStart < 2 ^ 64 by omega),
      toNat_small (show input.layout.region < 2 ^ 64 by omega),
      toNat_small (show input.layout.stackTop - 8 < 2 ^ 64 by omega)]
  omega

private theorem p_safe_glue {ns : List Nat} {s₀ : ByteEval.State} {xmms : XMMRegisters}
    (hrbp : s₀.core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : s₀.core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hslots : ∀ k < 5, wordOf (pInitDriver ce s₀).initBytes
      (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * k)) = UInt64.ofNat (ns[k]?.getD 0)) :
    ∀ s₁, Returned (pInitDriver ce s₀) (pInitDriver ce s₀).initBytes 0 s₁ →
      s₁.core.xmms = xmms →
      ∃ s₂, SafeByteRun ce.bytes (pSegs input) plainGlueSteps s₁ s₂ ∧
        64 ≤ (s₂.rip - fetchBase).toNat ∧
        AtCall ce.bytes input.object input.root
          ((pInitDriver ce s₀).withSite (pRootSite ce s₀ xmms))
          (ns.map UInt64.ofNat) s₁.core.memory.bytes s₂ := by
  intro s₁ hr hxmms
  have hrsp : s₁.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hr.rsp.trans (p_sp_add8 ce s₀)
  have hrax : s₁.core.readReg .rax = 0 := hr.rax
  have hsaved : ∀ r ∈ SysV.calleeSaved, s₁.core.readReg r = s₀.core.registers r := hr.saved
  have hrbp1 : s₁.core.readReg .rbp = UInt64.ofNat input.layout.stackTop :=
    (hsaved .rbp (by simp [SysV.calleeSaved])).trans hrbp
  have hr13_1 : s₁.core.readReg .r13 = UInt64.ofNat input.layout.stackTop :=
    (hsaved .r13 (by simp [SysV.calleeSaved])).trans hr13
  have hr14_1 : s₁.core.readReg .r14 = UInt64.ofNat input.layout.regionStart :=
    (hsaved .r14 (by simp [SysV.calleeSaved])).trans hr14
  have hslot1 : ∀ k < 5, s₁.core.memory.read64
      (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * k)) = UInt64.ofNat (ns[k]?.getD 0) := by
    intro k hk
    rw [← hslots k hk]
    apply Memory.readLittle_congr
    intro j hj
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    exact hr.frame _ (p_scratch_unmapped ce (plainAddr ce 8 10) s₀.core.memory.bytes s₀.flags
      s₀.core.registers (i := 8 * k + j) (by simp [Width.bytes] at hj; omega))
  -- block 8 terminator: cmp rsp, r13 (3 steps)
  have hc8 : Condition.holds .ne .w64 (s₁.core.readReg .rsp) (s₁.core.readReg .r13) = false := by
    rw [hrsp, hr13_1]; simp [Condition.holds]
  obtain ⟨f1, e1⟩ := p_safe_cmpR ce (b := 8) (j := 10) (by decide) (by rw [PB.block_callInit]; rfl)
    (by rw [PB.block_callInit]) s₁.core s₁.flags hc8
  have e1' : SafeByteRun ce.bytes (pSegs input) 3 s₁ ⟨s₁.core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 9 0, f1⟩ := by
    have hrip1 : s₁.rip = paddr ce 8 10 := hr.rip
    rw [show s₁ = ⟨s₁.core, paddr ce 8 10, s₁.flags⟩ from by rw [← hrip1]]; exact e1
  -- block 9: mov rsp, shellTop (1) + ifNz rax 33 10 (3)
  have e2 := p_safe_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
    (by rw [PB.block_initBack]; rfl) s₁.core f1
  let k2 := s₁.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have hk2ax : k2.readReg .rax = 0 := hrax
  let f2 := ByteEval.aluFlags .and .w64 0 0
  have e3 : SafeByteRun ce.bytes (pSegs input) 3 ⟨k2, paddr ce 9 1, f1⟩
      ⟨k2.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 10 0, f2⟩ := by
    have h := safe_run_branch (segs := pSegs input) ce.shell (p_offsets_ge64 ce).2.2 (plain_file_fit ce)
      (plainShell_get ce (b := 9) (by decide)) (by rw [PB.block_initBack])
      (s := ⟨k2, paddr ce 9 1, f1⟩) (by rw [PB.block_initBack]; rfl) (core := k2)
      (fl := ByteEval.aluFlags .and .w64 (k2.readReg .rax) (k2.readReg .rax))
      (exec_test ((⟨k2, paddr ce 9 1, f1⟩ : ByteEval.State).withPerms noHeaderR (inSegsW (pSegs input))) .rax .rax _)
      (taken := false) (by rw [test_ne_self]; exact congrArg some (by show (k2.readReg .rax != 0) = false; rw [hk2ax]; rfl))
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [show k2.readReg .rax = 0 from hk2ax] at h
    have h' : SafeByteRun ce.bytes (pSegs input) 3 ⟨k2, paddr ce 9 1, f1⟩
        ⟨k2.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 10 0, f2⟩ := by
      unfold paddr; rw [plainAddr_zero]; exact h
    exact h'
  -- block 10 instrs 0..8
  have e4 := p_safe_movR ce (b := 10) (j := 0) (by decide) (d := .rdi) (s := .r14)
    (by rw [PB.block_callRoot]; rfl) k2 f2
  rw [show k2.readReg .r14 = UInt64.ofNat input.layout.regionStart from hr14_1] at e4
  let k3 := k2.setReg .rdi (UInt64.ofNat input.layout.regionStart)
  have hslotNH : ∀ (c : Core) (d : Nat), c.readReg .rbp = UInt64.ofNat input.layout.stackTop → d ≤ 32 →
      ∀ j < 8, ¬ HeaderAddr ((SB.at_ .rbp d).eval c + UInt64.ofNat j) := by
    intro c d hrb hd' j hj
    rw [p_eval_at c .rbp (by omega), hrb, UInt64.add_assoc, ← UInt64.ofNat_add]
    exact p_scratch_notHeader ce (by omega)
  have e5 := p_safe_load64 ce (b := 10) (j := 1) (by decide) (by rw [PB.block_callRoot]; rfl) k3 f2 (hslotNH k3 0 hrbp1 (by decide))
  let v0 := k3.memory.read64 ((SB.at_ .rbp 0).eval k3)
  let k4 := k3.setReg .rsi v0
  have e6 := p_safe_load64 ce (b := 10) (j := 2) (by decide) (by rw [PB.block_callRoot]; rfl) k4 f2 (hslotNH k4 8 hrbp1 (by decide))
  let v1 := k4.memory.read64 ((SB.at_ .rbp 8).eval k4)
  let k5 := k4.setReg .rdx v1
  have e7 := p_safe_load64 ce (b := 10) (j := 3) (by decide) (by rw [PB.block_callRoot]; rfl) k5 f2 (hslotNH k5 16 hrbp1 (by decide))
  let v2 := k5.memory.read64 ((SB.at_ .rbp 16).eval k5)
  let k6 := k5.setReg .rcx v2
  have e8 := p_safe_load64 ce (b := 10) (j := 4) (by decide) (by rw [PB.block_callRoot]; rfl) k6 f2 (hslotNH k6 24 hrbp1 (by decide))
  let v3 := k6.memory.read64 ((SB.at_ .rbp 24).eval k6)
  let k7 := k6.setReg .r8 v3
  have e9 := p_safe_load64 ce (b := 10) (j := 5) (by decide) (by rw [PB.block_callRoot]; rfl) k7 f2 (hslotNH k7 32 hrbp1 (by decide))
  let v4 := k7.memory.read64 ((SB.at_ .rbp 32).eval k7)
  let k8 := k7.setReg .r9 v4
  have e10 := p_safe_movI ce (b := 10) (j := 6) (by decide) (r := .r10) (v := 0) (by rw [PB.block_callRoot]; rfl) k8 f2
  let k9 := k8.setReg .r10 0
  have e11 := p_safe_movI ce (b := 10) (j := 7) (by decide) (r := .r11) (v := 0) (by rw [PB.block_callRoot]; rfl) k9 f2
  let k10 := k9.setReg .r11 0
  have e12 := p_safe_movR ce (b := 10) (j := 8) (by decide) (d := .rsp) (s := .r13) (by rw [PB.block_callRoot]; rfl) k10 f2
  rw [show k10.readReg .r13 = UInt64.ofNat input.layout.stackTop from hr13_1] at e12
  let k11 := k10.setReg .rsp (UInt64.ofNat input.layout.stackTop)
  have hrun16 : SafeByteRun ce.bytes (pSegs input) plainGlueSteps s₁
      ⟨k11.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 10 9, f2⟩ :=
    e1' ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ (e7 ⟫ (e8 ⟫ (e9 ⟫ (e10 ⟫ (e11 ⟫ e12))))))))))
  have hv0Eq : v0 = (ns.map UInt64.ofNat).getD 0 0 := by
    change s₁.core.memory.read64 ((SB.at_ .rbp 0).eval k3) = _
    rw [p_eval_at k3 .rbp (by decide), show k3.readReg .rbp = UInt64.ofNat input.layout.stackTop from hrbp1,
      show (0 : Nat) = 8 * 0 from rfl, hslot1 0 (by decide)]
    cases ns with | nil => rfl | cons _ _ => rfl
  have hv1Eq : v1 = (ns.map UInt64.ofNat).getD 1 0 := by
    change s₁.core.memory.read64 ((SB.at_ .rbp 8).eval k4) = _
    rw [p_eval_at k4 .rbp (by decide), show k4.readReg .rbp = UInt64.ofNat input.layout.stackTop from hrbp1,
      show (8 : Nat) = 8 * 1 from rfl, hslot1 1 (by decide)]
    cases ns with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => rfl
  have hv2Eq : v2 = (ns.map UInt64.ofNat).getD 2 0 := by
    change s₁.core.memory.read64 ((SB.at_ .rbp 16).eval k5) = _
    rw [p_eval_at k5 .rbp (by decide), show k5.readReg .rbp = UInt64.ofNat input.layout.stackTop from hrbp1,
      show (16 : Nat) = 8 * 2 from rfl, hslot1 2 (by decide)]
    cases ns with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => rfl
  have hv3Eq : v3 = (ns.map UInt64.ofNat).getD 3 0 := by
    change s₁.core.memory.read64 ((SB.at_ .rbp 24).eval k6) = _
    rw [p_eval_at k6 .rbp (by decide), show k6.readReg .rbp = UInt64.ofNat input.layout.stackTop from hrbp1,
      show (24 : Nat) = 8 * 3 from rfl, hslot1 3 (by decide)]
    cases ns with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => rfl
  have hv4Eq : v4 = (ns.map UInt64.ofNat).getD 4 0 := by
    change s₁.core.memory.read64 ((SB.at_ .rbp 32).eval k7) = _
    rw [p_eval_at k7 .rbp (by decide), show k7.readReg .rbp = UInt64.ofNat input.layout.stackTop from hrbp1,
      show (32 : Nat) = 8 * 4 from rfl, hslot1 4 (by decide)]
    cases ns with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => rfl
  obtain ⟨off, hoff, hcalls⟩ := pcallsTo ce (b := 10) (j := 9) (by decide)
    (by rw [PB.block_callRoot]; rfl) (s := ⟨k11.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 10 9, f2⟩) rfl
  have h64Call : 64 ≤ (paddr ce 10 9 - fetchBase).toNat := by
    have hlt : plainAddr ce 10 9 < fileBase + ce.bytes.size := by
      have hterm := plainAddr_term_in ce (b := 10) (by decide)
      unfold plainAddr at hterm ⊢
      have hsz10 : (blockAt (plainShellOf ce) 10).instructions.size = 10 := by rw [PB.block_callRoot]; rfl
      have hsucc := instrOffset_succ (blk := blockAt (plainShellOf ce) 10) (j := 9)
        (i := .callExport input.root) (by rw [PB.block_callRoot]; rfl)
      rw [hsz10] at hterm; rw [show (9 + 1 : Nat) = 10 from rfl] at hsucc; omega
    exact p_addr_ge64 ce hlt
  refine ⟨⟨k11.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 10 9, f2⟩, hrun16, h64Call, ?_⟩
  refine ⟨⟨off, hoff, hcalls⟩, ?_, ?_, ?_, rfl, rfl, hxmms⟩
  · show UInt64.ofNat (plainAddr ce 10 10) = paddr ce 10 9 + 5
    exact (next_addr (p := plainShellOf ce) (origin := ce.plan.placement.shellOffset) (b := 10)
      (j := 9) (i := .callExport input.root) (by rw [PB.block_callRoot]; rfl)).symm
  · intro r hr'
    have h0 : s₁.core.registers .rax = 0 := hrax
    have h1 : s₁.core.registers .rbx = s₀.core.registers .rbx := hsaved .rbx (by simp [SysV.calleeSaved])
    have h2 : s₁.core.registers .rbp = s₀.core.registers .rbp := hsaved .rbp (by simp [SysV.calleeSaved])
    have h3 : s₁.core.registers .r12 = s₀.core.registers .r12 := hsaved .r12 (by simp [SysV.calleeSaved])
    have h4 : s₁.core.registers .r13 = s₀.core.registers .r13 := hsaved .r13 (by simp [SysV.calleeSaved])
    have h5 : s₁.core.registers .r14 = s₀.core.registers .r14 := hsaved .r14 (by simp [SysV.calleeSaved])
    have h6 : s₁.core.registers .r15 = s₀.core.registers .r15 := hsaved .r15 (by simp [SysV.calleeSaved])
    cases r with
    | rsp => exact absurd rfl hr'
    | rsi => simp [k11, k10, k9, k8, k7, k6, k5, k4, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, hv0Eq]
    | rdx => simp [k11, k10, k9, k8, k7, k6, k5, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, hv1Eq]
    | rcx => simp [k11, k10, k9, k8, k7, k6, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, hv2Eq]
    | r8 => simp [k11, k10, k9, k8, k7, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, hv3Eq]
    | r9 => simp [k11, k10, k9, k8, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, hv4Eq]
    | r10 => simp [k11, k10, k9, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite]
    | r11 => simp [k11, k10, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite]
    | rax => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h0]
    | rbx => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h1]
    | rbp => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h2]
    | rdi => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pInitDriver, Layout.driverAt]
    | r12 => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h3]
    | r13 => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h4]
    | r14 => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h5]
    | r15 => simp [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, Core.withPerms, Core.readReg, Core.setReg, Registers.set, Driver.withSite, Driver.core, Driver.regs, pRootSite, h6]
  · show k11.readReg .rsp = ((pInitDriver ce s₀).withSite (pRootSite ce s₀)).sp + 8
    simp [k11, Core.readReg, Core.setReg, Registers.set, Driver.withSite]
    exact (p_sp_add8 ce s₀).symm

private theorem p_safe_returned_fail {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {s₀ s' s_img t_img : ByteEval.State} {status k : Nat} {σ : List Sys} {xmms : XMMRegisters}
    (hst : status ≠ 0) (hstLt : status < 2 ^ 64)
    (hr13 : s₀.core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hret : Returned (pInitDriver ce s₀) (pInitDriver ce s₀).initBytes (UInt64.ofNat status) s' ∨
            Returned ((pInitDriver ce s₀).withSite (pRootSite ce s₀ xmms)) (pInitDriver ce s₀).initBytes (UInt64.ofNat status) s')
    (heq : HeaderEquiv s' s_img) (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) s' s_img t_img σ := by
  have hsp : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := by
    rcases hret with h | h <;> exact h.rsp.trans (p_sp_add8 ce s₀)
  have hax : s'.core.readReg .rax = UInt64.ofNat status := by
    rcases hret with h | h <;> exact h.rax
  have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
    rcases hret with h | h
    · exact (h.saved .r13 (by simp [SysV.calleeSaved])).trans hr13
    · have := h.saved .r13 (by simp [SysV.calleeSaved])
      simpa [pRootSite, Driver.withSite, Registers.set] using this.trans hr13
  have hcEq : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
    rw [hsp, hr13']; simp [Condition.holds]
  have haxNe : (s'.core.readReg .rax != 0) = true := by
    rw [hax]
    have : UInt64.ofNat status ≠ 0 := ne_of_toNat (by rw [toNat_small hstLt]; exact hst)
    simpa using this
  have hres : SafeRunResult ce.bytes img (pSegs input) s' s_img t_img σ ∨ False := by
    rcases hret with h | h
    · obtain ⟨f1, e1⟩ := p_safe_cmpR ce (b := 8) (j := 10) (by decide) (by rw [PB.block_callInit]; rfl)
        (by rw [PB.block_callInit]) s'.core s'.flags hcEq
      have e1' : SafeByteRun ce.bytes (pSegs input) 3 s' ⟨s'.core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 9 0, f1⟩ := by
        have hrip : s'.rip = paddr ce 8 10 := h.rip
        rw [show s' = ⟨s'.core, paddr ce 8 10, s'.flags⟩ from by rw [← hrip]]; exact e1
      have e2 := p_safe_movI ce (b := 9) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
        (by rw [PB.block_initBack]; rfl) s'.core f1
      let c2 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
      obtain ⟨f3, e3⟩ := p_safe_ifNz ce (b := 9) (j := 1) (by decide) (by rw [PB.block_initBack]; rfl)
        (by rw [PB.block_initBack]) c2 f1 (by change (s'.core.readReg .rax != 0) = true; exact haxNe)
      exact safeRun_through_bytes hag (e1' ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_fail ce hag heq1 hr1)
    · obtain ⟨f1, e1⟩ := p_safe_cmpR ce (b := 10) (j := 10) (by decide) (by rw [PB.block_callRoot]; rfl)
        (by rw [PB.block_callRoot]) s'.core s'.flags hcEq
      have e1' : SafeByteRun ce.bytes (pSegs input) 3 s' ⟨s'.core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 11 0, f1⟩ := by
        have hrip : s'.rip = paddr ce 10 10 := h.rip
        rw [show s' = ⟨s'.core, paddr ce 10 10, s'.flags⟩ from by rw [← hrip]]; exact e1
      have e2 := p_safe_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
        (by rw [PB.block_rootBack]; rfl) s'.core f1
      let c2 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
      obtain ⟨f3, e3⟩ := p_safe_ifNz ce (b := 11) (j := 1) (by decide) (by rw [PB.block_rootBack]; rfl)
        (by rw [PB.block_rootBack]) c2 f1 (by change (s'.core.readReg .rax != 0) = true; exact haxNe)
      exact safeRun_through_bytes hag (e1' ⟫ (e2 ⟫ e3)) heq hr fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_fail ce hag heq1 hr1)
  exact hres.elim id False.elim

private theorem p_safe_from_callInit {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {ns : List Nat} (hnsLt : ∀ x ∈ ns, x < 2 ^ 64)
    {k : Nat} {core : Core} {fl : ByteEval.Flags} {s_img t_img : ByteEval.State} {σ : List Sys}
    (hrbp : core.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr13 : core.readReg .r13 = UInt64.ofNat input.layout.stackTop)
    (hr14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hslots : ∀ idx < 5, core.memory.read64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
      UInt64.ofNat (ns[idx]?.getD 0))
    (heq : HeaderEquiv ⟨core, paddr ce 8 0, fl⟩ s_img)
    (hr : Cert.RunN img k s_img σ t_img) :
    SafeRunResult ce.bytes img (pSegs input) ⟨core, paddr ce 8 0, fl⟩ s_img t_img σ ∨
    objPlainCall (linkedOf input.object roots) ce.plan.placement.textSize input.result ns .stuck := by
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  -- block 8 instrs 0..8
  have e0 := p_safe_movI ce (b := 8) (j := 0) (by decide) (r := .rax) (v := input.layout.budget)
    (by rw [PB.block_callInit]; rfl) core fl
  let c0 := core.setReg .rax (UInt64.ofNat input.layout.budget)
  have heval16 : (SB.at_ .r14 16).eval c0 = UInt64.ofNat input.layout.regionStart + UInt64.ofNat 16 := by
    rw [p_eval_at c0 .r14 (by decide)]; exact congrArg (· + UInt64.ofNat 16) hr14
  have e1 := p_safe_store64 ce (b := 8) (j := 1) (by decide) (by rw [PB.block_callInit]; rfl) c0 fl
    (fun j hj => by rw [heval16]; exact p_budget_inRegion ce hj)
  let mem1 := core.memory.write .w64 (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)
  let c1 : Core := { c0 with memory := mem1 }
  have e1' : SafeByteRun ce.bytes (pSegs input) 1 ⟨c0, paddr ce 8 1, fl⟩
      ⟨c1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 8 2, fl⟩ := by
    have hc0m : c0.memory = core.memory := rfl
    have hc0a : c0.readReg .rax = UInt64.ofNat input.layout.budget := rfl
    simpa [c1, mem1, heval16, hc0m, hc0a] using e1
  have e2 := p_safe_movR ce (b := 8) (j := 2) (by decide) (d := .rdi) (s := .r14) (by rw [PB.block_callInit]; rfl) c1 fl
  rw [show c1.readReg .r14 = UInt64.ofNat input.layout.regionStart from hr14] at e2
  let c2 := c1.setReg .rdi (UInt64.ofNat input.layout.regionStart)
  have e3 := p_safe_movI ce (b := 8) (j := 3) (by decide) (r := .rsi) (v := input.layout.region) (by rw [PB.block_callInit]; rfl) c2 fl
  let c3 := c2.setReg .rsi (UInt64.ofNat input.layout.region)
  have e4 := p_safe_movI ce (b := 8) (j := 4) (by decide) (r := .rdx) (v := input.layout.budget) (by rw [PB.block_callInit]; rfl) c3 fl
  let c4 := c3.setReg .rdx (UInt64.ofNat input.layout.budget)
  have e5 := p_safe_movI ce (b := 8) (j := 5) (by decide) (r := .rcx) (v := 0) (by rw [PB.block_callInit]; rfl) c4 fl
  let c5 := c4.setReg .rcx 0
  have e6 := p_safe_movI ce (b := 8) (j := 6) (by decide) (r := .r8) (v := 0) (by rw [PB.block_callInit]; rfl) c5 fl
  let c6 := c5.setReg .r8 0
  have e7 := p_safe_movI ce (b := 8) (j := 7) (by decide) (r := .r9) (v := 0) (by rw [PB.block_callInit]; rfl) c6 fl
  let c7 := c6.setReg .r9 0
  have e8 := p_safe_movR ce (b := 8) (j := 8) (by decide) (d := .rsp) (s := .r13) (by rw [PB.block_callInit]; rfl) c7 fl
  rw [show c7.readReg .r13 = UInt64.ofNat input.layout.stackTop from hr13] at e8
  let c8 := c7.setReg .rsp (UInt64.ofNat input.layout.stackTop)
  have hpre := e0 ⟫ (e1' ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (e5 ⟫ (e6 ⟫ (e7 ⟫ e8)))))))
  let s₀ : ByteEval.State := ⟨c8.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 8 9, fl⟩
  refine safeRun_through_bytes hag hpre heq hr fun s0_img heq0 _ _ hr0 => ?_
  let D0 := pInitDriver ce s₀
  let initXmms := callExitXmms input.object initSymbol D0 [D0.size, D0.budget] D0.initBytes (k - 9)
  let L : LinkedAt := linkedOf input.object roots D0 (pRootSite ce s₀ initXmms)
  have hD1 : D0.Ok ce.plan.placement.textSize := pInitDriver_ok ce s₀
  have hD2 : L.rootDriver.Ok ce.plan.placement.textSize := pRootDriver_ok ce s₀ initXmms
  obtain ⟨text, htext, htw, hfit⟩ := p_file_text ce
  have hinitBytesEq : D0.initBytes = s₀.core.memory.bytes := by
    unfold Driver.initBytes
    rw [pInitDriver_ctx_sub48 ce s₀]
    funext a
    have hbud : D0.budget = UInt64.ofNat input.layout.budget := rfl
    have hinit : D0.init = mem1.bytes := rfl
    change _ = mem1.bytes a
    rw [hbud, hinit]
    exact congrFun (write_twice_bytes core.memory (fun _ => true) (fun _ => true)
      (UInt64.ofNat input.layout.regionStart + 16) (UInt64.ofNat input.layout.budget)) a
  have hslots0 : ∀ idx < 5, wordOf D0.initBytes (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
      UInt64.ofNat (ns[idx]?.getD 0) := by
    intro idx hidx
    rw [hinitBytesEq]
    show mem1.read64 _ = _
    unfold mem1
    rw [write_read64_apart]
    · exact hslots idx hidx
    · intro b1 hb1 b2 hb2 heqB
      have h1 := congrArg UInt64.toNat heqB
      rw [show (16 : Word) = UInt64.ofNat 16 from rfl,
        UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        ← UInt64.ofNat_add, ← UInt64.ofNat_add,
        toNat_small (by omega), toNat_small (by simp [Width.bytes] at hb2; omega)] at h1
      simp [Width.bytes] at hb2; omega
  obtain ⟨offInit, hoffInit, hcallsInit⟩ := pcallsTo ce (b := 8) (j := 9) (by decide)
    (by rw [PB.block_callInit]; rfl) (s := s₀) rfl
  have hAtInit : AtCall ce.bytes input.object L.linked.init D0 [D0.size, D0.budget] D0.initBytes s₀ := by
    refine ⟨⟨offInit, hoffInit, hcallsInit⟩, ?_, ?_, ?_, hinitBytesEq.symm, rfl, rfl⟩
    · show UInt64.ofNat (plainAddr ce 8 10) = paddr ce 8 9 + 5
      exact (next_addr (p := plainShellOf ce) (origin := ce.plan.placement.shellOffset) (b := 8)
        (j := 9) (i := .callExport initSymbol) (by rw [PB.block_callInit]; rfl)).symm
    · intro reg hreg
      cases reg <;> simp [Driver.core, Driver.regs, D0, pInitDriver, Layout.driverAt, s₀,
        c8, c7, c6, c5, c4, c3, c2, c1, c0, Core.withPerms, Core.readReg, Core.setReg, Registers.set] at hreg ⊢
    · show c8.readReg .rsp = D0.sp + 8
      rw [show c8.readReg .rsp = UInt64.ofNat input.layout.stackTop from rfl]
      exact (p_sp_add8 ce s₀).symm
  have h64Init : 64 ≤ (s₀.rip - fetchBase).toNat := by
    have hlt : plainAddr ce 8 9 < fileBase + ce.bytes.size := by
      have hterm := plainAddr_term_in ce (b := 8) (by decide)
      unfold plainAddr at hterm ⊢
      have hsz8 : (blockAt (plainShellOf ce) 8).instructions.size = 10 := by rw [PB.block_callInit]; rfl
      have hsucc := instrOffset_succ (blk := blockAt (plainShellOf ce) 8) (j := 9)
        (i := .callExport initSymbol) (by rw [PB.block_callInit]; rfl)
      rw [hsz8] at hterm; rw [show (9 + 1 : Nat) = 10 from rfl] at hsucc; omega
    exact p_addr_ge64 ce hlt
  have hnsAll : ns.all (· < 2 ^ 64) = true := List.all_eq_true.mpr fun x hx => decide_eq_true (hnsLt x hx)
  have hglue := p_safe_glue ce (ns := ns) (s₀ := s₀) (xmms := initXmms) hrbp hr13 hr14 hslots0
  rw [← hrm.1] at hglue
  have hlift := two_calls_safe (core := ce.bytes) (text := text) (segs := pSegs input)
    (textOffset := ce.plan.placement.textOffset) (L := L) (p_offsets_ge64 ce).1 htext htw hfit
    hD1 hD2
    (fun a ha => (p_driver_mapped_safe ce (plainAddr ce 8 10) s₀.core.memory.bytes s₀.flags s₀.core.registers ha).1)
    (fun a ha => (p_driver_mapped_safe ce (plainAddr ce 8 10) s₀.core.memory.bytes s₀.flags s₀.core.registers ha).2)
    rfl (r := r) (ns := ns) hnsAll h64Init hAtInit (k - 9) hglue
  cases hcall : L.call r ns (k - 9) with
  | stuck =>
    exact .inr ⟨D0, pRootSite ce s₀ initXmms, r, k - 9, hroot0, hD1, hD2, hcall⟩
  | timeout =>
    rw [hcall] at hlift
    obtain ⟨s', hr'⟩ := hlift
    exact safeRun_through_bytes hag hr' heq0 hr0 fun _ _ _ hle _ => by omega
  | trap =>
    rw [hcall] at hlift
    obtain ⟨m', s', -, hr', hret⟩ := hlift
    exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
      .inl (p_safe_returned_fail ce hag (status := 4) (by decide) (by decide) hr13 hret heq1 hr1)
  | resource f =>
    rw [hcall] at hlift
    obtain ⟨m', s', -, hr', hret⟩ := hlift
    cases f with
    | heap =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_returned_fail ce hag (status := 1) (by decide) (by decide) hr13 hret heq1 hr1)
    | stack =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_returned_fail ce hag (status := 2) (by decide) (by decide) hr13 hret heq1 hr1)
    | natOverflow =>
      exact safeRun_through_bytes hag hr' heq0 hr0 fun s1 heq1 _ _ hr1 =>
        .inl (p_safe_returned_fail ce hag (status := 3) (by decide) (by decide) hr13 hret heq1 hr1)
  | ok obsOpt =>
    rw [hcall] at hlift
    obtain ⟨m', s', w, memRes, -, hr', hret, hrdx, -, -⟩ := hlift
    have hrbp' : s'.core.readReg .rbp = UInt64.ofNat input.layout.stackTop := by
      have := hret.saved .rbp (by simp [SysV.calleeSaved])
      simpa [pRootSite, Driver.withSite, Registers.set] using this.trans hrbp
    have hr13' : s'.core.readReg .r13 = UInt64.ofNat input.layout.stackTop := by
      have := hret.saved .r13 (by simp [SysV.calleeSaved])
      simpa [pRootSite, Driver.withSite, Registers.set] using this.trans hr13
    have hsp' : s'.core.readReg .rsp = UInt64.ofNat input.layout.stackTop := hret.rsp.trans (p_sp_add8 ce s₀)
    have hc10 : Condition.holds .ne .w64 (s'.core.readReg .rsp) (s'.core.readReg .r13) = false := by
      rw [hsp', hr13']; simp [Condition.holds]
    obtain ⟨f10, e10⟩ := p_safe_cmpR ce (b := 10) (j := 10) (by decide) (by rw [PB.block_callRoot]; rfl)
      (by rw [PB.block_callRoot]) s'.core s'.flags hc10
    have e10' : SafeByteRun ce.bytes (pSegs input) 3 s'
        ⟨s'.core.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 11 0, f10⟩ := by
      have hrip : s'.rip = paddr ce 10 10 := hret.rip
      rw [show s' = ⟨s'.core, paddr ce 10 10, s'.flags⟩ from by rw [← hrip]]; exact e10
    have e11 := p_safe_movI ce (b := 11) (j := 0) (by decide) (r := .rsp) (v := input.layout.shellTop)
      (by rw [PB.block_rootBack]; rfl) s'.core f10
    let c11 := s'.core.setReg .rsp (UInt64.ofNat input.layout.shellTop)
    have hax0 : (c11.readReg .rax != 0) = false := by
      change (s'.core.readReg .rax != 0) = false; rw [hret.rax]; rfl
    obtain ⟨f12, e12⟩ := p_safe_ifNz ce (b := 11) (j := 1) (by decide) (by rw [PB.block_rootBack]; rfl)
      (by rw [PB.block_rootBack]) c11 f10 hax0
    exact safeRun_through_bytes hag (hr'.comp (e10' ⟫ (e11 ⟫ e12))) heq0 hr0 fun s1 heq1 _ _ hr1 =>
      .inl (p_safe_result ce hag hrbp' rfl heq1 hr1)

/-! ## Section 5: Master Plain Shell Safe-Run, `Kept`, and Trailer Transfer Theorems -/

/-- **Master Plain shell safe-run theorem**: for any fetch image `img` satisfying
`ExecAgree ce.bytes img` (both the core `ce.bytes` and any shipped `.ix.cert`
executable's `execImage`), any `HeaderEquiv` loader state `s_img` with `ArgBlock`
disjoint from the 64-byte ELF header, and any finite `Run img s_img σ t_img`,
either `SafeRunResult` holds (yielding exact `Run ce.bytes` transfer, `¬ Unspecified`,
and `OutsideSegments` preservation `Kept`) OR the run has passed a `.stuck` object call. -/
theorem plain_shell_kept_safe {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    SafeRunResult ce.bytes img input.layout.segments s_core s_img t_img σ ∨
    (args.length = input.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧
       objPlainCall (linkedOf input.object roots) ce.plan.placement.textSize input.result ns .stuck ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨k, hrN⟩ := Cert.Run.toRunN hr
  obtain ⟨hrip0, _, _⟩ := hload
  have hrip0' : s_core.rip = paddr ce 0 0 := hrip0.trans (plain_entry_addr ce)
  have hsEq : s_core = ⟨s_core.core, paddr ce 0 0, s_core.flags⟩ := by cases s_core; cases hrip0'; rfl
  rw [hsEq] at heq ⊢
  refine p_safe_confine ce hag heq hrN fun k2 core2 fl2 s2 σ2 hσ2 hmem2 hrsp2 heq2 _ hr2 => ?_
  let sp0 := s_core.core.readReg .rsp
  have hab2 : ArgBlock core2.memory sp0 args
      (fun a => OutsideSegments (pSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
    have hmeq : ∀ a, OutsideSegments (pSegs input) a → core2.memory.bytes a = s_core.core.memory.bytes a :=
      fun a _ => congrFun hmem2 a
    exact p_argBlock_preserve habNH hmeq
  have hff := plainFileFacts ce
  have hL := plainLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  -- block 2: ld rbx, [rsp]; lea r12, [rsp+8]; mov rsp, shellTop; mov rbp, stackTop; mov rax, 0
  have hargcNH : ∀ j < 8, ¬ HeaderAddr ((SB.at_ .rsp).eval core2 + UInt64.ofNat j) := by
    intro j hj
    rw [p_eval_at core2 .rsp (by decide), hrsp2, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    obtain ⟨argc, _, _, _, _, _, h6, _⟩ := hab2
    simpa using (h6 0 (Nat.zero_le _) j hj).2.2
  have e0 := p_safe_load64 ce (b := 2) (j := 0) (by decide) (by rw [PB.block_args]; rfl) core2 fl2 hargcNH
  let argcW := core2.memory.read64 sp0
  let a1 := core2.setReg .rbx argcW
  have e0' : SafeByteRun ce.bytes (pSegs input) 1 ⟨core2, paddr ce 2 0, fl2⟩
      ⟨a1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 1, fl2⟩ := by
    have hev : (SB.at_ .rsp).eval core2 = sp0 := by
      rw [p_eval_at core2 .rsp (by decide), hrsp2, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    simpa [a1, argcW, hev] using e0
  have e1 := p_safe_lea ce (b := 2) (j := 1) (by decide) (by rw [PB.block_args]; rfl) a1 fl2
  let a2 := a1.setReg .r12 (sp0 + 8)
  have e1' : SafeByteRun ce.bytes (pSegs input) 1 ⟨a1, paddr ce 2 1, fl2⟩
      ⟨a2.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 2, fl2⟩ := by
    have hev : (SB.at_ .rsp 8).eval a1 = sp0 + 8 := by
      rw [p_eval_at a1 .rsp (by decide)]; exact congrArg (· + 8) hrsp2
    simpa [a2, hev] using e1
  have e2 := p_safe_movI ce (b := 2) (j := 2) (by decide) (r := .rsp) (v := input.layout.shellTop) (by rw [PB.block_args]; rfl) a2 fl2
  let a3 := a2.setReg .rsp (UInt64.ofNat input.layout.shellTop)
  have e3 := p_safe_movI ce (b := 2) (j := 3) (by decide) (r := .rbp) (v := input.layout.stackTop) (by rw [PB.block_args]; rfl) a3 fl2
  let a4 := a3.setReg .rbp (UInt64.ofNat input.layout.stackTop)
  have e4 := p_safe_movI ce (b := 2) (j := 4) (by decide) (r := .rax) (v := 0) (by rw [PB.block_args]; rfl) a4 fl2
  let a5 := a4.setReg .rax 0
  -- 5 zero stores at [rbp + 0..32]
  have hstSlot : ∀ (c : Core) (d : Nat), c.readReg .rbp = UInt64.ofNat input.layout.stackTop → d ≤ 32 →
      ∀ j < 8, ¬ OutsideSegments (pSegs input) ((SB.at_ .rbp d).eval c + UInt64.ofNat j) := by
    intro c d hrb hd' j hj
    rw [p_eval_at c .rbp (by omega), hrb, UInt64.add_assoc, ← UInt64.ofNat_add]
    exact p_scratch_inStack ce (by omega)
  have s0 := p_safe_store64 ce (b := 2) (j := 5) (by decide) (by rw [PB.block_args]; rfl) a5 fl2 (hstSlot a5 0 rfl (by decide))
  let m0 := core2.memory.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat 0) 0
  let b0 : Core := { a5 with memory := m0 }
  have s0' : SafeByteRun ce.bytes (pSegs input) 1 ⟨a5, paddr ce 2 5, fl2⟩
      ⟨b0.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 6, fl2⟩ := by
    have hev : (SB.at_ .rbp 0).eval a5 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 0 := p_eval_at a5 .rbp (d := 0) (by decide)
    have hmem : a5.memory = core2.memory := rfl
    have hrax : a5.readReg .rax = 0 := rfl
    simpa [b0, m0, hev, hmem, hrax] using s0
  have s1 := p_safe_store64 ce (b := 2) (j := 6) (by decide) (by rw [PB.block_args]; rfl) b0 fl2 (hstSlot b0 8 rfl (by decide))
  let m1 := m0.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat 8) 0
  let b1 : Core := { b0 with memory := m1 }
  have s1' : SafeByteRun ce.bytes (pSegs input) 1 ⟨b0, paddr ce 2 6, fl2⟩
      ⟨b1.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 7, fl2⟩ := by
    have hev : (SB.at_ .rbp 8).eval b0 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 8 := p_eval_at b0 .rbp (d := 8) (by decide)
    have hrax : b0.readReg .rax = 0 := rfl
    simpa [b1, m1, hev, hrax] using s1
  have s2s := p_safe_store64 ce (b := 2) (j := 7) (by decide) (by rw [PB.block_args]; rfl) b1 fl2 (hstSlot b1 16 rfl (by decide))
  let m2 := m1.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat 16) 0
  let b2 : Core := { b1 with memory := m2 }
  have s2' : SafeByteRun ce.bytes (pSegs input) 1 ⟨b1, paddr ce 2 7, fl2⟩
      ⟨b2.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 8, fl2⟩ := by
    have hev : (SB.at_ .rbp 16).eval b1 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 16 := p_eval_at b1 .rbp (d := 16) (by decide)
    have hrax : b1.readReg .rax = 0 := rfl
    simpa [b2, m2, hev, hrax] using s2s
  have s3 := p_safe_store64 ce (b := 2) (j := 8) (by decide) (by rw [PB.block_args]; rfl) b2 fl2 (hstSlot b2 24 rfl (by decide))
  let m3 := m2.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat 24) 0
  let b3 : Core := { b2 with memory := m3 }
  have s3' : SafeByteRun ce.bytes (pSegs input) 1 ⟨b2, paddr ce 2 8, fl2⟩
      ⟨b3.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 9, fl2⟩ := by
    have hev : (SB.at_ .rbp 24).eval b2 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 24 := p_eval_at b2 .rbp (d := 24) (by decide)
    have hrax : b2.readReg .rax = 0 := rfl
    simpa [b3, m3, hev, hrax] using s3
  have s4 := p_safe_store64 ce (b := 2) (j := 9) (by decide) (by rw [PB.block_args]; rfl) b3 fl2 (hstSlot b3 32 rfl (by decide))
  let m4 := m3.write .w64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat 32) 0
  let b4 : Core := { b3 with memory := m4 }
  have s4' : SafeByteRun ce.bytes (pSegs input) 1 ⟨b3, paddr ce 2 9, fl2⟩
      ⟨b4.withPerms noHeaderR (inSegsW (pSegs input)), paddr ce 2 10, fl2⟩ := by
    have hev : (SB.at_ .rbp 32).eval b3 = UInt64.ofNat input.layout.stackTop + UInt64.ofNat 32 := p_eval_at b3 .rbp (d := 32) (by decide)
    have hrax : b3.readReg .rax = 0 := rfl
    simpa [b4, m4, hev, hrax] using s4
  have e10 := p_safe_movI ce (b := 2) (j := 10) (by decide) (r := .r14) (v := input.layout.regionStart) (by rw [PB.block_args]; rfl) b4 fl2
  let b5 := b4.setReg .r14 (UInt64.ofNat input.layout.regionStart)
  have e11 := p_safe_movI ce (b := 2) (j := 11) (by decide) (r := .r13) (v := input.layout.stackTop) (by rw [PB.block_args]; rfl) b5 fl2
  let b6 := b5.setReg .r13 (UInt64.ofNat input.layout.stackTop)
  have hpre2 := e0' ⟫ (e1' ⟫ (e2 ⟫ (e3 ⟫ (e4 ⟫ (s0' ⟫ (s1' ⟫ (s2' ⟫ (s3' ⟫ (s4' ⟫ (e10 ⟫ e11))))))))))
  have hzeroOut : ∀ a, OutsideSegments (pSegs input) a → m4.bytes a = core2.memory.bytes a := fun a ha =>
    (p_write_scratch_outside ce (by decide) a ha).trans
      ((p_write_scratch_outside ce (by decide) a ha).trans
        ((p_write_scratch_outside ce (by decide) a ha).trans
          ((p_write_scratch_outside ce (by decide) a ha).trans
            (p_write_scratch_outside ce (by decide) a ha))))
  have habM4 := p_argBlock_preserve hab2 hzeroOut
  obtain ⟨argc, hargcLt, hargcRead, hargcRel, _, _, _, _⟩ := hab2
  have hrbx : b6.readReg .rbx = UInt64.ofNat argc := hargcRead
  have har : input.arity ≤ 5 := hff.arity
  have hseA1 : signExtend32 (UInt32.ofNat (input.arity + 1)) = UInt64.ofNat (input.arity + 1) :=
    p_signExtend32_ofNat (by omega)
  by_cases hcnt : argc = input.arity + 1
  · have hlenArgs : args.length = input.arity := by
      rcases hargcRel with ⟨h0, _⟩ | heqA <;> omega
    have hneF : Condition.holds .ne .w64 (b6.readReg .rbx) (signExtend32 (UInt32.ofNat (input.arity + 1))) = false := by
      rw [hrbx, hcnt, hseA1]; simp [Condition.holds]
    obtain ⟨f3, e12⟩ := p_safe_cmpI ce (b := 2) (j := 12) (by decide) (by rw [PB.block_args]; rfl)
      (by rw [PB.block_args]) b6 fl2 hneF
    have e13 := p_safe_movI ce (b := 3) (j := 0) (by decide) (r := .r15) (v := 0) (by rw [PB.block_loopInit]; rfl) b6 f3
    let b7 := b6.setReg .r15 0
    have e14 := p_safe_jump ce (b := 3) (j := 1) (by decide) (by rw [PB.block_loopInit]; rfl)
      (by rw [PB.block_loopInit]) b7 f3
    have hslots0 : ∀ idx < 5, b7.memory.read64 (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * idx)) =
        UInt64.ofNat (([] : List Nat)[idx]?.getD 0) := by
      intro idx hidx
      change m4.read64 _ = 0
      have hap : ∀ (k1 k2 : Nat), k1 < 5 → k2 < 5 → k1 ≠ k2 →
          ∀ i1 < 8, ∀ i2 < Width.w64.bytes,
            (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * k1)) + UInt64.ofNat i1 ≠
            (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * k2)) + UInt64.ofNat i2 := by
        intro k1 k2 hk1 hk2 hne i1 hi1 i2 hi2 heqA
        have h1 := congrArg UInt64.toNat heqA
        rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.ofNat_add, ← UInt64.ofNat_add,
          ← UInt64.ofNat_add, ← UInt64.ofNat_add,
          toNat_small (by omega), toNat_small (by simp [Width.bytes] at hi2; omega)] at h1
        simp [Width.bytes] at hi2; omega
      unfold m4 m3 m2 m1 m0
      match idx with
      | 0 =>
        rw [write_read64_apart (hap 0 4 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 0 3 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 0 2 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 0 1 (by decide) (by decide) (by decide)), write_read64_same]
      | 1 =>
        rw [write_read64_apart (hap 1 4 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 1 3 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 1 2 (by decide) (by decide) (by decide)), write_read64_same]
      | 2 =>
        rw [write_read64_apart (hap 2 4 (by decide) (by decide) (by decide)),
          write_read64_apart (hap 2 3 (by decide) (by decide) (by decide)), write_read64_same]
      | 3 =>
        rw [write_read64_apart (hap 3 4 (by decide) (by decide) (by decide)), write_read64_same]
      | 4 => rw [write_read64_same]
      | idx' + 5 => omega
    refine safeRun_through_bytes hag (hpre2 ⟫ (e12 ⟫ (e13 ⟫ e14))) heq2 hr2 fun s4 heq4 _ _ hr4 =>
      p_safe_args_loop ce hag hargs hlenArgs input.arity 0 [] (core := b7.withPerms noHeaderR (inSegsW (pSegs input))) (fl := f3)
        (Nat.zero_add _) rfl (fun _ h => by cases h) (ArgBlock.withPerms habM4 _ _) rfl rfl rfl rfl rfl rfl
        (fun idx hidx => by
          change (b7.memory.withPerms noHeaderR (inSegsW (pSegs input))).read64 _ = _
          unfold Memory.read64 Memory.read; rw [ByteAgree.readLittle_withPerms]; exact hslots0 idx hidx)
        heq4 hr4
        (fun ns hns k8 c8 fl8 s8 hrbp8 hr13_8 hr14_8 _ hslots8 hnsLt heq8 hr8 => by
          rw [List.drop_zero] at hns
          rw [List.nil_append] at hslots8 hnsLt
          rcases p_safe_from_callInit ce hroot0 hrm hag hnsLt hrbp8 hr13_8 hr14_8 hslots8 heq8 hr8 with hres | hst
          · exact .inl hres
          · exact .inr ⟨hlenArgs, ns, hns, hst, ⟨σ2, hσ2.symm⟩⟩)
  · have hneT : Condition.holds .ne .w64 (b6.readReg .rbx) (signExtend32 (UInt32.ofNat (input.arity + 1))) = true := by
      rw [hrbx, hseA1, pholds_ne]
      have hne : UInt64.ofNat argc ≠ UInt64.ofNat (input.arity + 1) :=
        ne_of_toNat (by rw [toNat_small (by omega), toNat_small (by omega)]; exact hcnt)
      simpa using hne
    obtain ⟨f3, e12⟩ := p_safe_cmpI ce (b := 2) (j := 12) (by decide) (by rw [PB.block_args]; rfl)
      (by rw [PB.block_args]) b6 fl2 hneT
    exact safeRun_through_bytes hag (hpre2 ⟫ e12) heq2 hr2 fun s3 heq3 _ _ hr3 =>
      .inl (p_safe_report ce .count hag heq3 hr3)

/-- **Plain shell memory-safety (`Kept`) theorem** (works on both core and shipped images). -/
theorem plain_shell_kept {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ a, OutsideSegments input.layout.segments a → t_img.core.memory.bytes a = s_img.core.memory.bytes a) ∨
    (args.length = input.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧
       objPlainCall (linkedOf input.object roots) ce.plan.placement.textSize input.result ns .stuck ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) :=
  (plain_shell_kept_safe ce hroot0 hrm hag hargs hload habNH heq hr).elim (fun h => .inl h.2.2) .inr

/-- **Plain shell trailer trace transfer theorem**: every finite trace on an
`ExecAgree`-equivalent image (such as a shipped `.ix.cert` file) satisfies the
exact same `PlainShows` specification as the core executable. -/
theorem plain_shell_trailer_sound {roots : List Linked.Root} {r : Linked.Root}
    (hroot0 : roots[0]? = some r) (hrm : PlainRootMatches input r)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments input.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (ht : Trace img s_img σ) :
    PlainShows (linkedOf input.object roots) ce.plan.placement.textSize input.arity input.result
      (fileBase + ce.plan.placement.dataOffset) args σ := by
  have htr := SafeRunResult.toTrace
    (hup := fun {σ₀ σ'} hst hpre => ⟨hst.1, let ⟨ns, hp, ho, hs⟩ := hst.2; ⟨ns, hp, ho, hs.trans hpre⟩⟩)
    (fun hr => plain_shell_kept_safe ce hroot0 hrm hag hargs hload habNH heq hr) ht
  rcases htr with hcore | ⟨hlen, ns, hp, hst, ⟨ρ, hρ⟩⟩
  · exact plain_shell_sound ce hroot0 hrm hargs (Loaded.withPerms hload _ _) hcore
  · exact .inr (.inr ⟨ρ, hρ.symm, .inr ⟨hlen, by rw [hp]; exact .inr (.inr (.inr (.inr hst)))⟩⟩)

end Helpers

/-! ## Section 6: End-to-End Plain `Kept` and Trailer-Transfer Theorems -/

private theorem stuck_implies_goesWrong_imm {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

private theorem stuck_implies_goesWrong_rc {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.RcReplay.soundUnified_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

/-- **Plain executable `Kept` theorem** (immortal & zero-RC; works on both the core
`ce.bytes` and any shipped trailered image satisfying `ExecAgree ce.bytes img`). -/
theorem plain_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨_, _, _, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_imm h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **Plain executable `Kept` theorem** (plain-RC via `toRecheckArtifact`). -/
theorem Rc.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_rc h h' hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

/-- **Plain executable trailer soundness theorem** (immortal & zero-RC): transfers
`PlainExeOutcome` from `ce.bytes` to any `ExecAgree`-equivalent image (such as a
shipped `.ix.cert` file passing `checkTrailer`). -/
theorem plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.src a.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hroot0 := plain_linkedRoot h hf
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, -, -, hemit, -⟩ := Recheck.run_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.object := by rw [hinp]
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c (0, ns) := Recheck.Artifact.covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

/-- **Plain executable trailer `Unspecified` exclusion** (immortal & zero-RC). -/
theorem plain_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {s : ByteEval.State} (hr : Run img s_img σ s) (hu : Unspecified img s) :
    args.length = inp.arity ∧
    ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
      started (fileBase + ce.plan.placement.dataOffset) <+: σ :=
  PlainExeOutcome.goesWrong_of_other
    (plain_exe_trailer_sound h hb hag hargs hload habNH heq (Run.other_of_unspecified hr hu 0))

/-- **Plain executable trailer soundness theorem** (plain-RC via `toRecheckArtifact`). -/
theorem Rc.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨xv', xl', rfl⟩ := toRecheck_spec h'
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.RcReplay.runUnified_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.RcReplay.runUnified_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, xv, xl, -, -, hemit, -⟩ := Recheck.RcReplay.runUnified_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.soundUnified_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c (0, ns) := Recheck.RcReplay.Artifact.covered_head_unified h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.RcReplay.soundUnified_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

/-- **Plain executable trailer `Unspecified` exclusion** (plain-RC). -/
theorem Rc.plain_exe_trailer_unspecified {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (h : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {a' : Recheck.Artifact} (h' : a.toRecheckArtifact c = .ok a')
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a' layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {s : ByteEval.State} (hr : Run img s_img σ s) (hu : Unspecified img s) :
    args.length = inp.arity ∧
    ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
      started (fileBase + ce.plan.placement.dataOffset) <+: σ :=
  PlainExeOutcome.goesWrong_of_other
    (Rc.plain_exe_trailer_sound h h' hb hag hargs hload habNH heq (Run.other_of_unspecified hr hu 0))

private theorem stuck_implies_goesWrong_opt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.OptReplay.runOpt_sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

private theorem stuck_implies_goesWrong_rcOpt {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {ns : List Nat} (hlen : ns.length = inp.arity)
    (hst : objPlainCall (linkedOf inp.object a.linkedRoots) ce.plan.placement.textSize inp.result ns .stuck) :
    a.front.GoesWrong (0, ns) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, _⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  obtain ⟨Drv, site, r', k, hr0, hD, hR, hcm⟩ := hst
  have hrEq : r' = { symbol := r.symbol, params := r.params, ty := r.ty } := Option.some.inj (hr0.symm.trans hroot0)
  subst hrEq
  rw [hobjEq] at hcm
  have hcall : Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck := by
    show LinkedAt.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k = .stuck
    unfold LinkedAt.run; dsimp only
    rw [show (linkedOf a.backend.object a.linkedRoots Drv site).linked.roots[0]? =
      some { symbol := r.symbol, params := r.params, ty := r.ty } from hroot0]
    dsimp only; rw [Sem.entryRun_exact (hlen.trans hrp.symm) k]; exact hcm
  have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
  exact Classical.byContradiction fun hngw =>
    (Recheck.OptReplay.runOpt_rc_sound_at h Drv (hts ▸ hD) site (hts ▸ hR) (0, ns) hcov).2.1 hngw k
      (by change (Sem.Lang.run (linkedOf a.backend.object a.linkedRoots Drv site) (0, ns) k).GoesWrong
          rw [hcall]; exact Result.goesWrong_stuck)

theorem Opt.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_opt h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

theorem Opt.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOpt_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.exports :=
    (Rt.lower_shape (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).2.2.2.2.2.2.2).2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOpt_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c.base (0, ns) := opt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

theorem RcOpt.plain_exe_kept {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} {t_img : ByteEval.State} (hr : Run img s_img σ t_img) :
    (∀ addr, OutsideSegments inp.layout.segments addr → t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
    (args.length = inp.arity ∧
     ∃ ns, parseArgsList args = .ok ns ∧ a.front.GoesWrong (0, ns) ∧
       started (fileBase + ce.plan.placement.dataOffset) <+: σ) := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, _, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  rcases plain_shell_kept ce hroot0 hrm hag hargs hload habNH heq hr with hkept | ⟨hlen, ns, hp, hst, hpre⟩
  · exact .inl hkept
  · exact .inr ⟨hlen, ns, hp, stuck_implies_goesWrong_rcOpt h hb ((parseArgsList_ok_length hp).trans hlen) hst, hpre⟩

theorem RcOpt.plain_exe_trailer_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {layout : Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : Exe.build a.toRecheckArtifact layout = .ok ⟨inp, ce⟩)
    {img : ByteArray} (hag : ExecAgree ce.bytes img)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s_core s_img : ByteEval.State}
    (hload : Loaded (Certified.checked ce) args s_core)
    (habNH : ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
      (fun a => OutsideSegments inp.layout.segments a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (heq : HeaderEquiv s_core s_img)
    {σ : List Sys} (hσ : Trace img s_img σ) :
    PlainExeOutcome (srcPlainEval a.front.src a.front.checked a.front.view)
      (fun ns => a.front.GoesWrong (0, ns))
      inp.arity inp.result (fileBase + ce.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hf, hinp⟩ := build_spec hb
  obtain ⟨hahead, _, hnatParams, htySpec⟩ := fragment_spec hf
  have hhead' : a.roots.head? = some r := hahead
  rw [Recheck.OptReplay.runOptRc_roots h] at hhead'
  have hfst : a.front.lowered.roots.map Prod.fst = a.front.cfg.base.exports :=
    Recheck.RcReplay.unified_public_roots (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).2.2.2.2.2.2.2.2
  have hroot0 : a.linkedRoots[0]? = some { symbol := r.symbol, params := r.params, ty := r.ty } :=
    head_linkedRoot hfst hhead'
  have hrm : PlainRootMatches inp { symbol := r.symbol, params := r.params, ty := r.ty } :=
    ⟨by rw [hinp], by rw [hinp], htySpec⟩
  have hs := plain_shell_trailer_sound ce hroot0 hrm hag hargs hload habNH heq hσ
  obtain ⟨-, -, -, -, hemit, -⟩ := Recheck.OptReplay.runOptRc_parts h
  have hts : ce.plan.placement.textSize = a.backend.encoded.text.size :=
    plain_textSize_of_emit hemit (by rw [hinp]; rfl) ce
  have hobjEq : inp.object = a.backend.object := by rw [hinp]; rfl
  have hrp : ({ symbol := r.symbol, params := r.params, ty := r.ty } : Linked.Root).params = inp.arity := by rw [hinp]
  rw [hobjEq, hts] at hs
  exact PlainShows.refines_exe hroot0 hrp
    (fun ns D site k o hlen hD hR hrun => by
      have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_sound_at h D hD site hR (0, ns) hcov).1 k o hrun)
    (fun ns D site k hlen hD hR hngw => by
      have hcov : a.front.Covered c.rc (0, ns) := rcOpt_covered_head h hahead hnatParams (hlen.trans hrp.symm)
      exact (Recheck.OptReplay.runOpt_rc_sound_at h D hD site hR (0, ns) hcov).2.1 hngw k)
    hs

/-- **End-to-end certified plain executable theorem on the SHIPPED `.ix.cert` file on disk**:
from raw trailered bytes `exeBytes` accepted by `Exe.Cert.verifyExeBytes` with `v.exeKind = .plain`,
establishes `PlainExeOutcome`, `¬ Unspecified`, and `Kept` directly on the shipped file's
mapped executable image `exeBytes.extract 0 (alignUp ce.bytes.size 0x1000)`! -/
theorem verifyExeBytes_plain_trailer_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : Exe.Cert.VerifiedExe}
    (h : Exe.Cert.verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v)
    (hkind : v.exeKind = .plain)
    (hnoBigNat : v.isBigNat = false) :
    ∃ (payloadBytes : ByteArray) (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (inpExe : X86.Exe.Input) (ce : X86.Exe.Certified inpExe)
      (srcEval : List Nat → Option Obs → Prop) (goesWrong : List Nat → Prop),
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.build a v.layout = .ok ⟨inpExe, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded (Certified.checked ce) args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace shippedImg s_img σ →
            PlainExeOutcome srcEval goesWrong inpExe.arity inpExe.result
              (fileBase + ce.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
            (∀ addr, OutsideSegments inpExe.layout.segments addr →
              t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
            (args.length = inpExe.arity ∧
              ∃ ns, parseArgsList args = .ok ns ∧ goesWrong ns ∧
                started (fileBase + ce.plan.placement.dataOffset) <+: σ))) := by
  obtain ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, -, -, -, -, hacc, hrest, hmod, -, -, -, hchk, -, -, -, -,
    hImmRun, -, hRcRun, hPlain, -⟩ := Exe.Cert.verifyExeBytes_sound h
  obtain ⟨inpExe, ce, hb, hceEq⟩ := hPlain hkind
  subst hceEq
  have hag := execAgree_trailer hchk
  cases hpol : v.claim.policy with
  | immortal =>
    rcases hImmRun hnoBigNat (.inl hpol) with ⟨cert, _, hrun⟩ | ⟨cert, optArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, inpExe, ce,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => plain_exe_kept hrun hb hag hargs hload habNH heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, optArt.toRecheckArtifact, inpExe, ce,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => Opt.plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => Opt.plain_exe_kept hrun hb hag hargs hload habNH heq hr⟩⟩
  | zeroRc =>
    rcases hImmRun hnoBigNat (.inr hpol) with ⟨cert, _, hrun⟩ | ⟨cert, optArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, inpExe, ce,
        srcPlainEval a.src a.checked a.front.view, fun ns => a.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => plain_exe_kept hrun hb hag hargs hload habNH heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, optArt.toRecheckArtifact, inpExe, ce,
        srcPlainEval optArt.front.src optArt.front.checked optArt.front.view,
        fun ns => optArt.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => Opt.plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => Opt.plain_exe_kept hrun hb hag hargs hload habNH heq hr⟩⟩
  | plainRc =>
    rcases hRcRun hpol with ⟨cert, rcArt, _, hrun, hto⟩ | ⟨cert, rcOptArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, inpExe, ce,
        srcPlainEval rcArt.front.src rcArt.front.checked rcArt.front.view,
        fun ns => rcArt.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => Rc.plain_exe_trailer_sound hrun hto hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => Rc.plain_exe_kept hrun hto hb hag hargs hload habNH heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, rcOptArt.toRecheckArtifact, inpExe, ce,
        srcPlainEval rcOptArt.front.src rcOptArt.front.checked rcOptArt.front.view,
        fun ns => rcOptArt.front.GoesWrong (0, ns),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => RcOpt.plain_exe_trailer_sound hrun hb hag hargs hload habNH heq hσ,
           fun {_ _} hr => RcOpt.plain_exe_kept hrun hb hag hargs hload habNH heq hr⟩⟩

/-- **End-to-end certified machine executable theorem on the shipped `.ix.cert` file on disk**:
from raw trailered bytes `exeBytes` accepted by `Exe.Cert.verifyExeBytes` with `v.exeKind = .machine`,
establishes `Process.Outcome` and `Kept` directly on the shipped file's mapped executable image
`exeBytes.extract 0 (alignUp ce.checked.bytes.size 0x1000)`. -/
theorem verifyExeBytes_machine_trailer_sound {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {v : Exe.Cert.VerifiedExe}
    (h : Exe.Cert.verifyExeBytes exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok v)
    (hkind : v.exeKind = .machine)
    (hnoBigNat : v.isBigNat = false) :
    let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
    ∃ (payloadBytes : ByteArray) (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp v.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (root : Recheck.Root)
      (ce : X86.Exe.Machine.Certified L root.symbol a.object)
      (srcCall : Exe.Machine.Call) (goesWrong : Nat → Nat → Prop),
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧
      X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      let shippedImg := exeBytes.extract 0 (alignUp ce.checked.bytes.size X86.Exe.Cert.certPageSize)
      (∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments L.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace shippedImg s_img σ →
            Outcome srcCall goesWrong
              (fileBase + ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run shippedImg s_img σ t_img →
            (∀ addr, OutsideSegments L.segments addr →
              t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
            ∃ t₀ c' ρ₀, Exe.Machine.Reaches srcCall (Exe.Machine.Config.initial args) t₀ c' ∧
              goesWrong c'.state c'.event ∧ DenotesAll t₀ ρ₀ ∧
              started (fileBase + ce.checked.plan.placement.dataOffset) ++ ρ₀ <+: σ)) := by
  intro L
  obtain ⟨payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
    -, -, -, -, -, -, -, hacc, hrest, hmod, -, -, -, hchk, -, -, -, -,
    hImmRun, -, hRcRun, -, hMach⟩ := Exe.Cert.verifyExeBytes_sound h
  obtain ⟨root, ce, hb, hceEq⟩ := hMach hkind
  subst hceEq
  have hm : Exe.machine a = .ok root := by
    unfold Exe.buildMachine at hb
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    cases hmr : Exe.machine a with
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
  have hag := execAgree_trailer hchk
  cases hpol : v.claim.policy with
  | immortal =>
    rcases hImmRun hnoBigNat (.inl hpol) with ⟨cert, _, hrun⟩ | ⟨cert, optArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, root, ce,
        Exe.Machine.srcCall a, fun s e => a.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.machine_exe_trailer_sound hrun hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.machine_exe_kept hrun hm ce hargs hload habNH hag heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, optArt.toRecheckArtifact, root, ce,
        Exe.Machine.Opt.srcCall optArt, fun s e => optArt.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hload habNH hag heq hr⟩⟩
  | zeroRc =>
    rcases hImmRun hnoBigNat (.inr hpol) with ⟨cert, _, hrun⟩ | ⟨cert, optArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, root, ce,
        Exe.Machine.srcCall a, fun s e => a.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.machine_exe_trailer_sound hrun hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.machine_exe_kept hrun hm ce hargs hload habNH hag heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, optArt.toRecheckArtifact, root, ce,
        Exe.Machine.Opt.srcCall optArt, fun s e => optArt.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.Opt.machine_exe_trailer_sound hrun hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.Opt.machine_exe_kept hrun hm ce hargs hload habNH hag heq hr⟩⟩
  | plainRc =>
    rcases hRcRun hpol with ⟨cert, rcArt, _, hrun, hto⟩ | ⟨cert, rcOptArt, _, hrun, rfl⟩
    · exact ⟨payloadBytes, inp, tc, cl, a, root, ce,
        Exe.Machine.Rc.srcCall rcArt, fun s e => rcArt.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.Rc.machine_exe_trailer_sound hrun hto hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.Rc.machine_exe_kept hrun hto hm ce hargs hload habNH hag heq hr⟩⟩
    · exact ⟨payloadBytes, inp, tc, cl, rcOptArt.toRecheckArtifact, root, ce,
        Exe.Machine.RcOpt.srcCall rcOptArt, fun s e => rcOptArt.front.GoesWrong (0, [s, e]),
        hacc, hrest, hmod, hb, hchk,
        fun {_} hargs {_ _} hload habNH heq =>
          ⟨fun {_} hσ => X86.Exe.Cert.RcOpt.machine_exe_trailer_sound hrun hm ce hchk hargs hload habNH heq hσ,
           fun {_ _} hr => X86.Exe.Cert.RcOpt.machine_exe_kept hrun hm ce hargs hload habNH hag heq hr⟩⟩

end IxCC.Exe.Plain
