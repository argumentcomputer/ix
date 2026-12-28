import IxCC.X86.Exe.Cells.Proof.RunSpec
import IxCC.X86.Exe.Cert.TrailerProof

/-! # Generic `ShellAt` Safe-Step Primitives (`IxCC.Exe.Cells.SafeStepBase`)

Provides `SafeByteRun` and `SafeGoes` instruction-stepping lemmas polymorphic over any checked
shell `P : ShellAt` with `64 ≤ P.origin` and writable segments `segs`, keeping `P.prog` opaque so
elaboration never unfolds concrete multi-block shells. Also provides segment/header/address helpers
for `Cells.Certified input`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (exec_umul64 exec_div64 exec_div128 exec_add64_mr add64_carry_test)
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open SB CB

/-- The writable segments of a counted-cells executable (`stackArea` and `region`). -/
abbrev cSegs (input : X86.Exe.Input) : List (Nat × Nat) := input.layout.segments

/-- Compose two `SafeByteRun`s when the first lands in `c₂.withPerms noHeaderR (inSegsW segs)`. -/
theorem slink {core : ByteArray} {segs : List (Nat × Nat)} {n m : Nat} {s₁ : ByteEval.State}
    {c₂ : Core} {rip₂ : Word} {fl₂ : ByteEval.Flags} {s₃ : ByteEval.State}
    (h₁ : SafeByteRun core segs n s₁ ⟨c₂.withPerms noHeaderR (inSegsW segs), rip₂, fl₂⟩)
    (h₂ : SafeByteRun core segs m ⟨c₂, rip₂, fl₂⟩ s₃) :
    SafeByteRun core segs (n + m) s₁ s₃ :=
  h₁.comp (by cases m with | zero => exact h₂ | succ _ => exact h₂)

infixr:60 " ⟫ " => slink

/-! ## Strict-permission read/write and addressing helpers -/

theorem c_signExtend32_ofNat {d : Nat} (hd : d < 2 ^ 31) :
    signExtend32 (UInt32.ofNat d) = UInt64.ofNat d := by
  have hd32 : (UInt32.ofNat d).toNat = d :=
    UInt32.toNat_ofNat_of_lt' (by show d < 4294967296; omega)
  have hlt32 : UInt32.ofNat d < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt, hd32]; show d < 2147483648; omega
  simp only [signExtend32, hlt32, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt32.toNat_toUInt64, hd32, toNat_small (by omega)]

theorem c_eval_at (c : Core) (r : GPR) {d : Nat} (hd : d < 2 ^ 31) :
    (SB.at_ r d).eval c = c.readReg r + UInt64.ofNat d := by
  show c.readReg r + 0 + signExtend32 (UInt32.ofNat d) = _
  rw [c_signExtend32_ofNat hd, UInt64.add_zero]

theorem strict_read? {segs : List (Nat × Nat)} {m : Memory} {w : Width} {a : Word}
    (h : ∀ j < w.bytes, ¬ HeaderAddr (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW segs)).read? w a = .ok (m.read w a) := by
  unfold Memory.read?
  have hra : Memory.rangeAllowed noHeaderR a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => noHeaderR_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hra, ↓reduceIte]
  unfold Memory.read
  change Except.ok ((m.withPerms noHeaderR (inSegsW segs)).readLittle a w.bytes) = _
  rw [ByteAgree.readLittle_withPerms]

theorem strict_write? {segs : List (Nat × Nat)} {m : Memory} {w : Width} {a v : Word}
    (h : ∀ j < w.bytes, ¬ OutsideSegments segs (a + UInt64.ofNat j)) :
    (m.withPerms noHeaderR (inSegsW segs)).write? w a v =
      .ok ((m.write w a v).withPerms noHeaderR (inSegsW segs)) := by
  unfold Memory.write?
  have hwa : Memory.rangeAllowed (inSegsW segs) a w.bytes = true :=
    Memory.rangeAllowed_of_forall _ _ _ (fun j hj => inSegsW_true_iff.mpr (h j hj))
  simp only [Memory.withPerms, hwa, ↓reduceIte]
  unfold Memory.write
  change Except.ok ((m.withPerms noHeaderR (inSegsW segs)).writeLittle a v w.bytes) = _
  rw [ByteAgree.writeLittle_withPerms]; rfl

/-! ## Generic `ShellAt` `SafeByteRun` instruction wrappers -/

section GenericShell
variable {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}

include h64 in
theorem shell_addr_ge64 {b j : Nat}
    (hlt : fileBase + (P.origin + Shell.blockOffset P.prog b +
      Shell.instrOffset (blockAt P.prog b) j) < fileBase + P.image.size) :
    64 ≤ (P.addr b j - fetchBase).toNat := by
  have hfit := P.fit
  have heq : P.addr b j =
      UInt64.ofNat (fileBase + (P.origin + Shell.blockOffset P.prog b +
        Shell.instrOffset (blockAt P.prog b) j)) := rfl
  rw [heq, fetch_index (by omega)]
  omega

theorem shell_term_lt {b : Nat} (hb : b < P.prog.blocks.size) :
    fileBase + (P.origin + Shell.blockOffset P.prog b +
      Shell.instrOffset (blockAt P.prog b) (blockAt P.prog b).instructions.size) <
      fileBase + P.image.size := by
  have ht := P.valid.term b _ (P.get hb)
  cases h : (blockAt P.prog b).terminator with
  | ret =>
    rw [h] at ht; have := decodeAt_lt (decodes_some ht); omega
  | jump target =>
    rw [h] at ht; simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2); omega
  | branch o args cond yes no kind =>
    rw [h] at ht
    cases kind with
    | rel32 =>
      simp only [Shell.terminatorMatches, Bool.and_eq_true] at ht
      have := decodeAt_lt (decodes_some ht.1.1); omega
    | fall => simp [Shell.terminatorMatches] at ht
  | tailCall target =>
    rw [h] at ht; simp only [Shell.terminatorMatches, Shell.targets, Bool.and_eq_true] at ht
    have := decodeAt_lt (decodes_some ht.2); omega
  | externBlob _ =>
    rw [h] at ht; simp [Shell.terminatorMatches] at ht

theorem readReg_withPerms (c : Core) (r w : Word → Bool) (g : GPR) :
    (c.withPerms r w).readReg g = c.readReg g := rfl

theorem setReg_withPerms (c : Core) (r w : Word → Bool) (g : GPR) (v : Word) :
    (c.withPerms r w).setReg g v = (c.setReg g v).withPerms r w := rfl

theorem eval_withPerms (a : MemAddr) (c : Core) (r w : Word → Bool) :
    a.eval (c.withPerms r w) = a.eval c := rfl

theorem aluSource_eval_withPerms (src : AluSource) (c : Core) (r w : Word → Bool) :
    src.eval (c.withPerms r w) = src.eval c := by
  cases src <;> rfl

include h64 in
theorem safe_movI {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mI r v))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r (UInt64.ofNat v)).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hst := ShellAt.step_movI hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [setReg_withPerms] at hst
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

include h64 in
theorem safe_movR {b j : Nat} (hb : b < P.prog.blocks.size) {d s : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mR d s))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg d (core.readReg s)).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hst := ShellAt.step_movR hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [readReg_withPerms, setReg_withPerms] at hst
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

include h64 in
theorem safe_lea {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.lea r a)))
    (core : Core) (fl : ByteEval.Flags) :
    SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r (a.eval core)).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  have hst := ShellAt.step_lea hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [eval_withPerms, setReg_withPerms] at hst
  exact SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩

include h64 in
theorem safe_alu {b j : Nat} (hb : b < P.prog.blocks.size) {op : AluOp} {w : Width} {r : GPR}
    {src : AluSource}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.alu op w r src)))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.writeReg w r (op.eval (core.readReg r) (src.eval core))).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl'⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases src <;> cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_alu hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [readReg_withPerms, aluSource_eval_withPerms, ByteAgree.withPerms_writeReg] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩

include h64 in
theorem safe_shr {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.shrI r v))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r
          ⟨(ShiftOp.shr.apply .w64 (core.readReg r)
              (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩).withPerms
        noHeaderR (inSegsW segs), P.addr b (j + 1), fl'⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_shr hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [readReg_withPerms, setReg_withPerms] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩

include h64 in
theorem safe_shl8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.shl8 r))
    (core : Core) (fl : ByteEval.Flags) :
    ∃ fl', SafeByteRun P.image segs 1 ⟨core, P.addr b j, fl⟩
      ⟨(core.setReg r (core.readReg r <<< 8)).withPerms noHeaderR (inSegsW segs),
        P.addr b (j + 1), fl'⟩ := by
  have hlt := (ShellAt.addr_in hb hi (fun _ h => by cases h)).2
  obtain ⟨fl', hst⟩ := ShellAt.step_shl8 hb hi (core.withPerms noHeaderR (inSegsW segs)) fl
  rw [readReg_withPerms, setReg_withPerms] at hst
  exact ⟨fl', SafeByteRun.one ⟨shell_addr_ge64 h64 hlt, hst⟩⟩


end GenericShell

end IxCC.Exe.Cells
