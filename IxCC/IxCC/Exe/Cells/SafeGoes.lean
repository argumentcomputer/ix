import IxCC.Exe.Cells.SafeStepBranch

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process IxCC.X86.Exe.Cert SB CB

section GenericGoes
variable {P : ShellAt} (h64 : 64 ≤ P.origin) {segs : List (Nat × Nat)}


/-- From `c` at `a`, whatever the flags, `P` safely runs to `c'` at `a'`. -/
def SafeGoes (P : ShellAt) (segs : List (Nat × Nat)) (c : Core) (a : Word)
    (c' : Core) (a' : Word) : Prop :=
  ∀ fl : ByteEval.Flags, ∃ n fl',
    SafeByteRun P.image segs n ⟨c, a, fl⟩ ⟨c'.withPerms noHeaderR (inSegsW segs), a', fl'⟩

theorem SafeGoes.refl (c : Core) (a : Word) : SafeGoes P segs c a c a :=
  fun fl => ⟨0, fl, SafeByteRun.refl _ _ _⟩

theorem SafeGoes.trans {c c₁ c₂ : Core} {a a₁ a₂ : Word}
    (h₁ : SafeGoes P segs c a c₁ a₁) (h₂ : SafeGoes P segs c₁ a₁ c₂ a₂) :
    SafeGoes P segs c a c₂ a₂ := fun fl =>
  let ⟨n₁, f₁, e₁⟩ := h₁ fl
  let ⟨n₂, f₂, e₂⟩ := h₂ f₁
  ⟨n₁ + n₂, f₂, e₁ ⟫ e₂⟩

include h64 in
theorem sg_movI {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {v : Nat}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mI r v)) (c : Core) :
    SafeGoes P segs c (P.addr b j) (c.setReg r (UInt64.ofNat v)) (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, safe_movI h64 hb hi c fl⟩

include h64 in
theorem sg_movR {b j : Nat} (hb : b < P.prog.blocks.size) {d s : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.mR d s)) (c : Core) :
    SafeGoes P segs c (P.addr b j) (c.setReg d (c.readReg s)) (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, safe_movR h64 hb hi c fl⟩

include h64 in
theorem sg_lea {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.lea r a))) (c : Core) :
    SafeGoes P segs c (P.addr b j) (c.setReg r (a.eval c)) (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, safe_lea h64 hb hi c fl⟩

include h64 in
theorem sg_alu {b j : Nat} (hb : b < P.prog.blocks.size) {op : AluOp} {r : GPR} {src : AluSource}
    (hi : (blockAt P.prog b).instructions[j]? = some (.instr (Instr.alu op .w64 r src)))
    (c : Core) :
    SafeGoes P segs c (P.addr b j) (c.setReg r (op.eval (c.readReg r) (src.eval c)))
      (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := safe_alu h64 hb hi c fl
  ⟨1, fl', e⟩

include h64 in
theorem sg_shl8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.shl8 r)) (c : Core) :
    SafeGoes P segs c (P.addr b j) (c.setReg r (c.readReg r <<< 8)) (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := safe_shl8 h64 hb hi c fl
  ⟨1, fl', e⟩

include h64 in
theorem sg_umul64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.mulM r)) (c : Core) :
    let prod := (c.readReg r).toNat * (c.readReg .rax).toNat
    SafeGoes P segs c (P.addr b j)
      ((c.setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx (UInt64.ofNat (prod / 2 ^ 64)))
      (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := safe_umul64 h64 hb hi c fl
  ⟨1, fl', e⟩

include h64 in
theorem sg_load64 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld r a)) (c : Core)
    {v : Word} (hv : c.memory.read64 (a.eval c) = v)
    (hnh : ∀ k < 8, ¬ HeaderAddr (a.eval c + UInt64.ofNat k)) :
    SafeGoes P segs c (P.addr b j) (c.setReg r v) (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, hv ▸ safe_load64 h64 hb hi c fl hnh⟩

include h64 in
theorem sg_load8 {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR} {a : MemAddr}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.ld8 r a)) (c : Core)
    {v : Nat} (hv : (c.memory.bytes (a.eval c)).toNat = v)
    (hnh : ¬ HeaderAddr (a.eval c)) :
    SafeGoes P segs c (P.addr b j) (c.setReg r (UInt64.ofNat v)) (P.addr b (j + 1)) := fun fl => by
  have heq : Width.w8.truncate (c.memory.read .w8 (a.eval c)) = UInt64.ofNat v := by
    apply UInt64.toNat_inj.mp
    have hlt := (c.memory.bytes (a.eval c)).toNat_lt
    rw [load8_toNat, hv, toNat_small (by omega)]
  exact ⟨1, fl, heq ▸ safe_load8 h64 hb hi c fl hnh⟩

include h64 in
theorem sg_store64 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st a r)) (c : Core)
    (hseg : ∀ k < 8, ¬ OutsideSegments segs (a.eval c + UInt64.ofNat k)) :
    SafeGoes P segs c (P.addr b j)
      { c with memory := c.memory.write .w64 (a.eval c) (c.readReg r) } (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, safe_store64 h64 hb hi c fl hseg⟩

include h64 in
theorem sg_store8 {b j : Nat} (hb : b < P.prog.blocks.size) {a : MemAddr} {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (SB.st8 a r)) (c : Core)
    (hseg : ¬ OutsideSegments segs (a.eval c)) :
    SafeGoes P segs c (P.addr b j)
      { c with memory := c.memory.write .w8 (a.eval c) (c.readReg r) } (P.addr b (j + 1)) :=
  fun fl => ⟨1, fl, safe_store8 h64 hb hi c fl hseg⟩

include h64 in
theorem sg_jmp {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {t : Nat} (hterm : (blockAt P.prog b).terminator = SB.jmp t)
    (c : Core) (ht : t < 2 ^ 32 := by decide) :
    SafeGoes P segs c (P.addr b j) c (P.addr t 0) :=
  fun fl => ⟨1, fl, safe_jump h64 hb hsz hterm c fl ht⟩

include h64 in
theorem sg_cmpI' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {v : Nat} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpI r v cd t f)
    (c : Core) (p : Prop) [Decidable p]
    (htk : cd.holds .w64 (c.readReg r) (signExtend32 (UInt32.ofNat v)) = decide p)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    SafeGoes P segs c (P.addr b j) c (P.addr (if p then t else f) 0) := fun fl => by
  obtain ⟨fl', e⟩ := safe_cmpI h64 hb hsz hterm c fl htk ht hf
  exact ⟨_, fl', by simpa only [decide_eq_true_eq] using e⟩

include h64 in
theorem sg_cmpR' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r s : GPR} {cd : Condition} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.cmpR r s cd t f)
    (c : Core) (p : Prop) [Decidable p]
    (htk : cd.holds .w64 (c.readReg r) (c.readReg s) = decide p)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    SafeGoes P segs c (P.addr b j) c (P.addr (if p then t else f) 0) := fun fl => by
  obtain ⟨fl', e⟩ := safe_cmpR h64 hb hsz hterm c fl htk ht hf
  exact ⟨_, fl', by simpa only [decide_eq_true_eq] using e⟩

include h64 in
theorem sg_ifNz' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {r : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = SB.ifNz r t f)
    (c : Core) (p : Prop) [Decidable p]
    (htk : (c.readReg r != 0) = decide p)
    (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    SafeGoes P segs c (P.addr b j) c (P.addr (if p then t else f) 0) := fun fl => by
  obtain ⟨fl', e⟩ := safe_ifNz h64 hb hsz hterm c fl htk ht hf
  exact ⟨_, fl', by simpa only [decide_eq_true_eq] using e⟩

include h64 in
theorem sg_addCarry' {b j : Nat} (hb : b < P.prog.blocks.size)
    (hsz : (blockAt P.prog b).instructions.size = j)
    {d s : GPR} {t f : Nat}
    (hterm : (blockAt P.prog b).terminator = CB.addC d s t f)
    (c : Core) (ht : t < 2 ^ 32 := by decide) (hf : f < 2 ^ 32 := by decide) :
    SafeGoes P segs c (P.addr b j) (c.setReg d (c.readReg d + c.readReg s))
      (P.addr (if 2 ^ 64 ≤ (c.readReg d).toNat + (c.readReg s).toNat then t else f) 0) :=
  fun fl => by
    have e := safe_addCarry (segs := segs) h64 hb hsz hterm c fl rfl ht hf
    exact ⟨_, _, by simpa only [decide_eq_true_eq] using e⟩

end GenericGoes

/-! ## Layout, Segment, and Header Helpers for `ExeAt` / `Cells.Certified` -/

theorem c_notHeader_of_ge_dataBase {a : Word} (h : dataBase ≤ a.toNat) : ¬ HeaderAddr a := by
  intro hh
  have hd : dataBase = 268435456 := rfl
  have hfb : fileBase = 4194304 := rfl
  have := hh.2
  omega

theorem c_inStack_of_bounds {L : Layout} {a : Word}
    (hlo : dataBase ≤ a.toNat) (hhi : a.toNat < dataBase + L.stackArea) :
    ¬ OutsideSegments L.segments a := by
  intro hout
  have := hout (dataBase, L.stackArea) List.mem_cons_self
  omega

theorem c_inRegion_of_bounds {L : Layout} {a : Word}
    (hlo : L.regionStart ≤ a.toNat)
    (hhi : a.toNat < L.regionStart + alignUp L.region 0x1000) :
    ¬ OutsideSegments L.segments a := by
  intro hout
  have := hout (L.regionStart, alignUp L.region 0x1000)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  omega

theorem c_region_inRegion {L : Layout} {a : Word}
    (hlo : L.regionStart ≤ a.toNat) (hhi : a.toNat < regionEnd L) :
    ¬ OutsideSegments L.segments a := by
  have hregAl := le_alignUp L.region 0x1000 (by decide)
  exact c_inRegion_of_bounds hlo (by unfold regionEnd at hhi; omega)

theorem exe_region_notHeader {P : ShellAt} {s : Spec} (hE : ExeAt P s) {a : Word}
    (hlo : s.layout.regionStart ≤ a.toNat) : ¬ HeaderAddr a := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  exact c_notHeader_of_ge_dataBase (by omega)

theorem exe_scratch_bounds {P : ShellAt} {s : Spec} (hE : ExeAt P s) {k : Nat} (hk : k < 256) :
    (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k).toNat = s.layout.stackTop + k ∧
    dataBase ≤ (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k).toNat ∧
    (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k).toNat < dataBase + s.layout.stackArea := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  have hto : (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k).toNat = s.layout.stackTop + k := by
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  exact ⟨hto, by omega, by omega⟩

theorem exe_scratch_inStack {P : ShellAt} {s : Spec} (hE : ExeAt P s) {k : Nat} (hk : k < 256) :
    ¬ OutsideSegments s.layout.segments (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, h2⟩ := exe_scratch_bounds hE hk
  c_inStack_of_bounds h1 h2

theorem exe_scratch_notHeader {P : ShellAt} {s : Spec} (hE : ExeAt P s) {k : Nat} (hk : k < 256) :
    ¬ HeaderAddr (UInt64.ofNat s.layout.stackTop + UInt64.ofNat k) :=
  let ⟨_, h1, _⟩ := exe_scratch_bounds hE hk
  c_notHeader_of_ge_dataBase h1

theorem exe_shellTop_sub8_eq {P : ShellAt} {s : Spec} (hE : ExeAt P s) :
    UInt64.ofNat s.layout.shellTop - 8 = UInt64.ofNat s.layout.stackTop + UInt64.ofNat 248 := by
  have hL := hE.numbers
  have hd : dataBase = 268435456 := rfl
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat s.layout.shellTop).toNat = s.layout.shellTop := toNat_small (by omega)
  have h2 : (8 : Word).toNat = 8 := rfl
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h1, h2]; omega), h1, h2]
  rw [← UInt64.ofNat_add, toNat_small (by omega)]
  omega

theorem exe_shellTop_sub8_inStack {P : ShellAt} {s : Spec} (hE : ExeAt P s) {j : Nat} (hj : j < 8) :
    ¬ OutsideSegments s.layout.segments (UInt64.ofNat s.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [exe_shellTop_sub8_eq hE, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact exe_scratch_inStack hE (by omega)

theorem exe_shellTop_sub8_notHeader {P : ShellAt} {s : Spec} (hE : ExeAt P s)
    {j : Nat} (hj : j < 8) :
    ¬ HeaderAddr (UInt64.ofNat s.layout.shellTop - 8 + UInt64.ofNat j) := by
  rw [exe_shellTop_sub8_eq hE, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact exe_scratch_notHeader hE (by omega)

theorem exe_write_scratch_outside {P : ShellAt} {s : Spec} (hE : ExeAt P s)
    {m : Memory} {off : Nat} {v : Word} (hoff : off ≤ 248) :
    ∀ a, OutsideSegments s.layout.segments a →
      (m.write .w64 (UInt64.ofNat s.layout.stackTop + UInt64.ofNat off) v).bytes a = m.bytes a := by
  intro a hout
  rw [write_bytes_apart]
  intro j hj heq
  apply exe_scratch_inStack hE (k := off + j) (by simp [Width.bytes] at hj; omega)
  rw [UInt64.ofNat_add, ← UInt64.add_assoc, ← heq]
  exact hout

theorem c_argBlock_preserve {segs : List (Nat × Nat)} {m m' : Memory} {sp0 : Word}
    {args : List (List Nat)}
    (hab : ArgBlock m sp0 args
      (fun a => OutsideSegments segs a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (hout : ∀ a, OutsideSegments segs a → m'.bytes a = m.bytes a) :
    ArgBlock m' sp0 args
      (fun a => OutsideSegments segs a ∧ CanonicalUser a ∧ ¬ HeaderAddr a) := by
  obtain ⟨argc, h1, h2, h3, h4, h5, h6, h7⟩ := hab
  have hr_eq : ∀ s, (∀ b < 8, OutsideSegments segs (s + UInt64.ofNat b)) →
      m'.read64 s = m.read64 s := fun s hs => read64_congr hout hs
  have hslot_add : ∀ (a b : Nat),
      sp0 + UInt64.ofNat a + UInt64.ofNat b = sp0 + UInt64.ofNat (a + b) :=
    fun a b => by rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  have hslot_eq : ∀ idx a, args[idx]? = some a →
      m'.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) =
        m.read64 (sp0 + UInt64.ofNat (8 * (idx + 2))) := by
    intro idx a ha
    apply hr_eq; intro b hb; rw [hslot_add]
    have hlt' : idx < args.length := (List.getElem?_eq_some_iff.mp ha).1
    rcases h3 with ⟨rfl, rfl⟩ | rfl
    · simp at hlt'
    · exact (h6 (idx + 2) (by omega) b hb).1
  refine ⟨argc, h1, ?_, h3, ?_, ?_, h6, ?_⟩
  · rw [hr_eq _ (fun b hb => by simpa using (h6 0 (by omega) b hb).1)]; exact h2
  · rw [hr_eq _ (fun b hb => by rw [hslot_add]; exact (h6 (argc + 1) (Nat.le_refl _) b hb).1)]
    exact h4
  · intro idx a ha
    have hslot := hslot_eq idx a ha
    obtain ⟨hp, hbs, hnl⟩ := h5 idx a ha
    refine ⟨by rw [hslot]; exact hp, fun j hj => ?_, ?_⟩
    · rw [hslot, hout _ (h7 idx a ha j (by omega)).1]; exact hbs j hj
    · rw [hslot, hout _ (h7 idx a ha a.length (Nat.le_refl _)).1]; exact hnl
  · intro idx a ha j hj
    rw [hslot_eq idx a ha]; exact h7 idx a ha j hj

theorem c_offsets_ge64 {input : X86.Exe.Input} (ce : Cells.Certified input) :
    64 ≤ ce.plan.placement.textOffset ∧
    64 ≤ ce.plan.placement.dataOffset ∧
    64 ≤ ce.plan.placement.shellOffset :=
  checked_offsets_ge64 ce.checked

theorem c_origin_ge64 {input : X86.Exe.Input} (ce : Cells.Certified input) :
    64 ≤ (cellsAt ce).origin :=
  (c_offsets_ge64 ce).2.2

theorem c_data_ge64 {input : X86.Exe.Input} (ce : Cells.Certified input) :
    fileBase + 64 ≤ (cellsSpec ce).data := by
  have := (c_offsets_ge64 ce).2.1
  change fileBase + 64 ≤ fileBase + ce.plan.placement.dataOffset
  omega

theorem c_classTable_notHeader {input : X86.Exe.Input} (ce : Cells.Certified input)
    {i j : Nat} (hi : i < Rt.Rc.maxClass) (hj : j < 8) :
    ¬ HeaderAddr
      (UInt64.ofNat (classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i) +
        UInt64.ofNat j) := by
  have ff := cellsFileFacts ce
  have hdo := (c_offsets_ge64 ce).2.1
  have hfit := cells_file_fit ce
  have hds := dataBytes_size input.arity (fileBase + ce.plan.placement.dataOffset)
  have hto : (UInt64.ofNat
        (classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i) +
        UInt64.ofNat j).toNat =
      classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i + j := by
    rw [← UInt64.ofNat_add, toNat_small]
    unfold classTableAt
    have := ff.dataEnd; have := ff.size; have := ff.data.1
    have hsh : ce.plan.placement.shellOffset + ce.plan.placement.shellSize =
        ce.plan.placement.fileSize := rfl
    have hmc : Rt.Rc.maxClass = 71 := rfl
    omega
  intro hh
  have := hh.2
  rw [hto] at this
  unfold classTableAt at this
  omega

end IxCC.Exe.Cells
