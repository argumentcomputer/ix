import IxCC.Exe.Cells.SafePlaceParse

/-! # Safe Simulation of Cell Placement (`IxCC.Exe.Cells.SafePlace`)

Safe-run (`SafeGoes (cellsAt ce) (cSegs input)` / `SafeByteRun`) versions of class lookup, cell
writing, per-argument placement, and the full `place0`–`callRoot` placement pass (`PlaceCell.lean`
and `Place.lean`, blocks 50–58 and 71–76). -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Rt (limbsToNatList)
open IxCC.Rt.Rc (classWords classBytes maxClass)
open SB CB

section SafePlace
variable {input : X86.Exe.Input} (ce : Cells.Certified input)

private theorem sgSetStep {c : Core} {a a' : Word} {r : GPR} {v : Word}
    (g : SafeGoes (cellsAt ce) (cSegs input) c a (c.setReg r v) a') :
    ∃ d, SafeGoes (cellsAt ce) (cSegs input) c a d a' ∧ d.readReg r = v ∧
      (∀ r', r' ≠ r → d.readReg r' = c.readReg r') ∧ d.memory = c.memory :=
  ⟨_, g, by simp [rd_set], fun _ h => rd_set_ne c v h, rfl⟩

private theorem sgStoreStep {c : Core} {a a' : Word} {m : Memory}
    (g : SafeGoes (cellsAt ce) (cSegs input) c a { c with memory := m } a') :
    ∃ d, SafeGoes (cellsAt ce) (cSegs input) c a d a' ∧
      (∀ r, d.readReg r = c.readReg r) ∧ d.memory = m :=
  ⟨_, g, fun _ => rfl, rfl⟩

private theorem c_table_notHeader {i o : Nat} (hi : i < maxClass) (ho : o < 8) :
    ¬ HeaderAddr
      (UInt64.ofNat (classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i) +
        UInt64.ofNat o) := by
  have ff := cellsFileFacts ce
  have hfit := cells_file_fit ce
  have h64 : fileBase + 64 ≤ fileBase + ce.plan.placement.dataOffset := c_data_ge64 ce
  have hdb := dataBytes_size input.arity (fileBase + ce.plan.placement.dataOffset)
  have hsz : ce.plan.placement.dataOffset + ce.plan.placement.dataSize ≤ ce.bytes.size := by
    have := ff.dataEnd; have := ff.size
    have hsh : ce.plan.placement.shellOffset + ce.plan.placement.shellSize =
        ce.plan.placement.fileSize := rfl
    omega
  have hmc : maxClass = 71 := rfl
  have hTdef : classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) =
      fileBase + ce.plan.placement.dataOffset + tableOffset input.arity := rfl
  have hlt : classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i + o <
      2 ^ 64 := by
    have := ff.data.1; omega
  intro hh
  have hlo := hh.2
  rw [← UInt64.ofNat_add, toNat_small hlt] at hlo
  omega

include ce in
private theorem c_regWord_notHeader {a : Word} {o : Nat}
    (h1 : input.layout.regionStart ≤ a.toNat) (h2 : a.toNat + 8 ≤ regionEnd input.layout)
    (ho : o < 8) : ¬ HeaderAddr (a + UInt64.ofNat o) := by
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hE := c_regionEnd_le ce
  apply c_notHeader_of_ge_dataBase
  rw [toNat_add_small _ _ (by omega)]; omega

include ce in
private theorem c_regWord_inSegs {a : Word} {o : Nat}
    (h1 : input.layout.regionStart ≤ a.toNat) (h2 : a.toNat + 8 ≤ regionEnd input.layout)
    (ho : o < 8) : ¬ OutsideSegments (cSegs input) (a + UInt64.ofNat o) := by
  have hE := c_regionEnd_le ce
  apply c_region_inRegion
  · rw [toNat_add_small _ _ (by omega)]; omega
  · rw [toNat_add_small _ _ (by omega)]; omega

include ce in
private theorem c_slot_notHeader {i o : Nat} (hi : i < 5) (ho : o < 8) :
    ¬ HeaderAddr (UInt64.ofNat (input.layout.stackTop + 8 * i) + UInt64.ofNat o) := by
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  apply c_notHeader_of_ge_dataBase
  rw [slot_toNat ce hi ho]; omega

include ce in
private theorem c_slot_inSegs {i o : Nat} (hi : i < 5) (ho : o < 8) :
    ¬ OutsideSegments (cSegs input)
      (UInt64.ofNat input.layout.stackTop + UInt64.ofNat (8 * i) + UInt64.ofNat o) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]
  exact exe_scratch_inStack (cellsExeAt ce) (by omega)

/-! ## Section 1: Class Lookup and Cell Write (`cls0`–`cellWrite`, Blocks 71–76) -/

theorem sg_cls_loop (m : Memory) {need : Nat} (hneed : need < 2 ^ 64)
    (htab : ∀ i < maxClass,
      m.read64 (UInt64.ofNat
        (classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i)) =
        UInt64.ofNat (classWords (i + 1))) :
    let T := classTableAt input.arity (fileBase + ce.plan.placement.dataOffset)
    ∀ (k i : Nat) (c : Core), i + k = maxClass → c.memory = m →
      c.readReg .rcx = UInt64.ofNat i → c.readReg .rax = UInt64.ofNat need →
      c.readReg .rdi = UInt64.ofNat T →
      ((List.range' (i + 1) k).find? (fun c => decide (need ≤ classWords c)) = none →
        ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 72 0) c'
          ((cellsAt ce).addr 40 0) ∧ c'.memory = m) ∧
      (∀ cls, (List.range' (i + 1) k).find? (fun c => decide (need ≤ classWords c)) = some cls →
        ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 72 0) c'
          ((cellsAt ce).addr 75 0) ∧ c'.memory = m ∧
          c'.readReg .rcx = UInt64.ofNat (cls - 1) ∧
          c'.readReg .rdx = UInt64.ofNat (classWords cls) ∧
          ∀ r, r ∉ [GPR.rcx, .rdx] → c'.readReg r = c.readReg r) := by
  have h64 := c_origin_ge64 ce
  have hbL := cells_lt ce (b := 72)
  have kL := (congrArg (fun p => blockAt p 72) (cellsAt_prog ce)).trans
    (CBk.block_clsLoop (cellsSpec ce))
  have hbT := cells_lt ce (b := 73)
  have kT := (congrArg (fun p => blockAt p 73) (cellsAt_prog ce)).trans
    (CBk.block_clsTest (cellsSpec ce))
  have hbN := cells_lt ce (b := 74)
  have kN := (congrArg (fun p => blockAt p 74) (cellsAt_prog ce)).trans
    (CBk.block_clsNext (cellsSpec ce))
  have hmc : maxClass = 71 := rfl
  intro T k
  induction k with
  | zero =>
    intro i c hi hm hcx _ _
    have g := sg_cmpI' h64 (segs := cSegs input) hbL (j := 0) (by rw [kL]; rfl) (by rw [kL]) c True
      (by rw [Cells.holds_eq, sx_small (by decide), hcx, show i = maxClass by omega]; simp)
      (by decide) (by decide)
    simp only [↓reduceIte] at g
    exact ⟨fun _ => ⟨c, g, hm⟩, fun cls h => by simp at h⟩
  | succ k ih =>
    intro i c hi hm hcx hax hdi
    have hi71 : i < 71 := by omega
    have g0 := sg_cmpI' h64 (segs := cSegs input) hbL (j := 0) (by rw [kL]; rfl) (by rw [kL]) c
      False
      (by
        rw [Cells.holds_eq, sx_small (by decide), hcx, beq_ofNat _ (by decide),
          toNat_small (by omega)]
        simp; omega)
      (by decide) (by decide)
    simp only [↓reduceIte] at g0
    have hcw := classWords_le (i + 1) (by omega)
    have hev : (CB.atIdx .rdi 0 .rcx .eight).eval c = UInt64.ofNat (T + 8 * i) := by
      show c.readReg .rdi + c.readReg .rcx * 8 + signExtend32 (UInt32.ofNat 0) = _
      rw [sx_small (by decide), hdi, hcx, show (8 : Word) = UInt64.ofNat 8 from rfl,
        ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
      exact congrArg UInt64.ofNat (by omega)
    have g1 := sg_load64 h64 (segs := cSegs input) hbT (j := 0) (r := .rdx)
      (a := CB.atIdx .rdi 0 .rcx .eight) (v := UInt64.ofNat (classWords (i + 1)))
      (by rw [kT]; rfl) c
      (by rw [hev, hm]; exact htab i (by omega))
      (fun o ho => by rw [hev]; exact c_table_notHeader ce (by omega) ho)
    let c1 := c.setReg .rdx (UInt64.ofNat (classWords (i + 1)))
    have g2 := sg_cmpR' h64 (segs := cSegs input) hbT (j := 1) (by rw [kT]; rfl) (by rw [kT]) c1
      (need ≤ classWords (i + 1))
      (by
        rw [holds_unsignedGe]
        simp only [c1, rd_set, reduceCtorEq, ↓reduceIte, hax, toNat_small hneed,
          toNat_small (show classWords (i + 1) < 2 ^ 64 by omega)])
      (by decide) (by decide)
    have hfind : (List.range' (i + 1) (k + 1)).find? (fun c => decide (need ≤ classWords c)) =
        if need ≤ classWords (i + 1) then some (i + 1)
        else (List.range' (i + 1 + 1) k).find? (fun c => decide (need ≤ classWords c)) := by
      rw [List.range'_succ, List.find?_cons]
      by_cases h : need ≤ classWords (i + 1) <;> simp [h]
    by_cases hok : need ≤ classWords (i + 1)
    · simp only [hok, ↓reduceIte] at g2 hfind
      refine ⟨fun h => (by rw [hfind] at h; cases h), fun cls h => ?_⟩
      rw [hfind] at h
      obtain rfl := Option.some.inj h
      refine ⟨c1, g0.trans (g1.trans g2), hm, by simp [c1, rd_set, hcx], by simp [c1, rd_set],
        fun r hr => ?_⟩
      have : r ≠ .rdx := fun e => hr (by rw [e]; simp)
      simp [c1, rd_set, this]
    · simp only [hok, ↓reduceIte] at g2 hfind
      let c2 := c1.setReg .rcx (c1.readReg .rcx + signExtend32 (UInt32.ofNat 1))
      have g3 : SafeGoes (cellsAt ce) (cSegs input) c1 ((cellsAt ce).addr 74 0) c2
          ((cellsAt ce).addr 72 0) :=
        (sg_alu h64 hbN (j := 0) (op := .add) (r := .rcx) (src := .imm (UInt32.ofNat 1))
          (by rw [kN]; rfl) c1).trans
        (sg_jmp h64 hbN (by rw [kN]; rfl) (by rw [kN]) _ (by decide))
      have ih' := ih (i + 1) c2 (by omega) hm
        (by simp only [c2, c1, rd_set, ↓reduceIte, reduceCtorEq, hcx]; rw [sx1, ← UInt64.ofNat_add])
        (by simp [c2, c1, rd_set, hax]) (by simp [c2, c1, rd_set, hdi])
      rw [hfind]
      refine ⟨fun h => ?_, fun cls h => ?_⟩
      · obtain ⟨c', g', hm'⟩ := ih'.1 h
        exact ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hm'⟩
      · obtain ⟨c', g', hm', hcx', hdx', hk'⟩ := ih'.2 cls h
        refine ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hm', hcx', hdx', fun r hr => ?_⟩
        rw [hk' r hr]
        simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        simp [c2, c1, rd_set, hr.1, hr.2]

theorem sg_cell_tail (c : Core) {w : Word} {lim nL i : Nat}
    (hloW : input.layout.regionStart ≤ w.toNat) (hlimR : lim ≤ regionEnd input.layout)
    (hfit : w.toNat + 24 + 8 * nL ≤ lim) (hi5 : i < 5)
    (hf : FileIn (cellsAt ce) c.memory) (hr8 : c.readReg .r8 = w)
    (hr9 : c.readReg .r9 = UInt64.ofNat lim) (h10 : c.readReg .r10 = UInt64.ofNat nL)
    (h15 : c.readReg .r15 = UInt64.ofNat i)
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart) :
    (Rt.Rc.classFor (3 + nL) = none →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 71 0) c'
        ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
    ∀ cls, Rt.Rc.classFor (3 + nL) = some cls →
      (lim < w.toNat + classBytes cls →
        ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 71 0) c'
          ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
      (w.toNat + classBytes cls ≤ lim →
        ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 71 0) c'
          ((cellsAt ce).addr 57 0) ∧
          c'.memory = cellMem c.memory w cls nL (c.readReg .rbp + UInt64.ofNat (8 * i))
            (c.readReg .r14 + UInt64.ofNat 24) ∧
          c'.readReg .r8 = w + UInt64.ofNat (classBytes cls) ∧
          ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi, .r8] → c'.readReg r = c.readReg r) := by
  have h64 := c_origin_ge64 ce
  obtain ⟨-, -, -, -, hL5, -, -⟩ := lay ce
  have hE := c_regionEnd_le ce
  have hlim : lim < 2 ^ 62 := by omega
  have hRlen : 4096 ≤ input.layout.region := (cellsExeAt ce).numbers.2.2.2.2.2.2.2.2.1
  have hb := cells_lt ce (b := 71)
  have k := (congrArg (fun p => blockAt p 71) (cellsAt_prog ce)).trans
    (CBk.block_cls0 (cellsSpec ce))
  let T := classTableAt input.arity (fileBase + ce.plan.placement.dataOffset)
  let c0 := ((c.setReg .rax (c.readReg .r10 + UInt64.ofNat 3)).setReg .rdi (UInt64.ofNat T)).setReg
    .rcx (UInt64.ofNat 0)
  have g0 : SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 71 0) c0
      ((cellsAt ce).addr 72 0) := by
    have e := sg_lea h64 (segs := cSegs input) hb (j := 0) (r := .rax) (a := SB.at_ .r10 3)
      (by rw [k]; rfl) c
    rw [eval_atd c .r10 (by decide)] at e
    exact e.trans ((sg_movI h64 hb (j := 1) (r := .rdi) (v := T) (by rw [k]; rfl) _).trans
      ((sg_movI h64 hb (j := 2) (r := .rcx) (v := 0) (by rw [k]; rfl) _).trans
      (sg_jmp h64 hb (by rw [k]; rfl) (by rw [k]) _ (by decide))))
  have hL := sg_cls_loop ce c.memory (need := 3 + nL) (by omega)
    (fun i hi => table_read ce hf hi) Rt.Rc.maxClass 0 c0 (by simp) rfl (by simp [c0, rd_set])
    (by
      simp only [c0, rd_set, reduceCtorEq, ↓reduceIte, h10]
      rw [← UInt64.ofNat_add, Nat.add_comm])
    rfl
  rw [Nat.zero_add, ← classFor_scan _ (by omega)] at hL
  have hk0 : ∀ r, r ∉ [GPR.rax, .rcx, .rdi] → c0.readReg r = c.readReg r := fun r hr => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    simp [c0, rd_set, hr.1, hr.2.1, hr.2.2]
  refine ⟨fun h => ?_, fun cls h => ?_⟩
  · obtain ⟨c', g', hm'⟩ := hL.1 h; exact ⟨c', g0.trans g', hm'⟩
  obtain ⟨c1, g1, hm1, hcx1, hdx1, hk1⟩ := hL.2 cls h
  obtain ⟨hc1, hcM, hneed, -⟩ := Rt.Rc.classFor_spec h
  have hcw := classWords_le cls hcM
  have hcb : classBytes cls = 8 * classWords cls := rfl
  have hk1' : ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi] → c1.readReg r = c.readReg r := fun r hr => by
    rw [hk1 r (not_mem_of (by decide) hr), hk0 r (not_mem_of (by decide) hr)]
  have hbF := cells_lt ce (b := 75)
  have kF := (congrArg (fun p => blockAt p 75) (cellsAt_prog ce)).trans
    (CBk.block_clsFound (cellsSpec ce))
  have hev : (CB.atIdx .r8 0 .rdx .eight).eval c1 = w + UInt64.ofNat (0 + 8 * classWords cls) :=
    Cells.eval_idx8 c1 (i := .rdx) (by decide) (by rw [hk1' _ (by decide), hr8]) hdx1
  let c2 := c1.setReg .rdi (w + UInt64.ofNat (0 + 8 * classWords cls))
  have hdi2 : (c2.readReg .rdi).toNat = w.toNat + classBytes cls := by
    simp only [c2, rd_set, ↓reduceIte]; rw [toNat_add_small _ _ (by omega)]; omega
  have g2 := sg_lea h64 (segs := cSegs input) hbF (j := 0) (r := .rdi)
    (a := CB.atIdx .r8 0 .rdx .eight) (by rw [kF]; rfl) c1
  rw [hev] at g2
  have g3 := sg_cmpR' h64 (segs := cSegs input) hbF (j := 1) (by rw [kF]; rfl) (by rw [kF]) c2
    (lim < w.toNat + classBytes cls)
    (by
      rw [holds_unsignedGt, hdi2]
      simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]
      rw [hk1' _ (by decide), hr9, toNat_small (by omega)])
    (by decide) (by decide)
  refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · simp only [hgt, ↓reduceIte] at g3
    exact ⟨c2, g0.trans (g1.trans (g2.trans g3)), by simp only [c2, mem_set]; rw [hm1]⟩
  have hng : ¬ lim < w.toNat + classBytes cls := by omega
  simp only [hng, ↓reduceIte] at g3
  have hbW := cells_lt ce (b := 76)
  have kW := (congrArg (fun p => blockAt p 76) (cellsAt_prog ce)).trans
    (CBk.block_cellWrite (cellsSpec ce))
  have x2 : ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi] → c2.readReg r = c.readReg r := fun r hr => by
    rw [rd_set_ne c1 _ (ne_of_not_mem hr (by decide)), hk1' r hr]
  have hcx2 : c2.readReg .rcx = UInt64.ofNat (cls - 1) := by
    rw [rd_set_ne c1 _ (by decide)]; exact hcx1
  have hdx2 : c2.readReg .rdx = UInt64.ofNat (classWords cls) := by
    rw [rd_set_ne c1 _ (by decide)]; exact hdx1
  have hdi2' : c2.readReg .rdi = w + UInt64.ofNat (classBytes cls) := by
    simp only [c2, rd_set, ↓reduceIte, Nat.zero_add]; rfl
  have hcls : UInt64.ofNat (cls - 1) + UInt64.ofNat 1 = UInt64.ofNat cls := by
    rw [← UInt64.ofNat_add]; exact congrArg UInt64.ofNat (by omega)
  obtain ⟨d1, s1, a1, k1, m1⟩ := sgSetStep ce
    (sg_lea h64 hbW (j := 0) (r := .rax) (a := SB.at_ .rcx 1) (by rw [kW]; rfl) c2)
  rw [eval_atd c2 .rcx (by decide), hcx2, hcls] at a1
  obtain ⟨d2, s2, a2, k2, m2⟩ := sgSetStep ce
    (sg_shl8 h64 hbW (j := 1) (r := .rax) (by rw [kW]; rfl) d1)
  rw [a1] at a2
  obtain ⟨d3, s3, a3, k3, m3⟩ := sgSetStep ce
    (sg_alu h64 hbW (j := 2) (op := .add) (r := .rax)
      (src := .imm (UInt32.ofNat (65536 * X86.ELFRodata.tagLimbArray))) (by rw [kW]; rfl) d2)
  simp only [AluOp.eval, AluSource.eval, a2,
    sx_small (show 65536 * X86.ELFRodata.tagLimbArray < 2 ^ 31 by decide)] at a3
  have r3 : ∀ r, r ≠ .rax → d3.readReg r = c2.readReg r := fun r h => by
    rw [k3 r h, k2 r h, k1 r h]
  obtain ⟨d4, s4, k4, m4⟩ := sgStoreStep ce
    (sg_store64 h64 hbW (j := 3) (a := SB.at_ .r8 0) (r := .rax) (by rw [kW]; rfl) d3
      (fun o ho => by
        rw [eval_at0 d3 .r8, r3 _ (by decide), x2 _ (by decide), hr8]
        exact c_regWord_inSegs ce hloW (by omega) ho))
  rw [eval_at0 d3 .r8, r3 _ (by decide), x2 _ (by decide), hr8, a3] at m4
  obtain ⟨d5, s5, k5, m5⟩ := sgStoreStep ce
    (sg_store64 h64 hbW (j := 4) (a := SB.at_ .r8 8) (r := .r10) (by rw [kW]; rfl) d4
      (fun o ho => by
        rw [eval_atd d4 .r8 (by decide), k4, r3 _ (by decide), x2 _ (by decide), hr8]
        exact c_regWord_inSegs ce (by rw [toNat_add_small _ _ (by omega)]; omega)
          (by rw [toNat_add_small _ _ (by omega)]; omega) ho))
  rw [eval_atd d4 .r8 (by decide), k4, k4, r3 _ (by decide), r3 _ (by decide), x2 _ (by decide),
    x2 _ (by decide), hr8, h10] at m5
  obtain ⟨d6, s6, a6, k6, m6⟩ := sgSetStep ce
    (sg_movR h64 hbW (j := 5) (d := .rax) (s := .rdx) (by rw [kW]; rfl) d5)
  rw [k5, k4, r3 _ (by decide), hdx2] at a6
  obtain ⟨d7, s7, a7, k7, m7⟩ := sgSetStep ce
    (sg_alu h64 hbW (j := 6) (op := .sub) (r := .rax) (src := .imm (UInt32.ofNat 3))
      (by rw [kW]; rfl) d6)
  simp only [AluOp.eval, AluSource.eval, a6, sx_small (show 3 < 2 ^ 31 by decide)] at a7
  rw [ofNat_sub (by omega) (by omega)] at a7
  have r7 : ∀ r, r ≠ .rax → d7.readReg r = c2.readReg r := fun r h => by
    rw [k7 r h, k6 r h, k5, k4, r3 r h]
  obtain ⟨d8, s8, k8, m8⟩ := sgStoreStep ce
    (sg_store64 h64 hbW (j := 7) (a := SB.at_ .r8 16) (r := .rax) (by rw [kW]; rfl) d7
      (fun o ho => by
        rw [eval_atd d7 .r8 (by decide), r7 _ (by decide), x2 _ (by decide), hr8]
        exact c_regWord_inSegs ce (by rw [toNat_add_small _ _ (by omega)]; omega)
          (by rw [toNat_add_small _ _ (by omega)]; omega) ho))
  rw [eval_atd d7 .r8 (by decide), r7 _ (by decide), x2 _ (by decide), hr8, a7] at m8
  obtain ⟨d9, s9, k9, m9⟩ := sgStoreStep ce
    (sg_store64 h64 hbW (j := 8) (a := CB.atIdx .rbp 0 .r15 .eight) (r := .r8) (by rw [kW]; rfl) d8
      (fun o ho => by
        rw [Cells.eval_idx8 d8 (i := .r15) (by decide)
          (by rw [k8, r7 _ (by decide), x2 _ (by decide), hrbp])
          (by show d8.readReg .r15 = _; rw [k8, r7 _ (by decide), x2 _ (by decide), h15]),
          Nat.zero_add]
        exact c_slot_inSegs ce hi5 ho))
  rw [Cells.eval_idx8 d8 (i := .r15) (by decide)
    (by rw [k8, r7 _ (by decide), x2 _ (by decide)])
    (by show d8.readReg .r15 = _; rw [k8, r7 _ (by decide), x2 _ (by decide), h15]),
    k8, r7 _ (by decide), x2 _ (by decide), hr8, Nat.zero_add] at m9
  obtain ⟨d10, s10, a10, k10, m10⟩ := sgSetStep ce
    (sg_movR h64 hbW (j := 9) (d := .r8) (s := .rdi) (by rw [kW]; rfl) d9)
  rw [k9, k8, r7 _ (by decide), hdi2'] at a10
  obtain ⟨d11, s11, k11, m11⟩ := sgStoreStep ce
    (sg_store64 h64 hbW (j := 10) (a := SB.at_ .r14 24) (r := .r8) (by rw [kW]; rfl) d10
      (fun o ho => by
        rw [eval_atd d10 .r14 (by decide), k10 _ (by decide), k9, k8, r7 _ (by decide),
          x2 _ (by decide), hr14]
        have h24 : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24).toNat =
            input.layout.regionStart + 24 := by
          rw [toNat_add_small _ _ (by rw [toNat_small (by omega)]; omega), toNat_small (by omega)]
        exact c_regWord_inSegs ce (by rw [h24]; omega) (by rw [h24]; unfold regionEnd; omega) ho))
  rw [eval_atd d10 .r14 (by decide), a10, k10 _ (by decide), k9, k8, r7 _ (by decide),
    x2 _ (by decide)] at m11
  have s12 := sg_jmp h64 (segs := cSegs input) hbW (by rw [kW]) (by rw [kW]) d11 (by decide)
  refine ⟨d11, g0.trans (g1.trans (g2.trans (g3.trans (s1.trans (s2.trans (s3.trans (s4.trans
    (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans s12)))))))))))))),
    ?_, ?_, ?_⟩
  · rw [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    have : c2.memory = c.memory := by simp only [c2, mem_set]; exact hm1
    rw [this]; rfl
  · rw [k11, a10]
  · intro r hr
    have h8r : r ≠ .r8 := ne_of_not_mem hr (by decide)
    have hax : r ≠ .rax := ne_of_not_mem hr (by decide)
    rw [k11, k10 r h8r, k9, k8, r7 r hax, x2 r (not_mem_of (by decide) hr)]

theorem sg_cell_run (c : Core) {m : Memory} {ctx w A p : Word} {lim i : Nat} {ds : List Nat}
    {S : Word → Prop}
    (hloW : input.layout.regionStart ≤ w.toNat) (hlimR : lim ≤ regionEnd input.layout)
    (hwl : w.toNat ≤ lim) (hfile : fileBase + ce.bytes.size ≤ w.toNat) (hi5 : i < 5)
    (hf : FileIn (cellsAt ce) c.memory) (hr8 : c.readReg .r8 = w)
    (hr9 : c.readReg .r9 = UInt64.ofNat lim) (hr12 : c.readReg .r12 = A)
    (h15 : c.readReg .r15 = UInt64.ofNat i)
    (hrbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (harg : c.memory.read64 (A + UInt64.ofNat (8 + 8 * i)) = p)
    (hargNH : ∀ o < 8, ¬ HeaderAddr (A + UInt64.ofNat (8 + 8 * i) + UInt64.ofNat o))
    (hdig : Digits ds) (hpos : 0 < digVal 0 ds)
    (hbytes : ∀ j (hj : j < ds.length), c.memory.bytes (p + UInt64.ofNat j) = UInt8.ofNat ds[j])
    (hnul : c.memory.bytes (p + UInt64.ofNat ds.length) = 0)
    (hout : ∀ j ≤ ds.length,
      (p + UInt64.ofNat j).toNat < w.toNat ∨ lim ≤ (p + UInt64.ofNat j).toNat)
    (hnh : ∀ j ≤ ds.length, ¬ HeaderAddr (p + UInt64.ofNat j))
    (hm : ∀ y, ¬ S y → c.memory.bytes y = m.bytes y)
    (hbw : m.read .w64 (Rt.Rc.Procs.bumpAddress ctx) = w)
    (hlw : m.read .w64 (Rt.Rc.Procs.limitAddress ctx) = UInt64.ofNat lim)
    (hbA : Rt.Rc.Procs.bumpAddress ctx = c.readReg .r14 + UInt64.ofNat 24)
    (hbAw : (c.readReg .r14).toNat + 32 ≤ w.toNat)
    (hSw : ∀ y, S y → y.toNat < w.toNat ∨ lim ≤ y.toNat)
    (hSb : ∀ j < 8, ¬ S (Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j))
    (hSs : ∀ j < 8, S (c.readReg .rbp + UInt64.ofNat (8 * i) + UInt64.ofNat j)) :
    match Rt.placeLeaf ctx m (digVal 0 ds) with
    | none => ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 58 0) c'
        ((cellsAt ce).addr 40 0) ∧
        ∀ y, (y.toNat < w.toNat ∨ lim ≤ y.toNat) → c'.memory.bytes y = c.memory.bytes y
    | some (v, m') => ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 58 0) c'
        ((cellsAt ce).addr 57 0) ∧
        v = w ∧ (∀ y, ¬ S y → c'.memory.bytes y = m'.bytes y) ∧
        c'.memory.read64 (c.readReg .rbp + UInt64.ofNat (8 * i)) = w ∧
        (∀ y, S y → (∀ j < 8, y ≠ c.readReg .rbp + UInt64.ofNat (8 * i) + UInt64.ofNat j) →
          c'.memory.bytes y = c.memory.bytes y) ∧
        c'.readReg .r8 = m'.read .w64 (Rt.Rc.Procs.bumpAddress ctx) ∧
        w.toNat < (c'.readReg .r8).toNat ∧ (c'.readReg .r8).toNat ≤ lim ∧
        (∀ y, (y.toNat < w.toNat ∨ lim ≤ y.toNat) →
          (∀ j < 8, y ≠ Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j) → m'.bytes y = m.bytes y) ∧
        ∀ r, r ∉ rCell → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hE := c_regionEnd_le ce
  have hlim : lim < 2 ^ 62 := by omega
  have hlim64 : lim < 2 ^ 64 := by omega
  have hb58 := cells_lt ce (b := 58)
  have k58 := (congrArg (fun p => blockAt p 58) (cellsAt_prog ce)).trans
    (CBk.block_placeCell (cellsSpec ce))
  let c0 := (c.setReg .rsi p).setReg .r10 (UInt64.ofNat 0)
  have g0 : SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 58 0) c0
      ((cellsAt ce).addr 59 0) :=
    (sg_load64 h64 hb58 (j := 0) (r := .rsi) (a := CB.atIdx .r12 8 .r15 .eight) (by rw [k58]; rfl) c
      (by rw [Cells.eval_idx8 c (i := .r15) (by decide) hr12 h15]; exact harg)
      (fun o ho => by
        rw [Cells.eval_idx8 c (i := .r15) (by decide) hr12 h15]; exact hargNH o ho)).trans
    ((sg_movI h64 hb58 (j := 1) (r := .r10) (v := 0) (by rw [k58]; rfl) _).trans
    (sg_jmp h64 hb58 (by rw [k58]; rfl) (by rw [k58]) _ (by decide)))
  have hk0 : ∀ r, r ∉ [GPR.rsi, .r10] → c0.readReg r = c.readReg r := fun r hr => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    simp [c0, rd_set, hr.1, hr.2]
  have hsi0 : c0.readReg .rsi = p := by simp [c0, rd_set]
  have hm0 : c0.memory = c.memory := rfl
  have hbytes0 : ∀ j (hj : j < ds.length),
      c0.memory.bytes (c0.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j] :=
    fun j hj => by rw [hsi0, hm0]; exact hbytes j hj
  have hnul0 : c0.memory.bytes (c0.readReg .rsi + UInt64.ofNat ds.length) = 0 := by
    rw [hsi0, hm0]; exact hnul
  have hnh0 : ∀ j ≤ ds.length, ¬ HeaderAddr (c0.readReg .rsi + UInt64.ofNat j) := fun j hj => by
    rw [hsi0]; exact hnh j hj
  have r8_0 : c0.readReg .r8 = w := by rw [hk0 _ (by decide), hr8]
  have r9_0 : c0.readReg .r9 = UInt64.ofNat lim := by rw [hk0 _ (by decide), hr9]
  have r10_0 : c0.readReg .r10 = UInt64.ofNat 0 := by simp [c0, rd_set]
  by_cases hlo : lim < w.toNat + 24
  · obtain ⟨c', g', hall⟩ := sg_accum_low ce hloW hwl hlimR (by omega) (ds.length + 1) ds c0
      (by omega) hdig hpos hbytes0 hnul0 hnh0 r8_0 r9_0 r10_0
    rw [placeLeaf_none hlim64 hbw hlw (fun cls h => by
      obtain ⟨-, -, hn, -⟩ := Rt.Rc.classFor_spec h
      have : classBytes cls = 8 * classWords cls := rfl; omega)]
    exact ⟨c', g0.trans g', fun y _ => hall y⟩
  have hR : w.toNat + 24 + 8 * ((lim - (w.toNat + 24)) / 8) ≤ lim := by omega
  have hR' : lim < w.toNat + 24 + 8 * ((lim - (w.toNat + 24)) / 8 + 1) := by omega
  generalize (lim - (w.toNat + 24)) / 8 = R at hR hR'
  have ha := sg_accum_run ce hloW hlimR hR hR' (ds.length + 1) ds [] c0 (by omega) hdig top_nil
    (Nat.zero_le _) hbytes0 hnul0
    (fun j hj => by
      rw [hsi0]
      rcases hout j hj with h | h
      · exact .inl (by omega)
      · exact .inr (by omega))
    hnh0 r8_0 r9_0 r10_0 (fun j hj => absurd hj (Nat.not_lt_zero _))
  have e0 : Rt.limbsToNatList ([] : List Word) = 0 := rfl
  rw [e0, Nat.zero_mul, Nat.zero_add] at ha
  have hframe : ∀ y : Word, (y.toNat < w.toNat ∨ lim ≤ y.toNat) → ∀ n,
      w.toNat + 24 + 8 * n ≤ lim → Outside w n y := fun y hy n hn => by unfold Outside; omega
  by_cases hfitN : 2 ^ (64 * R) ≤ digVal 0 ds
  · have hfitR : ¬ digVal 0 ds < 2 ^ (64 * R) := by omega
    simp only [hfitR, ↓reduceIte] at ha
    obtain ⟨c', g', hfr⟩ := ha
    rw [placeLeaf_none hlim64 hbw hlw (fun cls h => by
      obtain ⟨-, -, hn, -⟩ := Rt.Rc.classFor_spec h
      have : classBytes cls = 8 * classWords cls := rfl
      have hlt := limbsToNatList_lt (Rt.natLimbs (digVal 0 ds))
      rw [natLimbs_value] at hlt
      have : R < (Rt.natLimbs (digVal 0 ds)).length := by
        apply Nat.lt_of_not_le; intro hle
        exact hfitR (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      omega)]
    exact ⟨c', g0.trans g', fun y hy => hfr y (hframe y hy R hR)⟩
  have hfitR : digVal 0 ds < 2 ^ (64 * R) := by omega
  simp only [hfitR, ↓reduceIte] at ha
  obtain ⟨c1, L, g1, htop, hval, hLR, h10, hW, hfr, hk1⟩ := ha
  have hnat : Rt.natLimbs (digVal 0 ds) = L := by rw [← hval]; exact natLimbs_eq_of_top htop
  have hk1' : ∀ r, r ∉ rCell → c1.readReg r = c.readReg r := fun r hr => by
    rw [hk1 r (not_mem_of (by decide) hr), hk0 r (not_mem_of (by decide) hr)]
  have hfitL : w.toNat + 24 + 8 * L.length ≤ lim := by omega
  have hc1 : ∀ y : Word, (y.toNat < w.toNat ∨ lim ≤ y.toNat) →
      c1.memory.bytes y = c.memory.bytes y := fun y hy => hfr y (hframe y hy _ hfitL)
  have hf1 : FileIn (cellsAt ce) c1.memory := fun k hk => by
    have hk' : k < ce.bytes.size := hk
    rw [hc1 _ (.inl (by rw [toNat_small (by omega)]; omega))]; exact hf k hk
  have hk1r : ∀ r, r ∉ [GPR.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r10] →
      c1.readReg r = c.readReg r := fun r hr => by
    rw [hk1 r hr, hk0 r (not_mem_of (by decide) hr)]
  have tail := sg_cell_tail ce c1 hloW hlimR hfitL hi5 hf1
    (by rw [hk1r _ (by decide), hr8]) (by rw [hk1r _ (by decide), hr9]) h10
    (by rw [hk1r _ (by decide), h15]) (by rw [hk1r _ (by decide), hrbp])
    (by rw [hk1r _ (by decide), hr14])
  rw [placeLeaf_eq hlim64 hbw hlw, hnat]
  rcases hcls : Rt.Rc.classFor (3 + L.length) with _ | cls
  · obtain ⟨c2, g2, hm2⟩ := tail.1 hcls
    exact ⟨c2, g0.trans (g1.trans g2), fun y hy => by rw [hm2]; exact hc1 y hy⟩
  obtain ⟨hcl1, hclM, hneed, -⟩ := Rt.Rc.classFor_spec hcls
  have hcb : classBytes cls = 8 * classWords cls := rfl
  have hcw := classWords_le cls hclM
  by_cases hcN : lim < w.toNat + classBytes cls
  · have hc : ¬ w.toNat + classBytes cls ≤ lim := by omega
    simp only [hc, ↓reduceIte]
    obtain ⟨c2, g2, hm2⟩ := (tail.2 cls hcls).1 (by omega)
    exact ⟨c2, g0.trans (g1.trans g2), fun y hy => by rw [hm2]; exact hc1 y hy⟩
  have hc : w.toNat + classBytes cls ≤ lim := by omega
  simp only [hc, ↓reduceIte]
  obtain ⟨c2, g2, hm2, hr82, hk2⟩ := (tail.2 cls hcls).2 hc
  have hbp1 : c1.readReg .rbp = c.readReg .rbp := hk1r _ (by decide)
  have h141 : c1.readReg .r14 = c.readReg .r14 := hk1r _ (by decide)
  rw [hbp1, h141, ← hbA] at hm2
  have hbAt : (Rt.Rc.Procs.bumpAddress ctx).toNat = (c.readReg .r14).toNat + 24 := by
    rw [hbA]; exact toNat_add_small _ _ (by omega)
  have hcells : Rt.leafCellWords cls L =
      ((UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray)) ::
      UInt64.ofNat L.length :: UInt64.ofNat (classWords cls - 3) :: L := by
    unfold Rt.leafCellWords
    rw [leafHeader_eq cls (by unfold Rt.Rc.maxClass at hclM; omega), leafCap_eq]; rfl
  rw [hcells]
  have hZ : cellMem c1.memory w cls L.length
        (c.readReg .rbp + UInt64.ofNat (8 * i)) (Rt.Rc.Procs.bumpAddress ctx) =
      ((Rt.storeWordsFrom c1.memory w 0
        [(UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray),
          UInt64.ofNat L.length, UInt64.ofNat (classWords cls - 3)]).write .w64
        (c.readReg .rbp + UInt64.ofNat (8 * i)) w).write .w64
        (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls)) := by
    unfold cellMem; rw [store_three' c1.memory w]
  rw [hZ] at hm2
  have hSbS : ∀ y, S y → ∀ j < 8, y ≠ Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j :=
    fun y hy j hj e => hSb j hj (e ▸ hy)
  have hnb : (w + UInt64.ofNat (classBytes cls)).toNat = w.toNat + classBytes cls :=
    toNat_add_small _ _ (by omega)
  refine ⟨c2, g0.trans (g1.trans g2), trivial, fun y hy => ?_, ?_, fun y hy hns => ?_, ?_,
    by rw [hr82, hnb]; omega, by rw [hr82, hnb]; exact hc, fun y hy hnb' => ?_, fun r hr => ?_⟩
  · rw [hm2]
    exact cell_bytes hlim hfitL (by rw [hbAt]; omega) hW
      (fun y hy hO => by rw [hfr y hO]; exact hm y hy) hSs y hy
  · rw [hm2, write_read64_apart (w := .w64) (fun a ha b hb e => hSb b hb (e ▸ hSs a ha)),
      write_read64_same]
  · rw [hm2, write_out' (hSbS y hy), write_out' hns,
      store_bytes_out w y _ 0 _ (by simp; omega)
        (by rcases hSw y hy with h | h <;> simp <;> omega)]
    exact hc1 y (hSw y hy)
  · rw [hr82]; symm
    rw [show Rt.storeWordsFrom
        (m.write .w64 (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls))) w 0 _ =
      _ from store_three _ _ _ _ _ _]
    show Memory.readLittle _ _ 8 = _
    rw [Memory.readLittle_congr _
      (m.write .w64 (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls))) _ 8
      (fun o ho => by
        have ht : (Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat o).toNat =
            (c.readReg .r14).toNat + 24 + o := by rw [toNat_add_small _ _ (by omega), hbAt]
        rw [store_bytes_out w _ _ 3 L (by omega) (.inl (by rw [ht]; omega)),
          store_bytes_out w _ _ 0 _ (by simp; omega) (.inl (by rw [ht]; omega))])]
    exact write_read64_same _ _ _
  · rw [store_three, store_bytes_out w y _ 3 L (by omega) (by omega),
      store_bytes_out w y _ 0 _ (by simp; omega) (by simp; omega), write_out' hnb']
  · rw [hk2 r (not_mem_of (by decide) hr), hk1' r hr]

/-! ## Section 2: Slot Loop, Checks, and Full Placement (`place0`–`callRoot`, Blocks 50–57) -/

theorem sg_head_step (c : Core) {k : Nat} (hk : c.readReg .r15 = UInt64.ofNat k) (hk5 : k ≤ 5) :
    SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 55 0) c
      ((cellsAt ce).addr (if input.arity ≤ k then 10 else 56) 0) := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 55)
  have k55 := (congrArg (fun p => blockAt p 55) (cellsAt_prog ce)).trans
    (CBk.block_placeHead (cellsSpec ce))
  have ha : input.arity ≤ 5 := (cellsExeAt ce).arity
  have har : (cellsSpec ce).arity = input.arity := rfl
  exact sg_cmpI' h64 hb (j := 0) (by rw [k55]; rfl) (by rw [k55]) c (input.arity ≤ k)
    (by
      rw [har, holds_unsignedGe, sx_small (by omega), hk, toNat_small (by omega),
        toNat_small (by omega)])
    (by decide) (by decide)

theorem sg_slot_step (c : Core) {k : Nat} {v : Word} (hk5 : k < 5)
    (hk : c.readReg .r15 = UInt64.ofNat k)
    (hbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hv : c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = v) :
    SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 56 0) (c.setReg .rax v)
      ((cellsAt ce).addr (if v ≠ 0 then 57 else 58) 0) := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 56)
  have k56 := (congrArg (fun p => blockAt p 56) (cellsAt_prog ce)).trans
    (CBk.block_placeSlot (cellsSpec ce))
  have ev : (CB.atIdx .rbp 0 .r15 .eight).eval c =
      UInt64.ofNat (input.layout.stackTop + 8 * k) := by
    rw [Cells.eval_idx8 c (i := .r15) (by decide) hbp hk, ← UInt64.ofNat_add, Nat.zero_add]
  exact (sg_load64 h64 hb (j := 0) (r := .rax) (a := CB.atIdx .rbp 0 .r15 .eight)
      (by rw [k56]; rfl) c (by rw [ev]; exact hv)
      (fun o ho => by rw [ev]; exact c_slot_notHeader ce hk5 ho)).trans
    (sg_ifNz' h64 hb (j := 1) (by rw [k56]; rfl) (by rw [k56]) _ (v ≠ 0)
      (by simp only [rd_set, ↓reduceIte]; rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq])
      (by decide) (by decide))

theorem sg_next_step (c : Core) {k : Nat} (hk : c.readReg .r15 = UInt64.ofNat k) :
    SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 57 0)
      (c.setReg .r15 (UInt64.ofNat (k + 1))) ((cellsAt ce).addr 55 0) := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 57)
  have k57 := (congrArg (fun p => blockAt p 57) (cellsAt_prog ce)).trans
    (CBk.block_placeNext (cellsSpec ce))
  have g := (sg_alu h64 (segs := cSegs input) hb (j := 0) (op := .add) (r := .r15)
    (src := .imm (UInt32.ofNat 1)) (by rw [k57]; rfl) c).trans
    (sg_jmp h64 hb (by rw [k57]; rfl) (by rw [k57]) _ (by decide))
  simp only [AluOp.eval, AluSource.eval, hk, sx1, ← UInt64.ofNat_add] at g
  exact g

theorem sg_place_loop {D : Driver} (hDr : D.region = UInt64.ofNat input.layout.regionStart)
    {sp0 : Word} {args : List (List Nat)} {ns : List Nat} {core : Core}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core)
    (habNH : ArgBlock core.memory sp0 args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a))
    (hlenA : args.length = input.arity) (hlenN : ns.length = input.arity)
    (hpa : ∀ (k : Nat) a, args[k]? = some a → Digits a ∧ ns[k]? = some (digVal 0 a))
    {lim : Nat} (hlimR : lim ≤ input.layout.regionStart + input.layout.region) :
    ∀ (t : Nat) (c : Core) (m : Memory) (acc : List Word), acc.length + t = input.arity →
      c.readReg .r15 = UInt64.ofNat acc.length → c.readReg .r9 = UInt64.ofNat lim →
      c.readReg .r8 = m.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24) →
      input.layout.regionStart + 640 ≤ (c.readReg .r8).toNat → (c.readReg .r8).toNat ≤ lim →
      m.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32) = UInt64.ofNat lim →
      (∀ r ∈ [GPR.r12, .r13, .r14, .rbp, .rsp], c.readReg r = core.readReg r) →
      (∀ y, ¬ SlotByte input.layout y → c.memory.bytes y = m.bytes y) →
      (∀ y, OffRegion input.layout y → m.bytes y = core.memory.bytes y) →
      (∀ j (hj : j < acc.length),
        c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) = acc[j]) →
      (∀ j, acc.length ≤ j → j < 5 →
        c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) =
          core.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j))) →
      match Rt.placeNatArgs D.ctx m (ns.drop acc.length) with
      | none => ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 55 0) c'
          ((cellsAt ce).addr 40 0) ∧
          ∀ y, OffRegion input.layout y → ¬ SlotByte input.layout y →
            c'.memory.bytes y = core.memory.bytes y
      | some (ws, m') => ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 55 0) c'
          ((cellsAt ce).addr 10 0) ∧
          (∀ r ∈ [GPR.r13, .r14, .rbp, .rsp], c'.readReg r = core.readReg r) ∧
          (∀ k < 5, c'.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) =
            (acc ++ ws).getD k 0) ∧
          (∀ y, ¬ SlotByte input.layout y → c'.memory.bytes y = m'.bytes y) ∧
          ∀ y, OffRegion input.layout y → m'.bytes y = core.memory.bytes y := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := lay ce
  have hslots : ∀ k < 5, core.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) =
      (ns[k]?.map slotWord).getD 0 := hA.slots
  intro t
  induction t with
  | zero =>
    intro c m acc hk h15 _ _ _ _ _ hregs hagree hoff hdone htodo
    have hk' : acc.length = input.arity := by omega
    rw [hk', ← hlenN, List.drop_length]
    have g := sg_head_step ce c h15 (by omega)
    rw [hk'] at g; simp only [Nat.le_refl, ↓reduceIte] at g
    refine ⟨c, g, fun r hr => hregs r (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr ⊢
      rcases hr with h | h | h | h <;> simp [h]), fun k hk5 => ?_, hagree, hoff⟩
    rw [List.append_nil]
    by_cases hka : k < acc.length
    · rw [hdone k hka, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some]
    · rw [htodo k (by omega) hk5, hslots k hk5, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
  | succ t ih =>
    intro c m acc hk h15 h9 h8 hlo hhi hlimw hregs hagree hoff hdone htodo
    have hkA : acc.length < input.arity := by omega
    have hk5 : acc.length < 5 := by omega
    have hkN : acc.length < ns.length := by omega
    obtain ⟨a, ha⟩ : ∃ a, args[acc.length]? = some a :=
      ⟨args[acc.length]'(by omega), List.getElem?_eq_getElem _⟩
    obtain ⟨hdig, hn⟩ := hpa _ a ha
    have hnk : ns[acc.length] = digVal 0 a := by
      rw [List.getElem?_eq_getElem hkN] at hn; exact Option.some.inj hn
    rw [List.drop_eq_getElem_cons hkN, hnk]
    have g0 := sg_head_step ce c h15 (by omega)
    simp only [show ¬ input.arity ≤ acc.length by omega, ↓reduceIte] at g0
    have hbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop := by
      rw [hregs .rbp (by simp)]; exact hA.rbp
    have hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
      rw [hregs .r14 (by simp)]; exact hA.r14
    have hsl : c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * acc.length)) =
        slotWord (digVal 0 a) := by
      rw [htodo _ (Nat.le_refl _) hk5, hslots _ hk5, List.getElem?_eq_getElem hkN, hnk]; rfl
    have g1 := sg_slot_step ce c hk5 h15 hbp hsl
    have hD : D.ctx = D.region + 64 := rfl
    by_cases hsmall : digVal 0 a < 2 ^ 63
    · have hsw : slotWord (digVal 0 a) = UInt64.ofNat (2 * digVal 0 a + 1) := by
        simp only [slotWord, hsmall, ↓reduceIte]
      have hne : slotWord (digVal 0 a) ≠ 0 := by
        rw [hsw]; intro h; have := congrArg UInt64.toNat h
        rw [toNat_small (by omega), show (0 : Word).toNat = 0 from rfl] at this; omega
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at g1
      have g2 := sg_next_step ce (c.setReg .rax (slotWord (digVal 0 a))) (k := acc.length)
        (by rw [rd_set_ne c _ (by decide)]; exact h15)
      have hpna : Rt.placeNatArg D.ctx m (digVal 0 a) =
          some (UInt64.ofNat (2 * digVal 0 a + 1), m) := by
        simp only [Rt.placeNatArg, Rt.natWord,
          show digVal 0 a < Rt.natLimit from hsmall, ↓reduceIte]
      have hih := ih
        ((c.setReg .rax (slotWord (digVal 0 a))).setReg .r15 (UInt64.ofNat (acc.length + 1))) m
        (acc ++ [UInt64.ofNat (2 * digVal 0 a + 1)]) (by simp; omega)
        (by simp [rd_set]) (by simp [rd_set, h9]) (by simp [rd_set, h8]) (by simp [rd_set]; omega)
        (by simp [rd_set]; omega) hlimw
        (fun r hr => by
          have hne' : r ≠ .r15 ∧ r ≠ .rax := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [rd_set_ne _ _ hne'.1, rd_set_ne _ _ hne'.2]; exact hregs r hr)
        (fun y hy => hagree y hy) hoff
        (fun j hj => by
          simp only [List.length_append, List.length_singleton] at hj
          show c.memory.read64 _ = _
          by_cases hjk : j < acc.length
          · rw [List.getElem_append_left hjk]; exact hdone j hjk
          · have hje : j = acc.length := by omega
            subst hje; rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]; rw [hsl, hsw])
        (fun j hj hj5 => by
          simp only [List.length_append, List.length_singleton] at hj
          exact htodo j (by omega) hj5)
      simp only [List.length_append, List.length_singleton] at hih
      simp only [Rt.placeNatArgs, hpna]
      rcases hr : Rt.placeNatArgs D.ctx m (List.drop (acc.length + 1) ns) with _ | ⟨ws, m'⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hfr⟩ := hih
        exact ⟨c', g0.trans (g1.trans (g2.trans g')), hfr⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hr', hsl', hag', hoff'⟩ := hih
        refine ⟨c', g0.trans (g1.trans (g2.trans g')), hr', fun k hk => ?_, hag', hoff'⟩
        rw [hsl' k hk, List.append_assoc]; rfl
    · have hsw : slotWord (digVal 0 a) = 0 := by simp only [slotWord, hsmall, ↓reduceIte]
      simp only [hsw, ne_eq, not_true_eq_false, ↓reduceIte] at g1
      obtain ⟨argc, -, -, hcase, -, hargsB, hwords, hbytesA⟩ := habNH
      have hargc : argc = args.length + 1 := by
        rcases hcase with ⟨-, h⟩ | h
        · rw [h] at ha; simp at ha
        · exact h
      obtain ⟨-, hbA, hnulA⟩ := hargsB _ a ha
      have hcore : ∀ y, ¬ SlotByte input.layout y → OffRegion input.layout y →
          c.memory.bytes y = core.memory.bytes y :=
        fun y h1 h2 => (hagree y h1).trans (hoff y h2)
      have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
      have hbumpA : Rt.Rc.Procs.bumpAddress D.ctx =
          UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24 := by
        rw [hD, bumpAddress_ctx, hDr]
      have hbt : ∀ j < 8, (Rt.Rc.Procs.bumpAddress D.ctx + UInt64.ofNat j).toNat =
          input.layout.regionStart + 24 + j := fun j hj => by
        rw [hbumpA, UInt64.add_assoc, ← UInt64.ofNat_add,
          toNat_add_small _ _ (by rw [toNat_small hR0]; omega), toNat_small hR0]; omega
      have hspEq : sp0 + 8 + UInt64.ofNat (8 + 8 * acc.length) =
          sp0 + UInt64.ofNat (8 * (acc.length + 2)) := by
        rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
        exact congrArg (sp0 + UInt64.ofNat ·) (by omega)
      have hcell := sg_cell_run ce (c.setReg .rax 0) (m := m) (ctx := D.ctx) (w := c.readReg .r8)
        (A := sp0 + 8)
        (p := core.memory.read64 (sp0 + UInt64.ofNat (8 * (acc.length + 2))))
        (lim := lim) (i := acc.length) (ds := a) (S := SlotByte input.layout)
        (by omega) (by unfold regionEnd; omega) hhi (by omega) hk5
        (fun i hi => by
          have hi' : i < ce.bytes.size := hi
          show c.memory.bytes _ = _
          rw [hcore _ (not_slot ce (.inl (by rw [toNat_small (by omega)]; omega)))
            (.inl (by rw [toNat_small (by omega)]; omega))]
          exact hA.file i hi)
        (by rw [rd_set_ne c _ (by decide)])
        (by rw [rd_set_ne c _ (by decide)]; exact h9)
        (by rw [rd_set_ne c _ (by decide), hregs .r12 (by simp)]; exact hA.r12)
        (by rw [rd_set_ne c _ (by decide)]; exact h15)
        (by rw [rd_set_ne c _ (by decide)]; exact hbp)
        (by rw [rd_set_ne c _ (by decide)]; exact hr14)
        (by
          show c.memory.read64 _ = core.memory.read64 _
          rw [hspEq]; apply Cells.read64_same; intro o ho
          have hap := hwords (acc.length + 2) (by omega) o ho
          rw [UInt64.add_assoc, ← UInt64.ofNat_add]
          have hf := apart_off ce hap.1
          exact hcore _ hf.1 hf.2.1)
        (fun o ho => by
          rw [hspEq, UInt64.add_assoc, ← UInt64.ofNat_add]
          exact (hwords (acc.length + 2) (by omega) o ho).2.2)
        hdig (by omega)
        (fun j hj => by
          show c.memory.bytes _ = _
          have hf := apart_off ce (hbytesA _ a ha j (Nat.le_of_lt hj)).1
          rw [hcore _ hf.1 hf.2.1, hbA j hj, getElem!_pos a j hj])
        (by
          show c.memory.bytes _ = _
          have hf := apart_off ce (hbytesA _ a ha a.length (Nat.le_refl _)).1
          rw [hcore _ hf.1 hf.2.1]; exact hnulA)
        (fun j hj => by
          rcases (apart_off ce (hbytesA _ a ha j hj).1).2.2 with h | h
          · exact .inl (by omega)
          · exact .inr (by omega))
        (fun j hj => (hbytesA _ a ha j hj).2.2)
        (fun y hy => hagree y hy)
        (by rw [hbumpA]; exact h8.symm)
        (by rw [hD, limitAddress_ctx, hDr]; exact hlimw)
        (by rw [hbumpA, rd_set_ne c _ (by decide), hr14])
        (by rw [rd_set_ne c _ (by decide), hr14, toNat_small hR0]; omega)
        (fun y hy => .inl (by have := slot_range ce hy; omega))
        (fun j hj => not_slot ce (.inr (by rw [hbt j hj]; omega)))
        (fun j hj => ⟨acc.length, hk5, j, hj,
          by rw [rd_set_ne c _ (by decide), hbp, ← UInt64.ofNat_add]⟩)
      have hpna : Rt.placeNatArg D.ctx m (digVal 0 a) = Rt.placeLeaf D.ctx m (digVal 0 a) := by
        simp only [Rt.placeNatArg, Rt.natWord,
          show ¬ digVal 0 a < Rt.natLimit from hsmall, ↓reduceIte]
      simp only [Rt.placeNatArgs, hpna]
      rcases hpl : Rt.placeLeaf D.ctx m (digVal 0 a) with _ | ⟨w', m'⟩
      · simp only [hpl] at hcell ⊢
        obtain ⟨c', g', hfr⟩ := hcell
        refine ⟨c', g0.trans (g1.trans g'), fun y hy hs => ?_⟩
        rw [hfr y (by unfold OffRegion at hy; omega)]; exact hcore y hs hy
      simp only [hpl] at hcell
      obtain ⟨c2, g2, hw', hag2, hsl2, hS2, hr82, hlo2, hhi2, hfrm, hk2⟩ := hcell
      subst hw'
      rw [rd_set_ne c _ (by decide), hbp, ← UInt64.ofNat_add] at hsl2 hS2
      have hr15 : c2.readReg .r15 = UInt64.ofNat acc.length := by
        rw [hk2 _ (by decide), rd_set_ne c _ (by decide)]; exact h15
      have g3 := sg_next_step ce c2 hr15
      have hkeep : ∀ j, j < 5 → j ≠ acc.length →
          c2.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) =
            c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) := fun j hj5 hjk =>
        Cells.read64_same (fun o ho => hS2 _ ⟨j, hj5, o, ho, rfl⟩
          (fun o' ho' e => slot_ne ce hj5 hk5 ho ho' hjk e))
      have hih := ih (c2.setReg .r15 (UInt64.ofNat (acc.length + 1))) m' (acc ++ [c.readReg .r8])
        (by simp; omega) (by simp [rd_set])
        (by rw [rd_set_ne _ _ (by decide), hk2 _ (by decide), rd_set_ne c _ (by decide)]; exact h9)
        (by rw [rd_set_ne _ _ (by decide), hr82, hbumpA]; rfl)
        (by rw [rd_set_ne _ _ (by decide)]; omega)
        (by rw [rd_set_ne _ _ (by decide)]; exact hhi2)
        (by
          rw [← hlimw]; apply Cells.read64_same; intro o ho
          have ht : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32 +
              UInt64.ofNat o).toNat = input.layout.regionStart + 32 + o := by
            rw [UInt64.add_assoc, ← UInt64.ofNat_add,
              toNat_add_small _ _ (by rw [toNat_small hR0]; omega), toNat_small hR0]; omega
          apply hfrm _ (.inl (by rw [ht]; omega))
          intro j hj e; have := congrArg UInt64.toNat e; rw [ht, hbt j hj] at this; omega)
        (fun r hr => by
          have hne' : r ≠ .r15 ∧ r ∉ rCell ∧ r ≠ .rax := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [rd_set_ne _ _ hne'.1, hk2 r hne'.2.1, rd_set_ne c _ hne'.2.2]; exact hregs r hr)
        (fun y hy => hag2 y hy)
        (fun y hy => by
          rw [hfrm y (by unfold OffRegion at hy; omega) (fun j hj e => by
            have := congrArg UInt64.toNat e; rw [hbt j hj] at this
            unfold OffRegion at hy; omega)]
          exact hoff y hy)
        (fun j hj => by
          simp only [List.length_append, List.length_singleton] at hj
          show c2.memory.read64 _ = _
          by_cases hjk : j < acc.length
          · rw [List.getElem_append_left hjk, hkeep j (by omega) (by omega)]; exact hdone j hjk
          · have hje : j = acc.length := by omega
            subst hje; rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]; exact hsl2)
        (fun j hj hj5 => by
          simp only [List.length_append, List.length_singleton] at hj
          show c2.memory.read64 _ = _
          rw [hkeep j hj5 (by omega)]; exact htodo j (by omega) hj5)
      simp only [List.length_append, List.length_singleton] at hih
      rcases hr : Rt.placeNatArgs D.ctx m' (List.drop (acc.length + 1) ns) with _ | ⟨ws, m''⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hfr⟩ := hih
        exact ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hfr⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hr', hsl', hag', hoff'⟩ := hih
        refine ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hr', fun k hk => ?_, hag', hoff'⟩
        rw [hsl' k hk, List.append_assoc]; rfl

theorem sg_checks_run (c : Core) {b l : Word}
    (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hb : c.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24) = b)
    (hl : c.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32) = l) :
    (¬ (b.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ b.toNat ∧ b.toNat ≤ l.toNat ∧
        l.toNat ≤ input.layout.regionStart + input.layout.region) →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 50 0) c'
        ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
    (b.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ b.toNat ∧ b.toNat ≤ l.toNat ∧
        l.toNat ≤ input.layout.regionStart + input.layout.region →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 50 0) c'
        ((cellsAt ce).addr 55 0) ∧ c'.memory = c.memory ∧
        c'.readReg .r8 = b ∧ c'.readReg .r9 = l ∧ c'.readReg .r15 = UInt64.ofNat 0 ∧
        ∀ r, r ∉ [GPR.rax, .r8, .r9, .r15] → c'.readReg r = c.readReg r) := by
  have h64 := c_origin_ge64 ce
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := lay ce
  have hRlen : 4096 ≤ input.layout.region := (cellsExeAt ce).numbers.2.2.2.2.2.2.2.2.1
  have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
  have hb50 := cells_lt ce (b := 50)
  have k50 := (congrArg (fun p => blockAt p 50) (cellsAt_prog ce)).trans
    (CBk.block_place0 (cellsSpec ce))
  have h24 : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24).toNat =
      input.layout.regionStart + 24 := by
    rw [toNat_add_small _ _ (by rw [toNat_small hR0]; omega), toNat_small hR0]
  have h32 : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32).toNat =
      input.layout.regionStart + 32 := by
    rw [toNat_add_small _ _ (by rw [toNat_small hR0]; omega), toNat_small hR0]
  obtain ⟨d1, s1, a1, k1, m1⟩ := sgSetStep ce
    (sg_load64 h64 hb50 (j := 0) (r := .r8) (a := SB.at_ .r14 24) (v := b)
      (by rw [k50]; rfl) c (by rw [eval_atd c .r14 (by decide), hr14]; exact hb)
      (fun o ho => by
        rw [eval_atd c .r14 (by decide), hr14]
        exact c_regWord_notHeader ce (by rw [h24]; omega)
          (by rw [h24]; unfold regionEnd; omega) ho))
  obtain ⟨d2, s2, a2, k2, m2⟩ := sgSetStep ce
    (sg_load64 h64 hb50 (j := 1) (r := .r9) (a := SB.at_ .r14 32) (v := l)
      (by rw [k50]; rfl) d1
      (by rw [eval_atd d1 .r14 (by decide), k1 _ (by decide), hr14, m1]; exact hl)
      (fun o ho => by
        rw [eval_atd d1 .r14 (by decide), k1 _ (by decide), hr14]
        exact c_regWord_notHeader ce (by rw [h32]; omega)
          (by rw [h32]; unfold regionEnd; omega) ho))
  obtain ⟨d3, s3, a3, k3, m3⟩ := sgSetStep ce
    (sg_movR h64 hb50 (j := 2) (d := .rax) (s := .r8) (by rw [k50]; rfl) d2)
  rw [k2 _ (by decide), a1] at a3
  obtain ⟨d4, s4, a4, k4, m4⟩ := sgSetStep ce
    (sg_alu h64 hb50 (j := 3) (op := .and) (r := .rax) (src := .imm (UInt32.ofNat 7))
      (by rw [k50]; rfl) d3)
  simp only [AluOp.eval, AluSource.eval, a3, sx_small (show 7 < 2 ^ 31 by decide)] at a4
  have hand : (b &&& UInt64.ofNat 7).toNat = b.toNat % 8 := by
    rw [UInt64.toNat_and, toNat_small (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  have r8_4 : d4.readReg .r8 = b := by rw [k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), a1]
  have r9_4 : d4.readReg .r9 = l := by rw [k4 _ (by decide), k3 _ (by decide), a2]
  have r14_4 : d4.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
    rw [k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), hr14]
  have mem4 : d4.memory = c.memory := by rw [m4, m3, m2, m1]
  have g5 := sg_cmpI' h64 (segs := cSegs input) hb50 (j := 4) (by rw [k50]; rfl) (by rw [k50]) d4
    (b.toNat % 8 ≠ 0)
    (by
      rw [Cells.holds_ne, sx_small (by decide), a4, bne, beq_ofNat _ (by decide), hand]
      exact decide_not.symm)
    (by decide) (by decide)
  have g4 := s1.trans (s2.trans (s3.trans (s4.trans g5)))
  by_cases h1 : b.toNat % 8 ≠ 0
  · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte] at g4
    exact ⟨fun _ => ⟨d4, g4, mem4⟩, fun h => absurd h.1 h1⟩
  simp only [h1, ↓reduceIte] at g4
  have hb51 := cells_lt ce (b := 51)
  have k51 := (congrArg (fun p => blockAt p 51) (cellsAt_prog ce)).trans
    (CBk.block_place1 (cellsSpec ce))
  obtain ⟨d5, s5, a5, k5, m5⟩ := sgSetStep ce
    (sg_lea h64 hb51 (j := 0) (r := .rax) (a := SB.at_ .r14 640) (by rw [k51]; rfl) d4)
  rw [eval_atd d4 .r14 (by decide), r14_4, ← UInt64.ofNat_add] at a5
  have g6 := sg_cmpR' h64 (segs := cSegs input) hb51 (j := 1) (by rw [k51]; rfl) (by rw [k51]) d5
    (b.toNat < input.layout.regionStart + 640)
    (by rw [holds_unsignedLt, a5, k5 .r8 (by decide), r8_4, toNat_small (by omega)])
    (by decide) (by decide)
  have g5' := g4.trans (s5.trans g6)
  by_cases h2 : b.toNat < input.layout.regionStart + 640
  · simp only [h2, ↓reduceIte] at g5'
    exact ⟨fun _ => ⟨d5, g5', by rw [m5, mem4]⟩, fun h => absurd h.2.1 (by omega)⟩
  simp only [h2, ↓reduceIte] at g5'
  have hb52 := cells_lt ce (b := 52)
  have k52 := (congrArg (fun p => blockAt p 52) (cellsAt_prog ce)).trans
    (CBk.block_place2 (cellsSpec ce))
  have g7 := sg_cmpR' h64 (segs := cSegs input) hb52 (j := 0) (by rw [k52]; rfl) (by rw [k52]) d5
    (l.toNat < b.toNat)
    (by rw [holds_unsignedGt, k5 .r8 (by decide), k5 .r9 (by decide), r8_4, r9_4])
    (by decide) (by decide)
  have g6' := g5'.trans g7
  by_cases h3 : l.toNat < b.toNat
  · simp only [h3, ↓reduceIte] at g6'
    exact ⟨fun _ => ⟨d5, g6', by rw [m5, mem4]⟩, fun h => absurd h.2.2.1 (by omega)⟩
  simp only [h3, ↓reduceIte] at g6'
  have hb53 := cells_lt ce (b := 53)
  have k53 := (congrArg (fun p => blockAt p 53) (cellsAt_prog ce)).trans
    (CBk.block_place3 (cellsSpec ce))
  obtain ⟨d6, s6, a6, k6, m6⟩ := sgSetStep ce
    (sg_movI h64 hb53 (j := 0) (r := .rax) (v := input.layout.regionStart + input.layout.region)
      (by rw [k53]; rfl) d5)
  have g8 := sg_cmpR' h64 (segs := cSegs input) hb53 (j := 1) (by rw [k53]; rfl) (by rw [k53]) d6
    (input.layout.regionStart + input.layout.region < l.toNat)
    (by rw [holds_unsignedGt, a6, k6 .r9 (by decide), k5 .r9 (by decide), r9_4,
      toNat_small (by omega)])
    (by decide) (by decide)
  have g7' := g6'.trans (s6.trans g8)
  by_cases h4 : input.layout.regionStart + input.layout.region < l.toNat
  · simp only [h4, ↓reduceIte] at g7'
    exact ⟨fun _ => ⟨d6, g7', by rw [m6, m5, mem4]⟩, fun h => absurd h.2.2.2 (by omega)⟩
  simp only [h4, ↓reduceIte] at g7'
  have hb54 := cells_lt ce (b := 54)
  have k54 := (congrArg (fun p => blockAt p 54) (cellsAt_prog ce)).trans
    (CBk.block_placeInit (cellsSpec ce))
  obtain ⟨d7, s7, a7, k7, m7⟩ := sgSetStep ce
    (sg_movI h64 hb54 (j := 0) (r := .r15) (v := 0) (by rw [k54]; rfl) d6)
  have g9 := sg_jmp h64 (segs := cSegs input) hb54 (by rw [k54]) (by rw [k54]) d7 (by decide)
  refine ⟨fun h => absurd ⟨by omega, by omega, by omega, by omega⟩ h, fun _ =>
    ⟨d7, g7'.trans (s7.trans g9), by rw [m7, m6, m5, mem4], ?_, ?_, a7, fun r hr => ?_⟩⟩
  · rw [k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), r8_4]
  · rw [k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), r9_4]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    rw [k7 r hr.2.2.2, k6 r hr.1, k5 r hr.1, k4 r hr.1, k3 r hr.1, k2 r hr.2.2.1, k1 r hr.2.1]

/-- Safe simulation of placement (`place0` to `B.message .heap` or `B.callRoot`). -/
theorem c_safe_place_run {D : Driver}
    (hDr : D.region = UInt64.ofNat input.layout.regionStart)
    (hDs : D.size = UInt64.ofNat input.layout.region)
    {sp0 : Word} {args : List (List Nat)} {ns : List Nat}
    (hp : Plain.parseArgsListBig args = .ok ns) (hlen : args.length = input.arity)
    {core : Core} {fl : ByteEval.Flags}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core)
    (habNH : ArgBlock core.memory sp0 args
      (fun a => OutsideSegments (cSegs input) a ∧ CanonicalUser a ∧ ¬ HeaderAddr a)) :
    match X86.placeArgs D core.memory.bytes ns with
    | none => ∃ (n : Nat) (core' : Core) (fl' : ByteEval.Flags),
        SafeByteRun ce.bytes (cSegs input) n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW (cSegs input)),
            (cellsAt ce).addr (X86.Exe.B.message .heap) 0, fl'⟩ ∧
        FileIn (cellsAt ce) core'.memory ∧
        ∀ a, D.inRegion a = false → ¬ SlotByte input.layout a →
          core'.memory.bytes a = core.memory.bytes a
    | some (ws, m) => ∃ (n : Nat) (core' : Core) (fl' : ByteEval.Flags),
        SafeByteRun ce.bytes (cSegs input) n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩
          ⟨core'.withPerms noHeaderR (inSegsW (cSegs input)),
            (cellsAt ce).addr X86.Exe.B.callRoot 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r13 = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r14 = UInt64.ofNat input.layout.regionStart ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        (∀ k < 5, core'.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) =
          ws.getD k 0) ∧
        FileIn (cellsAt ce) core'.memory ∧
        (∀ a, ¬ SlotByte input.layout a → core'.memory.bytes a = m.bytes a) ∧
        ∀ a, D.inRegion a = false → m.bytes a = core.memory.bytes a := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := lay ce
  have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
  have hZ : input.layout.region < 2 ^ 64 := by omega
  obtain ⟨hlenN', hpa⟩ := parse_list args ns hp
  have hlenN : ns.length = input.arity := by omega
  have hr14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart := hA.r14
  have e50 : (cellsAt ce).addr B.place0 0 = (cellsAt ce).addr 50 0 := rfl
  rw [heap_eq, e50]
  have hm0 : ∀ a, (⟨core.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 a =
      core.memory.read64 a := fun a => Cells.read64_same (fun _ _ => rfl)
  have hpe : X86.placeArgs D core.memory.bytes ns =
      if (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat % 8 =
            0 ∧
          input.layout.regionStart + 640 ≤
            (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ∧
          (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ≤
            (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ∧
          (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ≤
            input.layout.regionStart + input.layout.region then
        Rt.placeNatArgs D.ctx ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ ns else none := by
    unfold X86.placeArgs
    simp only [hm0, hDr, hDs, toNat_small hR0, toNat_small hZ]; rfl
  rw [hpe]
  have hc := sg_checks_run ce core hr14 rfl rfl
  have hfile : ∀ c' : Core, (∀ y, OffRegion input.layout y → ¬ SlotByte input.layout y →
      c'.memory.bytes y = core.memory.bytes y) →
      FileIn (cellsAt ce) c'.memory := fun c' h i hi => by
    have hi' : i < ce.bytes.size := hi
    rw [h _ (.inl (by rw [toNat_small (by omega)]; omega))
      (not_slot ce (.inl (by rw [toNat_small (by omega)]; omega)))]
    exact hA.file i hi
  rcases (Classical.em ((core.memory.read64 (UInt64.ofNat input.layout.regionStart +
        UInt64.ofNat 24)).toNat % 8 = 0 ∧
      input.layout.regionStart + 640 ≤
        (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ∧
      (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ≤
        (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ∧
      (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ≤
        input.layout.regionStart + input.layout.region)).symm with hP | hP
  · simp only [hP, ↓reduceIte]
    obtain ⟨c', g', hm'⟩ := hc.1 hP
    obtain ⟨n, fl', hrun⟩ := g' fl
    exact ⟨n, c', fl', hrun, hfile c' (fun y _ _ => by rw [hm']), fun a _ _ => by rw [hm']⟩
  simp only [hP, and_self, ↓reduceIte]
  obtain ⟨c55, g55, hm55, h8, h9, h15, hk55⟩ := hc.2 hP
  have hloop := sg_place_loop ce hDr hA habNH hlen hlenN hpa
    (lim := (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat)
    (by omega) input.arity c55 ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ []
    (by simp) (by rw [h15]; rfl) (by rw [h9, UInt64.ofNat_toNat]) (by rw [h8, hm0])
    (by rw [h8]; omega) (by rw [h8]; omega) (by rw [hm0, UInt64.ofNat_toNat])
    (fun r hr => hk55 r (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
    (fun y _ => by rw [hm55]) (fun y _ => rfl) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ _ => by rw [hm55])
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hloop
  rcases hr : Rt.placeNatArgs D.ctx ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ ns with
    _ | ⟨ws, m'⟩
  · simp only [hr] at hloop ⊢
    obtain ⟨c', g', hfr⟩ := hloop
    obtain ⟨n, fl', hrun⟩ := (g55.trans g') fl
    exact ⟨n, c', fl', hrun, hfile c' hfr,
      fun a ha hs => hfr a (off_of_inRegion ce hDr hDs ha) hs⟩
  · simp only [hr] at hloop ⊢
    obtain ⟨c', g', hr', hsl', hag', hoff'⟩ := hloop
    obtain ⟨n, fl', hrun⟩ := (g55.trans g') fl
    exact ⟨n, c', fl', hrun, (hr' .rbp (by simp)).trans hA.rbp, (hr' .r13 (by simp)).trans hA.r13,
      (hr' .r14 (by simp)).trans hA.r14, (hr' .rsp (by simp)).trans hA.rsp, hsl',
      hfile c' (fun y hy hs => (hag' y hs).trans (hoff' y hy)), hag',
      fun a ha => hoff' a (off_of_inRegion ce hDr hDs ha)⟩

end SafePlace

end IxCC.Exe.Cells
