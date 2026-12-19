import IxCC.Exe.Cells.SafeGoes
import IxCC.X86.Exe.Cells.Proof.Place

/-! # Safe Simulation of Placement Numeral Parsing (`IxCC.Exe.Cells.SafePlaceParse`)

Safe-run (`SafeGoes (cellsAt ce) (cSegs input)`) versions of the decimal chunk loop and
in-place multiply-add limb accumulation (`PlaceParse.lean`, blocks 59–70, plus `accum_low`
from `PlaceCell.lean`), reusing all pure arithmetic and limb lemmas from `PlaceParse`/`Place`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Cells
open IxCC.X86.Exe.Plain (mulAddLimbs mulAddLimbs_spec)
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert
open IxCC.Rt (limbsToNatList)
open SB CB

section SafePlaceParse
variable {input : X86.Exe.Input} (ce : Cells.Certified input)

theorem c_regionEnd_le (ce : Cells.Certified input) :
    regionEnd input.layout ≤ 2 ^ 47 := by
  have hL := cellsLayout_numbers ce
  unfold regionEnd; omega

private theorem c_region_inSegs {a : Word}
    (h1 : input.layout.regionStart ≤ a.toNat) (h2 : a.toNat < regionEnd input.layout) :
    ¬ OutsideSegments (cSegs input) a :=
  c_region_inRegion h1 h2

include ce in
private theorem c_limb_notHeader {w : Word} {i o : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * (i + 1) ≤ regionEnd input.layout) (ho : o < 8) :
    ¬ HeaderAddr (limbAddr w i + UInt64.ofNat o) := by
  have hL := cellsLayout_numbers ce
  have hd : dataBase = 268435456 := rfl
  have hE := c_regionEnd_le ce
  have hlt : w.toNat + 24 + 8 * i < 2 ^ 64 := by omega
  apply c_notHeader_of_ge_dataBase
  rw [toNat_add_small _ _ (by rw [limbAddr_toNat hlt]; omega), limbAddr_toNat hlt]
  omega

include ce in
private theorem c_limb_inSegs {w : Word} {i o : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * (i + 1) ≤ regionEnd input.layout) (ho : o < 8) :
    ¬ OutsideSegments (cSegs input) (limbAddr w i + UInt64.ofNat o) := by
  have hE := c_regionEnd_le ce
  have hlt : w.toNat + 24 + 8 * i < 2 ^ 64 := by omega
  apply c_region_inSegs
  · rw [toNat_add_small _ _ (by rw [limbAddr_toNat hlt]; omega), limbAddr_toNat hlt]; omega
  · rw [toNat_add_small _ _ (by rw [limbAddr_toNat hlt]; omega), limbAddr_toNat hlt]; omega

theorem sg_chunk_digit (c : Core) {x acc p d : Nat} (hx : 48 ≤ x) (hx' : x < 2 ^ 64)
    (hax : c.readReg .rax = UInt64.ofNat x) (hcx : c.readReg .rcx = UInt64.ofNat acc)
    (hdi : c.readReg .rdi = UInt64.ofNat p) (hbx : c.readReg .rbx = UInt64.ofNat d) (hd : d < 19) :
    ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 61 0) c'
        ((cellsAt ce).addr (if d + 1 = 19 then 62 else 60) 0) ∧
      c'.memory = c.memory ∧ c'.readReg .rcx = UInt64.ofNat (acc * 10 + (x - 48)) ∧
      c'.readReg .rdi = UInt64.ofNat (p * 10) ∧ c'.readReg .rbx = UInt64.ofNat (d + 1) ∧
      c'.readReg .rsi = c.readReg .rsi + 1 ∧ ∀ r, r ∉ rChunk → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 61)
  have k := (congrArg (fun p => blockAt p 61) (cellsAt_prog ce)).trans
    (CBk.block_chunkDigit (cellsSpec ce))
  refine ⟨_,
    (sg_alu h64 hb (j := 0) (op := .sub) (r := .rax) (src := .imm (UInt32.ofNat 48))
      (by rw [k]; rfl) c).trans
    ((sg_lea h64 hb (j := 1) (r := .rcx) (a := CB.atIdx .rcx 0 .rcx .four)
      (by rw [k]; rfl) _).trans
    ((sg_alu h64 hb (j := 2) (op := .add) (r := .rcx) (src := .reg .rcx)
      (by rw [k]; rfl) _).trans
    ((sg_alu h64 hb (j := 3) (op := .add) (r := .rcx) (src := .reg .rax)
      (by rw [k]; rfl) _).trans
    ((sg_lea h64 hb (j := 4) (r := .rdi) (a := CB.atIdx .rdi 0 .rdi .four)
      (by rw [k]; rfl) _).trans
    ((sg_alu h64 hb (j := 5) (op := .add) (r := .rdi) (src := .reg .rdi)
      (by rw [k]; rfl) _).trans
    ((sg_alu h64 hb (j := 6) (op := .add) (r := .rsi) (src := .imm (UInt32.ofNat 1))
      (by rw [k]; rfl) _).trans
    ((sg_alu h64 hb (j := 7) (op := .add) (r := .rbx) (src := .imm (UInt32.ofNat 1))
      (by rw [k]; rfl) _).trans
    (sg_cmpI' h64 hb (j := 8) (by rw [k]; rfl) (by rw [k]) _ (d + 1 = 19) ?_
      (by decide) (by decide))))))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Cells.holds_eq, sx_small (by decide), beq_ofNat _ (by decide)]
    simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hbx, sx1]
    rw [← UInt64.ofNat_add, toNat_small (by omega)]
  · rfl
  · simp only [rd_set, eval_x4, IndexReg.gpr, reduceCtorEq, ↓reduceIte, AluOp.eval,
      AluSource.eval, hcx, hax, sx48, sx_small (v := 0) (by decide)]
    rw [ofNat_sub hx hx', show (4 : Word) = UInt64.ofNat 4 from rfl]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    exact congrArg UInt64.ofNat (by omega)
  · simp only [rd_set, eval_x4, IndexReg.gpr, reduceCtorEq, ↓reduceIte, AluOp.eval,
      AluSource.eval, hdi, sx_small (v := 0) (by decide)]
    rw [show (4 : Word) = UInt64.ofNat 4 from rfl]
    simp only [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    exact congrArg UInt64.ofNat (by omega)
  · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, hbx, sx1]
    rw [← UInt64.ofNat_add]
  · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, sx1]; rfl
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr
    simp [rd_set, h1, h2, h3, h4, h5]

theorem sg_chunk_loop : ∀ (xs : List Nat) (c : Core) (d acc : Nat), d < 19 → Digits xs →
    (∀ j (hj : j < xs.length),
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat xs[j]) →
    (19 - d ≤ xs.length ∨ c.memory.bytes (c.readReg .rsi + UInt64.ofNat xs.length) = 0) →
    (∀ j ≤ xs.length, ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat j)) →
    c.readReg .rbx = UInt64.ofNat d → c.readReg .rcx = UInt64.ofNat acc →
    c.readReg .rdi = UInt64.ofNat (10 ^ d) →
    ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 60 0) c'
        ((cellsAt ce).addr 62 0) ∧ c'.memory = c.memory ∧
      c'.readReg .rbx = UInt64.ofNat (d + min (19 - d) xs.length) ∧
      c'.readReg .rcx = UInt64.ofNat (digVal acc (xs.take (19 - d))) ∧
      c'.readReg .rdi = UInt64.ofNat (10 ^ (d + min (19 - d) xs.length)) ∧
      c'.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min (19 - d) xs.length) ∧
      ∀ r, r ∉ rChunk → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 60)
  have k := (congrArg (fun p => blockAt p 60) (cellsAt_prog ce)).trans
    (CBk.block_chunkLoop (cellsSpec ce))
  intro xs
  induction xs with
  | nil =>
    intro c d acc hd _ _ hnul hnh hbx hcx hdi
    have hz : c.memory.bytes (c.readReg .rsi) = 0 := by
      rcases hnul with h | h
      · simp at h; omega
      · simpa [show UInt64.ofNat 0 = 0 from rfl] using h
    refine ⟨_,
      (sg_load8 h64 hb (j := 0) (r := .rax) (a := SB.at_ .rsi) (v := 0) (by rw [k]; rfl) c
        (by rw [eval_at0, hz]; rfl)
        (by rw [eval_at0]; simpa using hnh 0 (Nat.zero_le _))).trans
      (sg_cmpI' h64 hb (j := 1) (by rw [k]; rfl) (by rw [k]) _ True ?_ (by decide) (by decide)),
      rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Cells.holds_eq, sx_small (by decide)]; simp [rd_set]
    · simp [rd_set, hbx]
    · simp only [rd_set, reduceCtorEq, ↓reduceIte, hcx, List.take_nil]; rfl
    · simp [rd_set, hdi]
    · simp [rd_set, show UInt64.ofNat 0 = 0 from rfl]
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      simp [rd_set, hr.1]
  | cons x xs ih =>
    intro c d acc hd hdig hbytes hnul hnh hbx hcx hdi
    have hx := hdig x (by simp)
    have hx0 : c.memory.bytes (c.readReg .rsi) = UInt8.ofNat x := by
      have := hbytes 0 (by simp)
      simpa [show UInt64.ofNat 0 = 0 from rfl] using this
    have hxn : (UInt8.ofNat x).toNat = x :=
      UInt8.toNat_ofNat_of_lt' (by show x < 256; omega)
    obtain ⟨c1, g1, h1mem, h1ax, h1k⟩ : ∃ c1,
        SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 60 0) c1 ((cellsAt ce).addr 61 0) ∧
        c1.memory = c.memory ∧ c1.readReg .rax = UInt64.ofNat x ∧
        ∀ r, r ≠ .rax → c1.readReg r = c.readReg r := by
      refine ⟨_,
        (sg_load8 h64 hb (j := 0) (r := .rax) (a := SB.at_ .rsi) (v := x) (by rw [k]; rfl) c
          (by rw [eval_at0, hx0, hxn])
          (by rw [eval_at0]; simpa using hnh 0 (Nat.zero_le _))).trans
        (sg_cmpI' h64 hb (j := 1) (by rw [k]; rfl) (by rw [k]) _ False ?_ (by decide) (by decide)),
        rfl, by simp [rd_set], fun r hr => by simp [rd_set, hr]⟩
      rw [Cells.holds_eq, sx_small (by decide)]
      simp only [rd_set, ↓reduceIte]
      rw [beq_ofNat _ (by decide), toNat_small (show x < 2 ^ 64 by omega)]
      simp only [decide_eq_decide, iff_false]; omega
    obtain ⟨c2, g2, h2mem, h2cx, h2di, h2bx, h2si, h2k⟩ :=
      sg_chunk_digit ce c1 hx.1 (by omega) h1ax
        (by rw [h1k _ (by decide), hcx]) (by rw [h1k _ (by decide), hdi])
        (by rw [h1k _ (by decide), hbx]) hd
    have h2si' : c2.readReg .rsi = c.readReg .rsi + 1 := by rw [h2si, h1k _ (by decide)]
    have h2k' : ∀ r, r ∉ rChunk → c2.readReg r = c.readReg r := fun r hr =>
      (h2k r hr).trans (h1k r (fun e => hr (by rw [e]; simp)))
    have htake : (x :: xs).take (19 - d) = x :: xs.take (19 - (d + 1)) := by
      rw [show 19 - d = (19 - (d + 1)) + 1 by omega, List.take_succ_cons]
    by_cases hlast : d + 1 = 19
    · simp only [hlast, ↓reduceIte] at g2
      refine ⟨c2, g1.trans g2, h2mem.trans h1mem, ?_, ?_, ?_, ?_, h2k'⟩
      · rw [h2bx]; exact congrArg UInt64.ofNat (by simp only [List.length_cons]; omega)
      · rw [h2cx, htake, show 19 - (d + 1) = 0 by omega, List.take_zero]; rfl
      · rw [h2di, ← Nat.pow_succ]
        exact congrArg (fun n => UInt64.ofNat (10 ^ n)) (by simp only [List.length_cons]; omega)
      · rw [h2si', show min (19 - d) (x :: xs).length = 1 by simp only [List.length_cons]; omega]
        rfl
    · simp only [hlast, ↓reduceIte] at g2
      have hmem2 : c2.memory = c.memory := h2mem.trans h1mem
      obtain ⟨c', g', hm', hbx', hcx', hdi', hsi', hk'⟩ :=
        ih c2 (d + 1) (acc * 10 + (x - 48)) (by omega)
          (fun y hy => hdig y (by simp [hy]))
          (fun j hj => by
            rw [hmem2, h2si', add_one_ofNat, hbytes (j + 1) (by simp; omega)]; simp)
          (by
            rcases hnul with h | h
            · left; simp at h; omega
            · right; rw [hmem2, h2si', add_one_ofNat]; simpa using h)
          (fun j hj => by
            rw [h2si', add_one_ofNat]; exact hnh (j + 1) (by simp; omega))
          h2bx (by rw [h2cx]) (by rw [h2di, ← Nat.pow_succ])
      refine ⟨c', g1.trans (g2.trans g'), hm'.trans hmem2, ?_, ?_, ?_, ?_,
        fun r hr => (hk' r hr).trans (h2k' r hr)⟩
      · rw [hbx']; exact congrArg UInt64.ofNat (by simp only [List.length_cons]; omega)
      · rw [hcx', htake]; rfl
      · rw [hdi']
        exact congrArg (fun n => UInt64.ofNat (10 ^ n)) (by simp only [List.length_cons]; omega)
      · rw [hsi', h2si', add_one_ofNat]
        exact congrArg (fun n => c.readReg .rsi + UInt64.ofNat n)
          (by simp only [List.length_cons]; omega)

theorem sg_ma_step (c : Core) {w : Word} {i mlt cy : Nat} {v : Word}
    (hlo : input.layout.regionStart ≤ w.toNat)
    (hhi : w.toNat + 24 + 8 * (i + 1) ≤ regionEnd input.layout)
    (hmlt : mlt < 2 ^ 64) (hcy : cy < 2 ^ 64)
    (hbx : c.readReg .rbx = UInt64.ofNat i) (hr8 : c.readReg .r8 = w)
    (hdi : c.readReg .rdi = UInt64.ofNat mlt) (hcx : c.readReg .rcx = UInt64.ofNat cy)
    (hv : c.memory.read64 (limbAddr w i) = v) :
    ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 65 0) c'
        ((cellsAt ce).addr 64 0) ∧
      c'.memory = c.memory.write .w64 (limbAddr w i)
        (UInt64.ofNat ((v.toNat * mlt + cy) % 2 ^ 64)) ∧
      c'.readReg .rcx = UInt64.ofNat ((v.toNat * mlt + cy) / 2 ^ 64) ∧
      c'.readReg .rbx = UInt64.ofNat (i + 1) ∧
      ∀ r, r ∉ [GPR.rax, .rbx, .rcx, .rdx] → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hbM := cells_lt ce (b := 65)
  have kM := (congrArg (fun p => blockAt p 65) (cellsAt_prog ce)).trans
    (CBk.block_maMul (cellsSpec ce))
  have hbC := cells_lt ce (b := 66)
  have kC := (congrArg (fun p => blockAt p 66) (cellsAt_prog ce)).trans
    (CBk.block_maCarry (cellsSpec ce))
  have hbS := cells_lt ce (b := 67)
  have kS := (congrArg (fun p => blockAt p 67) (cellsAt_prog ce)).trans
    (CBk.block_maStore (cellsSpec ce))
  have hvl := v.toNat_lt
  obtain ⟨prod, hprod⟩ : ∃ p, p = mlt * v.toNat := ⟨_, rfl⟩
  obtain ⟨c2, g2, h2⟩ : ∃ c2,
      SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 65 0) c2 ((cellsAt ce).addr 65 2) ∧
      c2 = (((c.setReg .rax v).setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx
        (UInt64.ofNat (prod / 2 ^ 64))) := by
    refine ⟨_,
      (sg_load64 h64 hbM (j := 0) (r := .rax) (a := CB.atIdx .r8 24 .rbx .eight) (v := v)
        (by rw [kM]; rfl) c (by rw [eval_limbAt c (i := .rbx) hr8 hbx]; exact hv)
        (fun o ho => by
          rw [eval_limbAt c (i := .rbx) hr8 hbx]; exact c_limb_notHeader ce hlo hhi ho)).trans
      (sg_umul64 h64 hbM (j := 1) (r := .rdi) (by rw [kM]; rfl) _), ?_⟩
    simp only [rd_set, reduceCtorEq, ↓reduceIte, hdi, toNat_small hmlt, hprod]
  subst h2
  have hrax : (UInt64.ofNat (prod % 2 ^ 64)).toNat = prod % 2 ^ 64 :=
    toNat_small (Nat.mod_lt _ (by decide))
  have g3 := sg_addCarry' h64 (segs := cSegs input) hbM (j := 2) (d := .rax) (s := .rcx)
    (t := 66) (f := 67) (by rw [kM]; rfl) (by rw [kM])
    (((c.setReg .rax v).setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx
      (UInt64.ofNat (prod / 2 ^ 64))) (by decide) (by decide)
  simp only [rd_set, reduceCtorEq, ↓reduceIte, hcx, hrax, toNat_small hcy] at g3
  have hloW : UInt64.ofNat (prod % 2 ^ 64) + UInt64.ofNat cy =
      UInt64.ofNat ((v.toNat * mlt + cy) % 2 ^ 64) := by
    rw [← UInt64.ofNat_add]
    apply ofNat_eq_of_mod
    rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_comm, hprod]
  have hpm := Nat.mod_lt prod (show 2 ^ 64 > 0 by decide)
  have hdiv : (v.toNat * mlt + cy) / 2 ^ 64 = prod / 2 ^ 64 + (prod % 2 ^ 64 + cy) / 2 ^ 64 := by
    have := Nat.div_add_mod prod (2 ^ 64)
    rw [show v.toNat * mlt + cy = 2 ^ 64 * (prod / 2 ^ 64) + (prod % 2 ^ 64 + cy) by
      rw [Nat.mul_comm v.toNat mlt, ← hprod]; omega]
    rw [Nat.mul_add_div (by decide)]
  obtain ⟨c4, g4, h4ax, h4dx, h4mem, h4k⟩ : ∃ c4,
      SafeGoes (cellsAt ce) (cSegs input)
        (((c.setReg .rax v).setReg .rax (UInt64.ofNat (prod % 2 ^ 64))).setReg .rdx
          (UInt64.ofNat (prod / 2 ^ 64)))
        ((cellsAt ce).addr 65 2) c4 ((cellsAt ce).addr 67 0) ∧
      c4.readReg .rax = UInt64.ofNat ((v.toNat * mlt + cy) % 2 ^ 64) ∧
      c4.readReg .rdx = UInt64.ofNat ((v.toNat * mlt + cy) / 2 ^ 64) ∧
      c4.memory = c.memory ∧ ∀ r, r ∉ [GPR.rax, .rdx] → c4.readReg r = c.readReg r := by
    have hmod : prod % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt prod (by decide)
    by_cases hc : 2 ^ 64 ≤ prod % 2 ^ 64 + cy
    · simp only [hc, ↓reduceIte] at g3
      refine ⟨_, g3.trans
        ((sg_alu h64 hbC (j := 0) (op := .add) (r := .rdx) (src := .imm (UInt32.ofNat 1))
          (by rw [kC]; rfl) _).trans
        (sg_jmp h64 hbC (by rw [kC]; rfl) (by rw [kC]) _ (by decide))),
        ?_, ?_, rfl, fun r hr => ?_⟩
      · simp only [rd_set, reduceCtorEq, ↓reduceIte, hloW]
      · simp only [rd_set, reduceCtorEq, ↓reduceIte, AluOp.eval, AluSource.eval, sx1,
          ← UInt64.ofNat_add, hdiv]
        rw [show (prod % 2 ^ 64 + cy) / 2 ^ 64 = 1 from
          Nat.div_eq_of_lt_le (by omega) (by omega)]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        simp [rd_set, hr.1, hr.2]
    · simp only [hc, ↓reduceIte] at g3
      refine ⟨_, g3, ?_, ?_, rfl, fun r hr => ?_⟩
      · simp only [rd_set, ↓reduceIte, hloW]
      · simp only [rd_set, reduceCtorEq, ↓reduceIte, hdiv]
        rw [show (prod % 2 ^ 64 + cy) / 2 ^ 64 = 0 from Nat.div_eq_of_lt (by omega), Nat.add_zero]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
        simp [rd_set, hr.1, hr.2]
  have h4r8 : c4.readReg .r8 = w := by rw [h4k _ (by decide), hr8]
  have h4bx : c4.readReg .rbx = UInt64.ofNat i := by rw [h4k _ (by decide), hbx]
  refine ⟨_, g2.trans (g4.trans
    ((sg_store64 h64 hbS (j := 0) (a := CB.atIdx .r8 24 .rbx .eight) (r := .rax)
      (by rw [kS]; rfl) c4 (fun o ho => by
        rw [eval_limbAt c4 (i := .rbx) h4r8 h4bx]; exact c_limb_inSegs ce hlo hhi ho)).trans
    ((sg_movR h64 hbS (j := 1) (d := .rcx) (s := .rdx) (by rw [kS]; rfl) _).trans
    ((sg_alu h64 hbS (j := 2) (op := .add) (r := .rbx) (src := .imm (UInt32.ofNat 1))
      (by rw [kS]; rfl) _).trans
    (sg_jmp h64 hbS (by rw [kS]; rfl) (by rw [kS]) _ (by decide)))))), ?_, ?_, ?_, ?_⟩
  · simp only [mem_set]
    show Memory.write _ _ _ _ = _
    rw [eval_limbAt c4 (i := .rbx) h4r8 h4bx, h4ax, h4mem]
  · simp only [rd_set, reduceCtorEq, ↓reduceIte, rd_mem, h4dx]
  · simp only [rd_set, reduceCtorEq, ↓reduceIte, rd_mem, AluOp.eval, AluSource.eval, sx1, h4bx,
      ← UInt64.ofNat_add]
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    have := h4k r (by simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
                      exact ⟨hr.1, hr.2.2.2⟩)
    simp [rd_set, rd_mem, hr.2.1, hr.2.2.1, this]

theorem sg_ma_loop {w : Word} {n mlt : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat)
    (hhi : ∀ i < n, w.toNat + 24 + 8 * (i + 1) ≤ regionEnd input.layout)
    (hmlt : mlt < 2 ^ 64) :
    ∀ (rest : List Word) (i cy : Nat) (c : Core) (f : Nat → Word),
      i + rest.length = n → cy < 2 ^ 64 →
      c.readReg .rbx = UInt64.ofNat i → c.readReg .r10 = UInt64.ofNat n →
      c.readReg .rcx = UInt64.ofNat cy → c.readReg .rdi = UInt64.ofNat mlt → c.readReg .r8 = w →
      WordsAt c.memory w n f → (∀ j < rest.length, f (i + j) = rest.getD j 0) →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 64 0) c'
          ((cellsAt ce).addr 68 0) ∧
        WordsAt c'.memory w n
          (fun j => if j < i then f j else (mulAddLimbs mlt cy rest).getD (j - i) 0) ∧
        c'.readReg .rcx = UInt64.ofNat (maCarry mlt cy rest) ∧
        (∀ y : Word, y.toNat < w.toNat + 24 ∨ w.toNat + 24 + 8 * n ≤ y.toNat →
          c'.memory.bytes y = c.memory.bytes y) ∧
        ∀ r, r ∉ [GPR.rax, .rbx, .rcx, .rdx] → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hE := c_regionEnd_le ce
  have hb := cells_lt ce (b := 64)
  have k := (congrArg (fun p => blockAt p 64) (cellsAt_prog ce)).trans
    (CBk.block_maLoop (cellsSpec ce))
  intro rest
  induction rest with
  | nil =>
    intro i cy c f hi _ hbx h10 hcx _ _ hW _
    have hin : i = n := by simpa using hi
    have g := sg_cmpR' h64 (segs := cSegs input) hb (j := 0) (by rw [k]; rfl) (by rw [k]) c True
      (by rw [Cells.holds_eq, hbx, h10, hin]; simp) (by decide) (by decide)
    simp only [↓reduceIte] at g
    refine ⟨c, g, fun j hj => ?_, by rw [hcx]; rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [hW j hj]; simp only [show j < i by omega, ↓reduceIte]
  | cons v rest ih =>
    intro i cy c f hi hcy hbx h10 hcx hdi hr8 hW hf
    have hin : i < n := by simp at hi; omega
    have hhiN : w.toNat + 24 + 8 * n ≤ regionEnd input.layout := by
      have := hhi (n - 1) (by omega); omega
    have hfit : w.toNat + 24 + 8 * n < 2 ^ 64 := by omega
    have g0 := sg_cmpR' h64 (segs := cSegs input) hb (j := 0) (by rw [k]; rfl) (by rw [k]) c False
      (by
        rw [Cells.holds_eq, hbx, h10, beq_ofNat _ (by omega),
          toNat_small (show i < 2 ^ 64 by omega)]
        simp; omega) (by decide) (by decide)
    simp only [↓reduceIte] at g0
    have hfi : f i = v := by simpa using hf 0 (by simp)
    obtain ⟨c1, g1, h1mem, h1cx, h1bx, h1k⟩ :=
      sg_ma_step ce c hlo (hhi i hin) hmlt hcy hbx hr8 hdi hcx (hW i hin)
    rw [hfi] at h1mem h1cx
    let nv := UInt64.ofNat ((v.toNat * mlt + cy) % 2 ^ 64)
    have hW1 : WordsAt c1.memory w n (fun j => if j = i then nv else f j) := by
      rw [h1mem]; exact WordsAt.write hW hin nv hfit
    have hfi8 : w.toNat + 24 + 8 * i < 2 ^ 64 := by omega
    obtain ⟨c', g', hW', hcx', hfr', hk'⟩ :=
      ih (i + 1) ((v.toNat * mlt + cy) / 2 ^ 64) c1 (fun j => if j = i then nv else f j)
        (by simp at hi; omega) (maCarry_lt hmlt _ [v] hcy) h1bx
        (by rw [h1k _ (by decide), h10]) h1cx (by rw [h1k _ (by decide), hdi])
        (by rw [h1k _ (by decide), hr8]) hW1
        (fun j hj => by
          simp only [show i + 1 + j ≠ i by omega, ↓reduceIte]
          rw [show i + 1 + j = i + (j + 1) by omega, hf (j + 1) (by simp; omega)]; simp)
    refine ⟨c', g0.trans (g1.trans g'), WordsAt.mono hW' (Nat.le_refl n) (fun j _ => ?_), hcx',
      fun y hy => ?_, fun r hr => (hk' r hr).trans (h1k r hr)⟩
    · show (if j < i then f j else (mulAddLimbs mlt cy (v :: rest)).getD (j - i) 0) =
        (if j < i + 1 then (if j = i then nv else f j) else _)
      by_cases hji : j < i
      · simp only [hji, show j < i + 1 by omega, show j ≠ i by omega, ↓reduceIte]
      · by_cases hje : j = i
        · subst hje; simp only [hji, Nat.lt_succ_self, ↓reduceIte, Nat.sub_self]; rfl
        · simp only [hji, show ¬ j < i + 1 by omega, ↓reduceIte]
          rw [show j - i = (j - (i + 1)) + 1 by omega]; rfl
    · rw [hfr' y hy, h1mem]
      exact write_bytes_out _ _ _ _ _ (by rw [limbAddr_toNat hfi8]; show _ + 8 < _; omega)
        (by rw [limbAddr_toNat hfi8]; show _ ∨ _ + 8 ≤ _; omega)

theorem sg_ma_tail (c : Core) {w : Word} {n lim cy : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat) (hlimR : lim ≤ regionEnd input.layout)
    (hr8 : c.readReg .r8 = w) (hr9 : c.readReg .r9 = UInt64.ofNat lim)
    (h10 : c.readReg .r10 = UInt64.ofNat n) (hcx : c.readReg .rcx = UInt64.ofNat cy)
    (hcy : cy < 2 ^ 64) (hfit : w.toNat + 32 + 8 * n < 2 ^ 64) :
    (cy = 0 → SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 68 0) c
      ((cellsAt ce).addr 59 0)) ∧
    (cy ≠ 0 → lim < w.toNat + 32 + 8 * n →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 68 0) c'
        ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
    (cy ≠ 0 → w.toNat + 32 + 8 * n ≤ lim →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 68 0) c'
        ((cellsAt ce).addr 59 0) ∧
        c'.memory = c.memory.write .w64 (limbAddr w n) (UInt64.ofNat cy) ∧
        c'.readReg .r10 = UInt64.ofNat (n + 1) ∧
        ∀ r, r ∉ [GPR.rax, .r10] → c'.readReg r = c.readReg r) := by
  have h64 := c_origin_ge64 ce
  have hE := c_regionEnd_le ce
  have hlim : lim < 2 ^ 64 := by omega
  have hbT := cells_lt ce (b := 68)
  have kT := (congrArg (fun p => blockAt p 68) (cellsAt_prog ce)).trans
    (CBk.block_maTail (cellsSpec ce))
  have hbG := cells_lt ce (b := 69)
  have kG := (congrArg (fun p => blockAt p 69) (cellsAt_prog ce)).trans
    (CBk.block_maGrow (cellsSpec ce))
  have hbP := cells_lt ce (b := 70)
  have kP := (congrArg (fun p => blockAt p 70) (cellsAt_prog ce)).trans
    (CBk.block_maPush (cellsSpec ce))
  have gT := sg_cmpI' h64 (segs := cSegs input) hbT (j := 0) (by rw [kT]; rfl) (by rw [kT]) c
    (cy = 0)
    (by rw [Cells.holds_eq, sx_small (by decide), beq_ofNat _ (by decide), hcx, toNat_small hcy])
    (by decide) (by decide)
  refine ⟨fun h => by simpa only [h, ↓reduceIte] using gT, fun h hlt => ?_, fun h hle => ?_⟩
  · simp only [h, ↓reduceIte] at gT
    refine ⟨_, gT.trans
      ((sg_lea h64 hbG (j := 0) (r := .rax) (a := CB.atIdx .r8 32 .r10 .eight)
        (by rw [kG]; rfl) c).trans
      (sg_cmpR' h64 hbG (j := 1) (by rw [kG]; rfl) (by rw [kG]) _ True ?_
        (by decide) (by decide))), rfl⟩
    rw [holds_unsignedGt]
    simp only [rd_set, reduceCtorEq, ↓reduceIte, eval_limbTop c hr8 h10 (by omega), hr9,
      toNat_small hlim, toNat_small hfit, hlt, decide_true]
  · simp only [h, ↓reduceIte] at gT
    have g1 := sg_lea h64 (segs := cSegs input) hbG (j := 0) (r := .rax)
      (a := CB.atIdx .r8 32 .r10 .eight) (by rw [kG]; rfl) c
    rw [eval_limbTop c hr8 h10 hfit] at g1
    have g2 := sg_cmpR' h64 (segs := cSegs input) hbG (j := 1) (by rw [kG]; rfl) (by rw [kG])
      (c.setReg .rax (UInt64.ofNat (w.toNat + 32 + 8 * n))) False
      (by
        rw [holds_unsignedGt]
        simp only [rd_set, reduceCtorEq, ↓reduceIte, hr9, toNat_small hlim, toNat_small hfit,
          decide_false, decide_eq_false_iff_not]; omega)
      (by decide) (by decide)
    simp only [↓reduceIte] at g2
    have hevP : (CB.atIdx .r8 24 .r10 .eight).eval
        (c.setReg .rax (UInt64.ofNat (w.toNat + 32 + 8 * n))) = limbAddr w n :=
      eval_limbAt _ (w := w) (i := .r10) (j := n)
        (by simp only [rd_set, reduceCtorEq, ↓reduceIte, hr8])
        (by simp only [IndexReg.gpr, rd_set, reduceCtorEq, ↓reduceIte, h10])
    refine ⟨_, gT.trans (g1.trans (g2.trans
      ((sg_store64 h64 hbP (j := 0) (a := CB.atIdx .r8 24 .r10 .eight) (r := .rcx)
        (by rw [kP]; rfl) _ (fun o ho => by
          rw [hevP]; exact c_limb_inSegs ce hlo (by omega) ho)).trans
      ((sg_alu h64 hbP (j := 1) (op := .add) (r := .r10) (src := .imm (UInt32.ofNat 1))
        (by rw [kP]; rfl) _).trans
      (sg_jmp h64 hbP (by rw [kP]; rfl) (by rw [kP]) _ (by decide)))))), ?_, ?_, ?_⟩
    · show Memory.write _ _ _ _ = _
      rw [hevP]; simp only [rd_set, reduceCtorEq, ↓reduceIte, hcx, mem_set]
    · simp only [rd_set, rd_mem, ↓reduceIte, AluOp.eval, AluSource.eval, reduceCtorEq, h10, sx1,
        ← UInt64.ofNat_add]
    · intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
      simp [rd_set, rd_mem, hr.1, hr.2]

theorem sg_chunk_start (c : Core) {ds : List Nat} (hdig : Digits ds)
    (hbytes : ∀ j (hj : j < ds.length),
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j])
    (hnul : c.memory.bytes (c.readReg .rsi + UInt64.ofNat ds.length) = 0)
    (hnh : ∀ j ≤ ds.length, ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat j)) :
    ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c'
        ((cellsAt ce).addr 62 0) ∧ c'.memory = c.memory ∧
      c'.readReg .rbx = UInt64.ofNat (min 19 ds.length) ∧
      c'.readReg .rcx = UInt64.ofNat (digVal 0 (ds.take 19)) ∧
      c'.readReg .rdi = UInt64.ofNat (10 ^ min 19 ds.length) ∧
      c'.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min 19 ds.length) ∧
      ∀ r, r ∉ rChunk → c'.readReg r = c.readReg r := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 59)
  have k := (congrArg (fun p => blockAt p 59) (cellsAt_prog ce)).trans
    (CBk.block_chunkStart (cellsSpec ce))
  let c0 := ((c.setReg .rcx (UInt64.ofNat 0)).setReg .rdi (UInt64.ofNat 1)).setReg .rbx
    (UInt64.ofNat 0)
  have g0 : SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c0
      ((cellsAt ce).addr 60 0) :=
    (sg_movI h64 hb (j := 0) (r := .rcx) (v := 0) (by rw [k]; rfl) c).trans
    ((sg_movI h64 hb (j := 1) (r := .rdi) (v := 1) (by rw [k]; rfl) _).trans
    ((sg_movI h64 hb (j := 2) (r := .rbx) (v := 0) (by rw [k]; rfl) _).trans
    (sg_jmp h64 hb (by rw [k]; rfl) (by rw [k]) _ (by decide))))
  have hsi : c0.readReg .rsi = c.readReg .rsi := by simp [c0, rd_set]
  obtain ⟨c', g', hm', hbx', hcx', hdi', hsi', hk'⟩ := sg_chunk_loop ce ds c0 0 0 (by decide) hdig
    (fun j hj => by rw [hsi]; exact hbytes j hj) (.inr (by rw [hsi]; exact hnul))
    (fun j hj => by rw [hsi]; exact hnh j hj)
    (by simp [c0, rd_set]) (by simp [c0, rd_set]) (by simp [c0, rd_set])
  refine ⟨c', g0.trans g', hm', by simpa using hbx', by simpa using hcx', by simpa using hdi',
    by rw [hsi', hsi], fun r hr => ?_⟩
  rw [hk' r hr]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
  simp [c0, rd_set, hr.2.1, hr.2.2.1, hr.2.2.2.1]

theorem sg_chunk_end (c : Core) {t : Nat} (ht : t < 2 ^ 64)
    (hbx : c.readReg .rbx = UInt64.ofNat t) :
    (t = 0 → SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 62 0) c
      ((cellsAt ce).addr 71 0)) ∧
    (t ≠ 0 → SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 62 0)
      (c.setReg .rbx (UInt64.ofNat 0)) ((cellsAt ce).addr 64 0)) := by
  have h64 := c_origin_ge64 ce
  have hb := cells_lt ce (b := 62)
  have k := (congrArg (fun p => blockAt p 62) (cellsAt_prog ce)).trans
    (CBk.block_chunkEnd (cellsSpec ce))
  have hbI := cells_lt ce (b := 63)
  have kI := (congrArg (fun p => blockAt p 63) (cellsAt_prog ce)).trans
    (CBk.block_maInit (cellsSpec ce))
  have g := sg_cmpI' h64 (segs := cSegs input) hb (j := 0) (by rw [k]; rfl) (by rw [k]) c (t = 0)
    (by rw [Cells.holds_eq, sx_small (by decide), beq_ofNat _ (by decide), hbx, toNat_small ht])
    (by decide) (by decide)
  refine ⟨fun h => by simpa only [h, ↓reduceIte] using g, fun h => ?_⟩
  simp only [h, ↓reduceIte] at g
  exact g.trans ((sg_movI h64 hbI (j := 0) (r := .rbx) (v := 0) (by rw [kI]; rfl) c).trans
    (sg_jmp h64 hbI (by rw [kI]; rfl) (by rw [kI]) _ (by decide)))

theorem sg_chunk_pass {w : Word} {lim R : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat) (hlimR : lim ≤ regionEnd input.layout)
    (hR : w.toNat + 24 + 8 * R ≤ lim) (hR' : lim < w.toNat + 24 + 8 * (R + 1))
    (c : Core) {ds : List Nat} {L : List Word} (hne : ds ≠ [])
    (hdig : Digits ds) (htop : TopNonzero L) (hLR : L.length ≤ R)
    (hbytes : ∀ j (hj : j < ds.length),
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j])
    (hnul : c.memory.bytes (c.readReg .rsi + UInt64.ofNat ds.length) = 0)
    (hnh : ∀ j ≤ ds.length, ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat j))
    (hr8 : c.readReg .r8 = w) (hr9 : c.readReg .r9 = UInt64.ofNat lim)
    (h10 : c.readReg .r10 = UInt64.ofNat L.length)
    (hW : WordsAt c.memory w L.length (fun j => L.getD j 0)) :
    (∃ c1 L1, SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c1
        ((cellsAt ce).addr 59 0) ∧ TopNonzero L1 ∧
      limbsToNatList L1 = limbsToNatList L * 10 ^ (min 19 ds.length) + digVal 0 (ds.take 19) ∧
      L1.length ≤ R ∧ c1.readReg .r10 = UInt64.ofNat L1.length ∧
      WordsAt c1.memory w L1.length (fun j => L1.getD j 0) ∧
      (∀ y, Outside w L1.length y → c1.memory.bytes y = c.memory.bytes y) ∧
      c1.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min 19 ds.length) ∧
      ∀ r, r ∉ rAccum → c1.readReg r = c.readReg r) ∨
    (∃ c1, SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c1
        ((cellsAt ce).addr 40 0) ∧
      (∀ y, Outside w R y → c1.memory.bytes y = c.memory.bytes y) ∧
      2 ^ (64 * R) ≤ limbsToNatList L * 10 ^ (min 19 ds.length) + digVal 0 (ds.take 19)) := by
  have hE := c_regionEnd_le ce
  have hdl : 1 ≤ ds.length := by
    cases ds with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  obtain ⟨c1, g1, m1, bx1, cx1, di1, si1, k1⟩ := sg_chunk_start ce c hdig hbytes hnul hnh
  have ht1 : 1 ≤ min 19 ds.length := by omega
  have ht19 : min 19 ds.length ≤ 19 := Nat.min_le_left _ _
  have g2 := (sg_chunk_end ce c1 (show min 19 ds.length < 2 ^ 64 by omega) bx1).2 (by omega)
  have hpow : 10 ^ min 19 ds.length ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) ht19
  have hmlt : 10 ^ min 19 ds.length < 2 ^ 64 := Nat.lt_of_le_of_lt hpow (by decide)
  have hmlt1 : 1 ≤ 10 ^ min 19 ds.length := Nat.one_le_pow _ _ (by decide)
  have hch : digVal 0 (ds.take 19) < 10 ^ min 19 ds.length := by
    have := digVal_lt (ds.take 19) (fun x hx => hdig x (List.mem_of_mem_take hx))
    rwa [List.length_take] at this
  have hch64 : digVal 0 (ds.take 19) < 2 ^ 64 := by omega
  have hfit : w.toNat + 24 + 8 * L.length < 2 ^ 64 := by omega
  let c2 := c1.setReg .rbx (UInt64.ofNat 0)
  have hk2 : ∀ r, r ∉ rChunk → c2.readReg r = c.readReg r := fun r hr => by
    have : r ≠ .rbx := fun e => hr (by rw [e]; simp)
    simp only [c2, rd_set, this, ↓reduceIte]; exact k1 r hr
  obtain ⟨c3, g3, W3, cx3, fr3, k3⟩ :=
    sg_ma_loop ce (w := w) (n := L.length) (mlt := 10 ^ min 19 ds.length) hlo
      (fun i hi => by omega) hmlt
      L 0 (digVal 0 (ds.take 19)) c2 (fun j => L.getD j 0) (by simp) hch64
      (by simp [c2, rd_set]) (by rw [hk2 _ (by decide), h10])
      (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact cx1)
      (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact di1)
      (by rw [hk2 _ (by decide), hr8]) (by simp only [c2, mem_set]; rw [m1]; exact hW)
      (fun j _ => by simp)
  have hval1 := mulAddLimbs_spec hmlt (digVal 0 (ds.take 19)) L hch64
  have htop1 := IxCC.X86.Exe.Cells.mulAddLimbs_top hmlt1 hmlt (digVal 0 (ds.take 19)) hch64 L htop
  have hlen1 := mulAddLimbs_length (10 ^ min 19 ds.length) (digVal 0 (ds.take 19)) L
  have W3' : WordsAt c3.memory w L.length
      (fun j => (mulAddLimbs (10 ^ min 19 ds.length) (digVal 0 (ds.take 19)) L).getD j 0) :=
    W3.mono (Nat.le_refl _) (fun j _ => by simp)
  have hfr3 : ∀ y, Outside w L.length y → c3.memory.bytes y = c.memory.bytes y := fun y hy => by
    rw [fr3 y hy]; simp only [c2, mem_set]; rw [m1]
  have hk3 : ∀ r, r ∉ rAccum → c3.readReg r = c.readReg r := fun r hr => by
    rw [k3 r (not_mem_of (by decide) hr), hk2 r (not_mem_of (by decide) hr)]
  have hsi3 : c3.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min 19 ds.length) := by
    rw [k3 _ (by decide)]; simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact si1
  have tail := sg_ma_tail ce c3 (w := w) (n := L.length) (lim := lim)
    (cy := maCarry (10 ^ min 19 ds.length) (digVal 0 (ds.take 19)) L) hlo hlimR
    (by rw [hk3 _ (by decide), hr8]) (by rw [hk3 _ (by decide), hr9])
    (by rw [k3 _ (by decide), hk2 _ (by decide), h10]) cx3 (maCarry_lt hmlt _ _ hch64) (by omega)
  by_cases hcy : maCarry (10 ^ min 19 ds.length) (digVal 0 (ds.take 19)) L = 0
  · simp only [hcy, ite_true, Nat.add_zero] at hlen1
    refine .inl ⟨c3, _, g1.trans (g2.trans (g3.trans (tail.1 hcy))), htop1, hval1, by omega, ?_,
      by rw [hlen1]; exact W3', fun y hy => hfr3 y (by rw [hlen1] at hy; exact hy), hsi3, hk3⟩
    rw [hlen1, k3 _ (by decide), hk2 _ (by decide), h10]
  · simp only [hcy, ite_false] at hlen1
    by_cases hfits : w.toNat + 32 + 8 * L.length ≤ lim
    · obtain ⟨c4, g4, m4, r10', k4⟩ := tail.2.2 hcy hfits
      have hli : (limbAddr w L.length).toNat = w.toNat + 24 + 8 * L.length := limbAddr_toNat hfit
      have hout4 : ∀ y : Word,
          y.toNat < w.toNat + 24 + 8 * L.length ∨ w.toNat + 32 + 8 * L.length ≤ y.toNat →
          c4.memory.bytes y = c3.memory.bytes y := fun y hy => by
        rw [m4]
        exact write_bytes_out _ _ _ _ _ (by rw [hli]; show _ + 8 < _; omega)
          (by rw [hli]; show _ ∨ _ + 8 ≤ _; omega)
      refine .inl ⟨c4, _, g1.trans (g2.trans (g3.trans g4)), htop1, hval1, by omega,
        by rw [hlen1]; exact r10', fun j hj => ?_, fun y hy => ?_,
        by rw [k4 _ (by decide), hsi3], fun r hr => ?_⟩
      · rw [hlen1] at hj
        by_cases hjl : j < L.length
        · rw [← W3' j hjl]
          apply read64_congr (apart := fun y => y.toNat < w.toNat + 24 + 8 * L.length)
            (fun y hy => hout4 y (.inl hy))
          intro b hb'
          rw [toNat_add_small _ _ (by rw [limbAddr_toNat (by omega)]; omega),
            limbAddr_toNat (by omega)]
          omega
        · have hje : j = L.length := by omega
          subst hje
          show c4.memory.read64 (limbAddr w L.length) =
            (mulAddLimbs (10 ^ min 19 ds.length) (digVal 0 (ds.take 19)) L).getD L.length 0
          rw [m4, write_read64_same, mulAddLimbs_getD_top]
      · rw [hlen1] at hy
        unfold Outside at hy
        rw [hout4 y (by omega), hfr3 y (by unfold Outside; omega)]
      · rw [k4 r (not_mem_of (by decide) hr), hk3 r hr]
    · obtain ⟨c4, g4, m4⟩ := tail.2.1 hcy (by omega)
      refine .inr ⟨c4, g1.trans (g2.trans (g3.trans g4)), fun y hy => ?_, ?_⟩
      · rw [m4, hfr3 y (hy.mono hLR)]
      · rw [← hval1]
        exact Nat.le_of_not_lt fun hlt => absurd ((canon_fits htop1 R).mpr hlt) (by omega)

theorem sg_accum_run {w : Word} {lim R : Nat}
    (hlo : input.layout.regionStart ≤ w.toNat) (hlimR : lim ≤ regionEnd input.layout)
    (hR : w.toNat + 24 + 8 * R ≤ lim) (hR' : lim < w.toNat + 24 + 8 * (R + 1)) :
    ∀ (k : Nat) (ds : List Nat) (L : List Word) (c : Core), ds.length < k → Digits ds →
      TopNonzero L → L.length ≤ R →
      (∀ j (hj : j < ds.length),
        c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j]) →
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat ds.length) = 0 →
      (∀ j ≤ ds.length, Outside w R (c.readReg .rsi + UInt64.ofNat j)) →
      (∀ j ≤ ds.length, ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat j)) →
      c.readReg .r8 = w → c.readReg .r9 = UInt64.ofNat lim →
      c.readReg .r10 = UInt64.ofNat L.length →
      WordsAt c.memory w L.length (fun j => L.getD j 0) →
      if limbsToNatList L * 10 ^ ds.length + digVal 0 ds < 2 ^ (64 * R) then
        ∃ c' L', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c'
            ((cellsAt ce).addr 71 0) ∧ TopNonzero L' ∧
          limbsToNatList L' = limbsToNatList L * 10 ^ ds.length + digVal 0 ds ∧ L'.length ≤ R ∧
          c'.readReg .r10 = UInt64.ofNat L'.length ∧
          WordsAt c'.memory w L'.length (fun j => L'.getD j 0) ∧
          (∀ y, Outside w L'.length y → c'.memory.bytes y = c.memory.bytes y) ∧
          ∀ r, r ∉ rAccum → c'.readReg r = c.readReg r
      else ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c'
          ((cellsAt ce).addr 40 0) ∧
          ∀ y, Outside w R y → c'.memory.bytes y = c.memory.bytes y := by
  intro k
  induction k with
  | zero => intro ds _ _ h; omega
  | succ k ih =>
    intro ds L c hk hdig htop hLR hbytes hnul hout hnh hr8 hr9 h10 hW
    by_cases hne : ds = []
    · subst hne
      obtain ⟨c1, g1, m1, bx1, _, _, _, k1⟩ := sg_chunk_start ce c hdig hbytes hnul hnh
      have g2 := (sg_chunk_end ce c1 (by simp) bx1).1 (by simp)
      have hfits : limbsToNatList L < 2 ^ (64 * R) := (canon_fits htop R).mp hLR
      have e : limbsToNatList L * 10 ^ ([] : List Nat).length + digVal 0 [] =
          limbsToNatList L := by simp only [List.length_nil, Nat.pow_zero, Nat.mul_one]; rfl
      rw [e]; simp only [hfits, ↓reduceIte]
      refine ⟨c1, L, g1.trans g2, htop, rfl, hLR, by rw [k1 _ (by decide), h10],
        by rw [m1]; exact hW, fun y _ => by rw [m1], fun r hr => k1 r (not_mem_of (by decide) hr)⟩
    · have hsplit : 10 ^ ds.length = 10 ^ min 19 ds.length * 10 ^ (ds.length - 19) := by
        rw [← Nat.pow_add]; exact congrArg (10 ^ ·) (by omega)
      have hval : ∀ L1 : List Word,
          limbsToNatList L1 =
            limbsToNatList L * 10 ^ (min 19 ds.length) + digVal 0 (ds.take 19) →
          limbsToNatList L1 * 10 ^ (ds.drop 19).length + digVal 0 (ds.drop 19) =
            limbsToNatList L * 10 ^ ds.length + digVal 0 ds := by
        intro L1 h1
        rw [h1, digVal_split ds 19, List.length_drop, hsplit]
        generalize limbsToNatList L = a; generalize digVal 0 (ds.take 19) = b
        generalize 10 ^ min 19 ds.length = p; generalize 10 ^ (ds.length - 19) = q
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have hdl : 1 ≤ ds.length := by
        cases ds with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      rcases sg_chunk_pass ce hlo hlimR hR hR' c hne hdig htop hLR hbytes hnul hnh hr8 hr9 h10 hW
        with ⟨c1, L1, g1, htop1, hval1, hL1R, h10', hW1, hfr1, hsi1, hk1⟩ | ⟨c1, g1, hfr1, hge⟩
      · have hV := hval L1 hval1
        have hrest := ih (ds.drop 19) L1 c1 (by simp; omega)
          (fun x hx => hdig x (List.mem_of_mem_drop hx)) htop1 hL1R
          (fun j hj => by
            have hj' : 19 + j < ds.length := by simp at hj; omega
            rw [hsi1, add_ofNat_ofNat, hfr1 _ ((hout _ (by omega)).mono hL1R),
              show min 19 ds.length + j = 19 + j by omega, hbytes (19 + j) hj']; simp)
          (by
            rw [hsi1, add_ofNat_ofNat, hfr1 _ ((hout _ (by simp; omega)).mono hL1R),
              List.length_drop, show min 19 ds.length + (ds.length - 19) = ds.length by omega]
            exact hnul)
          (fun j hj => by rw [hsi1, add_ofNat_ofNat]; exact hout _ (by simp at hj; omega))
          (fun j hj => by rw [hsi1, add_ofNat_ofNat]; exact hnh _ (by simp at hj; omega))
          (by rw [hk1 _ (by decide), hr8]) (by rw [hk1 _ (by decide), hr9]) h10' hW1
        rw [hV] at hrest
        by_cases hfit : limbsToNatList L * 10 ^ ds.length + digVal 0 ds < 2 ^ (64 * R)
        · simp only [hfit, ↓reduceIte] at hrest ⊢
          obtain ⟨c', L', g', htop', hval', hLR', h10'', hW', hfr', hk'⟩ := hrest
          have hle : L1.length ≤ L'.length := canon_len_le htop1 (by
            rw [hval', ← hV]
            exact Nat.le_add_right_of_le
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10))))
          exact ⟨c', L', g1.trans g', htop', hval', hLR', h10'', hW',
            fun y hy => (hfr' y hy).trans (hfr1 y (hy.mono hle)),
            fun r hr => (hk' r hr).trans (hk1 r hr)⟩
        · simp only [hfit, ↓reduceIte] at hrest ⊢
          obtain ⟨c', g', hfr'⟩ := hrest
          exact ⟨c', g1.trans g', fun y hy => (hfr' y hy).trans (hfr1 y (hy.mono hL1R))⟩
      · have hnf : ¬ limbsToNatList L * 10 ^ ds.length + digVal 0 ds < 2 ^ (64 * R) := by
          intro hlt
          rw [digVal_split ds 19, List.length_drop, hsplit] at hlt
          have h1 : limbsToNatList L * 10 ^ min 19 ds.length + digVal 0 (ds.take 19) ≤
              (limbsToNatList L * 10 ^ min 19 ds.length + digVal 0 (ds.take 19)) *
                10 ^ (ds.length - 19) :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10))
          rw [Nat.add_mul, Nat.mul_assoc] at h1; omega
        simp only [hnf, ↓reduceIte]
        exact ⟨c1, g1, hfr1⟩

theorem sg_accum_low {w : Word} {lim : Nat}
    (hloW : input.layout.regionStart ≤ w.toNat) (hw : w.toNat ≤ lim)
    (hlimR : lim ≤ regionEnd input.layout) (hlo : lim < w.toNat + 32) :
    ∀ (k : Nat) (ds : List Nat) (c : Core), ds.length < k → Digits ds → 0 < digVal 0 ds →
      (∀ j (hj : j < ds.length),
        c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j]) →
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat ds.length) = 0 →
      (∀ j ≤ ds.length, ¬ HeaderAddr (c.readReg .rsi + UInt64.ofNat j)) →
      c.readReg .r8 = w → c.readReg .r9 = UInt64.ofNat lim → c.readReg .r10 = UInt64.ofNat 0 →
      ∃ c', SafeGoes (cellsAt ce) (cSegs input) c ((cellsAt ce).addr 59 0) c'
          ((cellsAt ce).addr 40 0) ∧
        ∀ y, c'.memory.bytes y = c.memory.bytes y := by
  have hE := c_regionEnd_le ce
  intro k
  induction k with
  | zero => intro ds _ h; omega
  | succ k ih =>
    intro ds c hk hdig hpos hbytes hnul hnh hr8 hr9 h10
    have hne : ds ≠ [] := by intro e; subst e; exact absurd hpos (by show ¬ 0 < 0; omega)
    have hdl : 1 ≤ ds.length := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    obtain ⟨c1, g1, m1, bx1, cx1, di1, si1, k1⟩ := sg_chunk_start ce c hdig hbytes hnul hnh
    have g2 := (sg_chunk_end ce c1 (show min 19 ds.length < 2 ^ 64 by omega) bx1).2 (by omega)
    have ht19 : min 19 ds.length ≤ 19 := Nat.min_le_left _ _
    have hpow : 10 ^ min 19 ds.length ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) ht19
    have hmlt : 10 ^ min 19 ds.length < 2 ^ 64 := Nat.lt_of_le_of_lt hpow (by decide)
    have hch : digVal 0 (ds.take 19) < 10 ^ min 19 ds.length := by
      have := digVal_lt (ds.take 19) (fun x hx => hdig x (List.mem_of_mem_take hx))
      rwa [List.length_take] at this
    have hch64 : digVal 0 (ds.take 19) < 2 ^ 64 := by omega
    let c2 := c1.setReg .rbx (UInt64.ofNat 0)
    have hk2 : ∀ r, r ∉ rChunk → c2.readReg r = c.readReg r := fun r hr => by
      have : r ≠ .rbx := fun e => hr (by rw [e]; simp)
      simp only [c2, rd_set, this, ↓reduceIte]; exact k1 r hr
    obtain ⟨c3, g3, -, cx3, fr3, k3⟩ :=
      sg_ma_loop ce (w := w) (n := 0) (mlt := 10 ^ min 19 ds.length) hloW
        (fun i hi => absurd hi (Nat.not_lt_zero _)) hmlt
        [] 0 (digVal 0 (ds.take 19)) c2 (fun _ => 0) (by simp) hch64 (by simp [c2, rd_set])
        (by rw [hk2 _ (by decide), h10])
        (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact cx1)
        (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact di1)
        (by rw [hk2 _ (by decide), hr8])
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj => absurd hj (Nat.not_lt_zero _))
    have hm3 : ∀ y, c3.memory.bytes y = c.memory.bytes y := fun y => by
      rw [fr3 y (by omega)]; simp only [c2, mem_set]; rw [m1]
    have hk3 : ∀ r, r ∉ rAccum → c3.readReg r = c.readReg r := fun r hr => by
      rw [k3 r (not_mem_of (by decide) hr), hk2 r (not_mem_of (by decide) hr)]
    have hsi3 : c3.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min 19 ds.length) := by
      rw [k3 _ (by decide)]; simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact si1
    have tail := sg_ma_tail ce c3 (w := w) (n := 0) (lim := lim) (cy := digVal 0 (ds.take 19))
      hloW hlimR (by rw [hk3 _ (by decide), hr8]) (by rw [hk3 _ (by decide), hr9])
      (by rw [k3 _ (by decide), hk2 _ (by decide), h10]) cx3 hch64 (by omega)
    by_cases hz : digVal 0 (ds.take 19) = 0
    · have hrest : 0 < digVal 0 (ds.drop 19) := by
        have := digVal_split ds 19; rw [hz, Nat.zero_mul, Nat.zero_add] at this; omega
      have hlen : 19 ≤ ds.length := by
        apply Nat.le_of_not_lt; intro hl
        rw [List.drop_of_length_le (by omega)] at hrest; exact absurd hrest (by show ¬ 0 < 0; omega)
      obtain ⟨c', g', hm'⟩ := ih (ds.drop 19) c3 (by simp; omega)
        (fun x hx => hdig x (List.mem_of_mem_drop hx)) hrest
        (fun j hj => by
          have hj' : 19 + j < ds.length := by simp at hj; omega
          rw [hsi3, add_ofNat_ofNat, hm3, show min 19 ds.length + j = 19 + j by omega,
            hbytes (19 + j) hj']; simp)
        (by
          rw [hsi3, add_ofNat_ofNat, hm3, List.length_drop,
            show min 19 ds.length + (ds.length - 19) = ds.length by omega]; exact hnul)
        (fun j hj => by rw [hsi3, add_ofNat_ofNat]; exact hnh _ (by simp at hj; omega))
        (by rw [hk3 _ (by decide), hr8]) (by rw [hk3 _ (by decide), hr9])
        (by rw [k3 _ (by decide), hk2 _ (by decide), h10])
      exact ⟨c', g1.trans (g2.trans (g3.trans ((tail.1 hz).trans g'))),
        fun y => (hm' y).trans (hm3 y)⟩
    · obtain ⟨c4, g4, m4⟩ := tail.2.1 hz (by omega)
      exact ⟨c4, g1.trans (g2.trans (g3.trans g4)), fun y => by rw [m4, hm3]⟩

end SafePlaceParse

end IxCC.Exe.Cells
