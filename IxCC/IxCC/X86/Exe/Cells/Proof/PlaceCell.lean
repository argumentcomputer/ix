import IxCC.X86.Exe.Cells.Proof.PlaceParse
import IxCC.X86.Exe.Cells.Proof.RunSpec
import IxCC.Xv.Select.Proof.Words

/-! # Placing an argument: the size class and the cell's words

`cls_run`: from `cls0`, with `n` limbs read, the blocks `clsLoop`–`clsNext` scan the class table in
the read-only data for the least class holding `3 + n` words (`Rt.leafClass`), report heap
exhaustion when there is none or when the class's bytes would cross the limit, and otherwise
(`cellWrite`) write the cell's header, size and capacity words, store the cell's address in the
argument's slot, and advance and store the bump pointer, then go on at `placeNext`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Rt.Rc (classWords classBytes maxClass)
open SB CB ShellAt

/-! ## Words read from bytes -/

theorem read64_of_bytes' {m : Memory} {a v : Word}
    (h : ∀ j < 8, m.bytes (a + UInt64.ofNat j) = (v >>> UInt64.ofNat (8 * j)).toUInt8) : m.read64 a = v := by
  rw [← Memory.read64_write64 m a v]
  exact Memory.readLittle_congr _ _ _ _ (fun j hj => by
    rw [h j hj]
    exact (Memory.writeLittle_bytes m a v (by decide) hj).symm)

theorem byte_of_word {v j : Nat} (hv : v < 2 ^ 64) (hj : j < 8) :
    (UInt64.ofNat v >>> UInt64.ofNat (8 * j)).toUInt8 = UInt8.ofNat (v / 256 ^ j) := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, toNat_small hv, toNat_small (by omega),
    Nat.mod_eq_of_lt (show 8 * j < 64 by omega), Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat',
    Nat.pow_mul]

theorem classWords_le : ∀ c, c ≤ maxClass → classWords c ≤ 2 ^ 26 := by decide

/-- The class table in a memory holding the cells file. -/
theorem table_read {input : X86.Exe.Input} (ce : Certified input) {m : Memory} (hf : FileIn (cellsAt ce) m)
    {i : Nat} (hi : i < maxClass) :
    m.read64 (UInt64.ofNat (classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i)) =
      UInt64.ofNat (classWords (i + 1)) := by
  have ff := cellsFileFacts ce
  have hcw := classWords_le (i + 1) (by omega)
  have hdb := dataBytes_size input.arity (fileBase + ce.plan.placement.dataOffset)
  have hfit := cells_file_fit ce
  apply read64_of_bytes'
  intro j hj
  rw [byte_of_word (by omega) hj]
  have hidx : tableOffset input.arity + 8 * i + j < ce.plan.placement.dataSize := by
    rw [← ff.data.1, hdb]; omega
  have hd := ff.data.2 _ hidx
  rw [dataBytes_table _ _ _ _ hi hj] at hd
  have hlt : ce.plan.placement.dataOffset + (tableOffset input.arity + 8 * i + j) < ce.bytes.size := by
    apply Nat.lt_of_not_le
    intro hn
    rw [getElem?_neg _ _ (by omega)] at hd
    cases hd
  have e := hf _ hlt
  rw [← UInt64.ofNat_add, show classTableAt input.arity (fileBase + ce.plan.placement.dataOffset) + 8 * i + j =
    fileBase + (ce.plan.placement.dataOffset + (tableOffset input.arity + 8 * i + j)) by
      unfold classTableAt; omega]
  rw [e]
  show ce.bytes[_]! = _
  rw [getElem!_pos ce.bytes _ hlt]
  rw [getElem?_pos ce.bytes _ hlt] at hd
  exact Option.some.inj hd

theorem ShellAt.goes_shl8 {P : ShellAt} {b j : Nat} (hb : b < P.prog.blocks.size) {r : GPR}
    (hi : (blockAt P.prog b).instructions[j]? = some (CB.shl8 r)) (c : Core) :
    Goes P c (P.addr b j) (c.setReg r (c.readReg r <<< 8)) (P.addr b (j + 1)) := fun fl =>
  let ⟨fl', e⟩ := step_shl8 hb hi c fl
  .inl ⟨1, fl', run_one e⟩

/-! ## Bytes under word stores -/

theorem in_span {a y : Word} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (h1 : a.toNat ≤ y.toNat)
    (h2 : y.toNat < a.toNat + n) : ∃ i < n, y = a + UInt64.ofNat i :=
  ⟨y.toNat - a.toNat, by omega, by
    apply UInt64.toNat_inj.mp
    rw [toNat_add_small _ _ (by have := y.toNat_lt; omega)]
    omega⟩

theorem writeLittle_bytes_eq (m1 m2 : Memory) (a v y : Word) :
    ∀ n, (m1.bytes y = m2.bytes y ∨ ∃ i < n, y = a + UInt64.ofNat i) →
      (m1.writeLittle a v n).bytes y = (m2.writeLittle a v n).bytes y
  | 0, h => by
    rcases h with h | ⟨i, hi, _⟩
    · exact h
    · exact absurd hi (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [Memory.writeLittle, Memory.writeByte]
    by_cases hy : y = a + UInt64.ofNat n
    · simp [hy]
    · simp only [beq_iff_eq, hy, ↓reduceIte]
      apply writeLittle_bytes_eq m1 m2 a v y n
      rcases h with h | ⟨i, hi, e⟩
      · exact .inl h
      · refine .inr ⟨i, ?_, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
        · exact h'
        · exact absurd (h' ▸ e) hy

/-- A word store gives equal bytes on memories equal at the byte, and inside its own span. -/
theorem write_bytes_eq (m1 m2 : Memory) {a y : Word} (v : Word) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (h : m1.bytes y = m2.bytes y ∨ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 8)) :
    (m1.write .w64 a v).bytes y = (m2.write .w64 a v).bytes y :=
  writeLittle_bytes_eq m1 m2 a v y 8 (h.imp_right fun h => in_span ha h.1 h.2)

theorem store_bytes_eq (base y : Word) : ∀ (m1 m2 : Memory) (k : Nat) (ws : List Word),
    base.toNat + 8 * (k + ws.length) ≤ 2 ^ 64 →
    (m1.bytes y = m2.bytes y ∨ (base.toNat + 8 * k ≤ y.toNat ∧ y.toNat < base.toNat + 8 * (k + ws.length))) →
    (Rt.storeWordsFrom m1 base k ws).bytes y = (Rt.storeWordsFrom m2 base k ws).bytes y
  | _, _, _, [], _, h => by
    rcases h with h | h
    · exact h
    · simp only [List.length_nil, Nat.add_zero] at h; omega
  | m1, m2, k, w :: ws, hfit, h => by
    simp only [List.length_cons] at hfit h
    simp only [Rt.storeWordsFrom]
    have hk : (base + UInt64.ofNat (8 * k)).toNat = base.toNat + 8 * k := toNat_add_small _ _ (by omega)
    apply store_bytes_eq base y _ _ (k + 1) ws (by omega)
    by_cases hy : base.toNat + 8 * k ≤ y.toNat ∧ y.toNat < base.toNat + 8 * k + 8
    · exact .inl (write_bytes_eq _ _ _ (by rw [hk]; omega) (.inr (by rw [hk]; exact hy)))
    · rcases h with h | h
      · exact .inl (write_bytes_eq _ _ _ (by rw [hk]; omega) (.inl h))
      · exact .inr (by omega)

theorem store_bytes_out (base y : Word) : ∀ (m : Memory) (k : Nat) (ws : List Word),
    base.toNat + 8 * (k + ws.length) < 2 ^ 64 →
    (y.toNat < base.toNat + 8 * k ∨ base.toNat + 8 * (k + ws.length) ≤ y.toNat) →
    (Rt.storeWordsFrom m base k ws).bytes y = m.bytes y
  | _, _, [], _, _ => rfl
  | m, k, w :: ws, hfit, h => by
    simp only [List.length_cons] at hfit h
    simp only [Rt.storeWordsFrom]
    have hk : (base + UInt64.ofNat (8 * k)).toNat = base.toNat + 8 * k := toNat_add_small _ _ (by omega)
    rw [store_bytes_out base y _ (k + 1) ws (by omega) (by omega)]
    exact write_bytes_out _ _ _ _ _ (by rw [hk]; show _ + 8 < _; omega) (by rw [hk]; show _ ∨ _ + 8 ≤ _; omega)

theorem read64_byte' (m : Memory) (a : Word) {i : Nat} (hi : i < 8) :
    ((m.read .w64 a) >>> UInt64.ofNat (8 * i)).toUInt8 = m.bytes (a + UInt64.ofNat i) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hshift : ((UInt64.ofNat (8 * i)).toBitVec % 64).toNat = 8 * i := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat (8 * i)).toNat % 64 = 8 * i
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * i < UInt64.size by simp [UInt64.size]; omega),
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_setWidth, hb,
    decide_true, Bool.true_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hshift]
  rw [X86.Memory.read, Xv.Select.Proof.readLittle_bit _ _ _ _ (by decide)]
  have h1 : (8 * i + b) / 8 = i := by omega
  have h2 : (8 * i + b) % 8 = b := by omega
  have h3 : 8 * i + b < 8 * X86.Width.bytes .w64 := by simp [X86.Width.bytes]; omega
  simp only [h1, h2, h3, decide_true, Bool.true_and]

/-- Storing a word read from the same place leaves every byte. -/
theorem write_back_bytes (m : Memory) (a y : Word) : (m.write .w64 a (m.read .w64 a)).bytes y = m.bytes y := by
  by_cases h : ∃ i < 8, y = a + UInt64.ofNat i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [show m.write .w64 a (m.read .w64 a) = m.writeLittle a (m.read .w64 a) 8 from rfl,
      Memory.writeLittle_bytes m a _ (by decide) hi, read64_byte' m a hi]
  · exact Memory.writeLittle_bytes_outside m a _ y 8 (fun i hi e => h ⟨i, hi, e⟩)

theorem store_back (base : Word) : ∀ (m : Memory) (k : Nat) (ws : List Word),
    (∀ j (hj : j < ws.length), m.read .w64 (base + UInt64.ofNat (8 * (k + j))) = ws[j]) →
    ∀ y, (Rt.storeWordsFrom m base k ws).bytes y = m.bytes y
  | _, _, [], _, _ => rfl
  | m, k, w :: ws, h, y => by
    simp only [Rt.storeWordsFrom]
    have e0 : m.read .w64 (base + UInt64.ofNat (8 * k)) = w := by
      have := h 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using this
    have hb : ∀ y, (m.write .w64 (base + UInt64.ofNat (8 * k)) w).bytes y = m.bytes y := fun y => by
      rw [← e0]; exact write_back_bytes m _ y
    rw [store_back base _ (k + 1) ws (fun j hj => ?_) y, hb y]
    rw [show (m.write .w64 (base + UInt64.ofNat (8 * k)) w).read .w64 (base + UInt64.ofNat (8 * (k + 1 + j))) =
        m.read .w64 (base + UInt64.ofNat (8 * (k + 1 + j))) from
      Memory.readLittle_congr _ _ _ _ (fun o _ => hb _)]
    have := h (j + 1) (by simp; omega)
    rw [show k + (j + 1) = k + 1 + j by omega] at this
    simpa using this

theorem natLimbs_value (n : Nat) : Rt.limbsToNatList (Rt.natLimbs n) = n := by
  rw [IxCC.Rt.NatCells.limbsToNatList_eq_toNat]
  unfold Rt.natLimbs
  rw [Array.toArray_toList, IxCC.NatLib.toNat_ofNat]

theorem setStep {P : ShellAt} {c : Core} {a a' : Word} {r : GPR} {v : Word}
    (g : Goes P c a (c.setReg r v) a') :
    ∃ d, Goes P c a d a' ∧ d.readReg r = v ∧ (∀ r', r' ≠ r → d.readReg r' = c.readReg r') ∧ d.memory = c.memory :=
  ⟨_, g, by simp [rd_set], fun _ h => rd_set_ne c v h, rfl⟩

theorem storeStep {P : ShellAt} {c : Core} {a a' : Word} {m : Memory}
    (g : Goes P c a { c with memory := m } a') :
    ∃ d, Goes P c a d a' ∧ (∀ r, d.readReg r = c.readReg r) ∧ d.memory = m :=
  ⟨_, g, fun _ => rfl, rfl⟩

section Cells

variable {input : X86.Exe.Input} (ce : Certified input)

/-- `clsLoop`/`clsTest`/`clsNext`: the table entries from `i` on scanned for `need` words. -/
theorem cls_loop (m : Memory) {T need : Nat} (hneed : need < 2 ^ 64)
    (htab : ∀ i < maxClass, m.read64 (UInt64.ofNat (T + 8 * i)) = UInt64.ofNat (classWords (i + 1))) :
    ∀ (k i : Nat) (c : Core), i + k = maxClass → c.memory = m → c.readReg .rcx = UInt64.ofNat i →
      c.readReg .rax = UInt64.ofNat need → c.readReg .rdi = UInt64.ofNat T →
      ((List.range' (i + 1) k).find? (fun c => decide (need ≤ classWords c)) = none →
        ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 72 0) c' ((cellsAt ce).addr 40 0) ∧ c'.memory = m) ∧
      (∀ cls, (List.range' (i + 1) k).find? (fun c => decide (need ≤ classWords c)) = some cls →
        ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 72 0) c' ((cellsAt ce).addr 75 0) ∧ c'.memory = m ∧
          c'.readReg .rcx = UInt64.ofNat (cls - 1) ∧ c'.readReg .rdx = UInt64.ofNat (classWords cls) ∧
          ∀ r, r ∉ [GPR.rcx, .rdx] → c'.readReg r = c.readReg r) := by
  have hbL := cells_lt ce (b := 72)
  have kL : blockAt (cellsAt ce).prog 72 = _ := CBk.block_clsLoop (cellsSpec ce)
  have hbT := cells_lt ce (b := 73)
  have kT : blockAt (cellsAt ce).prog 73 = _ := CBk.block_clsTest (cellsSpec ce)
  have hbN := cells_lt ce (b := 74)
  have kN : blockAt (cellsAt ce).prog 74 = _ := CBk.block_clsNext (cellsSpec ce)
  have hmc : maxClass = 71 := rfl
  intro k
  induction k with
  | zero =>
    intro i c hi hm hcx _ _
    have g := goes_cmpI' hbL (j := 0) (by rw [kL]; try rfl) (by rw [kL]; try rfl) c True
      (by rw [holds_eq, sx_small (by decide), hcx, show i = maxClass by omega]; simp) (by decide) (by decide)
    simp only [↓reduceIte] at g
    refine ⟨fun _ => ⟨c, g, hm⟩, fun cls h => ?_⟩
    simp at h
  | succ k ih =>
    intro i c hi hm hcx hax hdi
    have hi71 : i < 71 := by omega
    have g0 := goes_cmpI' hbL (j := 0) (by rw [kL]; try rfl) (by rw [kL]; try rfl) c False
      (by rw [holds_eq, sx_small (by decide), hcx, beq_ofNat _ (by decide), toNat_small (by omega)]; simp; omega)
      (by decide) (by decide)
    simp only [↓reduceIte] at g0
    have hcw := classWords_le (i + 1) (by omega)
    have hev : (CB.atIdx .rdi 0 .rcx .eight).eval c = UInt64.ofNat (T + 8 * i) := by
      show c.readReg .rdi + c.readReg .rcx * 8 + signExtend32 (UInt32.ofNat 0) = _
      rw [sx_small (by decide), hdi, hcx, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul,
        ← UInt64.ofNat_add, ← UInt64.ofNat_add]
      exact congrArg UInt64.ofNat (by omega)
    have g1 := goes_load64F hbT (j := 0) (r := .rdx) (a := CB.atIdx .rdi 0 .rcx .eight)
      (v := UInt64.ofNat (classWords (i + 1))) (by rw [kT]; try rfl) c (by rw [hev, hm]; exact htab i (by omega))
    let c1 := c.setReg .rdx (UInt64.ofNat (classWords (i + 1)))
    have g2 := goes_cmpR' hbT (j := 1) (by rw [kT]; try rfl) (by rw [kT]; try rfl) c1 (need ≤ classWords (i + 1))
      (by
        rw [holds_unsignedGe]
        simp only [c1, rd_set, reduceCtorEq, ↓reduceIte, hax, toNat_small hneed, toNat_small (show classWords (i + 1) < 2 ^ 64 by omega)])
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
      refine ⟨c1, g0.trans (g1.trans g2), hm, by simp [c1, rd_set, hcx], by simp [c1, rd_set], fun r hr => ?_⟩
      have : r ≠ .rdx := fun e => hr (by rw [e]; simp)
      simp [c1, rd_set, this]
    · simp only [hok, ↓reduceIte] at g2 hfind
      let c2 := c1.setReg .rcx (c1.readReg .rcx + signExtend32 (UInt32.ofNat 1))
      have g3 : Goes (cellsAt ce) c1 ((cellsAt ce).addr 74 0) c2 ((cellsAt ce).addr 72 0) :=
        (goes_alu hbN (j := 0) (op := .add) (r := .rcx) (src := .imm (UInt32.ofNat 1)) (by rw [kN]; try rfl) c1).trans
          (goes_jmp hbN (by rw [kN]; try rfl) (by decide) (by rw [kN]; try rfl) _)
      have ih' := ih (i + 1) c2 (by omega) hm (by simp only [c2, c1, rd_set, ↓reduceIte, reduceCtorEq, hcx]; rw [sx1, ← UInt64.ofNat_add])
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

/-- The numeral read with less than one limb of room below the limit: the first nonzero chunk
needs a limb, and growing reports heap exhaustion. No byte moves. -/
theorem accum_low {w : Word} {lim : Nat} (hlim : lim < 2 ^ 62) (hw : w.toNat < 2 ^ 62)
    (hlo : lim < w.toNat + 32) :
    ∀ (k : Nat) (ds : List Nat) (c : Core), ds.length < k → Digits ds → 0 < digVal 0 ds →
      (∀ j (hj : j < ds.length), c.memory.bytes (c.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j]) →
      c.memory.bytes (c.readReg .rsi + UInt64.ofNat ds.length) = 0 →
      c.readReg .r8 = w → c.readReg .r9 = UInt64.ofNat lim → c.readReg .r10 = UInt64.ofNat 0 →
      ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 59 0) c' ((cellsAt ce).addr 40 0) ∧
        ∀ y, c'.memory.bytes y = c.memory.bytes y := by
  intro k
  induction k with
  | zero => intro ds _ h; omega
  | succ k ih =>
    intro ds c hk hdig hpos hbytes hnul hr8 hr9 h10
    have hne : ds ≠ [] := by
      intro e; subst e; exact absurd hpos (by show ¬ 0 < 0; omega)
    have hdl : 1 ≤ ds.length := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    obtain ⟨c1, g1, m1, bx1, cx1, di1, si1, k1⟩ := chunk_start ce c hdig hbytes hnul
    have g2 := (chunk_end ce c1 (show min 19 ds.length < 2 ^ 64 by omega) bx1).2 (by omega)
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
      simp only [c2, rd_set, this, ↓reduceIte]
      exact k1 r hr
    obtain ⟨c3, g3, -, cx3, fr3, k3⟩ := ma_loop ce (w := w) (n := 0) (mlt := 10 ^ min 19 ds.length) hmlt
      (by omega) [] 0 (digVal 0 (ds.take 19)) c2 (fun _ => 0) (by simp) hch64 (by simp [c2, rd_set])
      (by rw [hk2 _ (by decide), h10]) (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact cx1)
      (by simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact di1) (by rw [hk2 _ (by decide), hr8])
      (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj => absurd hj (Nat.not_lt_zero _))
    have hm3 : ∀ y, c3.memory.bytes y = c.memory.bytes y := fun y => by
      rw [fr3 y (by omega)]; simp only [c2, mem_set]; rw [m1]
    have hk3 : ∀ r, r ∉ rAccum → c3.readReg r = c.readReg r := fun r hr => by
      rw [k3 r (not_mem_of (by decide) hr), hk2 r (not_mem_of (by decide) hr)]
    have hsi3 : c3.readReg .rsi = c.readReg .rsi + UInt64.ofNat (min 19 ds.length) := by
      rw [k3 _ (by decide)]; simp only [c2, rd_set, reduceCtorEq, ↓reduceIte]; exact si1
    have tail := ma_tail ce c3 (w := w) (n := 0) (lim := lim) (cy := digVal 0 (ds.take 19))
      (by rw [hk3 _ (by decide), hr8]) (by rw [hk3 _ (by decide), hr9]) (by omega)
      (by rw [k3 _ (by decide), hk2 _ (by decide), h10]) cx3 hch64 (by omega)
    by_cases hz : digVal 0 (ds.take 19) = 0
    · have hrest : 0 < digVal 0 (ds.drop 19) := by
        have := digVal_split ds 19
        rw [hz, Nat.zero_mul, Nat.zero_add] at this
        omega
      have hlen : 19 ≤ ds.length := by
        apply Nat.le_of_not_lt
        intro hl
        rw [List.drop_of_length_le (by omega)] at hrest
        exact absurd hrest (by show ¬ 0 < 0; omega)
      obtain ⟨c', g', hm'⟩ := ih (ds.drop 19) c3 (by simp; omega)
        (fun x hx => hdig x (List.mem_of_mem_drop hx)) hrest
        (fun j hj => by
          have hj' : 19 + j < ds.length := by simp at hj; omega
          rw [hsi3, add_ofNat_ofNat, hm3, show min 19 ds.length + j = 19 + j by omega, hbytes (19 + j) hj']
          simp)
        (by
          rw [hsi3, add_ofNat_ofNat, hm3, List.length_drop,
            show min 19 ds.length + (ds.length - 19) = ds.length by omega]
          exact hnul)
        (by rw [hk3 _ (by decide), hr8]) (by rw [hk3 _ (by decide), hr9])
        (by rw [k3 _ (by decide), hk2 _ (by decide), h10])
      exact ⟨c', g1.trans (g2.trans (g3.trans ((tail.1 hz).trans g'))), fun y => (hm' y).trans (hm3 y)⟩
    · obtain ⟨c4, g4, m4⟩ := tail.2.1 hz (by omega)
      exact ⟨c4, g1.trans (g2.trans (g3.trans g4)), fun y => by rw [m4, hm3]⟩

theorem eval_idx8 (c : Core) {r : GPR} {i : IndexReg} {d j : Nat} {x : Word} (hd : d < 2 ^ 31)
    (hr : c.readReg r = x) (hi : c.readReg i.gpr = UInt64.ofNat j) :
    (CB.atIdx r d i .eight).eval c = x + UInt64.ofNat (d + 8 * j) := by
  show c.readReg r + c.readReg i.gpr * 8 + signExtend32 (UInt32.ofNat d) = _
  rw [sx_small hd, hr, hi, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_mul,
    UInt64.add_assoc, ← UInt64.ofNat_add]
  exact congrArg (x + UInt64.ofNat ·) (by omega)

/-- The words `cellWrite` stores: the header, size and capacity of the cell at `w`, the cell's
address in the slot at `s`, and the advanced bump pointer at `bA`. -/
def cellMem (m : Memory) (w : Word) (cls nL : Nat) (s bA : Word) : Memory :=
  ((((m.write .w64 w ((UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray))).write .w64
    (w + UInt64.ofNat 8) (UInt64.ofNat nL)).write .w64 (w + UInt64.ofNat 16)
    (UInt64.ofNat (classWords cls - 3))).write .w64 s w).write .w64 bA (w + UInt64.ofNat (classBytes cls))

/-- `cls0` to `cellWrite`: the least class for `3 + nL` words, heap exhaustion when there is none
or when its bytes cross the limit, else the cell's words stored and `placeNext`. -/
theorem cell_tail (c : Core) {w : Word} {lim nL i : Nat} (hlim : lim < 2 ^ 62)
    (hfit : w.toNat + 24 + 8 * nL ≤ lim)
    (hf : FileIn (cellsAt ce) c.memory) (hr8 : c.readReg .r8 = w) (hr9 : c.readReg .r9 = UInt64.ofNat lim)
    (h10 : c.readReg .r10 = UInt64.ofNat nL) (h15 : c.readReg .r15 = UInt64.ofNat i) :
    (Rt.Rc.classFor (3 + nL) = none →
      ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 71 0) c' ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
    ∀ cls, Rt.Rc.classFor (3 + nL) = some cls →
      (lim < w.toNat + classBytes cls →
        ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 71 0) c' ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
      (w.toNat + classBytes cls ≤ lim →
        ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 71 0) c' ((cellsAt ce).addr 57 0) ∧
          c'.memory = cellMem c.memory w cls nL (c.readReg .rbp + UInt64.ofNat (8 * i))
            (c.readReg .r14 + UInt64.ofNat 24) ∧
          c'.readReg .r8 = w + UInt64.ofNat (classBytes cls) ∧
          ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi, .r8] → c'.readReg r = c.readReg r) := by
  have hb := cells_lt ce (b := 71)
  have k : blockAt (cellsAt ce).prog 71 = _ := CBk.block_cls0 (cellsSpec ce)
  let T := classTableAt input.arity (fileBase + ce.plan.placement.dataOffset)
  let c0 := ((c.setReg .rax (c.readReg .r10 + UInt64.ofNat 3)).setReg .rdi (UInt64.ofNat T)).setReg .rcx
    (UInt64.ofNat 0)
  have g0 : Goes (cellsAt ce) c ((cellsAt ce).addr 71 0) c0 ((cellsAt ce).addr 72 0) := by
    have e := goes_lea hb (j := 0) (r := .rax) (a := SB.at_ .r10 3) (by rw [k]; try rfl) c
    rw [eval_atd c .r10 (by decide)] at e
    exact e.trans ((goes_movI hb (j := 1) (r := .rdi) (v := T) (by rw [k]; try rfl) _).trans
      ((goes_movI hb (j := 2) (r := .rcx) (v := 0) (by rw [k]; try rfl) _).trans
      (goes_jmp hb (by rw [k]; try rfl) (by decide) (by rw [k]; try rfl) _)))
  have hL := cls_loop ce c.memory (T := T) (need := 3 + nL) (by omega)
    (fun i hi => table_read ce hf hi) Rt.Rc.maxClass 0 c0 (by simp) rfl (by simp [c0, rd_set])
    (by simp only [c0, rd_set, reduceCtorEq, ↓reduceIte, h10]; rw [← UInt64.ofNat_add, Nat.add_comm])
    (by simp [c0, rd_set])
  rw [Nat.zero_add, ← classFor_scan _ (by omega)] at hL
  have hk0 : ∀ r, r ∉ [GPR.rax, .rcx, .rdi] → c0.readReg r = c.readReg r := fun r hr => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    simp [c0, rd_set, hr.1, hr.2.1, hr.2.2]
  refine ⟨fun h => ?_, fun cls h => ?_⟩
  · obtain ⟨c', g', hm'⟩ := hL.1 h
    exact ⟨c', g0.trans g', hm'⟩
  obtain ⟨c1, g1, hm1, hcx1, hdx1, hk1⟩ := hL.2 cls h
  obtain ⟨hc1, hcM, hneed, -⟩ := Rt.Rc.classFor_spec h
  have hcw := classWords_le cls hcM
  have hcb : classBytes cls = 8 * classWords cls := rfl
  have hk1' : ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi] → c1.readReg r = c.readReg r := fun r hr => by
    rw [hk1 r (not_mem_of (by decide) hr), hk0 r (not_mem_of (by decide) hr)]
  have hbF := cells_lt ce (b := 75)
  have kF : blockAt (cellsAt ce).prog 75 = _ := CBk.block_clsFound (cellsSpec ce)
  have hev : (CB.atIdx .r8 0 .rdx .eight).eval c1 = w + UInt64.ofNat (0 + 8 * classWords cls) :=
    eval_idx8 c1 (i := .rdx) (by decide) (by rw [hk1' _ (by decide), hr8]) hdx1
  let c2 := c1.setReg .rdi (w + UInt64.ofNat (0 + 8 * classWords cls))
  have hdi2 : (c2.readReg .rdi).toNat = w.toNat + classBytes cls := by
    simp only [c2, rd_set, ↓reduceIte]
    rw [toNat_add_small _ _ (by omega)]
    omega
  have g2 := (goes_lea hbF (j := 0) (r := .rdi) (a := CB.atIdx .r8 0 .rdx .eight) (by rw [kF]; try rfl) c1)
  rw [hev] at g2
  have g3 := goes_cmpR' hbF (j := 1) (by rw [kF]; try rfl) (by rw [kF]; try rfl) c2 (lim < w.toNat + classBytes cls)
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
  have kW : blockAt (cellsAt ce).prog 76 = _ := CBk.block_cellWrite (cellsSpec ce)
  have x2 : ∀ r, r ∉ [GPR.rax, .rcx, .rdx, .rdi] → c2.readReg r = c.readReg r := fun r hr => by
    rw [rd_set_ne c1 _ (ne_of_not_mem hr (by decide)), hk1' r hr]
  have hcx2 : c2.readReg .rcx = UInt64.ofNat (cls - 1) := by rw [rd_set_ne c1 _ (by decide)]; exact hcx1
  have hdx2 : c2.readReg .rdx = UInt64.ofNat (classWords cls) := by rw [rd_set_ne c1 _ (by decide)]; exact hdx1
  have hdi2' : c2.readReg .rdi = w + UInt64.ofNat (classBytes cls) := by
    simp only [c2, rd_set, ↓reduceIte, Nat.zero_add]; rfl
  have hcls : UInt64.ofNat (cls - 1) + UInt64.ofNat 1 = UInt64.ofNat cls := by
    rw [← UInt64.ofNat_add]; exact congrArg UInt64.ofNat (by omega)
  -- lea rax, [rcx + 1]
  obtain ⟨d1, s1, a1, k1, m1⟩ := setStep (goes_lea hbW (j := 0) (r := .rax) (a := SB.at_ .rcx 1)
    (by rw [kW]; try rfl) c2)
  rw [eval_atd c2 .rcx (by decide), hcx2, hcls] at a1
  -- shl rax, 8
  obtain ⟨d2, s2, a2, k2, m2⟩ := setStep (ShellAt.goes_shl8 hbW (j := 1) (r := .rax) (by rw [kW]; try rfl) d1)
  rw [a1] at a2
  -- add rax, tag
  obtain ⟨d3, s3, a3, k3, m3⟩ := setStep (goes_alu hbW (j := 2) (op := .add) (r := .rax)
    (src := .imm (UInt32.ofNat (65536 * X86.ELFRodata.tagLimbArray))) (by rw [kW]; try rfl) d2)
  simp only [AluOp.eval, AluSource.eval, a2, sx_small (show 65536 * X86.ELFRodata.tagLimbArray < 2 ^ 31 by decide)]
    at a3
  have r3 : ∀ r, r ≠ .rax → d3.readReg r = c2.readReg r := fun r h => by rw [k3 r h, k2 r h, k1 r h]
  -- mov [r8], rax
  obtain ⟨d4, s4, k4, m4⟩ := storeStep (goes_store64F hbW (j := 3) (a := SB.at_ .r8 0) (r := .rax)
    (by rw [kW]; try rfl) d3)
  rw [eval_at0 d3 .r8, r3 _ (by decide), x2 _ (by decide), hr8, a3] at m4
  -- mov [r8 + 8], r10
  obtain ⟨d5, s5, k5, m5⟩ := storeStep (goes_store64F hbW (j := 4) (a := SB.at_ .r8 8) (r := .r10)
    (by rw [kW]; try rfl) d4)
  rw [eval_atd d4 .r8 (by decide), k4, k4, r3 _ (by decide), r3 _ (by decide), x2 _ (by decide),
    x2 _ (by decide), hr8, h10] at m5
  -- mov rax, rdx
  obtain ⟨d6, s6, a6, k6, m6⟩ := setStep (goes_movR hbW (j := 5) (d := .rax) (s := .rdx) (by rw [kW]; try rfl) d5)
  rw [k5, k4, r3 _ (by decide), hdx2] at a6
  -- sub rax, 3
  obtain ⟨d7, s7, a7, k7, m7⟩ := setStep (goes_alu hbW (j := 6) (op := .sub) (r := .rax)
    (src := .imm (UInt32.ofNat 3)) (by rw [kW]; try rfl) d6)
  simp only [AluOp.eval, AluSource.eval, a6, sx_small (show 3 < 2 ^ 31 by decide)] at a7
  rw [ofNat_sub (by omega) (by omega)] at a7
  have r7 : ∀ r, r ≠ .rax → d7.readReg r = c2.readReg r := fun r h => by
    rw [k7 r h, k6 r h, k5, k4, r3 r h]
  -- mov [r8 + 16], rax
  obtain ⟨d8, s8, k8, m8⟩ := storeStep (goes_store64F hbW (j := 7) (a := SB.at_ .r8 16) (r := .rax)
    (by rw [kW]; try rfl) d7)
  rw [eval_atd d7 .r8 (by decide), r7 _ (by decide), x2 _ (by decide), hr8, a7] at m8
  -- mov [rbp + 8 r15], r8
  obtain ⟨d9, s9, k9, m9⟩ := storeStep (goes_store64F hbW (j := 8) (a := CB.atIdx .rbp 0 .r15 .eight) (r := .r8)
    (by rw [kW]; try rfl) d8)
  rw [eval_idx8 d8 (i := .r15) (by decide) (by rw [k8, r7 _ (by decide), x2 _ (by decide)])
    (by show d8.readReg .r15 = _; rw [k8, r7 _ (by decide), x2 _ (by decide), h15]),
    k8, r7 _ (by decide), x2 _ (by decide), hr8, Nat.zero_add] at m9
  -- mov r8, rdi
  obtain ⟨d10, s10, a10, k10, m10⟩ := setStep (goes_movR hbW (j := 9) (d := .r8) (s := .rdi)
    (by rw [kW]; try rfl) d9)
  rw [k9, k8, r7 _ (by decide), hdi2'] at a10
  -- mov [r14 + 24], r8
  obtain ⟨d11, s11, k11, m11⟩ := storeStep (goes_store64F hbW (j := 10) (a := SB.at_ .r14 24) (r := .r8)
    (by rw [kW]; try rfl) d10)
  rw [eval_atd d10 .r14 (by decide), a10, k10 _ (by decide), k9, k8, r7 _ (by decide), x2 _ (by decide)] at m11
  have s12 := goes_jmp hbW (by rw [kW]; try rfl) (by decide) (by rw [kW]; try rfl) d11
  refine ⟨d11, g0.trans (g1.trans (g2.trans (g3.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans
    (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans s12)))))))))))))), ?_, ?_, ?_⟩
  · rw [m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    have : c2.memory = c.memory := by simp only [c2, mem_set]; exact hm1
    rw [this]
    rfl
  · rw [k11, a10]
  · intro r hr
    have h8r : r ≠ .r8 := ne_of_not_mem hr (by decide)
    have hax : r ≠ .rax := ne_of_not_mem hr (by decide)
    rw [k11, k10 r h8r, k9, k8, r7 r hax, x2 r (not_mem_of (by decide) hr)]

/-! ## The model's leaf cell -/

theorem leafClass_eq (k : Nat) : Rt.leafClass k = Rt.Rc.classFor (3 + k) := by
  unfold Rt.leafClass Rt.Rc.Array.wordArrayWords
  rfl

theorem placeLeaf_eq {ctx : Word} {m : Memory} {n : Nat} {w : Word} {lim : Nat} (hlim : lim < 2 ^ 64)
    (hb : m.read .w64 (Rt.Rc.Procs.bumpAddress ctx) = w)
    (hl : m.read .w64 (Rt.Rc.Procs.limitAddress ctx) = UInt64.ofNat lim) :
    Rt.placeLeaf ctx m n = match Rt.Rc.classFor (3 + (Rt.natLimbs n).length) with
      | none => none
      | some cls => if w.toNat + classBytes cls ≤ lim then
          some (w, Rt.storeWordsFrom (m.write .w64 (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls)))
            w 0 (Rt.leafCellWords cls (Rt.natLimbs n)))
        else none := by
  simp only [Rt.placeLeaf, leafClass_eq, hb, hl, toNat_small hlim]
  rcases Rt.Rc.classFor (3 + (Rt.natLimbs n).length) with _ | cls
  · rfl
  · by_cases h : w.toNat + classBytes cls ≤ lim <;> simp [h]

theorem placeLeaf_none {ctx : Word} {m : Memory} {n : Nat} {w : Word} {lim : Nat} (hlim : lim < 2 ^ 64)
    (hb : m.read .w64 (Rt.Rc.Procs.bumpAddress ctx) = w)
    (hl : m.read .w64 (Rt.Rc.Procs.limitAddress ctx) = UInt64.ofNat lim)
    (h : ∀ cls, Rt.Rc.classFor (3 + (Rt.natLimbs n).length) = some cls → lim < w.toNat + classBytes cls) :
    Rt.placeLeaf ctx m n = none := by
  rw [placeLeaf_eq hlim hb hl]
  rcases hc : Rt.Rc.classFor (3 + (Rt.natLimbs n).length) with _ | cls
  · rfl
  · have := h cls hc
    simp only [show ¬ w.toNat + classBytes cls ≤ lim by omega, ↓reduceIte]

theorem store_three (X : Memory) (w a b d : Word) (L : List Word) :
    Rt.storeWordsFrom X w 0 (a :: b :: d :: L) = Rt.storeWordsFrom (Rt.storeWordsFrom X w 0 [a, b, d]) w 3 L := rfl

theorem store_three' (X : Memory) (w a b d : Word) :
    Rt.storeWordsFrom X w 0 [a, b, d] =
      ((X.write .w64 w a).write .w64 (w + UInt64.ofNat 8) b).write .w64 (w + UInt64.ofNat 16) d := by
  have h0 : w + UInt64.ofNat (8 * 0) = w := UInt64.add_zero w
  show ((X.write .w64 (w + UInt64.ofNat (8 * 0)) a).write .w64 (w + UInt64.ofNat (8 * (0 + 1))) b).write .w64
    (w + UInt64.ofNat (8 * (0 + 1 + 1))) d = _
  rw [h0]

/-- The registers placing a cell moves. -/
abbrev rCell : List GPR := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r10]

theorem write_out' {M : Memory} {a v y : Word} (h : ∀ j < 8, y ≠ a + UInt64.ofNat j) :
    (M.write .w64 a v).bytes y = M.bytes y :=
  Memory.writeLittle_bytes_outside M a v y 8 h

theorem write_eq' {m1 m2 : Memory} {a v y : Word} (h : m1.bytes y = m2.bytes y ∨ ∃ j < 8, y = a + UInt64.ofNat j) :
    (m1.write .w64 a v).bytes y = (m2.write .w64 a v).bytes y :=
  writeLittle_bytes_eq m1 m2 a v y 8 h

/-- The machine's cell (limbs in place, then header, size and capacity, the slot word and the bump
pointer) against the model's (the bump pointer, then the cell's words), off the slot bytes `S`. -/
theorem cell_bytes {M m : Memory} {w sA bA hdr sz cap nb : Word} {L : List Word} {lim : Nat}
    {S : Word → Prop} (hlim : lim < 2 ^ 62) (hfit : w.toNat + 24 + 8 * L.length ≤ lim)
    (hbAw : bA.toNat + 8 ≤ w.toNat) (hW : WordsAt M w L.length (fun j => L.getD j 0))
    (hM : ∀ y, ¬ S y → (y.toNat < w.toNat + 24 ∨ w.toNat + 24 + 8 * L.length ≤ y.toNat) →
      M.bytes y = m.bytes y)
    (hSs : ∀ j < 8, S (sA + UInt64.ofNat j)) :
    ∀ y, ¬ S y → (((Rt.storeWordsFrom M w 0 [hdr, sz, cap]).write .w64 sA w).write .w64 bA nb).bytes y =
      (Rt.storeWordsFrom (m.write .w64 bA nb) w 0 (hdr :: sz :: cap :: L)).bytes y := by
  intro y hy
  have hns : ∀ j < 8, y ≠ sA + UInt64.ofNat j := fun j hj e => hy (e ▸ hSs j hj)
  have hwl : w.toNat < 2 ^ 62 := by omega
  rw [write_eq' (.inl (write_out' hns)), store_three (m.write .w64 bA nb) w hdr sz cap L]
  by_cases hl : w.toNat + 24 ≤ y.toNat ∧ y.toNat < w.toNat + 24 + 8 * L.length
  · rw [store_bytes_eq w y _ M 3 L (by omega) (.inr (by omega)), store_back w M 3 L (fun j hj => ?_) y]
    · rw [write_bytes_out _ _ _ _ _ (by show _ + 8 < _; omega) (.inr (by show _ + 8 ≤ _; omega)),
        store_bytes_out w y M 0 _ (by simp; omega) (.inr (by simp; omega))]
    · have := hW j hj
      unfold limbAddr at this
      simp only at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
      rw [show 8 * (3 + j) = 24 + 8 * j by omega]
      exact this
  · by_cases hb : ∃ j < 8, y = bA + UInt64.ofNat j
    · obtain ⟨j, hj, rfl⟩ := hb
      have hyt : (bA + UInt64.ofNat j).toNat = bA.toNat + j := toNat_add_small _ _ (by omega)
      rw [store_bytes_out w _ _ 3 L (by omega) (.inl (by rw [hyt]; omega)),
        store_bytes_out w _ _ 0 _ (by simp; omega) (.inl (by rw [hyt]; omega))]
      exact write_eq' (.inr ⟨j, hj, rfl⟩)
    · have hb' : ∀ j < 8, y ≠ bA + UInt64.ofNat j := fun j hj e => hb ⟨j, hj, e⟩
      rw [write_out' hb', store_bytes_out w y _ 3 L (by omega) (by omega)]
      apply store_bytes_eq w y M _ 0 _ (by simp; omega)
      by_cases hh : w.toNat ≤ y.toNat ∧ y.toNat < w.toNat + 24
      · exact .inr (by simp; omega)
      · exact .inl (by rw [hM y hy (by omega), write_out' hb'])

/-- **One argument placed** (`placeCell` to `placeNext`): argument `i`, the numeral `ds` at `p`,
read into limbs at the bump pointer `w` and placed as a leaf cell, against `Rt.placeLeaf` on a model
memory `m` that agrees with the machine off the bytes `S` (the argument slots). When the model has
no room, the shell reports heap exhaustion having moved only bytes in `[w, lim)`. -/
theorem cell_run (c : Core) {m : Memory} {ctx w A p : Word} {lim i : Nat} {ds : List Nat}
    {S : Word → Prop} (hlim : lim < 2 ^ 62) (hwl : w.toNat ≤ lim) (hfile : fileBase + ce.bytes.size ≤ w.toNat)
    (hf : FileIn (cellsAt ce) c.memory) (hr8 : c.readReg .r8 = w) (hr9 : c.readReg .r9 = UInt64.ofNat lim)
    (hr12 : c.readReg .r12 = A) (h15 : c.readReg .r15 = UInt64.ofNat i)
    (harg : c.memory.read64 (A + UInt64.ofNat (8 + 8 * i)) = p) (hdig : Digits ds) (hpos : 0 < digVal 0 ds)
    (hbytes : ∀ j (hj : j < ds.length), c.memory.bytes (p + UInt64.ofNat j) = UInt8.ofNat ds[j])
    (hnul : c.memory.bytes (p + UInt64.ofNat ds.length) = 0)
    (hout : ∀ j ≤ ds.length, (p + UInt64.ofNat j).toNat < w.toNat ∨ lim ≤ (p + UInt64.ofNat j).toNat)
    (hm : ∀ y, ¬ S y → c.memory.bytes y = m.bytes y)
    (hbw : m.read .w64 (Rt.Rc.Procs.bumpAddress ctx) = w)
    (hlw : m.read .w64 (Rt.Rc.Procs.limitAddress ctx) = UInt64.ofNat lim)
    (hbA : Rt.Rc.Procs.bumpAddress ctx = c.readReg .r14 + UInt64.ofNat 24)
    (hbAw : (c.readReg .r14).toNat + 32 ≤ w.toNat)
    (hSw : ∀ y, S y → y.toNat < w.toNat ∨ lim ≤ y.toNat)
    (hSb : ∀ j < 8, ¬ S (Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j))
    (hSs : ∀ j < 8, S (c.readReg .rbp + UInt64.ofNat (8 * i) + UInt64.ofNat j)) :
    match Rt.placeLeaf ctx m (digVal 0 ds) with
    | none => ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 58 0) c' ((cellsAt ce).addr 40 0) ∧
        ∀ y, (y.toNat < w.toNat ∨ lim ≤ y.toNat) → c'.memory.bytes y = c.memory.bytes y
    | some (v, m') => ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 58 0) c' ((cellsAt ce).addr 57 0) ∧
        v = w ∧ (∀ y, ¬ S y → c'.memory.bytes y = m'.bytes y) ∧
        c'.memory.read64 (c.readReg .rbp + UInt64.ofNat (8 * i)) = w ∧
        (∀ y, S y → (∀ j < 8, y ≠ c.readReg .rbp + UInt64.ofNat (8 * i) + UInt64.ofNat j) →
          c'.memory.bytes y = c.memory.bytes y) ∧
        c'.readReg .r8 = m'.read .w64 (Rt.Rc.Procs.bumpAddress ctx) ∧
        w.toNat < (c'.readReg .r8).toNat ∧ (c'.readReg .r8).toNat ≤ lim ∧
        (∀ y, (y.toNat < w.toNat ∨ lim ≤ y.toNat) →
          (∀ j < 8, y ≠ Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j) → m'.bytes y = m.bytes y) ∧
        ∀ r, r ∉ rCell → c'.readReg r = c.readReg r := by
  have hlim64 : lim < 2 ^ 64 := by omega
  -- placeCell: rsi := argv[i + 1], r10 := 0
  have hb58 := cells_lt ce (b := 58)
  have k58 : blockAt (cellsAt ce).prog 58 = _ := CBk.block_placeCell (cellsSpec ce)
  let c0 := (c.setReg .rsi p).setReg .r10 (UInt64.ofNat 0)
  have g0 : Goes (cellsAt ce) c ((cellsAt ce).addr 58 0) c0 ((cellsAt ce).addr 59 0) :=
    (goes_load64F hb58 (j := 0) (r := .rsi) (a := CB.atIdx .r12 8 .r15 .eight) (by rw [k58]; try rfl) c
      (by rw [eval_idx8 c (i := .r15) (by decide) hr12 h15]; exact harg)).trans
    ((goes_movI hb58 (j := 1) (r := .r10) (v := 0) (by rw [k58]; try rfl) _).trans
    (goes_jmp hb58 (by rw [k58]; try rfl) (by decide) (by rw [k58]; try rfl) _))
  have hk0 : ∀ r, r ∉ [GPR.rsi, .r10] → c0.readReg r = c.readReg r := fun r hr => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    simp [c0, rd_set, hr.1, hr.2]
  have hsi0 : c0.readReg .rsi = p := by simp [c0, rd_set]
  have hm0 : c0.memory = c.memory := rfl
  have hbytes0 : ∀ j (hj : j < ds.length), c0.memory.bytes (c0.readReg .rsi + UInt64.ofNat j) = UInt8.ofNat ds[j] :=
    fun j hj => by rw [hsi0, hm0]; exact hbytes j hj
  have hnul0 : c0.memory.bytes (c0.readReg .rsi + UInt64.ofNat ds.length) = 0 := by rw [hsi0, hm0]; exact hnul
  have r8_0 : c0.readReg .r8 = w := by rw [hk0 _ (by decide), hr8]
  have r9_0 : c0.readReg .r9 = UInt64.ofNat lim := by rw [hk0 _ (by decide), hr9]
  have r10_0 : c0.readReg .r10 = UInt64.ofNat 0 := by simp [c0, rd_set]
  by_cases hlo : lim < w.toNat + 24
  · -- less than one limb of room: heap exhaustion in both
    obtain ⟨c', g', hall⟩ := accum_low ce hlim (by omega) (by omega) (ds.length + 1) ds c0 (by omega) hdig hpos
      hbytes0 hnul0 r8_0 r9_0 r10_0
    rw [placeLeaf_none hlim64 hbw hlw (fun cls h => by
      obtain ⟨-, -, hn, -⟩ := Rt.Rc.classFor_spec h
      have : classBytes cls = 8 * classWords cls := rfl
      omega)]
    exact ⟨c', g0.trans g', fun y _ => hall y⟩
  -- at least one limb of room: `R` limbs fit below the limit
  have hR : w.toNat + 24 + 8 * ((lim - (w.toNat + 24)) / 8) ≤ lim := by omega
  have hR' : lim < w.toNat + 24 + 8 * ((lim - (w.toNat + 24)) / 8 + 1) := by omega
  generalize (lim - (w.toNat + 24)) / 8 = R at hR hR'
  have ha := accum_run ce hlim hR hR' (ds.length + 1) ds [] c0 (by omega) hdig top_nil (Nat.zero_le _) hbytes0
    hnul0 (fun j hj => by
      rw [hsi0]
      rcases hout j hj with h | h
      · exact .inl (by omega)
      · exact .inr (by omega)) r8_0 r9_0 r10_0 (fun j hj => absurd hj (Nat.not_lt_zero _))
  have e0 : Rt.limbsToNatList ([] : List Word) = 0 := rfl
  rw [e0, Nat.zero_mul, Nat.zero_add] at ha
  have hframe : ∀ y : Word, (y.toNat < w.toNat ∨ lim ≤ y.toNat) → ∀ n, w.toNat + 24 + 8 * n ≤ lim →
      Outside w n y := fun y hy n hn => by
    unfold Outside; omega
  by_cases hfitN : 2 ^ (64 * R) ≤ digVal 0 ds
  · -- more than `R` limbs: heap exhaustion in both
    have hfitR : ¬ digVal 0 ds < 2 ^ (64 * R) := by omega
    simp only [hfitR, ↓reduceIte] at ha
    obtain ⟨c', g', hfr⟩ := ha
    rw [placeLeaf_none hlim64 hbw hlw (fun cls h => by
      obtain ⟨-, -, hn, -⟩ := Rt.Rc.classFor_spec h
      have : classBytes cls = 8 * classWords cls := rfl
      have hlt := limbsToNatList_lt (Rt.natLimbs (digVal 0 ds))
      rw [natLimbs_value] at hlt
      have : R < (Rt.natLimbs (digVal 0 ds)).length := by
        apply Nat.lt_of_not_le
        intro hle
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
  have hc1 : ∀ y : Word, (y.toNat < w.toNat ∨ lim ≤ y.toNat) → c1.memory.bytes y = c.memory.bytes y :=
    fun y hy => hfr y (hframe y hy _ hfitL)
  have hf1 : FileIn (cellsAt ce) c1.memory := fun k hk => by
    have hk' : k < ce.bytes.size := hk
    rw [hc1 _ (.inl (by rw [toNat_small (by omega)]; omega))]
    exact hf k hk
  have hk1r : ∀ r, r ∉ [GPR.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r10] → c1.readReg r = c.readReg r := fun r hr => by
    rw [hk1 r hr, hk0 r (not_mem_of (by decide) hr)]
  have tail := cell_tail ce c1 hlim hfitL hf1 (by rw [hk1r _ (by decide), hr8]) (by rw [hk1r _ (by decide), hr9])
    h10 (by rw [hk1r _ (by decide), h15])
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
  have hcells : Rt.leafCellWords cls L = ((UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray)) ::
      UInt64.ofNat L.length :: UInt64.ofNat (classWords cls - 3) :: L := by
    unfold Rt.leafCellWords
    rw [leafHeader_eq cls (by unfold Rt.Rc.maxClass at hclM; omega), leafCap_eq]
    rfl
  rw [hcells]
  have hZ : cellMem c1.memory w cls L.length (c.readReg .rbp + UInt64.ofNat (8 * i)) (Rt.Rc.Procs.bumpAddress ctx) =
      ((Rt.storeWordsFrom c1.memory w 0 [(UInt64.ofNat cls <<< 8) + UInt64.ofNat (65536 * X86.ELFRodata.tagLimbArray),
        UInt64.ofNat L.length, UInt64.ofNat (classWords cls - 3)]).write .w64 (c.readReg .rbp + UInt64.ofNat (8 * i)) w).write .w64
        (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls)) := by
    unfold cellMem
    rw [store_three' c1.memory w]
  rw [hZ] at hm2
  have hSbS : ∀ y, S y → ∀ j < 8, y ≠ Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat j :=
    fun y hy j hj e => hSb j hj (e ▸ hy)
  have hnb : (w + UInt64.ofNat (classBytes cls)).toNat = w.toNat + classBytes cls := toNat_add_small _ _ (by omega)
  refine ⟨c2, g0.trans (g1.trans g2), trivial, fun y hy => ?_, ?_, fun y hy hns => ?_, ?_, by rw [hr82, hnb]; omega,
    by rw [hr82, hnb]; exact hc, fun y hy hnb' => ?_, fun r hr => ?_⟩
  · rw [hm2]
    exact cell_bytes hlim hfitL (by rw [hbAt]; omega) hW
      (fun y hy hO => by rw [hfr y hO]; exact hm y hy) hSs y hy
  · rw [hm2, write_read64_apart (w := .w64) (fun a ha b hb e => hSb b hb (e ▸ hSs a ha)), write_read64_same]
  · rw [hm2, write_out' (hSbS y hy), write_out' hns, store_bytes_out w y _ 0 _ (by simp; omega)
      (by rcases hSw y hy with h | h <;> simp <;> omega)]
    exact hc1 y (hSw y hy)
  · rw [hr82]
    symm
    rw [show Rt.storeWordsFrom (m.write .w64 (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls))) w 0 _ =
      _ from store_three _ _ _ _ _ _]
    show Memory.readLittle _ _ 8 = _
    rw [Memory.readLittle_congr _ (m.write .w64 (Rt.Rc.Procs.bumpAddress ctx) (w + UInt64.ofNat (classBytes cls))) _ 8
      (fun o ho => by
        have ht : (Rt.Rc.Procs.bumpAddress ctx + UInt64.ofNat o).toNat = (c.readReg .r14).toNat + 24 + o := by
          rw [toNat_add_small _ _ (by omega), hbAt]
        rw [store_bytes_out w _ _ 3 L (by omega) (.inl (by rw [ht]; omega)),
          store_bytes_out w _ _ 0 _ (by simp; omega) (.inl (by rw [ht]; omega))])]
    exact write_read64_same _ _ _
  · rw [store_three, store_bytes_out w y _ 3 L (by omega) (by omega),
      store_bytes_out w y _ 0 _ (by simp; omega) (by simp; omega), write_out' hnb']
  · rw [hk2 r (not_mem_of (by decide) hr), hk1' r hr]



end Cells

end IxCC.X86.Exe.Cells
