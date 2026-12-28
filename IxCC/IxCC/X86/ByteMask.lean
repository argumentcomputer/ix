import IxCC.X86.ByteAgree
import IxCC.X86.ObjectCall
import IxCC.X86.Driver

/-!
# The byte machine ignores the bytes it may neither read nor write

`Memory.mask` keeps a memory's bytes where it is readable or writable and zeroes the others.
Every memory access of the byte machine goes through `read?`, `write?`, `read128?` or
`write128?`, which fault on a byte outside the permission they need, so one step commutes with
the mask (`step_mask`): it reads the same values, faults alike and writes the same bytes. Lifted
through `ObjectEval.runTo` and `finish`, a call commutes with the mask (`call_mask`). A model
call's memory is the driver's mapping (`Driver.mem`, readable and writable exactly on
`D.mapped`), so two calls from byte maps that agree on the mapping have the same outcome, with
memories equal up to the mask (`call_congr_mapped`).
-/

set_option autoImplicit false

namespace IxCC.X86

open IxCC.Sem (Result)

/-- The memory's bytes where it is readable or writable, zero elsewhere; the same permissions. -/
def Memory.mask (m : Memory) : Memory :=
  { m with bytes := fun a => if (m.readable a || m.writable a) = true then m.bytes a else 0 }

/-- A core with its memory masked. -/
def Core.mask (c : Core) : Core := { c with memory := c.memory.mask }

/-- A byte-machine state with its memory masked. -/
def ByteEval.State.mask (s : ByteEval.State) : ByteEval.State := { s with core := s.core.mask }

namespace ByteMask

/-! ## `Except` -/

theorem ex_map_bind {ε α β γ : Type} (e : Except ε α) (k : α → Except ε β) (f : β → γ) :
    (e >>= k).map f = e >>= fun a => (k a).map f := by
  cases e <;> rfl

theorem ex_bind_map {ε α β γ : Type} (e : Except ε α) (g : α → β) (k : β → Except ε γ) :
    e.map g >>= k = e >>= fun a => k (g a) := by
  cases e <;> rfl

theorem ex_mapError_map {ε ε' α β : Type} (e : Except ε α) (g : α → β) (h : ε → ε') :
    (e.map g).mapError h = (e.mapError h).map g := by
  cases e <;> rfl

theorem ex_map_pure {ε α β : Type} (a : α) (f : α → β) : (pure a : Except ε α).map f = pure (f a) := rfl

theorem res_ite_map {α β : Type} {c : Prop} [Decidable c] (t e : Result α) (f : α → β) :
    (if c then t else e).map f = if c then t.map f else e.map f := by
  split <;> rfl

/-! ## Memory -/

@[simp] theorem mask_readable (m : Memory) : m.mask.readable = m.readable := rfl
@[simp] theorem mask_writable (m : Memory) : m.mask.writable = m.writable := rfl
@[simp] theorem core_mask_memory (c : Core) : c.mask.memory = c.memory.mask := rfl
@[simp] theorem core_mask_readReg (c : Core) (r : GPR) : c.mask.readReg r = c.readReg r := rfl
@[simp] theorem state_mask_core (s : ByteEval.State) : s.mask.core = s.core.mask := rfl
@[simp] theorem state_mask_rip (s : ByteEval.State) : s.mask.rip = s.rip := rfl
@[simp] theorem state_mask_flags (s : ByteEval.State) : s.mask.flags = s.flags := rfl
@[simp] theorem eval_mask (ad : MemAddr) (c : Core) : ad.eval c.mask = ad.eval c := rfl

theorem mask_bytes_of {m : Memory} {a : Word} (h : (m.readable a || m.writable a) = true) :
    m.mask.bytes a = m.bytes a := by
  dsimp only [Memory.mask]
  split
  · rfl
  · contradiction

/-- Two memories with the same mask hold the same byte wherever the first is readable. -/
theorem bytes_of_mask_eq {m₁ m₂ : Memory} (h : m₁.mask = m₂.mask) {a : Word}
    (ha : m₁.readable a = true) : m₁.bytes a = m₂.bytes a := by
  have hr : m₁.readable = m₂.readable := by
    have h' := congrArg Memory.readable h
    exact h'
  have hb : m₁.mask.bytes a = m₂.mask.bytes a := congrArg (fun m : Memory => m.bytes a) h
  have h₂ : m₂.readable a = true := by rw [← hr]; exact ha
  rw [mask_bytes_of (by simp [ha]), mask_bytes_of (by simp [h₂])] at hb
  exact hb

theorem readLittle_mask {m : Memory} {a : Word} :
    ∀ n, Memory.rangeAllowed m.readable a n = true → m.mask.readLittle a n = m.readLittle a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
    simp only [Memory.readLittle, readLittle_mask n h.1,
      mask_bytes_of (show (m.readable (a + UInt64.ofNat n) || m.writable (a + UInt64.ofNat n)) = true by
        simp [h.2])]

theorem read?_mask (m : Memory) (w : Width) (a : Word) : m.mask.read? w a = m.read? w a := by
  unfold Memory.read?
  cases h : Memory.rangeAllowed m.readable a w.bytes
  · simp [h]
  · simp [h, Memory.read, readLittle_mask _ h]

theorem read64?_mask (m : Memory) (a : Word) : m.mask.read64? a = m.read64? a :=
  read?_mask m .w64 a

theorem writeByte_mask {M : Memory} {p : Word} {b : UInt8} (hp : M.writable p = true) :
    (M.writeByte p b).mask = M.mask.writeByte p b := by
  obtain ⟨bytes, r, w⟩ := M
  change w p = true at hp
  simp only [Memory.writeByte, Memory.mask]
  congr 1
  funext x
  by_cases hx : x = p
  · subst hx
    simp [hp]
  · simp [hx]

theorem writeLittle_mask {m : Memory} {a v : Word} :
    ∀ n, Memory.rangeAllowed m.writable a n = true → (m.writeLittle a v n).mask = m.mask.writeLittle a v n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
    simp only [Memory.writeLittle]
    rw [← writeLittle_mask n h.1]
    exact writeByte_mask (by rw [(ByteAgree.writeLittle_perms m a v n).2]; exact h.2)

theorem write?_mask (m : Memory) (w : Width) (a v : Word) :
    m.mask.write? w a v = (m.write? w a v).map Memory.mask := by
  unfold Memory.write?
  cases h : Memory.rangeAllowed m.writable a w.bytes
  · simp [h, Except.map]
  · simp [h, Except.map, Memory.write, writeLittle_mask _ h]

theorem write64?_mask (m : Memory) (a v : Word) :
    m.mask.write64? a v = (m.write64? a v).map Memory.mask :=
  write?_mask m .w64 a v

theorem rangeAllowed_16 {p : Word → Bool} {a : Word} (h : Memory.rangeAllowed p a 16 = true) :
    Memory.rangeAllowed p a 8 = true ∧ Memory.rangeAllowed p (a + 8) 8 = true := by
  have hsplit := ByteAgree.rangeAllowed_add p a 8 8
  rw [show (8 + 8 : Nat) = 16 from rfl, h] at hsplit
  simpa [Bool.and_eq_true] using hsplit.symm

theorem read128?_mask (m : Memory) (a : Word) : m.mask.read128? a = m.read128? a := by
  unfold Memory.read128?
  cases h : Memory.rangeAllowed m.readable a 16
  · simp [h]
  · obtain ⟨h1, h2⟩ := rangeAllowed_16 h
    have e1 : m.mask.read64 a = m.read64 a := readLittle_mask 8 h1
    have e2 : m.mask.read64 (a + 8) = m.read64 (a + 8) := readLittle_mask 8 h2
    simp [h, Memory.read128, e1, e2]

theorem write128?_mask (m : Memory) (a : Word) (v : Vec128) :
    m.mask.write128? a v = (m.write128? a v).map Memory.mask := by
  unfold Memory.write128?
  cases h : Memory.rangeAllowed m.writable a 16
  · simp [h, Except.map]
  · obtain ⟨h1, h2⟩ := rangeAllowed_16 h
    have h2' : Memory.rangeAllowed (m.writeLittle a v.lo 8).writable (a + 8) 8 = true := by
      rw [(ByteAgree.writeLittle_perms m a v.lo 8).2]; exact h2
    have e : (m.write128 a v).mask = m.mask.write128 a v := by
      show ((m.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).mask =
        (m.mask.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8
      rw [writeLittle_mask 8 h2', writeLittle_mask 8 h1]
    simp [h, Except.map, e]

/-! ## Operands -/

theorem mask_setReg (c : Core) (r : GPR) (v : Word) : (c.setReg r v).mask = c.mask.setReg r v := rfl

theorem mask_writeReg (c : Core) (w : Width) (r : GPR) (v : Word) :
    (c.writeReg w r v).mask = c.mask.writeReg w r v := by
  cases w <;> rfl

theorem load_mask (c : Core) (w : Width) (arg : Arg) : arg.load c.mask w = arg.load c w := by
  cases arg with
  | mem ad => exact read?_mask c.memory w (ad.eval c)
  | _ => rfl

theorem address_mask (c : Core) (arg : Arg) : arg.address c.mask = arg.address c := by
  cases arg <;> rfl

theorem store_mask (before c : Core) (w : Width) (v : Word) (arg : Arg) :
    arg.store before.mask w v c.mask = (arg.store before w v c).map Core.mask := by
  cases arg with
  | reg r => exact congrArg Except.ok (mask_writeReg c w r v).symm
  | xmm r => rfl
  | imm x => rfl
  | mem ad =>
    simp only [Arg.store, core_mask_memory, eval_mask, write?_mask]
    cases c.memory.write? w (ad.eval before) v <;> rfl

theorem loadVec_mask (c : Core) (slot : Slot) (arg : Arg) : arg.loadVec c.mask slot = arg.loadVec c slot := by
  cases arg with
  | mem ad => simp only [Arg.loadVec, core_mask_memory, eval_mask, read128?_mask, read?_mask]
  | _ => rfl

theorem storeVec_mask (before c : Core) (slot : Slot) (v : RegVal) (arg : Arg) :
    arg.storeVec before.mask slot v c.mask = (arg.storeVec before slot v c).map Core.mask := by
  cases arg with
  | reg r => exact congrArg Except.ok (mask_writeReg c slot.width r v.asWord).symm
  | xmm r => rfl
  | imm x => rfl
  | mem ad =>
    simp only [Arg.storeVec, core_mask_memory, eval_mask]
    cases slot.vec
    · simp only [Bool.false_eq_true, ↓reduceIte, write?_mask]
      cases c.memory.write? slot.width (ad.eval before) v.asWord <;> rfl
    · simp only [↓reduceIte, write128?_mask]
      cases c.memory.write128? (ad.eval before) v.asVec <;> rfl

theorem readVecSlots_mask (c : Core) :
    ∀ (slots : List Slot) (args : List Arg), readVecSlots c.mask slots args = readVecSlots c slots args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | slot :: slots, arg :: args => by
    unfold readVecSlots
    cases slot.role <;> simp only [loadVec_mask, address_mask, readVecSlots_mask c slots args]

theorem writeVecSlots_mask (before : Core) :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List RegVal),
      writeVecSlots before.mask c.mask slots args results =
        (writeVecSlots before c slots args results).map Core.mask
  | c, [], _, _ => rfl
  | c, _ :: _, [], _ => rfl
  | c, slot :: slots, arg :: args, results => by
    unfold writeVecSlots
    cases slot.role
    · exact writeVecSlots_mask before c slots args results
    · show (arg.storeVec before.mask slot (results.headD (.vec 0)) c.mask >>= fun c' =>
          writeVecSlots before.mask c' slots args results.tail) = _
      rw [storeVec_mask]
      cases arg.storeVec before slot (results.headD (.vec 0)) c with
      | error e => rfl
      | ok c₁ => exact writeVecSlots_mask before c₁ slots args results.tail
    · show (arg.storeVec before.mask slot (results.headD (.vec 0)) c.mask >>= fun c' =>
          writeVecSlots before.mask c' slots args results.tail) = _
      rw [storeVec_mask]
      cases arg.storeVec before slot (results.headD (.vec 0)) c with
      | error e => rfl
      | ok c₁ => exact writeVecSlots_mask before c₁ slots args results.tail
    · exact writeVecSlots_mask before c slots args results

theorem readSlots_mask (c : Core) :
    ∀ (slots : List Slot) (args : List Arg), readSlots c.mask slots args = readSlots c slots args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | slot :: slots, arg :: args => by
    unfold readSlots
    cases slot.role <;> simp only [load_mask, address_mask, readSlots_mask c slots args]

theorem writeSlots_mask (before : Core) :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List Word),
      writeSlots before.mask c.mask slots args results = (writeSlots before c slots args results).map Core.mask
  | c, [], _, _ => rfl
  | c, _ :: _, [], _ => rfl
  | c, slot :: slots, arg :: args, results => by
    unfold writeSlots
    cases slot.role
    · exact writeSlots_mask before c slots args results
    · show (arg.store before.mask slot.width (results.headD 0) c.mask >>= fun c' =>
          writeSlots before.mask c' slots args results.tail) = _
      rw [store_mask]
      cases arg.store before slot.width (results.headD 0) c with
      | error e => rfl
      | ok c₁ => exact writeSlots_mask before c₁ slots args results.tail
    · show (arg.store before.mask slot.width (results.headD 0) c.mask >>= fun c' =>
          writeSlots before.mask c' slots args results.tail) = _
      rw [store_mask]
      cases arg.store before slot.width (results.headD 0) c with
      | error e => rfl
      | ok c₁ => exact writeSlots_mask before c₁ slots args results.tail
    · exact writeSlots_mask before c slots args results

theorem readImplicits_mask (c : Core) (is : List Implicit) : readImplicits c.mask is = readImplicits c is := rfl

theorem writeImplicits_mask : ∀ (c : Core) (is : List Implicit) (rs : List Word),
    writeImplicits c.mask is rs = (writeImplicits c is rs).mask
  | c, [], rs => by simp only [writeImplicits_nil]
  | c, i :: is, rs => by
    unfold writeImplicits
    split
    · rw [← mask_writeReg]
      exact writeImplicits_mask _ is rs.tail
    · exact writeImplicits_mask c is rs

/-! ## Rows -/

theorem inputs_mask (o : Op) (args : List Arg) (c : Core) : o.inputs args c.mask = o.inputs args c := by
  unfold Op.inputs
  simp only [readSlots_mask, readImplicits_mask, core_mask_memory, core_mask_readReg, read64?_mask]

theorem stage_mask (o : Op) (c : Core) (out : SemOut) : o.stage c.mask out = (o.stage c out).map Core.mask := by
  unfold Op.stage
  cases (desc o).stack
  · rfl
  · simp only [core_mask_memory, core_mask_readReg, write64?_mask]
    cases c.memory.write64? (c.readReg .rsp - 8) (out.results.headD 0) <;> rfl
  · rfl

theorem opRun_mask (o : Op) (args : List Arg) (c : Core) (obs : ByteEval.Flags) :
    o.run args c.mask obs = (o.run args c obs).map (fun p => (p.1.mask, p.2)) := by
  unfold Op.run
  cases (desc o).vecSem with
  | some f =>
    simp only [readVecSlots_mask, writeVecSlots_mask, ex_mapError_map, ex_bind_map, ex_map_bind, ex_map_pure]
  | none =>
    simp only [inputs_mask, stage_mask, writeSlots_mask, writeImplicits_mask, ex_mapError_map, ex_bind_map,
      ex_map_bind, ex_map_pure]

theorem exec_mask (o : Op) (args : List Arg) (c : Core) (f : ByteEval.Flags) :
    o.exec args c.mask f = (o.exec args c f).map (fun p => (p.1.mask, p.2)) := by
  unfold Op.exec
  rw [opRun_mask]
  cases o.run args c (f.restrict (desc o).flagsIn) with
  | error e => rfl
  | ok p =>
    obtain ⟨a, b⟩ := p
    rfl

/-! ## The byte machine -/

theorem execute_mask (d : Decode.Decoded) (s : ByteEval.State) :
    ByteEval.execute d s.mask = (ByteEval.execute d s).map ByteEval.State.mask := by
  obtain ⟨⟨o, args⟩, len⟩ := d
  unfold ByteEval.execute
  dsimp only
  split
  · (simp only [state_mask_core, state_mask_rip, core_mask_memory, core_mask_readReg, write64?_mask,
      ex_mapError_map, ex_bind_map, ex_map_bind, ex_map_pure]) <;> rfl
  · rfl
  · (simp only [state_mask_flags, ex_map_bind, ex_map_pure]) <;> rfl
  · (simp only [state_mask_core, core_mask_memory, core_mask_readReg, read64?_mask, ex_map_bind,
      ex_map_pure]) <;> rfl
  · (simp only [state_mask_core, state_mask_flags, state_mask_rip, exec_mask, ex_mapError_map, ex_bind_map,
      ex_map_bind, ex_map_pure]) <;> rfl

private theorem writeByte_mask_w {m : Memory} {a : Word} {b : UInt8} (hw : m.writable a = true) :
    (m.writeByte a b).mask = m.mask.writeByte a b := by
  unfold Memory.mask Memory.writeByte
  congr 1
  funext x
  by_cases hx : x = a
  · subst hx; simp [hw]
  · simp [hx]

theorem read512?_mask (m : Memory) (a : Word) : Avx2.Avx512.read512? m.mask a = Avx2.Avx512.read512? m a := by
  unfold Avx2.Avx512.read512?
  simp only [mask_readable]
  by_cases h : Memory.rangeAllowed m.readable a 64 = true
  · simp only [h, ↓reduceIte, Except.ok.injEq]
    congr 1
    funext i
    have hr := ByteAgree.rangeAllowed_at h i.val i.isLt
    simp [Memory.mask, hr]
  · simp [h]

theorem write512?_mask (m : Memory) (a : Word) (v : BitVec 512) :
    Avx2.Avx512.write512? m.mask a v = (Avx2.Avx512.write512? m a v).map Memory.mask := by
  unfold Avx2.Avx512.write512?
  simp only [mask_writable]
  by_cases h : Memory.rangeAllowed m.writable a 64 = true
  · simp only [h, ↓reduceIte, Except.map, Except.ok.injEq]
    unfold Avx2.Avx512.writeBytes64
    suffices ∀ (xs : List (Fin 64)) (acc : Memory),
        acc.writable = m.writable →
        xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc.mask =
        (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc).mask from
      this (List.finRange 64) m rfl
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons i xs ih =>
        intro acc hwr
        simp only [List.foldl_cons]
        have hwi : acc.writable (a + UInt64.ofNat i.val) = true := by
          rw [hwr]; exact ByteAgree.rangeAllowed_at h i.val i.isLt
        rw [← writeByte_mask_w hwi]
        exact ih (acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) hwr
  · simp [h, Except.map]

private def avx512Mask (st : Avx2.Avx512.Avx512State) : Avx2.Avx512.Avx512State :=
  { st with core := st.core.mask }

private theorem setZmm_mask (st : Avx2.Avx512.Avx512State) (dst : Avx2.Avx512.Zmm) (v : BitVec 512) :
    (avx512Mask st).setZmm dst v = avx512Mask (st.setZmm dst v) := by
  unfold Avx2.Avx512.Avx512State.setZmm avx512Mask
  cases dst.toXmm? <;> rfl

private theorem execAvx512Core_mask (i : Avx2.Avx512.Avx512Instr) (st : Avx2.Avx512.Avx512State) :
    Avx2.Avx512.Avx512State.execInstr i (avx512Mask st) =
      (Avx2.Avx512.Avx512State.execInstr i st).map avx512Mask := by
  have hmem : (avx512Mask st).core.memory = st.core.memory.mask := rfl
  have heval : ∀ addr : MemAddr, addr.eval (avx512Mask st).core = addr.eval st.core := fun _ => rfl
  have hrz : ∀ src, (avx512Mask st).readZmm src = st.readZmm src := fun _ => rfl
  cases i with
  | vmovdqu64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr
      dsimp only
      rw [hmem, heval addr, read512?_mask]
      cases Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
      | error _ => rfl
      | ok v => simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.map, setZmm_mask]
  | vmovdqu64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr
      dsimp only
      rw [hmem, heval addr, hrz src, write512?_mask]
      cases Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) <;> rfl
  | vmovdqa64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr
      dsimp only
      rw [heval addr]
      split
      · rfl
      · rw [hmem, read512?_mask]
        cases Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
        | error _ => rfl
        | ok v => simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.map, setZmm_mask]
  | vmovdqa64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr
      dsimp only
      rw [heval addr]
      split
      · rfl
      · rw [hmem, hrz src, write512?_mask]
        cases Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) <;> rfl
  | vpbroadcastqMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U?
      dsimp only
      rw [hmem, heval addr, read?_mask]
      cases st.core.memory.read? .w64 (addr.eval st.core) with
      | error _ => rfl
      | ok v => simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.map, setZmm_mask]
  | vpbroadcastdMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U?
      dsimp only
      rw [hmem, heval addr, read?_mask]
      cases st.core.memory.read? .w32 (addr.eval st.core) with
      | error _ => rfl
      | ok v => simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, setZmm_mask]
  | vpbroadcastbMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U?
      dsimp only
      rw [hmem, heval addr, read?_mask]
      cases st.core.memory.read? .w8 (addr.eval st.core) with
      | error _ => rfl
      | ok v => simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, setZmm_mask]
  | vzeroupper => rfl
  | _ => simp only [Avx2.Avx512.Avx512State.execInstr, Except.map, setZmm_mask]; rfl

private theorem execAvx512Ext_mask (i : Avx2.Avx512.Ext.Avx512ExtInstr) (st : Avx2.Avx512.Avx512State) :
    Avx2.Avx512.Ext.execExtInstr i (avx512Mask st) =
      (Avx2.Avx512.Ext.execExtInstr i st).map avx512Mask := by
  have hmem : (avx512Mask st).core.memory = st.core.memory.mask := rfl
  have heval : ∀ addr : MemAddr, addr.eval (avx512Mask st).core = addr.eval st.core := fun _ => rfl
  have hrz : ∀ src, (avx512Mask st).readZmm src = st.readZmm src := fun _ => rfl
  cases i with
  | vinserti64x2Mem dst s1 addr imm =>
      unfold Avx2.Avx512.Ext.execExtInstr
      dsimp only
      rw [hmem, heval addr, hrz s1, read128?_mask]
      cases st.core.memory.read128? (addr.eval st.core) with
      | error _ => rfl
      | ok v => simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.map, setZmm_mask]
  | _ => simp only [Avx2.Avx512.Ext.execExtInstr, Except.map, setZmm_mask]; rfl

theorem executeAvx512_mask (d : ByteEval.DecodedAvx512) (s : ByteEval.State) :
    ByteEval.executeAvx512 d s.mask = (ByteEval.executeAvx512 d s).map ByteEval.State.mask := by
  unfold ByteEval.executeAvx512
  dsimp only
  cases d with
  | core i len =>
      dsimp only
      have hst : (⟨s.mask.core, ByteEval.zmmOfCore s.mask.core.zmms, s.mask.rip, s.mask.flags⟩ : Avx2.Avx512.Avx512State) =
          avx512Mask ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ := rfl
      rw [hst, execAvx512Core_mask]
      cases Avx2.Avx512.Avx512State.execInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => cases e <;> rfl
      | ok st' => rfl
  | ext i len =>
      dsimp only
      have hst : (⟨s.mask.core, ByteEval.zmmOfCore s.mask.core.zmms, s.mask.rip, s.mask.flags⟩ : Avx2.Avx512.Avx512State) =
          avx512Mask ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ := rfl
      rw [hst, execAvx512Ext_mask]
      cases Avx2.Avx512.Ext.execExtInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => cases e <;> rfl
      | ok st' => rfl

/-- **One step commutes with the mask.** -/
theorem step_mask (text : ByteArray) (base : Word) (s : ByteEval.State) :
    ByteEval.step text base s.mask = (ByteEval.step text base s).map ByteEval.State.mask := by
  unfold ByteEval.step
  dsimp only
  rw [state_mask_rip]
  cases Decode.decodeAt text (s.rip - base).toNat with
  | some d => exact execute_mask d s
  | none =>
      cases ByteEval.decodeAvx512At text (s.rip - base).toNat with
      | none => rfl
      | some d512 => exact executeAvx512_mask d512 s

theorem runTo_mask (text : ByteArray) (base stop : Word) :
    ∀ (k : Nat) (s : ByteEval.State),
      ObjectEval.runTo text base stop k s.mask = (ObjectEval.runTo text base stop k s).map ByteEval.State.mask
  | 0, s => rfl
  | k + 1, s => by
    simp only [ObjectEval.runTo, state_mask_rip, step_mask]
    split
    · rfl
    · cases ByteEval.step text base s with
      | error f => rfl
      | ok n => exact runTo_mask text base stop k n

theorem finish_mask (core₀ : Core) (ret : Word) (s : ByteEval.State) :
    ObjectEval.finish core₀ ret s.mask = (ObjectEval.finish core₀ ret s).map (fun p => (p.1, p.2.mask)) := by
  unfold ObjectEval.finish ObjectEval.restored ObjectEval.statusResult
  simp only [state_mask_rip, state_mask_core, core_mask_readReg, core_mask_memory, res_ite_map]
  rfl

/-- **A call commutes with the mask.** -/
theorem call_mask (bytes : ByteArray) (name : String) (base : Word) (c : Core) (fl : ByteEval.Flags) (k : Nat) :
    ObjectEval.call bytes name base c.mask fl k =
      (ObjectEval.call bytes name base c fl k).map (fun p => (p.1, p.2.mask)) := by
  unfold ObjectEval.call
  simp only [core_mask_memory, core_mask_readReg, read64?_mask]
  cases ELFRead.text? bytes with
  | none => rfl
  | some text =>
    cases ELF.symbol? bytes name with
    | none => rfl
    | some off =>
      cases c.memory.read64? (c.readReg .rsp) with
      | error e => rfl
      | ok ret =>
        have e : (⟨c.mask, base + UInt64.ofNat off, fl⟩ : ByteEval.State) =
            ByteEval.State.mask ⟨c, base + UInt64.ofNat off, fl⟩ := rfl
        simp only [e, runTo_mask]
        cases ObjectEval.runTo text base ret k ⟨c, base + UInt64.ofNat off, fl⟩ with
        | error f => rfl
        | ok st => exact finish_mask c ret st

/-! ## A model call depends on the mapped bytes only -/

theorem writeLittle_bytes_congr {m₁ m₂ : Memory} {a x v : Word} (h : m₁.bytes x = m₂.bytes x) :
    ∀ n, (m₁.writeLittle a v n).bytes x = (m₂.writeLittle a v n).bytes x
  | 0 => h
  | n + 1 => by
    simp only [Memory.writeLittle, Memory.writeByte]
    rw [writeLittle_bytes_congr h n]

/-- A call's memory, masked, depends only on the bytes in the driver's mapping. -/
theorem driver_core_mask {D : Driver} (args : List Word) {b₁ b₂ : Word → UInt8}
    (h : ∀ a, D.mapped a = true → b₁ a = b₂ a) : (D.core args b₁).mask = (D.core args b₂).mask := by
  have hperm : ∀ b : Word → UInt8, (D.mem b).readable = D.mapped ∧ (D.mem b).writable = D.mapped :=
    fun b => ByteAgree.writeLittle_perms _ _ _ _
  simp only [Core.mask, Driver.core]
  congr 1
  simp only [Memory.mask, (hperm b₁).1, (hperm b₁).2, (hperm b₂).1, (hperm b₂).2]
  congr 1
  funext a
  cases ha : D.mapped a
  · simp
  · have hb : (D.mem b₁).bytes a = (D.mem b₂).bytes a :=
      writeLittle_bytes_congr (m₁ := ⟨b₁, D.mapped, D.mapped⟩) (m₂ := ⟨b₂, D.mapped, D.mapped⟩) (h a ha) _
    simp [hb]

/-- **A model call from two byte maps equal on the driver's mapping**: the same outcome, the
returned memories equal up to the mask. -/
theorem call_congr_mapped (bytes : ByteArray) (name : String) {D : Driver} (args : List Word)
    {b₁ b₂ : Word → UInt8} (h : ∀ a, D.mapped a = true → b₁ a = b₂ a) (k : Nat) :
    (ObjectEval.call bytes name D.base (D.core args b₁) D.flags k).map (fun p => (p.1, p.2.mask)) =
      (ObjectEval.call bytes name D.base (D.core args b₂) D.flags k).map (fun p => (p.1, p.2.mask)) := by
  rw [← call_mask, ← call_mask, driver_core_mask args h]

/-! ## The permissions a call returns -/

theorem runTo_frame {text : ByteArray} {base stop : Word} :
    ∀ (k : Nat) {s s' : ByteEval.State}, ObjectEval.runTo text base stop k s = .ok s' →
      ByteAgree.Frame s.core s'.core
  | 0, s, s', h => by
    cases h
    exact ByteAgree.Frame.refl _
  | k + 1, s, s', h => by
    simp only [ObjectEval.runTo] at h
    split at h
    · cases h
      exact ByteAgree.Frame.refl _
    · cases hs : ByteEval.step text base s with
      | error f =>
        rw [hs] at h
        cases h
      | ok n =>
        rw [hs] at h
        exact (ByteAgree.step_frame hs).trans (runTo_frame k h)

theorem finish_ok_memory {core₀ : Core} {r : Word} {st : ByteEval.State} {p : Word × Memory}
    (h : ObjectEval.finish core₀ r st = .ok p) : p.2 = st.core.memory := by
  unfold ObjectEval.finish ObjectEval.statusResult at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | cases h

/-- A call that returns a value returns the permissions it was called with. -/
theorem call_ok_perms {bytes : ByteArray} {name : String} {base : Word} {c : Core} {fl : ByteEval.Flags}
    {k : Nat} {p : Word × Memory} (h : ObjectEval.call bytes name base c fl k = .ok p) :
    p.2.readable = c.memory.readable ∧ p.2.writable = c.memory.writable := by
  unfold ObjectEval.call at h
  split at h
  · split at h
    · rename_i st hst
      have hf := runTo_frame k hst
      rw [finish_ok_memory h]
      exact ⟨hf.readable, hf.writable⟩
    · cases h
  · cases h

end ByteMask

end IxCC.X86
