import IxCC.X86.ByteEval

/-!
# The byte machine on the process's memory

A compiled object's call is modelled on a memory whose permissions are the
driver's mapping (`Driver.mapped`: the region and the call stack). A process
runs the same instructions on a memory with the same bytes and its own
permissions (its file, the shell's own bytes, the initial stack). Two facts
connect them, for every row of the instruction table (through `Op.exec`'s
`read?`, `write?`, `read64?` and `write64?`) and every control row:

* **Agreement or fault** (`step_agree`, `run_agree`): where the byte machine
  steps on the model's memory, it steps alike on a memory with the same
  registers and bytes and any permissions, or faults there on a memory
  access. The bytes it writes are the same; the permissions are the
  process's own.
* **The frame** (`step_frame`, `run_frame`): a step that succeeds changes no
  permission and no byte its memory does not let it write.

Together: a run the model shows non-faulting is the process's run, or the
process stops on a fault, and it writes nothing outside the model's mapping.
This replaces the ledgers' "a run the model shows non-faulting touches only
modelled memory" with a theorem.
-/

set_option autoImplicit false

namespace IxCC.X86

/-- A memory with other permissions and the same bytes. -/
def Memory.withPerms (m : Memory) (r w : Word → Bool) : Memory := { m with readable := r, writable := w }

/-- A core with other permissions and the same registers and bytes. -/
def Core.withPerms (c : Core) (r w : Word → Bool) : Core := { c with memory := c.memory.withPerms r w }

/-- A byte-machine state with other permissions. -/
def ByteEval.State.withPerms (s : ByteEval.State) (r w : Word → Bool) : ByteEval.State :=
  { s with core := s.core.withPerms r w }

namespace ByteAgree

/-- `e` is `.ok v`, or a memory fault. -/
def OkOr {α : Type} : Except MemoryFault α → α → Prop
  | .ok x, v => x = v
  | .error _, _ => True

/-- `e` is `.ok v`, or a memory fault (an executor's fault). -/
def OkOrE {α : Type} : Except ExecFault α → α → Prop
  | .ok x, v => x = v
  | .error (.memory _), _ => True
  | .error (.semantic _), _ => False

/-- `e` is `.ok v`, or a memory fault (the byte machine's fault). -/
def OkOrF {α : Type} : Except ByteEval.Fault α → α → Prop
  | .ok x, v => x = v
  | .error (.memory _), _ => True
  | .error _, _ => False

/-- A step's frame: the permissions kept, and no byte changed that the memory
does not let it write. -/
structure Frame (c c' : Core) : Prop where
  readable : c'.memory.readable = c.memory.readable
  writable : c'.memory.writable = c.memory.writable
  bytes : ∀ a, c.memory.writable a = false → c'.memory.bytes a = c.memory.bytes a

theorem Frame.refl (c : Core) : Frame c c := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Frame.trans {c₁ c₂ c₃ : Core} (h₁ : Frame c₁ c₂) (h₂ : Frame c₂ c₃) : Frame c₁ c₃ :=
  ⟨h₂.readable.trans h₁.readable, h₂.writable.trans h₁.writable, fun a ha => by
    rw [h₂.bytes a (by rw [h₁.writable]; exact ha), h₁.bytes a ha]⟩

theorem Frame.of_memory {c c' : Core} (h : c'.memory = c.memory) : Frame c c' :=
  ⟨by rw [h], by rw [h], fun _ _ => by rw [h]⟩

/-! ## `Except` -/

theorem bind_ok {ε α β : Type} {e : Except ε α} {k : α → Except ε β} {b : β} (h : (e >>= k) = .ok b) :
    ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e with
  | error x => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {e : Except ε α} {a : α} (h : e.mapError f = .ok a) :
    e = .ok a := by
  cases e with
  | error x => cases h
  | ok x => cases h; rfl

theorem OkOr.bind {α β : Type} {e : Except MemoryFault α} {a : α} {k : α → Except MemoryFault β} {b : β}
    (he : OkOr e a) (hk : OkOr (k a) b) : OkOr (e >>= k) b := by
  cases e with
  | error _ => trivial
  | ok x => cases he; exact hk

theorem OkOrE.bind {α β : Type} {e : Except ExecFault α} {a : α} {k : α → Except ExecFault β} {b : β}
    (he : OkOrE e a) (hk : OkOrE (k a) b) : OkOrE (e >>= k) b := by
  cases e with
  | error f => cases f with
    | memory _ => trivial
    | semantic _ => cases he
  | ok x => cases he; exact hk

theorem OkOr.mapError {α : Type} {e : Except MemoryFault α} {a : α} (h : OkOr e a) :
    OkOrE (e.mapError ExecFault.memory) a := by
  cases e with
  | error _ => trivial
  | ok x => exact h

theorem OkOrF.bind {α β : Type} {e : Except ByteEval.Fault α} {a : α} {k : α → Except ByteEval.Fault β} {b : β}
    (he : OkOrF e a) (hk : OkOrF (k a) b) : OkOrF (e >>= k) b := by
  cases e with
  | error f => cases f <;> first | trivial | cases he
  | ok x => cases he; exact hk

theorem OkOr.mapErrorF {α : Type} {e : Except MemoryFault α} {a : α} (h : OkOr e a) :
    OkOrF (e.mapError ByteEval.Fault.memory) a := by
  cases e with
  | error _ => trivial
  | ok x => exact h

theorem OkOrE.mapErrorF {α : Type} {e : Except ExecFault α} {a : α} (h : OkOrE e a) :
    OkOrF (e.mapError ByteEval.Fault.ofExec) a := by
  cases e with
  | error f => cases f with
    | memory _ => trivial
    | semantic _ => cases h
  | ok x => exact h

variable {R W : Word → Bool}

/-! ## Memory -/

theorem writeLittle_withPerms (m : Memory) (a v : Word) (n : Nat) :
    (m.withPerms R W).writeLittle a v n = (m.writeLittle a v n).withPerms R W := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Memory.writeLittle, ih]; rfl

theorem readLittle_withPerms (m : Memory) (a : Word) (n : Nat) :
    (m.withPerms R W).readLittle a n = m.readLittle a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Memory.readLittle, ih]; rfl

theorem writeLittle_perms (m : Memory) (a v : Word) (n : Nat) :
    (m.writeLittle a v n).readable = m.readable ∧ (m.writeLittle a v n).writable = m.writable := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ih

theorem writeLittle_out (m : Memory) (a v : Word) {x : Word} (hx : m.writable x = false) :
    ∀ n, Memory.rangeAllowed m.writable a n = true → (m.writeLittle a v n).bytes x = m.bytes x
  | 0, _ => rfl
  | n + 1, hr => by
    simp only [Memory.rangeAllowed, Bool.and_eq_true] at hr
    have hne : x ≠ a + UInt64.ofNat n := fun he => by rw [he] at hx; rw [hx] at hr; exact absurd hr.2 (by simp)
    simp only [Memory.writeLittle, Memory.writeByte, beq_iff_eq, hne, ↓reduceIte]
    exact writeLittle_out m a v hx n hr.1

theorem read?_agree {m : Memory} {w : Width} {a v : Word} (h : m.read? w a = .ok v) :
    OkOr ((m.withPerms R W).read? w a) v := by
  have hv : m.read w a = v := by
    unfold Memory.read? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Memory.read?
  split
  · show (m.withPerms R W).readLittle a w.bytes = v
    rw [readLittle_withPerms]; exact hv
  · trivial

theorem write?_agree {m m' : Memory} {w : Width} {a v : Word} (h : m.write? w a v = .ok m') :
    OkOr ((m.withPerms R W).write? w a v) (m'.withPerms R W) := by
  have hm : m.write w a v = m' := by
    unfold Memory.write? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Memory.write?
  split
  · show (m.withPerms R W).writeLittle a v w.bytes = m'.withPerms R W
    rw [writeLittle_withPerms, ← hm]; rfl
  · trivial

theorem write?_frame {m m' : Memory} {w : Width} {a v : Word} (h : m.write? w a v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧ ∀ x, m.writable x = false → m'.bytes x = m.bytes x := by
  unfold Memory.write? at h
  split at h
  · rename_i hr
    cases h
    exact ⟨(writeLittle_perms m a v _).1, (writeLittle_perms m a v _).2, fun x hx => writeLittle_out m a v hx _ hr⟩
  · cases h

theorem rangeAllowed_add (p : Word → Bool) (a : Word) (m : Nat) :
    ∀ n, Memory.rangeAllowed p a (m + n) = (Memory.rangeAllowed p a m && Memory.rangeAllowed p (a + UInt64.ofNat m) n)
  | 0 => by simp [Memory.rangeAllowed]
  | n + 1 => by
      have haddr : a + UInt64.ofNat (m + n) = a + UInt64.ofNat m + UInt64.ofNat n := by
        rw [UInt64.ofNat_add, UInt64.add_assoc]
      change Memory.rangeAllowed p a ((m + n) + 1) = _
      simp only [Memory.rangeAllowed, rangeAllowed_add p a m n, haddr, Bool.and_assoc]

theorem read128?_agree {m : Memory} {a : Word} {v : Vec128} (h : m.read128? a = .ok v) :
    OkOr ((m.withPerms R W).read128? a) v := by
  have hv : m.read128 a = v := by
    unfold Memory.read128? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Memory.read128?
  split
  · show Vec128.ofWords ((m.withPerms R W).readLittle a 8) ((m.withPerms R W).readLittle (a + 8) 8) = v
    rw [readLittle_withPerms, readLittle_withPerms]; exact hv
  · trivial

theorem write128?_agree {m m' : Memory} {a : Word} {v : Vec128} (h : m.write128? a v = .ok m') :
    OkOr ((m.withPerms R W).write128? a v) (m'.withPerms R W) := by
  have hm : m.write128 a v = m' := by
    unfold Memory.write128? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Memory.write128?
  split
  · show (((m.withPerms R W).writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8) = m'.withPerms R W
    rw [writeLittle_withPerms, writeLittle_withPerms, ← hm]; rfl
  · trivial

theorem write128?_frame {m m' : Memory} {a : Word} {v : Vec128} (h : m.write128? a v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧ ∀ x, m.writable x = false → m'.bytes x = m.bytes x := by
  unfold Memory.write128? at h
  split at h
  · rename_i hr
    cases h
    have hsplit := rangeAllowed_add m.writable a 8 8
    rw [show (8 + 8 : Nat) = 16 from rfl, hr] at hsplit
    have h8 : Memory.rangeAllowed m.writable a 8 = true ∧ Memory.rangeAllowed m.writable (a + 8) 8 = true := by
      simpa [Bool.and_eq_true] using hsplit.symm
    have hp1 := writeLittle_perms m a v.lo 8
    have hp2 := writeLittle_perms (m.writeLittle a v.lo 8) (a + 8) v.hi 8
    refine ⟨hp2.1.trans hp1.1, hp2.2.trans hp1.2, fun x hx => ?_⟩
    have hx1 : (m.writeLittle a v.lo 8).writable x = false := by rw [hp1.2]; exact hx
    have h8' : Memory.rangeAllowed (m.writeLittle a v.lo 8).writable (a + 8) 8 = true := by
      rw [hp1.2]; exact h8.2
    rw [show m.write128 a v = (m.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8 from rfl]
    rw [writeLittle_out _ (a + 8) v.hi hx1 8 h8', writeLittle_out m a v.lo hx 8 h8.1]
  · cases h

/-! ## Operands -/

@[simp] theorem withPerms_readReg (c : Core) (r : GPR) : (c.withPerms R W).readReg r = c.readReg r := rfl

theorem withPerms_writeReg (c : Core) (w : Width) (r : GPR) (v : Word) :
    (c.withPerms R W).writeReg w r v = (c.writeReg w r v).withPerms R W := by
  cases w <;> rfl

theorem writeReg_memory (c : Core) (w : Width) (r : GPR) (v : Word) : (c.writeReg w r v).memory = c.memory := by
  cases w <;> rfl

theorem withPerms_setReg (c : Core) (r : GPR) (v : Word) :
    (c.withPerms R W).setReg r v = (c.setReg r v).withPerms R W := rfl

theorem load_agree {c : Core} {w : Width} {arg : Arg} {v : Word} (h : arg.load c w = .ok v) :
    OkOr (arg.load (c.withPerms R W) w) v := by
  cases arg with
  | reg r => cases h; rfl
  | xmm r => cases h; rfl
  | mem ad => exact read?_agree (m := c.memory) h
  | imm x => cases h; rfl

theorem store_agree {before c c' : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v c = .ok c') :
    OkOr (arg.store (before.withPerms R W) w v (c.withPerms R W)) (c'.withPerms R W) := by
  cases arg with
  | reg r => cases h; exact withPerms_writeReg c w r v
  | xmm r => cases h; rfl
  | mem ad =>
    obtain ⟨m', hm, hc⟩ := bind_ok h
    cases hc
    exact OkOr.bind (write?_agree (m := c.memory) hm) rfl
  | imm x => cases h; rfl

theorem store_frame {before c c' : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v c = .ok c') : Frame c c' := by
  cases arg with
  | reg r => cases h; exact Frame.of_memory (writeReg_memory c w r v)
  | xmm r => cases h; exact Frame.refl c
  | mem ad =>
    obtain ⟨m', hm, hc⟩ := bind_ok h
    cases hc
    obtain ⟨hr, hw, hb⟩ := write?_frame hm
    exact ⟨hr, hw, hb⟩
  | imm x => cases h; exact Frame.refl c

theorem loadVec_agree {c : Core} {slot : Slot} {arg : Arg} {v : RegVal} (h : arg.loadVec c slot = .ok v) :
    OkOr (arg.loadVec (c.withPerms R W) slot) v := by
  cases arg with
  | xmm r => cases h; rfl
  | reg r => cases h; rfl
  | imm x => cases h; rfl
  | mem ad =>
    simp only [Arg.loadVec] at h ⊢
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨val, hv, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (read?_agree (m := c.memory) hv) rfl
    · obtain ⟨val, hv, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (read128?_agree (m := c.memory) hv) rfl

theorem storeVec_agree {before c c' : Core} {slot : Slot} {v : RegVal} {arg : Arg}
    (h : arg.storeVec before slot v c = .ok c') :
    OkOr (arg.storeVec (before.withPerms R W) slot v (c.withPerms R W)) (c'.withPerms R W) := by
  cases arg with
  | xmm r => cases h; rfl
  | reg r => cases h; exact withPerms_writeReg c slot.width r v.asWord
  | imm x => cases h; rfl
  | mem ad =>
    simp only [Arg.storeVec] at h ⊢
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · obtain ⟨m', hm, hc⟩ := bind_ok h
      cases hc
      exact OkOr.bind (write?_agree (m := c.memory) hm) rfl
    · obtain ⟨m', hm, hc⟩ := bind_ok h
      cases hc
      exact OkOr.bind (write128?_agree (m := c.memory) hm) rfl

theorem storeVec_frame {before c c' : Core} {slot : Slot} {v : RegVal} {arg : Arg}
    (h : arg.storeVec before slot v c = .ok c') : Frame c c' := by
  cases arg with
  | xmm r => cases h; exact Frame.of_memory rfl
  | reg r => cases h; exact Frame.of_memory (writeReg_memory c slot.width r v.asWord)
  | imm x => cases h; exact Frame.refl c
  | mem ad =>
    simp only [Arg.storeVec] at h
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨m', hm, hc⟩ := bind_ok h
      cases hc
      obtain ⟨hr, hw, hb⟩ := write?_frame hm
      exact ⟨hr, hw, hb⟩
    · obtain ⟨m', hm, hc⟩ := bind_ok h
      cases hc
      obtain ⟨hr, hw, hb⟩ := write128?_frame hm
      exact ⟨hr, hw, hb⟩

theorem readVecSlots_agree {c : Core} :
    ∀ (slots : List Slot) (args : List Arg) {vs : List RegVal},
      readVecSlots c slots args = .ok vs → OkOr (readVecSlots (c.withPerms R W) slots args) vs
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h; rfl
  | slot :: slots, arg :: args, vs, h => by
    unfold readVecSlots at h ⊢
    cases hr : slot.role <;> simp only [hr] at h ⊢
    · obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (loadVec_agree hv) (OkOr.bind (readVecSlots_agree slots args hvs) rfl)
    · exact readVecSlots_agree slots args h
    · obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (loadVec_agree hv) (OkOr.bind (readVecSlots_agree slots args hvs) rfl)
    · obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (readVecSlots_agree slots args hvs) rfl

theorem writeVecSlots_agree {before : Core} :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List RegVal) {c' : Core},
      writeVecSlots before c slots args results = .ok c' →
      OkOr (writeVecSlots (before.withPerms R W) (c.withPerms R W) slots args results) (c'.withPerms R W)
  | _, [], _, _, _, h => by cases h; rfl
  | _, _ :: _, [], _, _, h => by cases h; rfl
  | c, slot :: slots, arg :: args, results, c', h => by
    unfold writeVecSlots at h ⊢
    cases hr : slot.role <;> simp only [hr] at h ⊢
    · exact writeVecSlots_agree c slots args results h
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact OkOr.bind (storeVec_agree h₁) (writeVecSlots_agree c₁ slots args results.tail h)
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact OkOr.bind (storeVec_agree h₁) (writeVecSlots_agree c₁ slots args results.tail h)
    · exact writeVecSlots_agree c slots args results h

theorem writeVecSlots_frame {before : Core} :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List RegVal) {c' : Core},
      writeVecSlots before c slots args results = .ok c' → Frame c c'
  | c, [], _, _, _, h => by cases h; exact Frame.refl c
  | c, _ :: _, [], _, _, h => by cases h; exact Frame.refl c
  | c, slot :: slots, arg :: args, results, c', h => by
    unfold writeVecSlots at h
    cases hr : slot.role <;> simp only [hr] at h
    · exact writeVecSlots_frame c slots args results h
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact (storeVec_frame h₁).trans (writeVecSlots_frame c₁ slots args results.tail h)
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact (storeVec_frame h₁).trans (writeVecSlots_frame c₁ slots args results.tail h)
    · exact writeVecSlots_frame c slots args results h

theorem readSlots_agree {c : Core} :
    ∀ (slots : List Slot) (args : List Arg) {vs : List Word},
      readSlots c slots args = .ok vs → OkOr (readSlots (c.withPerms R W) slots args) vs
  | [], _, _, h => by cases h; rfl
  | _ :: _, [], _, h => by cases h; rfl
  | slot :: slots, arg :: args, vs, h => by
    unfold readSlots at h ⊢
    cases hr : slot.role <;> simp only [hr] at h ⊢
    · obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (load_agree hv) (OkOr.bind (readSlots_agree slots args hvs) rfl)
    · exact readSlots_agree slots args h
    · obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (load_agree hv) (OkOr.bind (readSlots_agree slots args hvs) rfl)
    · obtain ⟨vs', hvs, h⟩ := bind_ok h
      cases h
      exact OkOr.bind (readSlots_agree slots args hvs) rfl

theorem writeSlots_agree {before : Core} :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List Word) {c' : Core},
      writeSlots before c slots args results = .ok c' →
      OkOr (writeSlots (before.withPerms R W) (c.withPerms R W) slots args results) (c'.withPerms R W)
  | _, [], _, _, _, h => by cases h; rfl
  | _, _ :: _, [], _, _, h => by cases h; rfl
  | c, slot :: slots, arg :: args, results, c', h => by
    unfold writeSlots at h ⊢
    cases hr : slot.role <;> simp only [hr] at h ⊢
    · exact writeSlots_agree c slots args results h
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact OkOr.bind (store_agree h₁) (writeSlots_agree c₁ slots args results.tail h)
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact OkOr.bind (store_agree h₁) (writeSlots_agree c₁ slots args results.tail h)
    · exact writeSlots_agree c slots args results h

theorem writeSlots_frame {before : Core} :
    ∀ (c : Core) (slots : List Slot) (args : List Arg) (results : List Word) {c' : Core},
      writeSlots before c slots args results = .ok c' → Frame c c'
  | c, [], _, _, _, h => by cases h; exact Frame.refl c
  | c, _ :: _, [], _, _, h => by cases h; exact Frame.refl c
  | c, slot :: slots, arg :: args, results, c', h => by
    unfold writeSlots at h
    cases hr : slot.role <;> simp only [hr] at h
    · exact writeSlots_frame c slots args results h
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact (store_frame h₁).trans (writeSlots_frame c₁ slots args results.tail h)
    · obtain ⟨c₁, h₁, h⟩ := bind_ok h
      exact (store_frame h₁).trans (writeSlots_frame c₁ slots args results.tail h)
    · exact writeSlots_frame c slots args results h

theorem writeImplicits_withPerms :
    ∀ (c : Core) (is : List Implicit) (rs : List Word),
      writeImplicits (c.withPerms R W) is rs = (writeImplicits c is rs).withPerms R W
  | c, [], rs => by simp only [writeImplicits_nil]
  | c, i :: is, rs => by
    unfold writeImplicits
    split
    · rw [withPerms_writeReg]; exact writeImplicits_withPerms _ is rs.tail
    · exact writeImplicits_withPerms c is rs

theorem writeImplicits_memory :
    ∀ (c : Core) (is : List Implicit) (rs : List Word), (writeImplicits c is rs).memory = c.memory
  | c, [], rs => by simp only [writeImplicits_nil]
  | c, i :: is, rs => by
    unfold writeImplicits
    split
    · rw [writeImplicits_memory _ is rs.tail, writeReg_memory]
    · exact writeImplicits_memory c is rs

theorem readImplicits_withPerms (c : Core) (is : List Implicit) :
    readImplicits (c.withPerms R W) is = readImplicits c is := rfl

/-! ## Rows -/

theorem inputs_agree {o : Op} {args : List Arg} {c : Core} {vs : List Word} (h : o.inputs args c = .ok vs) :
    OkOr (o.inputs args (c.withPerms R W)) vs := by
  unfold Op.inputs at h ⊢
  obtain ⟨v₁, h₁, h⟩ := bind_ok h
  refine OkOr.bind (readSlots_agree _ _ h₁) ?_
  rw [readImplicits_withPerms]
  cases hs : (desc o).stack <;> simp only [hs] at h ⊢
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨v, hv, h⟩ := bind_ok h
    cases h
    exact OkOr.bind (read?_agree (m := c.memory) hv) rfl

theorem stage_agree {o : Op} {c c' : Core} {out : SemOut} (h : o.stage c out = .ok c') :
    OkOr (o.stage (c.withPerms R W) out) (c'.withPerms R W) := by
  unfold Op.stage at h ⊢
  cases hs : (desc o).stack <;> simp only [hs] at h ⊢
  · cases h; rfl
  · obtain ⟨m, hm, h⟩ := bind_ok h
    cases h
    exact OkOr.bind (write?_agree (m := c.memory) hm) rfl
  · cases h; rfl

theorem stage_frame {o : Op} {c c' : Core} {out : SemOut} (h : o.stage c out = .ok c') : Frame c c' := by
  unfold Op.stage at h
  cases hs : (desc o).stack <;> simp only [hs] at h
  · cases h; exact Frame.refl c
  · obtain ⟨m, hm, h⟩ := bind_ok h
    cases h
    obtain ⟨hr, hw, hb⟩ := write?_frame hm
    exact ⟨hr, hw, hb⟩
  · cases h; exact Frame.of_memory rfl

theorem opRun_agree {o : Op} {args : List Arg} {c c' : Core} {obs : ByteEval.Flags} {out : SemOut}
    (h : o.run args c obs = .ok (c', out)) :
    OkOrE (o.run args (c.withPerms R W) obs) (c'.withPerms R W, out) := by
  unfold Op.run at h ⊢
  cases hvec : (desc o).vecSem with
  | some f =>
    simp only [hvec] at h ⊢
    obtain ⟨ins, hi, h⟩ := bind_ok h
    obtain ⟨fin, hf, h⟩ := bind_ok h
    cases h
    refine OkOrE.bind (OkOr.mapError (readVecSlots_agree _ _ (mapError_ok hi))) ?_
    exact OkOrE.bind (OkOr.mapError (writeVecSlots_agree _ _ _ _ (mapError_ok hf))) rfl
  | none =>
    simp only [hvec] at h ⊢
    obtain ⟨ins, hi, h⟩ := bind_ok h
    obtain ⟨out', ho, h⟩ := bind_ok h
    obtain ⟨st, hs, h⟩ := bind_ok h
    obtain ⟨fin, hf, h⟩ := bind_ok h
    cases h
    refine OkOrE.bind (OkOr.mapError (inputs_agree (mapError_ok hi))) ?_
    rw [ho]
    refine OkOrE.bind (a := out) rfl ?_
    refine OkOrE.bind (OkOr.mapError (stage_agree (mapError_ok hs))) ?_
    refine OkOrE.bind (OkOr.mapError (writeSlots_agree _ _ _ _ (mapError_ok hf))) ?_
    show (writeImplicits (fin.withPerms R W) (desc o).implicit out.implicit, out) = _
    rw [writeImplicits_withPerms]

theorem opRun_frame {o : Op} {args : List Arg} {c c' : Core} {obs : ByteEval.Flags} {out : SemOut}
    (h : o.run args c obs = .ok (c', out)) : Frame c c' := by
  unfold Op.run at h
  cases hvec : (desc o).vecSem with
  | some f =>
    simp only [hvec] at h
    obtain ⟨ins, hi, h⟩ := bind_ok h
    obtain ⟨fin, hf, h⟩ := bind_ok h
    cases h
    exact writeVecSlots_frame _ _ _ _ (mapError_ok hf)
  | none =>
    simp only [hvec] at h
    obtain ⟨ins, hi, h⟩ := bind_ok h
    obtain ⟨out', ho, h⟩ := bind_ok h
    obtain ⟨st, hs, h⟩ := bind_ok h
    obtain ⟨fin, hf, h⟩ := bind_ok h
    cases h
    exact ((stage_frame (mapError_ok hs)).trans (writeSlots_frame _ _ _ _ (mapError_ok hf))).trans
      (Frame.of_memory (writeImplicits_memory _ _ _))

theorem exec_agree {o : Op} {args : List Arg} {c c' : Core} {f f' : ByteEval.Flags}
    (h : o.exec args c f = .ok (c', f')) :
    OkOrE (o.exec args (c.withPerms R W) f) (c'.withPerms R W, f') := by
  unfold Op.exec at h ⊢
  obtain ⟨⟨fin, out⟩, hr, h⟩ := bind_ok h
  cases h
  exact OkOrE.bind (opRun_agree hr) rfl

theorem exec_frame {o : Op} {args : List Arg} {c c' : Core} {f f' : ByteEval.Flags}
    (h : o.exec args c f = .ok (c', f')) : Frame c c' := by
  unfold Op.exec at h
  obtain ⟨⟨fin, out⟩, hr, h⟩ := bind_ok h
  cases h
  exact opRun_frame hr

/-! ## The byte machine -/

theorem execute_agree {d : Decode.Decoded} {s s' : ByteEval.State} (h : ByteEval.execute d s = .ok s') :
    OkOrF (ByteEval.execute d (s.withPerms R W)) (s'.withPerms R W) := by
  obtain ⟨⟨o, args⟩, len⟩ := d
  revert h
  unfold ByteEval.execute
  dsimp only
  split
  · intro h
    obtain ⟨m, hm, h⟩ := bind_ok h
    cases h
    exact OkOrF.bind (OkOr.mapErrorF (write?_agree (m := s.core.memory) (mapError_ok hm))) rfl
  · intro h
    cases h
    exact rfl
  · intro h
    obtain ⟨out, ho, h⟩ := bind_ok h
    cases h
    refine OkOrF.bind (a := out) ?_ rfl
    rw [show (s.withPerms R W).flags = s.flags from rfl, ho]
    exact rfl
  · intro h
    obtain ⟨t, ht, h⟩ := bind_ok h
    cases h
    exact OkOrF.bind (OkOr.mapErrorF (read?_agree (m := s.core.memory) (mapError_ok ht))) rfl
  · intro h
    obtain ⟨⟨c, f⟩, he, h⟩ := bind_ok h
    cases h
    exact OkOrF.bind (OkOrE.mapErrorF (exec_agree (mapError_ok he))) rfl

theorem execute_frame {d : Decode.Decoded} {s s' : ByteEval.State} (h : ByteEval.execute d s = .ok s') :
    Frame s.core s'.core := by
  obtain ⟨⟨o, args⟩, len⟩ := d
  revert h
  unfold ByteEval.execute
  dsimp only
  split
  · intro h
    obtain ⟨m, hm, h⟩ := bind_ok h
    cases h
    obtain ⟨hr, hw, hb⟩ := write?_frame (mapError_ok hm)
    exact ⟨hr, hw, hb⟩
  · intro h
    cases h
    exact Frame.refl _
  · intro h
    obtain ⟨out, ho, h⟩ := bind_ok h
    cases h
    exact Frame.refl _
  · intro h
    obtain ⟨t, ht, h⟩ := bind_ok h
    cases h
    exact Frame.of_memory rfl
  · intro h
    obtain ⟨⟨c, f⟩, he, h⟩ := bind_ok h
    cases h
    exact exec_frame (mapError_ok he)

theorem writeByte_withPerms (m : Memory) (a : Word) (b : UInt8) :
    (m.withPerms R W).writeByte a b = (m.writeByte a b).withPerms R W := rfl

theorem writeBytes64_withPerms (m : Memory) (a : Word) (v : BitVec 512) :
    Avx2.Avx512.writeBytes64 (m.withPerms R W) a v = (Avx2.Avx512.writeBytes64 m a v).withPerms R W := by
  unfold Avx2.Avx512.writeBytes64
  suffices ∀ (xs : List (Fin 64)) (acc : Memory),
      xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i))
        (acc.withPerms R W) =
      (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i))
        acc).withPerms R W from this (List.finRange 64) m
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih => intro acc; simp only [List.foldl_cons, writeByte_withPerms]; exact ih _

theorem writeBytes64_perms (m : Memory) (a : Word) (v : BitVec 512) :
    (Avx2.Avx512.writeBytes64 m a v).readable = m.readable ∧
      (Avx2.Avx512.writeBytes64 m a v).writable = m.writable := by
  unfold Avx2.Avx512.writeBytes64
  suffices ∀ (xs : List (Fin 64)) (acc : Memory),
      (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc).readable =
        acc.readable ∧
      (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc).writable =
        acc.writable from this (List.finRange 64) m
  intro xs
  induction xs with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons x xs ih => intro acc; simp only [List.foldl_cons]; exact ih _

theorem rangeAllowed_at {p : Word → Bool} {a : Word} :
    ∀ {n : Nat}, Memory.rangeAllowed p a n = true → ∀ j < n, p (a + UInt64.ofNat j) = true
  | 0, _, _, hj => by omega
  | n + 1, hr, j, hj => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at hr
      by_cases hlast : j = n
      · subst hlast; exact hr.2
      · exact rangeAllowed_at hr.1 j (by omega)

theorem writeBytes64_out (m : Memory) (a : Word) (v : BitVec 512) {x : Word} (hx : m.writable x = false)
    (hr : Memory.rangeAllowed m.writable a 64 = true) :
    (Avx2.Avx512.writeBytes64 m a v).bytes x = m.bytes x := by
  unfold Avx2.Avx512.writeBytes64
  suffices ∀ (xs : List (Fin 64)) (acc : Memory), acc.bytes x = m.bytes x →
      (xs.foldl (fun acc i => acc.writeByte (a + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) acc).bytes x =
        m.bytes x from this (List.finRange 64) m rfl
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons i xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      have hne : x ≠ a + UInt64.ofNat i.val := by
        intro heq
        have ht := rangeAllowed_at hr i.val i.isLt
        rw [heq] at hx; rw [ht] at hx; cases hx
      simp only [Memory.writeByte, beq_iff_eq, hne, ↓reduceIte]
      exact hacc

theorem read512?_agree {m : Memory} {a : Word} {v : BitVec 512} (h : Avx2.Avx512.read512? m a = .ok v) :
    OkOr (Avx2.Avx512.read512? (m.withPerms R W) a) v := by
  have hv : Avx2.Avx512.ofLanes8_512 (fun i => m.bytes (a + UInt64.ofNat i.val)) = v := by
    unfold Avx2.Avx512.read512? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Avx2.Avx512.read512?
  split
  · exact hv
  · trivial

theorem write512?_agree {m m' : Memory} {a : Word} {v : BitVec 512}
    (h : Avx2.Avx512.write512? m a v = .ok m') :
    OkOr (Avx2.Avx512.write512? (m.withPerms R W) a v) (m'.withPerms R W) := by
  have hm : Avx2.Avx512.writeBytes64 m a v = m' := by
    unfold Avx2.Avx512.write512? at h
    split at h
    · cases h; rfl
    · cases h
  unfold Avx2.Avx512.write512?
  split
  · rw [writeBytes64_withPerms, ← hm]; rfl
  · trivial

theorem write512?_frame {m m' : Memory} {a : Word} {v : BitVec 512}
    (h : Avx2.Avx512.write512? m a v = .ok m') :
    m'.readable = m.readable ∧ m'.writable = m.writable ∧ ∀ x, m.writable x = false → m'.bytes x = m.bytes x := by
  unfold Avx2.Avx512.write512? at h
  split at h
  · rename_i hr
    cases h
    exact ⟨(writeBytes64_perms m a v).1, (writeBytes64_perms m a v).2, fun x hx => writeBytes64_out m a v hx hr⟩
  · cases h

private def avx512WithPerms (st : Avx2.Avx512.Avx512State) (R W : Word → Bool) : Avx2.Avx512.Avx512State :=
  { st with core := st.core.withPerms R W }

private def OkOr512 : Except Avx2.Avx512.Avx512Fault Avx2.Avx512.Avx512State → Avx2.Avx512.Avx512State → Prop
  | .ok x, v => x = v
  | .error (.memory _), _ => True
  | .error _, _ => False

private theorem setZmm_withPerms (st : Avx2.Avx512.Avx512State) (dst : Avx2.Avx512.Zmm) (v : BitVec 512) :
    (avx512WithPerms st R W).setZmm dst v = avx512WithPerms (st.setZmm dst v) R W := by
  unfold Avx2.Avx512.Avx512State.setZmm avx512WithPerms
  cases dst.toXmm? <;> rfl

private theorem setZmm_memory (st : Avx2.Avx512.Avx512State) (dst : Avx2.Avx512.Zmm) (v : BitVec 512) :
    (st.setZmm dst v).core.memory = st.core.memory := by
  unfold Avx2.Avx512.Avx512State.setZmm
  cases dst.toXmm? <;> rfl

private theorem execAvx512Core_agree (i : Avx2.Avx512.Avx512Instr) (st st' : Avx2.Avx512.Avx512State)
    (h : Avx2.Avx512.Avx512State.execInstr i st = .ok st') :
    OkOr512 (Avx2.Avx512.Avx512State.execInstr i (avx512WithPerms st R W)) (avx512WithPerms st' R W) := by
  cases i with
  | vmovdqu64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr at h ⊢
      cases hr : Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
      | error e => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok v =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := read512?_agree (R := R) (W := W) hr
          change OkOr512 ((Avx2.Avx512.read512? (st.core.memory.withPerms R W) (addr.eval st.core)).mapError
            Avx2.Avx512.Avx512Fault.memory >>= fun v => pure ((avx512WithPerms st R W).setZmm dst v)) _
          cases hr' : Avx2.Avx512.read512? (st.core.memory.withPerms R W) (addr.eval st.core) with
          | error _ => trivial
          | ok v' =>
              rw [hr'] at hag; subst hag
              simp only [Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
              exact setZmm_withPerms st dst v'
  | vmovdqu64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr at h ⊢
      cases hw : Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
      | error e => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok m' =>
          simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := write512?_agree (R := R) (W := W) hw
          change OkOr512 ((Avx2.Avx512.write512? (st.core.memory.withPerms R W) (addr.eval st.core)
            (st.readZmm src)).mapError Avx2.Avx512.Avx512Fault.memory >>= fun m'' =>
            pure { avx512WithPerms st R W with core := { (avx512WithPerms st R W).core with memory := m'' } }) _
          cases hw' : Avx2.Avx512.write512? (st.core.memory.withPerms R W) (addr.eval st.core) (st.readZmm src) with
          | error _ => trivial
          | ok m'' =>
              rw [hw'] at hag; subst hag
              rfl
  | vmovdqa64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr at h ⊢
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hal
        have hal' : ((addr.eval (avx512WithPerms st R W).core).toNat % 64 != 0) = false := by
          simpa [avx512WithPerms, MemAddr.eval, Core.withPerms, Core.readReg] using hal
        simp only [hal', Bool.false_eq_true, ↓reduceIte]
        cases hr : Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
        | error e => simp [hr, Except.mapError, bind, Except.bind] at h
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h
            have hag := read512?_agree (R := R) (W := W) hr
            change OkOr512 ((Avx2.Avx512.read512? (st.core.memory.withPerms R W) (addr.eval st.core)).mapError
              Avx2.Avx512.Avx512Fault.memory >>= fun v => pure ((avx512WithPerms st R W).setZmm dst v)) _
            cases hr' : Avx2.Avx512.read512? (st.core.memory.withPerms R W) (addr.eval st.core) with
            | error _ => trivial
            | ok v' =>
                rw [hr'] at hag; subst hag
                simp only [Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
                exact setZmm_withPerms st dst v'
  | vmovdqa64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr at h ⊢
      dsimp only at h ⊢
      split at h
      · cases h
      · rename_i hal
        have hal' : ((addr.eval (avx512WithPerms st R W).core).toNat % 64 != 0) = false := by
          simpa [avx512WithPerms, MemAddr.eval, Core.withPerms, Core.readReg] using hal
        simp only [hal', Bool.false_eq_true, ↓reduceIte]
        cases hw : Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
        | error e => simp [hw, Except.mapError, bind, Except.bind] at h
        | ok m' =>
            simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h
            have hag := write512?_agree (R := R) (W := W) hw
            change OkOr512 ((Avx2.Avx512.write512? (st.core.memory.withPerms R W) (addr.eval st.core)
              (st.readZmm src)).mapError Avx2.Avx512.Avx512Fault.memory >>= fun m'' =>
              pure { avx512WithPerms st R W with core := { (avx512WithPerms st R W).core with memory := m'' } }) _
            cases hw' : Avx2.Avx512.write512? (st.core.memory.withPerms R W) (addr.eval st.core) (st.readZmm src) with
            | error _ => trivial
            | ok m'' =>
                rw [hw'] at hag; subst hag
                rfl
  | vpbroadcastqMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U? at h ⊢
      cases hr : st.core.memory.read? .w64 (addr.eval st.core) with
      | error e => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok w =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := read?_agree (R := R) (W := W) hr
          change OkOr512 (((st.core.memory.withPerms R W).read? .w64 (addr.eval st.core)).mapError
            Avx2.Avx512.Avx512Fault.memory >>= fun w =>
            pure ((avx512WithPerms st R W).setZmm dst (Avx2.Avx512.vec512Broadcast64Word w))) _
          cases hr' : (st.core.memory.withPerms R W).read? .w64 (addr.eval st.core) with
          | error _ => trivial
          | ok w' =>
              rw [hr'] at hag; subst hag
              simp only [Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
              exact setZmm_withPerms st dst _
  | vpbroadcastdMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U? at h ⊢
      cases hr : st.core.memory.read? .w32 (addr.eval st.core) with
      | error e => simp [hr, Except.map, Except.mapError, bind, Except.bind] at h
      | ok w =>
          simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := read?_agree (R := R) (W := W) hr
          change OkOr512 ((((st.core.memory.withPerms R W).read? .w32 (addr.eval st.core)).map UInt64.toUInt32).mapError
            Avx2.Avx512.Avx512Fault.memory >>= fun w =>
            pure ((avx512WithPerms st R W).setZmm dst (Avx2.Avx512.vec512Broadcast32Word w))) _
          cases hr' : (st.core.memory.withPerms R W).read? .w32 (addr.eval st.core) with
          | error _ => trivial
          | ok w' =>
              rw [hr'] at hag; subst hag
              simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
              exact setZmm_withPerms st dst _
  | vpbroadcastbMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U? at h ⊢
      cases hr : st.core.memory.read? .w8 (addr.eval st.core) with
      | error e => simp [hr, Except.map, Except.mapError, bind, Except.bind] at h
      | ok w =>
          simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := read?_agree (R := R) (W := W) hr
          change OkOr512 ((((st.core.memory.withPerms R W).read? .w8 (addr.eval st.core)).map UInt64.toUInt8).mapError
            Avx2.Avx512.Avx512Fault.memory >>= fun w =>
            pure ((avx512WithPerms st R W).setZmm dst (Avx2.Avx512.vec512Broadcast8Byte w))) _
          cases hr' : (st.core.memory.withPerms R W).read? .w8 (addr.eval st.core) with
          | error _ => trivial
          | ok w' =>
              rw [hr'] at hag; subst hag
              simp only [Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
              exact setZmm_withPerms st dst _
  | vzeroupper =>
      simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at h ⊢
      subst h; rfl
  | _ =>
      simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at h ⊢
      subst h; exact setZmm_withPerms st _ _

private theorem execAvx512Ext_agree (i : Avx2.Avx512.Ext.Avx512ExtInstr) (st st' : Avx2.Avx512.Avx512State)
    (h : Avx2.Avx512.Ext.execExtInstr i st = .ok st') :
    OkOr512 (Avx2.Avx512.Ext.execExtInstr i (avx512WithPerms st R W)) (avx512WithPerms st' R W) := by
  cases i with
  | vinserti64x2Mem dst s1 addr imm =>
      unfold Avx2.Avx512.Ext.execExtInstr at h ⊢
      cases hr : st.core.memory.read128? (addr.eval st.core) with
      | error e => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok v =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hag := read128?_agree (R := R) (W := W) hr
          change OkOr512 (((st.core.memory.withPerms R W).read128? (addr.eval st.core)).mapError
            Avx2.Avx512.Avx512Fault.memory >>= fun v =>
            pure ((avx512WithPerms st R W).setZmm dst (Avx2.Avx512.Ext.vec512Insert128 (st.readZmm s1) v imm))) _
          cases hr' : (st.core.memory.withPerms R W).read128? (addr.eval st.core) with
          | error _ => trivial
          | ok v' =>
              rw [hr'] at hag; subst hag
              simp only [Except.mapError, bind, Except.bind, pure, Except.pure, OkOr512]
              exact setZmm_withPerms st dst _
  | _ =>
      simp only [Avx2.Avx512.Ext.execExtInstr, Except.ok.injEq] at h ⊢
      subst h; exact setZmm_withPerms st _ _

private theorem execAvx512Core_frame (i : Avx2.Avx512.Avx512Instr) (st st' : Avx2.Avx512.Avx512State)
    (h : Avx2.Avx512.Avx512State.execInstr i st = .ok st') : Frame st.core st'.core := by
  cases i with
  | vmovdqu64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr at h
      cases hr : Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok v =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Frame.of_memory (setZmm_memory st dst v)
  | vmovdqu64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr at h
      cases hw : Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
      | error _ => simp [hw, Except.mapError, bind, Except.bind] at h
      | ok m' =>
          simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; obtain ⟨hr, hwr, hb⟩ := write512?_frame hw; exact ⟨hr, hwr, hb⟩
  | vmovdqa64Load dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr at h
      dsimp only at h
      split at h
      · cases h
      · cases hr : Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
        | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
        | ok v =>
            simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h; exact Frame.of_memory (setZmm_memory st dst v)
  | vmovdqa64Store addr src =>
      unfold Avx2.Avx512.Avx512State.execInstr at h
      dsimp only at h
      split at h
      · cases h
      · cases hw : Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
        | error _ => simp [hw, Except.mapError, bind, Except.bind] at h
        | ok m' =>
            simp only [hw, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h; obtain ⟨hr, hwr, hb⟩ := write512?_frame hw; exact ⟨hr, hwr, hb⟩
  | vpbroadcastqMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.Avx512.read64U? at h
      cases hr : st.core.memory.read? .w64 (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Frame.of_memory (setZmm_memory st dst _)
  | vpbroadcastdMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read32U? at h
      cases hr : st.core.memory.read? .w32 (addr.eval st.core) with
      | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Frame.of_memory (setZmm_memory st dst _)
  | vpbroadcastbMem dst addr =>
      unfold Avx2.Avx512.Avx512State.execInstr Avx2.read8U? at h
      cases hr : st.core.memory.read? .w8 (addr.eval st.core) with
      | error _ => simp [hr, Except.map, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Frame.of_memory (setZmm_memory st dst _)
  | vzeroupper =>
      simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at h
      subst h; exact Frame.of_memory rfl
  | _ =>
      simp only [Avx2.Avx512.Avx512State.execInstr, Except.ok.injEq] at h
      subst h; exact Frame.of_memory (setZmm_memory st _ _)

private theorem execAvx512Ext_frame (i : Avx2.Avx512.Ext.Avx512ExtInstr) (st st' : Avx2.Avx512.Avx512State)
    (h : Avx2.Avx512.Ext.execExtInstr i st = .ok st') : Frame st.core st'.core := by
  cases i with
  | vinserti64x2Mem dst s1 addr imm =>
      unfold Avx2.Avx512.Ext.execExtInstr at h
      cases hr : st.core.memory.read128? (addr.eval st.core) with
      | error _ => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok _ =>
          simp only [hr, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h; exact Frame.of_memory (setZmm_memory st dst _)
  | _ =>
      simp only [Avx2.Avx512.Ext.execExtInstr, Except.ok.injEq] at h
      subst h; exact Frame.of_memory (setZmm_memory st _ _)

private theorem okOr512_lift {len : Nat} {s : ByteEval.State}
    {res' : Except Avx2.Avx512.Avx512Fault Avx2.Avx512.Avx512State} {st' : Avx2.Avx512.Avx512State}
    (hag : OkOr512 res' (avx512WithPerms st' R W)) :
    OkOrF (match res' with
      | .ok st'' => .ok { core := { st''.core with zmms := ByteEval.coreOfZmm st''.zmms }
                          rip := (s.withPerms R W).rip + UInt64.ofNat len
                          flags := (s.withPerms R W).flags }
      | .error (.memory f) => .error (.memory f)
      | .error (.unaligned64 a) => .error (.unaligned64 a)
      | .error (.decode rip) => .error (.decode rip))
      ({ core := { st'.core with zmms := ByteEval.coreOfZmm st'.zmms }
         rip := s.rip + UInt64.ofNat len
         flags := s.flags : ByteEval.State }.withPerms R W) := by
  cases res' with
  | ok st'' =>
      have : st'' = avx512WithPerms st' R W := hag
      subst this; rfl
  | error e =>
      cases e with
      | memory _ => trivial
      | unaligned64 _ => exact hag.elim
      | decode _ => exact hag.elim

theorem executeAvx512_agree {d : ByteEval.DecodedAvx512} {s s' : ByteEval.State}
    (h : ByteEval.executeAvx512 d s = .ok s') :
    OkOrF (ByteEval.executeAvx512 d (s.withPerms R W)) (s'.withPerms R W) := by
  unfold ByteEval.executeAvx512 at h ⊢
  dsimp only at h ⊢
  cases d with
  | core i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Avx512State.execInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st' =>
          rw [hx] at h; cases h
          exact okOr512_lift (R := R) (W := W) (len := len) (s := s)
            (execAvx512Core_agree (R := R) (W := W) i _ st' hx)
  | ext i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Ext.execExtInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st' =>
          rw [hx] at h; cases h
          exact okOr512_lift (R := R) (W := W) (len := len) (s := s)
            (execAvx512Ext_agree (R := R) (W := W) i _ st' hx)

theorem executeAvx512_frame {d : ByteEval.DecodedAvx512} {s s' : ByteEval.State}
    (h : ByteEval.executeAvx512 d s = .ok s') : Frame s.core s'.core := by
  unfold ByteEval.executeAvx512 at h
  dsimp only at h
  cases d with
  | core i len =>
      dsimp only at h
      cases hx : Avx2.Avx512.Avx512State.execInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st' =>
          rw [hx] at h; cases h
          obtain ⟨hr, hwr, hb⟩ := execAvx512Core_frame i _ st' hx
          exact ⟨hr, hwr, hb⟩
  | ext i len =>
      dsimp only at h
      cases hx : Avx2.Avx512.Ext.execExtInstr i ⟨s.core, ByteEval.zmmOfCore s.core.zmms, s.rip, s.flags⟩ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st' =>
          rw [hx] at h; cases h
          obtain ⟨hr, hwr, hb⟩ := execAvx512Ext_frame i _ st' hx
          exact ⟨hr, hwr, hb⟩

/-- **Agreement or fault, one step.** -/
theorem step_agree {text : ByteArray} {base : Word} {s s' : ByteEval.State}
    (h : ByteEval.step text base s = .ok s') :
    OkOrF (ByteEval.step text base (s.withPerms R W)) (s'.withPerms R W) := by
  unfold ByteEval.step at h ⊢
  dsimp only at h ⊢
  rw [show (s.withPerms R W).rip = s.rip from rfl]
  cases hd : Decode.decodeAt text (s.rip - base).toNat with
  | some d => rw [hd] at h; exact execute_agree h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (s.rip - base).toNat with
      | none => rw [h512] at h; cases h
      | some d512 => rw [h512] at h; exact executeAvx512_agree h

/-- **The frame, one step.** -/
theorem step_frame {text : ByteArray} {base : Word} {s s' : ByteEval.State}
    (h : ByteEval.step text base s = .ok s') : Frame s.core s'.core := by
  unfold ByteEval.step at h
  dsimp only at h
  cases hd : Decode.decodeAt text (s.rip - base).toNat with
  | some d => rw [hd] at h; exact execute_frame h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (s.rip - base).toNat with
      | none => rw [h512] at h; cases h
      | some d512 => rw [h512] at h; exact executeAvx512_frame h

/-- **Agreement or fault, a run.** -/
theorem run_agree {text : ByteArray} {base : Word} :
    ∀ (n : Nat) {s s' : ByteEval.State}, ByteEval.run text base n s = .ok s' →
      OkOrF (ByteEval.run text base n (s.withPerms R W)) (s'.withPerms R W)
  | 0, s, s', h => by cases h; exact rfl
  | n + 1, s, s', h => by
    obtain ⟨s₁, h₁, h⟩ := bind_ok h
    exact OkOrF.bind (step_agree h₁) (run_agree n h)

/-- **The frame, a run.** -/
theorem run_frame {text : ByteArray} {base : Word} :
    ∀ (n : Nat) {s s' : ByteEval.State}, ByteEval.run text base n s = .ok s' → Frame s.core s'.core
  | 0, s, s', h => by cases h; exact Frame.refl _
  | n + 1, s, s', h => by
    obtain ⟨s₁, h₁, h⟩ := bind_ok h
    exact (step_frame h₁).trans (run_frame n h)

/-- What `OkOrF` says: the value, or a memory fault. -/
theorem OkOrF.cases {α : Type} {e : Except ByteEval.Fault α} {a : α} (h : OkOrF e a) :
    e = .ok a ∨ ∃ f, e = .error (.memory f) := by
  cases e with
  | ok x => exact .inl (congrArg _ h)
  | error f => cases f <;> first | exact .inr ⟨_, rfl⟩ | cases h

end ByteAgree

/-- **Agreement or fault** (`ByteAgree.step_agree`, stated on two memories):
where the byte machine steps on memory `m₁`, it steps alike on a memory `m₂`
with the same bytes and any permissions, or faults there on a memory access;
the bytes it writes are the same and `m₂` keeps its permissions. -/
theorem ByteEval.step_agree {text : ByteArray} {base : Word} {regs : Registers} {xmms : XMMRegisters}
    {zmms : ZMMRegisters}
    {m₁ m₂ : Memory} {rip : Word} {flags : ByteEval.Flags} {s₁ : ByteEval.State} (hb : m₁.bytes = m₂.bytes)
    (h : ByteEval.step text base ⟨⟨regs, m₁, xmms, zmms⟩, rip, flags⟩ = .ok s₁) :
    (∃ fault, ByteEval.step text base ⟨⟨regs, m₂, xmms, zmms⟩, rip, flags⟩ = .error (.memory fault)) ∨
    ByteEval.step text base ⟨⟨regs, m₂, xmms, zmms⟩, rip, flags⟩ = .ok (s₁.withPerms m₂.readable m₂.writable) := by
  have he : (⟨⟨regs, m₂, xmms, zmms⟩, rip, flags⟩ : ByteEval.State) =
      (⟨⟨regs, m₁, xmms, zmms⟩, rip, flags⟩ : ByteEval.State).withPerms m₂.readable m₂.writable := by
    obtain ⟨b₂, r₂, w₂⟩ := m₂
    cases hb
    rfl
  rw [he]
  exact (ByteAgree.OkOrF.cases (ByteAgree.step_agree h)).symm

end IxCC.X86
