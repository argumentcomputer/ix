import IxCC.X86.ExternStep

/-!
# Rows on two related cores, and what a row leaves alone

Layout's proofs run one typed program beside a renumbered copy. Their
cores have equal registers and memories that agree outside a mask of
return-slot bytes (`Stream.MemoryRelated`), exactly E2's relation between
the typed and the byte machine with no active frames. So E2's generic
`run_pair` applies: on such cores a row computes the same result, faults
alike, and leaves cores related under the mask with its written bytes
cleared (`exec_pair`).

A row also leaves every byte outside its write footprint (`Op.writes`)
unchanged (`run_bytes_outside`), so the return tokens of active frames,
which no safe row writes, survive it (`TokensAt`).
-/

namespace IxCC.X86.Layout.Proof

open IxCC.X86
open IxCC.X86.Stream

/-! ## Related cores -/

/-- The outcome of a row on two related cores: the same fault, or the same
flags and related cores under the next mask. -/
def ExecPair (holes : Holes) : Except ExecFault (Core × ByteEval.Flags) → Except ExecFault (Core × ByteEval.Flags) → Prop
  | .ok (c, f), .ok (c', f') =>
      f' = f ∧ c'.registers = c.registers ∧ c'.xmms = c.xmms ∧ c'.zmms = c.zmms ∧ MemoryRelated holes c.memory c'.memory
  | .error e, .error e' => e' = e
  | _, _ => False

theorem OperationSafe.noFrames {holes : Holes} {frames : List ReturnFrame} {op : Decode.Operation} {core : Core}
    (safe : OperationSafe holes frames op core) : OperationSafe holes [] op core :=
  ⟨safe.1, fun _ _ frame member => by simp at member⟩

/-- E2's `run_pair` with no active frames, for `Op.exec`. -/
theorem exec_pair {holes : Holes} {core core' : Core} (registers : core'.registers = core.registers)
    (xmms : core'.xmms = core.xmms) (zmms : core'.zmms = core.zmms)
    (memory : MemoryRelated holes core.memory core'.memory) (o : Op) (args : List Arg) (flags : ByteEval.Flags)
    {frames : List ReturnFrame} (safe : OperationSafe holes frames (.op o args) core) :
    ExecPair (nextHoles holes (.op o args) core) (o.exec args core flags) (o.exec args core' flags) := by
  have related : CoreRelated default 0 holes [] core core' :=
    ⟨registers.symm, xmms.symm, zmms.symm, memory, fun frame member => by simp at member⟩
  have pair := run_pair related o args (flags.restrict (desc o).flagsIn) (OperationSafe.noFrames safe)
  unfold Op.exec
  cases h : o.run args core (flags.restrict (desc o).flagsIn) <;>
    cases h' : o.run args core' (flags.restrict (desc o).flagsIn) <;>
    simp only [h, h', RunPair] at pair
  · simp [bind, Except.bind, ExecPair, pair]
  · rename_i r r'
    obtain ⟨c, out⟩ := r
    obtain ⟨c', out'⟩ := r'
    obtain ⟨same, rel⟩ := pair
    subst same
    simp only [bind, Except.bind, pure, Except.pure, ExecPair]
    exact ⟨trivial, rel.registers.symm, rel.xmms.symm, rel.zmms.symm, rel.memory⟩

/-! ## Bytes a row does not write -/

/-- `a` lies outside every range of an access list. -/
def Outside (a : Word) (accesses : List Access) : Prop :=
  ∀ access ∈ accesses, ∀ i < access.bytes, a ≠ access.address + UInt64.ofNat i

theorem write?_bytes {memory memory' : Memory} {width : Width} {address value a : Word}
    (h : memory.write? width address value = .ok memory') (outside : ∀ i < width.bytes, a ≠ address + UInt64.ofNat i) :
    memory'.bytes a = memory.bytes a := by
  simp only [Memory.write?] at h
  split at h
  · cases h
    exact Memory.writeLittle_bytes_outside _ _ _ _ _ outside
  · cases h

theorem store_bytes {before core core' : Core} {width : Width} {value : Word} {arg : Arg}
    (h : arg.store before width value core = .ok core') {a : Word} (outside : Outside a (arg.access before width)) :
    core'.memory.bytes a = core.memory.bytes a := by
  cases arg with
  | reg r =>
      simp only [Arg.store, Except.ok.injEq] at h
      subst h
      cases width <;> rfl
  | xmm r =>
      simp only [Arg.store, Except.ok.injEq] at h
      subst h
      rfl
  | imm v =>
      simp only [Arg.store, Except.ok.injEq] at h
      subst h
      rfl
  | mem address =>
      simp only [Arg.store, bind, Except.bind] at h
      cases hw : core.memory.write? width (address.eval before) value with
      | error e => simp [hw] at h
      | ok mem' =>
          simp only [hw, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact write?_bytes hw (outside ⟨address.eval before, width.bytes⟩ (by simp [Arg.access, Arg.accessBytes]))

theorem write128?_bytes {memory memory' : Memory} {address a : Word} {value : Vec128}
    (h : memory.write128? address value = .ok memory') (outside : ∀ i < 16, a ≠ address + UInt64.ofNat i) :
    memory'.bytes a = memory.bytes a := by
  simp only [Memory.write128?] at h
  split at h
  · cases h
    have h1 : ∀ i < 8, a ≠ address + UInt64.ofNat i := fun i hi => outside i (by omega)
    have h2 : ∀ i < 8, a ≠ address + 8 + UInt64.ofNat i := fun i hi => by
      have hne := outside (8 + i) (by omega)
      rw [UInt64.ofNat_add, ← UInt64.add_assoc] at hne
      exact hne
    show ((memory.writeLittle address value.lo 8).writeLittle (address + 8) value.hi 8).bytes a = memory.bytes a
    rw [Memory.writeLittle_bytes_outside _ _ _ _ _ h2, Memory.writeLittle_bytes_outside _ _ _ _ _ h1]
  · cases h

theorem storeVec_bytes {before core core' : Core} {slot : Slot} {value : RegVal} {arg : Arg}
    (h : arg.storeVec before slot value core = .ok core') {a : Word}
    (outside : Outside a (arg.accessBytes before slot.bytes)) :
    core'.memory.bytes a = core.memory.bytes a := by
  cases arg with
  | xmm r =>
      simp only [Arg.storeVec, Except.ok.injEq] at h
      subst h; rfl
  | reg r =>
      simp only [Arg.storeVec, Except.ok.injEq] at h
      subst h; cases slot.width <;> rfl
  | imm v =>
      simp only [Arg.storeVec, Except.ok.injEq] at h
      subst h; rfl
  | mem address =>
      simp only [Arg.storeVec] at h
      cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      · have hsb : slot.bytes = slot.width.bytes := by simp [Slot.bytes, hvec]
        cases hw : core.memory.write? slot.width (address.eval before) value.asWord with
        | error e => simp [hw] at h
        | ok mem' =>
            simp only [hw, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact write?_bytes hw (by simpa [hsb] using outside ⟨address.eval before, slot.bytes⟩ (by simp [Arg.accessBytes]))
      · have hsb : slot.bytes = 16 := by simp [Slot.bytes, hvec]
        cases hw : core.memory.write128? (address.eval before) value.asVec with
        | error e => simp [hw] at h
        | ok mem' =>
            simp only [hw, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact write128?_bytes hw (by simpa [hsb] using outside ⟨address.eval before, slot.bytes⟩ (by simp [Arg.accessBytes]))

theorem writeVecSlots_bytes (before : Core) :
    ∀ (core : Core) (slots : List Slot) (args : List Arg) (results : List RegVal) (core' : Core),
      writeVecSlots before core slots args results = .ok core' → ∀ a, Outside a (slotWrites before slots args) →
        core'.memory.bytes a = core.memory.bytes a
  | core, [], args, results, core', h, a, _ => by
      cases args <;> simp [writeVecSlots, pure, Except.pure] at h <;> rw [h]
  | core, slot :: slots, [], results, core', h, a, _ => by
      simp [writeVecSlots, pure, Except.pure] at h
      rw [h]
  | core, slot :: slots, arg :: args, results, core', h, a, outside => by
      simp only [slotWrites] at outside
      cases hrole : slot.role
      case read | address =>
        simp only [writeVecSlots, hrole] at h
        exact writeVecSlots_bytes before core slots args results core' h a
          (fun access member => outside access (List.mem_append_right _ (by simpa [hrole] using member)))
      all_goals
        simp only [writeVecSlots, hrole, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i mid hs
          rw [writeVecSlots_bytes before mid slots args results.tail core' h a
            (fun access member => outside access (List.mem_append_right _ member))]
          exact storeVec_bytes hs (fun access member => outside access
            (List.mem_append_left _ (by simpa [hrole] using member)))

theorem writeSlots_bytes (before : Core) :
    ∀ (core : Core) (slots : List Slot) (args : List Arg) (results : List Word) (core' : Core),
      writeSlots before core slots args results = .ok core' → ∀ a, Outside a (slotWrites before slots args) →
        core'.memory.bytes a = core.memory.bytes a
  | core, [], args, results, core', h, a, _ => by
      cases args <;> simp [writeSlots, pure, Except.pure] at h <;> rw [h]
  | core, slot :: slots, [], results, core', h, a, _ => by
      simp [writeSlots, pure, Except.pure] at h
      rw [h]
  | core, slot :: slots, arg :: args, results, core', h, a, outside => by
      simp only [slotWrites] at outside
      cases hrole : slot.role
      case read | address =>
        simp only [writeSlots, hrole] at h
        exact writeSlots_bytes before core slots args results core' h a
          (fun access member => outside access (List.mem_append_right _ (by simpa [hrole] using member)))
      all_goals
        simp only [writeSlots, hrole, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i mid hs
          rw [writeSlots_bytes before mid slots args results.tail core' h a
            (fun access member => outside access (List.mem_append_right _ member))]
          have hbytes : slot.width.bytes = slot.bytes ∨ slot.vec = true := by
            cases hv : slot.vec <;> simp [Slot.bytes, hv]
          -- Note: scalar rows have `slot.vec = false`, and in general `slot.width.bytes ≤ slot.bytes`
          exact store_bytes hs (fun access member => by
            cases arg with
            | mem addr =>
                simp only [Arg.access, Arg.accessBytes, List.mem_singleton] at member
                subst member
                intro i hi
                have hle : slot.width.bytes ≤ slot.bytes := by
                  cases hv : slot.vec <;> simp [Slot.bytes, hv]
                  cases slot.width <;> decide
                exact outside ⟨addr.eval before, slot.bytes⟩
                  (List.mem_append_left _ (by simp [hrole, Arg.accessBytes])) i (Nat.lt_of_lt_of_le hi hle)
            | reg _ | xmm _ | imm _ => simp [Arg.access, Arg.accessBytes] at member)

theorem writeImplicits_memory :
    ∀ (core : Core) (implicits : List Implicit) (results : List Word),
      (writeImplicits core implicits results).memory = core.memory
  | core, [], results => by cases results <;> rfl
  | core, implicit :: implicits, results => by
      simp only [writeImplicits]
      split
      · rw [writeImplicits_memory]
        cases implicit.width <;> rfl
      · exact writeImplicits_memory core implicits results

theorem stage_bytes {o : Op} {core staged : Core} {out : SemOut} (h : o.stage core out = .ok staged) {a : Word}
    (outside : Outside a (o.pushes core)) : staged.memory.bytes a = core.memory.bytes a := by
  unfold Op.stage at h
  unfold Op.pushes at outside
  cases hstack : (desc o).stack with
  | none =>
      simp only [hstack, pure, Except.pure, Except.ok.injEq] at h
      rw [h]
  | pop =>
      simp only [hstack, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]
      rfl
  | push =>
      simp only [hstack] at h outside
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · rename_i mem hw
        simp only [pure, Except.pure, Except.ok.injEq] at h
        rw [← h]
        exact write?_bytes hw (outside ⟨core.readReg .rsp - 8, 8⟩ (by simp))

/-- A successful row leaves every byte outside its write footprint. -/
theorem run_bytes_outside {o : Op} {args : List Arg} {core core₁ : Core} {observed : ByteEval.Flags}
    {out : SemOut} (h : o.run args core observed = .ok (core₁, out)) {a : Word}
    (outside : Outside a (o.writes args core)) : core₁.memory.bytes a = core.memory.bytes a := by
  unfold Op.run at h
  cases hvec : (desc o).vecSem with
  | some f =>
      simp only [hvec, bind, Except.bind, Except.mapError] at h
      cases hi : readVecSlots core (desc o).slots args with
      | error e => simp [hi] at h
      | ok inputs =>
      simp only [hi] at h
      cases hw : writeVecSlots core core (desc o).slots args (f inputs) with
      | error e => simp [hw] at h
      | ok final =>
      simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold Op.writes at outside
      exact writeVecSlots_bytes core core _ _ _ final hw a
        (fun access member => outside access (List.mem_append_right _ member))
  | none =>
      simp only [hvec, bind, Except.bind, Except.mapError] at h
      cases hi : o.inputs args core with
      | error e => simp [hi] at h
      | ok inputs =>
      simp only [hi] at h
      cases hs : (desc o).sem ⟨inputs, observed⟩ with
      | error e => simp [hs] at h
      | ok sout =>
      simp only [hs] at h
      cases hst : o.stage core sout with
      | error e => simp [hst] at h
      | ok staged =>
      simp only [hst] at h
      cases hw : writeSlots core staged (desc o).slots args sout.results with
      | error e => simp [hw] at h
      | ok final =>
      simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      unfold Op.writes at outside
      rw [writeImplicits_memory, writeSlots_bytes core staged _ _ _ final hw a
        (fun access member => outside access (List.mem_append_right _ member))]
      exact stage_bytes hst (fun access member => outside access (List.mem_append_left _ member))

theorem exec_bytes_outside {o : Op} {args : List Arg} {core core₁ : Core} {flags flags₁ : ByteEval.Flags}
    (h : o.exec args core flags = .ok (core₁, flags₁)) {a : Word} (outside : Outside a (o.writes args core)) :
    core₁.memory.bytes a = core.memory.bytes a := by
  unfold Op.exec at h
  simp only [bind, Except.bind] at h
  cases hr : o.run args core (flags.restrict (desc o).flagsIn) with
  | error e => simp [hr] at h
  | ok r =>
      obtain ⟨c, out⟩ := r
      simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact run_bytes_outside hr outside

/-! ## Return tokens -/

/-- Each active frame's return slot holds its continuation token. -/
def TokensAt (memory : Memory) (frames : List ReturnFrame) : Prop :=
  ∀ frame ∈ frames, memory.read64 frame.returnSlot = frame.continuation.encode

theorem TokensAt.bytes {memory memory' : Memory} {frames : List ReturnFrame} (tokens : TokensAt memory frames)
    (same : ∀ frame ∈ frames, ∀ i < 8, memory'.bytes (frame.returnSlot + UInt64.ofNat i) =
      memory.bytes (frame.returnSlot + UInt64.ofNat i)) : TokensAt memory' frames := by
  intro frame member
  rw [← tokens frame member]
  exact Memory.readLittle_congr _ _ _ _ (fun i bound => same frame member i bound)

theorem TokensAt.suffix {memory : Memory} {frames rest : List ReturnFrame} (tokens : TokensAt memory frames)
    (suffix : rest <:+ frames) : TokensAt memory rest :=
  fun frame member => tokens frame (suffix.subset member)

/-- A row whose writes miss every active return slot keeps the tokens. -/
theorem TokensAt.exec {frames : List ReturnFrame} {o : Op} {args : List Arg} {core core₁ : Core}
    {flags flags₁ : ByteEval.Flags} (tokens : TokensAt core.memory frames)
    (h : o.exec args core flags = .ok (core₁, flags₁))
    (disjoint : ∀ access ∈ o.writes args core, FramesDisjoint frames access.address access.bytes) :
    TokensAt core₁.memory frames :=
  tokens.bytes fun frame member i bound => exec_bytes_outside h fun access accessMember j jBound =>
    disjoint access accessMember frame member i bound j jBound

end IxCC.X86.Layout.Proof
