import Aiur.Optimized.LookupPayloads

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

/-- Pack the address as a separate field wire. The stored value keeps its full
nominal type and width, so unrelated ROM layouts cannot accidentally merge. -/
def memoryWords (address : Polynomial F) (value : WireValue (Polynomial F)) : List (WireValue (Polynomial F)) :=
  [WireValue.field address, value]

def unpackMemory (zero : α) (wires : List (WireValue α)) : α × WireValue α :=
  match wires with
  | address :: value :: _ => (address.words.headD zero, value)
  | _ => (zero, ⟨.tuple [], []⟩)

omit [DecidableEq F] in
theorem unpackMemory_denote (wires : List (WireValue (Polynomial F))) (a : Witness → F) :
    unpackMemory (0 : F) (denoteWires a wires) =
      ((unpackMemory (.const 0) wires).1.denote a,
       (unpackMemory (.const 0) wires).2.map (Circuit.ArithExpr.denote a)) := by
  cases wires with
  | nil => rfl
  | cons address rest =>
    cases rest with
    | nil => rfl
    | cons value rest =>
      rcases address with ⟨type, words⟩
      cases words <;> rfl

def Payload.emitMemory {ctx : Context F} (p : Payload ctx) : Circuit.MemoryLookup F :=
  let (address, value) := unpackMemory (.const 0) p.wires
  ⟨address, value, p.guard.expr⟩

theorem Payload.emitMemory_valid {ctx : Context F} (p : Payload ctx) (rom : WireROM F) (a : Witness → F) :
    p.emitMemory.Valid rom a ↔
      (p.guard.expr.denote a = 1 → unpackMemory (0 : F) (denoteWires a p.wires) ∈ rom.entries) := by
  rw [unpackMemory_denote]
  rfl

theorem Payload.join_memory {ctx : Context F} {left right : Payload ctx}
    (different : left.guard.exclusive right.guard = true)
    (shape : left.wires.map wireShape = right.wires.map wireShape)
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    (left.join right different).emitMemory.Valid rom a ↔
      left.emitMemory.Valid rom a ∧ right.emitMemory.Valid rom a := by
  rw [Payload.emitMemory_valid, Payload.emitMemory_valid, Payload.emitMemory_valid]
  rcases left.guard.boolean a valid with l | l
  · rcases right.guard.boolean a valid with r | r
    · simp [Payload.join, Guard.join, Scalar.Circuit.ArithExpr.denote, l, r]
    · rw [Payload.join_right different shape valid r]
      simp [Payload.join, Guard.join, Scalar.Circuit.ArithExpr.denote, l, r]
  · have r := Guard.exclusive_sound different valid (by rw [l]; exact one_ne_zero)
    rw [Payload.join_left different shape valid l]
    simp [Payload.join, Guard.join, Scalar.Circuit.ArithExpr.denote, l, r]

def memoryValid {ctx : Context F} (rom : WireROM F) (a : Witness → F) (slots : List (Payload ctx)) : Prop :=
  ∀ slot ∈ slots, slot.emitMemory.Valid rom a

@[simp] theorem memoryValid_cons {ctx : Context F} (rom : WireROM F) (a : Witness → F)
    (slot : Payload ctx) (slots : List (Payload ctx)) :
    memoryValid rom a (slot :: slots) ↔ slot.emitMemory.Valid rom a ∧ memoryValid rom a slots := by
  simp only [memoryValid, List.forall_mem_cons]

def insertMemory {ctx : Context F} (right : Payload ctx) : List (Payload ctx) → List (Payload ctx)
  | [] => [right]
  | left :: rest =>
    if left.wires.map wireShape = right.wires.map wireShape then
      if different : left.guard.exclusive right.guard = true then
        left.join right different :: rest
      else left :: insertMemory right rest
    else left :: insertMemory right rest

theorem insertMemory_valid {ctx : Context F} (right : Payload ctx) (slots : List (Payload ctx))
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (insertMemory right slots) ↔ memoryValid rom a slots ∧ right.emitMemory.Valid rom a := by
  induction slots with
  | nil => simp [insertMemory, memoryValid]
  | cons left rest ih =>
    unfold insertMemory
    split
    · split
      · rw [memoryValid_cons, memoryValid_cons, Payload.join_memory (by assumption) (by assumption) valid]
        tauto
      · rw [memoryValid_cons, memoryValid_cons, ih]; tauto
    · rw [memoryValid_cons, memoryValid_cons, ih]; tauto

def mergeMemory {ctx : Context F} (slots : List (Payload ctx)) : List (Payload ctx) :=
  slots.foldl (fun acc slot => insertMemory slot acc) []

theorem mergeMemory_valid {ctx : Context F} (slots : List (Payload ctx))
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (mergeMemory slots) ↔ memoryValid rom a slots := by
  have fold (rest acc : List (Payload ctx)) :
      memoryValid rom a (rest.foldl (fun acc slot => insertMemory slot acc) acc) ↔
        memoryValid rom a acc ∧ memoryValid rom a rest := by
    induction rest generalizing acc with
    | nil => simp [memoryValid]
    | cons slot rest ih =>
      rw [List.foldl_cons, ih, insertMemory_valid slot acc valid, memoryValid_cons]
      tauto
  simpa only [mergeMemory, memoryValid, List.not_mem_nil, false_implies, implies_true, true_and] using fold slots []

/-- A merged memory bucket retaining both the combined payload and its original
members, allowing `≥ minSize`-way (or degree-`≤ 1`) selective merging. -/
structure MemoryGroup (ctx : Context F) where
  merged : Payload ctx
  members : List (Payload ctx)
  valid_iff : ∀ a, ctx.Valid a → ∀ rom, merged.emitMemory.Valid rom a ↔ memoryValid rom a members

def MemoryGroup.single {ctx : Context F} (slot : Payload ctx) : MemoryGroup ctx where
  merged := slot
  members := [slot]
  valid_iff _ _ _ := by simp [memoryValid]

def MemoryGroup.join {ctx : Context F} (left : MemoryGroup ctx) (right : Payload ctx)
    (different : left.merged.guard.exclusive right.guard = true)
    (shape : left.merged.wires.map wireShape = right.wires.map wireShape) : MemoryGroup ctx where
  merged := left.merged.join right different
  members := left.members ++ [right]
  valid_iff a valid rom := by
    rw [Payload.join_memory different shape valid rom, left.valid_iff a valid rom]
    simp only [memoryValid, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hl, hr⟩ s (hs | rfl)
      · exact hl s hs
      · exact hr
    · intro h
      exact ⟨fun s hs => h s (Or.inl hs), h right (Or.inr rfl)⟩

def Payload.maxArgDeg {ctx : Context F} (p : Payload ctx) : Nat :=
  p.wires.foldl (fun acc w => w.words.foldl (fun d q => max d q.degree) acc) 0

def MemoryGroup.select {ctx : Context F} (minSize : Nat) (g : MemoryGroup ctx) : List (Payload ctx) :=
  if g.members.length ≥ minSize || g.merged.maxArgDeg ≤ 1 then [g.merged] else g.members

theorem MemoryGroup.select_valid {ctx : Context F} (minSize : Nat) (g : MemoryGroup ctx)
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (g.select minSize) ↔ g.merged.emitMemory.Valid rom a := by
  unfold MemoryGroup.select
  split
  · simp [memoryValid]
  · exact (g.valid_iff a valid rom).symm

def memoryGroupsValid {ctx : Context F} (rom : WireROM F) (a : Witness → F)
    (groups : List (MemoryGroup ctx)) : Prop :=
  ∀ g ∈ groups, g.merged.emitMemory.Valid rom a

def insertMemoryGroup {ctx : Context F} (right : Payload ctx) :
    List (MemoryGroup ctx) → List (MemoryGroup ctx)
  | [] => [MemoryGroup.single right]
  | left :: rest =>
    if shape : left.merged.wires.map wireShape = right.wires.map wireShape then
      if different : left.merged.guard.exclusive right.guard = true then
        left.join right different shape :: rest
      else left :: insertMemoryGroup right rest
    else left :: insertMemoryGroup right rest

theorem insertMemoryGroup_valid {ctx : Context F} (right : Payload ctx)
    (groups : List (MemoryGroup ctx)) {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryGroupsValid rom a (insertMemoryGroup right groups) ↔
      memoryGroupsValid rom a groups ∧ right.emitMemory.Valid rom a := by
  induction groups with
  | nil => simp [insertMemoryGroup, MemoryGroup.single, memoryGroupsValid]
  | cons left rest ih =>
    unfold insertMemoryGroup
    split
    · split
      · rename_i shape different
        simp only [memoryGroupsValid, List.forall_mem_cons, MemoryGroup.join]
        rw [Payload.join_memory different shape valid rom]
        tauto
      · simp only [memoryGroupsValid, List.forall_mem_cons] at ih ⊢; tauto
    · simp only [memoryGroupsValid, List.forall_mem_cons] at ih ⊢; tauto

def mergeMemoryMin {ctx : Context F} (minSize : Nat) (slots : List (Payload ctx)) :
    List (Payload ctx) :=
  (slots.foldl (fun acc slot => insertMemoryGroup slot acc) []).flatMap (MemoryGroup.select minSize)

theorem mergeMemoryMin_valid {ctx : Context F} (minSize : Nat) (slots : List (Payload ctx))
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (mergeMemoryMin minSize slots) ↔ memoryValid rom a slots := by
  have flat : ∀ groups : List (MemoryGroup ctx),
      memoryValid rom a (groups.flatMap (MemoryGroup.select minSize)) ↔
        memoryGroupsValid rom a groups := by
    intro groups
    induction groups with
    | nil => simp [memoryValid, memoryGroupsValid]
    | cons g gs ih =>
        simp only [List.flatMap_cons, memoryValid, List.mem_append,
          memoryGroupsValid, List.forall_mem_cons] at ih ⊢
        constructor
        · intro h
          refine ⟨(MemoryGroup.select_valid minSize g valid rom).mp (fun s hs => h s (Or.inl hs)), ?_⟩
          exact ih.mp (fun s hs => h s (Or.inr hs))
        · rintro ⟨hg, hgs⟩ s (hs | hs)
          · exact (MemoryGroup.select_valid minSize g valid rom).mpr hg s hs
          · exact ih.mpr hgs s hs
  have fold (rest : List (Payload ctx)) (acc : List (MemoryGroup ctx)) :
      memoryGroupsValid rom a (rest.foldl (fun acc slot => insertMemoryGroup slot acc) acc) ↔
        memoryGroupsValid rom a acc ∧ memoryValid rom a rest := by
    induction rest generalizing acc with
    | nil => simp [memoryValid]
    | cons slot rest ih =>
      rw [List.foldl_cons, ih, insertMemoryGroup_valid slot acc valid rom, memoryValid_cons]
      tauto
  unfold mergeMemoryMin
  rw [flat, fold]
  simp [memoryGroupsValid]

def insertMemoryDeg1 {ctx : Context F} (right : Payload ctx) : List (Payload ctx) → List (Payload ctx)
  | [] => [right]
  | left :: rest =>
    if left.wires.map wireShape = right.wires.map wireShape then
      if different : left.guard.exclusive right.guard = true then
        if left.canJoinDeg1 right then
          let joined := left.join right different
          if joined.maxDegree ≤ 1 then joined :: rest
          else left :: insertMemoryDeg1 right rest
        else left :: insertMemoryDeg1 right rest
      else left :: insertMemoryDeg1 right rest
    else left :: insertMemoryDeg1 right rest

theorem insertMemoryDeg1_valid {ctx : Context F} (right : Payload ctx) (slots : List (Payload ctx))
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (insertMemoryDeg1 right slots) ↔ memoryValid rom a slots ∧ right.emitMemory.Valid rom a := by
  induction slots with
  | nil => simp [insertMemoryDeg1, memoryValid]
  | cons left rest ih =>
    unfold insertMemoryDeg1
    split
    · split
      · split
        · dsimp only
          split
          · rw [memoryValid_cons, memoryValid_cons, Payload.join_memory (by assumption) (by assumption) valid]
            tauto
          · rw [memoryValid_cons, memoryValid_cons, ih]; tauto
        · rw [memoryValid_cons, memoryValid_cons, ih]; tauto
      · rw [memoryValid_cons, memoryValid_cons, ih]; tauto
    · rw [memoryValid_cons, memoryValid_cons, ih]; tauto

def mergeMemoryDeg1 {ctx : Context F} (slots : List (Payload ctx)) : List (Payload ctx) :=
  slots.foldl (fun acc slot => insertMemoryDeg1 slot acc) []

theorem mergeMemoryDeg1_valid {ctx : Context F} (slots : List (Payload ctx))
    {a : Witness → F} (valid : ctx.Valid a) (rom : WireROM F) :
    memoryValid rom a (mergeMemoryDeg1 slots) ↔ memoryValid rom a slots := by
  have fold (rest acc : List (Payload ctx)) :
      memoryValid rom a (rest.foldl (fun acc slot => insertMemoryDeg1 slot acc) acc) ↔
        memoryValid rom a acc ∧ memoryValid rom a rest := by
    induction rest generalizing acc with
    | nil => simp [memoryValid]
    | cons slot rest ih =>
      rw [List.foldl_cons, ih, insertMemoryDeg1_valid slot acc valid, memoryValid_cons]
      tauto
  simpa only [mergeMemoryDeg1, memoryValid, List.not_mem_nil, false_implies, implies_true, true_and] using fold slots []

end Aiur.Optimized.LookupMerging
