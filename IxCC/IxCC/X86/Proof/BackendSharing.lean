import IxCC.X86.BlockSharing
import IxCC.X86.Layout.Proof.Linearize
import IxCC.X86.CompactObjectSafe

/-!
# Soundness of Certified Block Sharing & Tail-Merging (`IxCC.X86.Proof.BackendSharing`)

Proves that any typed x86 program pair `(p, q)` accepted by the hash-free certificate
checker `BlockSharing.checkSharing p q map = true` is a step-for-step exact simulation
(zero step overhead, zero clock slowdown, zero reliance on `Std.HashMap` or `Hashable`):

- **`checkSharing_sound`**: inverts `checkSharing p q map = true` into the graph
  homomorphism `SharingSetup p q map`.
- **`sharing_safe` & `sharing_step`**: every safe step of `cp` is matched by a safe step
  of `cq` with identical return-slot mask `holeStep` and preserved bisimulation `SRel`.
- **`sharing_safeSteps` & `sharing_run`**: `Stream.SafeSteps` runs from `Machine.initial`
  transfer with the exact same step count `n` and final mask `holes'`.
- **`sharing_end`**: `.running`, `.halted v`, `Exit core₀ retAddr st val`, and registers
  transfer from `cp` to `cq`.
- **`sharing_ends`**: `ObjectEval.Ends` transfers from `cp` to `cq` with the exact same
  clock bound `bound` (composing directly with `ObjectEval.sim_of_ends_compact` for
  certified compact-encoded ELF objects).
-/

set_option autoImplicit false

namespace IxCC.X86.Proof.BackendSharing

open IxCC.X86
open IxCC.X86.Stream
open IxCC.X86.BlockSharing
open IxCC.X86.Layout.Proof

/-! ## Certificate Inversion (`SharingSetup`) -/

/-- Decoded graph-homomorphism invariants guaranteed by `checkSharing p q map = true`
together with `p.wellFormed = true`. -/
structure SharingSetup (p q : Program) (map : Array Nat) : Prop where
  wf : p.wellFormed = true
  mapSize : map.size = p.blocks.size
  smallQ : q.blocks.size < UInt32.size
  entryBound : p.entry.toNat < p.blocks.size
  entryEq : q.entry = remapBlockId map p.entry
  blockRel : ∀ i < p.blocks.size,
    ∃ src j dst,
      p.blocks[i]? = some src ∧
      map[i]? = some j ∧
      j < q.blocks.size ∧
      q.blocks[j]? = some dst ∧
      dst.instructions = src.instructions.map (remapInstr map) ∧
      clearReachTerm dst.terminator = remapTerm map src.terminator

theorem checkSharing_sound {p q : Program} {map : Array Nat}
    (wf : p.wellFormed = true) (h : checkSharing p q map = true) :
    SharingSetup p q map := by
  simp only [checkSharing, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hsz, hqsz⟩, hentry⟩, hentryEq⟩, hall⟩ := h
  refine ⟨wf, hsz, hqsz, by omega, hentryEq, fun i hi => ?_⟩
  have hi' := hall i (List.mem_range.2 hi)
  cases hsrc : p.blocks[i]? with
  | none => simp [hsrc] at hi'
  | some src =>
      cases hmap : map[i]? with
      | none => simp [hsrc, hmap] at hi'
      | some j =>
          simp only [hsrc, hmap] at hi'
          cases hdst : q.blocks[j]? with
          | none => simp [hdst] at hi'
          | some dst =>
              simp only [hdst, Bool.and_eq_true, decide_eq_true_eq, BlockSharing.blockMatches, beq_iff_eq] at hi'
              have hins : dst.instructions = src.instructions.map (remapInstr map) := by
                apply Array.ext'
                rw [Array.toList_map]
                exact hi'.2.1
              exact ⟨src, j, dst, rfl, rfl, hi'.1, hdst, hins, hi'.2.2⟩

variable {p q : Program} {map : Array Nat}

theorem SharingSetup.block (setup : SharingSetup p q map) {t : BlockId} (ht : t.toNat < p.blocks.size) :
    ∃ src dst,
      p.blocks[t.toNat]? = some src ∧
      (remapBlockId map t).toNat < q.blocks.size ∧
      q.blocks[(remapBlockId map t).toNat]? = some dst ∧
      dst.instructions = src.instructions.map (remapInstr map) ∧
      clearReachTerm dst.terminator = remapTerm map src.terminator := by
  obtain ⟨src, j, dst, hsrc, hmap, hj, hdst, hins, hterm⟩ := setup.blockRel t.toNat ht
  have hrn : (remapBlockId map t).toNat = j := by
    simp only [remapBlockId, hmap, Option.getD_some]
    exact UInt32.toNat_ofNat_of_lt' (Nat.lt_trans hj setup.smallQ)
  exact ⟨src, dst, hsrc, hrn ▸ hj, hrn ▸ hdst, hins, hterm⟩

theorem SharingSetup.hasBlock_source (_setup : SharingSetup p q map) {t : BlockId}
    (ht : t.toNat < p.blocks.size) : p.hasBlock t = true :=
  hasBlock_iff.2 ht

theorem SharingSetup.hasBlock (setup : SharingSetup p q map) {t : BlockId}
    (ht : t.toNat < p.blocks.size) : q.hasBlock (remapBlockId map t) = true := by
  obtain ⟨_, _, _, hlt, _, _, _⟩ := setup.block ht
  exact hasBlock_iff.2 hlt

theorem SharingSetup.target (setup : SharingSetup p q map) {b : BlockId} {blk : Block}
    (found : p.blocks[b.toNat]? = some blk) {t : BlockId} (ht : t ∈ blk.targets) :
    t.toNat < p.blocks.size := by
  have htv := (wellFormed_block setup.wf found).2.1
  simp only [Block.targetsValid, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at htv
  simp only [Block.targets, List.mem_append, List.mem_filterMap] at ht
  rcases ht with ⟨ins, hmem, hcall⟩ | hterm
  · cases ins with
    | call u =>
        simp only [Option.some.injEq] at hcall
        subst hcall
        have := htv.1 (.call u) (Array.mem_toList_iff.1 hmem)
        simp only [Instr.targetsValid] at this
        exact hasBlock_iff.1 this
    | _ => simp at hcall
  · cases hbt : blk.terminator with
    | jump u =>
        simp only [hbt, List.mem_singleton] at hterm
        subst hterm
        have := htv.2
        simp only [hbt, Terminator.targetsValid] at this
        exact hasBlock_iff.1 this
    | tailCall u =>
        simp only [hbt, List.mem_singleton] at hterm
        subst hterm
        have := htv.2
        simp only [hbt, Terminator.targetsValid] at this
        exact hasBlock_iff.1 this
    | ret =>
        simp only [hbt, List.not_mem_nil] at hterm
    | externBlob _ =>
        simp only [hbt, List.not_mem_nil] at hterm
    | branch _ _ _ yes no _ =>
        simp only [hbt, List.mem_cons, List.not_mem_nil, or_false] at hterm
        have := htv.2
        simp only [hbt, Terminator.targetsValid, Bool.and_eq_true] at this
        rcases hterm with rfl | rfl
        · exact hasBlock_iff.1 this.1
        · exact hasBlock_iff.1 this.2

theorem clearReachTerm_eq_jump {t₁ t₂ : Terminator} {u : BlockId}
    (h : clearReachTerm t₁ = t₂) (ht : t₂ = .jump u) : t₁ = .jump u := by
  cases t₁ <;> simp [clearReachTerm, ht] at h <;> exact h ▸ rfl

theorem clearReachTerm_eq_tailCall {t₁ t₂ : Terminator} {u : BlockId}
    (h : clearReachTerm t₁ = t₂) (ht : t₂ = .tailCall u) : t₁ = .tailCall u := by
  cases t₁ <;> simp [clearReachTerm, ht] at h <;> exact h ▸ rfl

theorem clearReachTerm_eq_ret {t₁ t₂ : Terminator}
    (h : clearReachTerm t₁ = t₂) (ht : t₂ = .ret) : t₁ = .ret := by
  cases t₁ <;> simp [clearReachTerm, ht] at h <;> rfl

theorem clearReachTerm_eq_externBlob {t₁ t₂ : Terminator} {k : ExternBlob}
    (h : clearReachTerm t₁ = t₂) (ht : t₂ = .externBlob k) : t₁ = .externBlob k := by
  cases t₁ <;> simp [clearReachTerm, ht] at h <;> exact h ▸ rfl

theorem clearReachTerm_eq_branch {t₁ : Terminator} {prod : Op} {args : List Arg}
    {cond : Condition} {yes no : BlockId}
    (h : clearReachTerm t₁ = .branch prod args cond yes no .rel32) :
    ∃ r, t₁ = .branch prod args cond yes no r := by
  cases t₁ with
  | branch p' a' c' y' n' r' =>
      simp only [clearReachTerm, Terminator.branch.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨r', rfl⟩
  | _ => simp [clearReachTerm] at h

/-! ## Frame & Machine Bisimulation Relation (`SRel`) -/

structure SFrameRel (p : Program) (map : Array Nat) (f f' : ReturnFrame) : Prop where
  continuation : f'.continuation = ⟨remapBlockId map f.continuation.block, f.continuation.offset⟩
  inBounds : f.continuation.block.toNat < p.blocks.size
  slot : f'.returnSlot = f.returnSlot
  saved : f'.calleeSaved = f.calleeSaved

inductive SFramesRel (p : Program) (map : Array Nat) : List ReturnFrame → List ReturnFrame → Prop where
  | nil : SFramesRel p map [] []
  | cons {f f' : ReturnFrame} {fs fs' : List ReturnFrame} (head : SFrameRel p map f f')
      (tail : SFramesRel p map fs fs') : SFramesRel p map (f :: fs) (f' :: fs')

theorem SFramesRel.slots {fs fs' : List ReturnFrame} (h : SFramesRel p map fs fs') :
    fs'.map (·.returnSlot) = fs.map (·.returnSlot) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [head.slot, ih]

theorem SFramesRel.drop {fs fs' : List ReturnFrame} (h : SFramesRel p map fs fs') (n : Nat) :
    SFramesRel p map (fs.drop n) (fs'.drop n) := by
  induction h generalizing n with
  | nil => simpa using SFramesRel.nil
  | cons head tail ih =>
      cases n with
      | zero => exact .cons head tail
      | succ n => simpa using ih n

theorem SFramesRel.findIdx {fs fs' : List ReturnFrame} (h : SFramesRel p map fs fs') (sp : Word) :
    fs'.findIdx? (·.returnSlot + 8 == sp) = fs.findIdx? (·.returnSlot + 8 == sp) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [List.findIdx?_cons, head.slot, ih]

theorem SFramesRel.cutAt {fs fs' : List ReturnFrame} (h : SFramesRel p map fs fs') (sp : Word) :
    (cutAt sp fs = none ∧ cutAt sp fs' = none) ∨
      ∃ rest rest', cutAt sp fs = some rest ∧ cutAt sp fs' = some rest' ∧ SFramesRel p map rest rest' := by
  cases h with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | @cons f f' fs fs' head tail =>
      have hf := (SFramesRel.cons head tail).findIdx sp
      simp only [X86.cutAt]
      rw [hf]
      cases hidx : List.findIdx? (fun x : ReturnFrame => x.returnSlot + 8 == sp) (f :: fs) with
      | none => exact .inl ⟨rfl, rfl⟩
      | some i => exact .inr ⟨_, _, rfl, rfl, (SFramesRel.cons head tail).drop (i + 1)⟩

theorem SFramesRel.disjoint {fs fs' : List ReturnFrame} (h : SFramesRel p map fs fs')
    {address : Word} {count : Nat} (d : FramesDisjoint fs address count) :
    FramesDisjoint fs' address count := by
  intro f' member i hi j hj
  have hm : f'.returnSlot ∈ fs'.map (·.returnSlot) := List.mem_map_of_mem member
  rw [h.slots] at hm
  obtain ⟨f, fm, hs⟩ := List.mem_map.1 hm
  rw [← hs]
  exact d f fm i hi j hj

theorem SFramesRel.cons_inv {f : ReturnFrame} {fs fs' : List ReturnFrame}
    (h : SFramesRel p map (f :: fs) fs') :
    ∃ f' rest', fs' = f' :: rest' ∧ SFrameRel p map f f' ∧ SFramesRel p map fs rest' := by
  cases h with
  | cons head tail => exact ⟨_, _, rfl, head, tail⟩

theorem SFramesRel.nil_inv {fs' : List ReturnFrame} (h : SFramesRel p map [] fs') : fs' = [] := by
  cases h
  rfl

/-- Exact 1-to-1 bisimulation relation between the unshared machine `m` (running `p`)
and the block-shared machine `m'` (running `q`) under return-slot mask `holes`. -/
structure SRel (p : Program) (map : Array Nat) (holes : Holes) (m m' : Machine) : Prop where
  registers : m'.core.registers = m.core.registers
  xmms : m'.core.xmms = m.core.xmms
  zmms : m'.core.zmms = m.core.zmms
  readable : m'.core.memory.readable = m.core.memory.readable
  writable : m'.core.memory.writable = m.core.memory.writable
  bytes : (∀ f, m.status ≠ .trapped f) → ∀ a, ¬holes a → m'.core.memory.bytes a = m.core.memory.bytes a
  pc : m'.pc = ⟨remapBlockId map m.pc.block, m.pc.offset⟩
  inBounds : m.pc.block.toNat < p.blocks.size
  returns : SFramesRel p map m.returns m'.returns
  status : StatusRel m.status m'.status
  kernel : m'.kernel = m.kernel
  tokens : TokensAt m'.core.memory m'.returns
  atRet : ∀ v, m.status = .halted v → ∃ blk, p.blocks[m.pc.block.toNat]? = some blk ∧
    m.pc.offset.toNat = blk.instructions.size ∧
    (blk.terminator = .ret ∨
      ∃ k, blk.terminator = .externBlob k ∧
        (m.kernel.getD { relRip := 0, flags := {} }).relRip.toNat = k.retOffset)

theorem SRel.memory {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m')
    (notTrapped : ∀ f, m.status ≠ .trapped f) : MemoryRelated holes m.core.memory m'.core.memory :=
  ⟨rel.readable.symm, rel.writable.symm, fun a ha => (rel.bytes notTrapped a ha).symm⟩

theorem SRel.readReg {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m') (r : GPR) :
    m'.core.readReg r = m.core.readReg r := by
  simp [Core.readReg, rel.registers]

theorem SRel.running {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m')
    (running : m.status = .running) : m'.status = .running := by
  have := rel.status
  rw [running] at this
  cases h : m'.status <;> simp_all [StatusRel]

theorem SRel.trapped {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m') {f : Trap}
    (trapped : m.status = .trapped f) : ∃ f', m'.status = .trapped f' := by
  have := rel.status
  rw [trapped] at this
  cases h : m'.status <;> simp_all [StatusRel]

theorem SRel.halted {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m') {v : Word}
    (halted : m.status = .halted v) : m'.status = .halted v := by
  have := rel.status
  rw [halted] at this
  cases h : m'.status <;> simp_all [StatusRel]

theorem SRel.ofTrapped {holes : Holes} {m m' : Machine} {f f' : Trap}
    (hs : m.status = .trapped f) (hs' : m'.status = .trapped f')
    (regs : m'.core.registers = m.core.registers) (xmms : m'.core.xmms = m.core.xmms)
    (zmms : m'.core.zmms = m.core.zmms)
    (readable : m'.core.memory.readable = m.core.memory.readable)
    (writable : m'.core.memory.writable = m.core.memory.writable)
    (pc : m'.pc = ⟨remapBlockId map m.pc.block, m.pc.offset⟩)
    (inBounds : m.pc.block.toNat < p.blocks.size)
    (returns : SFramesRel p map m.returns m'.returns)
    (kernel : m'.kernel = m.kernel)
    (tokens : TokensAt m'.core.memory m'.returns) : SRel p map holes m m' where
  registers := regs
  xmms := xmms
  zmms := zmms
  readable := readable
  writable := writable
  bytes h := absurd hs (h f)
  pc := pc
  inBounds := inBounds
  returns := returns
  status := by rw [hs, hs']; trivial
  kernel := kernel
  tokens := tokens
  atRet _ h := by rw [hs] at h; cases h

theorem SRel.trap {holes holes' : Holes} {m m' : Machine} (rel : SRel p map holes m m')
    (f f' : Trap) : SRel p map holes' (m.trap f) (m'.trap f') :=
  SRel.ofTrapped rfl rfl rel.registers rel.xmms rel.zmms rel.readable rel.writable rel.pc rel.inBounds
    rel.returns rel.kernel rel.tokens

private theorem opSafe_transfer {holes : Holes} {frames frames' : List ReturnFrame} {op : Decode.Operation}
    {core core' : Core} (safe : OperationSafe holes frames op core) (registers : core'.registers = core.registers)
    (rel : SFramesRel p map frames frames') : OperationSafe holes frames' op core' := by
  obtain ⟨reads, writes⟩ := safe
  refine ⟨?_, ?_⟩
  · rw [operationReads_registers registers]
    exact reads
  · rw [operationWrites_registers registers]
    exact fun access member => rel.disjoint (writes access member)

private theorem afterRow_srel {holes holes' : Holes} {m m' : Machine} (rel : SRel p map holes m m')
    (running : m.status = .running)
    {r r' : Except ExecFault (Core × ByteEval.Flags)}
    (pair : ExecPair holes' r r')
    (tokens : ∀ c' f', r' = .ok (c', f') → TokensAt c'.memory m'.returns) :
    SRel p map holes' (m.afterRow r) (m'.afterRow r') := by
  cases r with
  | error e =>
      cases r' with
      | ok _ => cases pair
      | error e' =>
          simp only [Machine.afterRow]
          cases e <;> cases e' <;> exact rel.trap _ _
  | ok res =>
      cases r' with
      | error _ => cases pair
      | ok res' =>
          obtain ⟨c, f⟩ := res
          obtain ⟨c', f'⟩ := res'
          obtain ⟨-, regs, xmms, zmms, mem⟩ := pair
          simp only [Machine.afterRow, Machine.advanceWith]
          rw [rel.pc, PC.next?_rename]
          cases hn : m.pc.next? with
          | none => exact rel.trap _ _
          | some n =>
              have hb := PC.next?_block hn
              exact {
                registers := regs
                xmms := xmms
                zmms := zmms
                readable := mem.readable.symm
                writable := mem.writable.symm
                bytes := fun _ a ha => (mem.bytes a ha).symm
                pc := rfl
                inBounds := by rw [hb]; exact rel.inBounds
                returns := rel.returns
                status := by simp only [running, rel.running running]; trivial
                kernel := rel.kernel
                tokens := tokens c' f' rfl
                atRet := fun v h => by simp only [running] at h; cases h }

private theorem fused_flagsOnly' {blk : Block} {j : Nat} {producer consumer : Op}
    {pargs cargs : List Arg} (wf : p.wellFormed = true) {b : Nat}
    (found : p.blocks[b]? = some blk)
    (hi : blk.instructions[j]? = some (.fused producer pargs consumer cargs)) :
    producer.flagsOnly = true := by
  have valid := (wellFormed_block wf found).2.2.1
  simp only [Block.instructionsValid, Array.all_eq_true_iff_forall_mem] at valid
  have := valid _ (Array.mem_of_getElem? hi)
  simp only [Instr.wellFormed, Bool.and_eq_true] at this
  exact this.1.1.1.1.1.2

private theorem chain_rows' {blk : Block} {j : Nat} {first : Op × List Arg}
    {rest : List (Op × List Arg)} (wf : p.wellFormed = true) {b : Nat}
    (found : p.blocks[b]? = some blk)
    (hi : blk.instructions[j]? = some (.chain first rest)) :
    ∀ part ∈ first :: rest, chainRowOk part = true := by
  have valid := (wellFormed_block wf found).2.2.1
  simp only [Block.instructionsValid, Array.all_eq_true_iff_forall_mem] at valid
  exact (Encode.wellFormed_chain (valid _ (Array.mem_of_getElem? hi))).2.2.1

/-! ## Step Safety, Lock-Step Simulation, and Runs -/

/-- Safety and return-slot masks transfer verbatim from `p` to `q`. -/
theorem sharing_safe (setup : SharingSetup p q map) {holes : Holes} {m m' : Machine}
    (rel : SRel p map holes m m') (safe : SafeAt p holes m) :
    SafeAt q holes m' ∧ holeStep q m' holes = holeStep p m holes := by
  obtain ⟨src, dst, hsrc, _, hdst, hins, hterm⟩ := setup.block rel.inBounds
  have regs := rel.registers
  have hpc := rel.pc
  have hdst_get : ∀ (k : Nat), dst.instructions[k]? = (src.instructions[k]?).map (remapInstr map) := by
    intro k; rw [hins, Array.getElem?_map]
  have hdst_sz : dst.instructions.size = src.instructions.size := by
    rw [hins, Array.size_map]
  unfold SafeAt at safe ⊢
  unfold holeStep
  simp only [hsrc, hpc, hdst, hdst_get] at safe ⊢
  cases hi : src.instructions[m.pc.offset.toNat]? with
  | some ins =>
      simp only [hi, Option.map_some] at safe ⊢
      cases ins with
      | op o args =>
          exact ⟨opSafe_transfer safe regs rel.returns, nextHoles_registers regs⟩
      | fused producer pargs consumer cargs =>
          exact ⟨⟨opSafe_transfer safe.1 regs rel.returns, opSafe_transfer safe.2 regs rel.returns⟩,
            nextHoles_registers regs⟩
      | chain first rest =>
          exact ⟨trivial, rfl⟩
      | unwind source =>
          exact ⟨opSafe_transfer safe regs rel.returns, nextHoles_registers regs⟩
      | callRuntime r => exact absurd safe id
      | call t =>
          obtain ⟨aligned, allowed, disjoint⟩ := safe
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · rw [rel.readReg]; exact aligned
          · rw [rel.readReg, rel.writable]; exact allowed
          · rw [rel.readReg]; exact rel.returns.disjoint disjoint
          · simp [remapInstr, rel.readReg]
  | none =>
      simp only [hi, Option.map_none] at safe ⊢
      obtain ⟨position, tsafe⟩ := safe
      cases ht : src.terminator with
      | jump t =>
          have hdt := clearReachTerm_eq_jump (u := remapBlockId map t) hterm (by simp [ht, remapTerm])
          simp only [hdt, hdst_sz, position, terminatorHoles]
          exact ⟨⟨trivial, trivial⟩, trivial⟩
      | tailCall t =>
          have hdt := clearReachTerm_eq_tailCall (u := remapBlockId map t) hterm (by simp [ht, remapTerm])
          simp only [hdt, hdst_sz, position, terminatorHoles]
          exact ⟨⟨trivial, trivial⟩, trivial⟩
      | ret =>
          have hdt := clearReachTerm_eq_ret hterm (by simp [ht, remapTerm])
          simp only [hdt, hdst_sz, position, terminatorHoles]
          refine ⟨⟨trivial, ?_⟩, trivial⟩
          simp only [ht] at tsafe
          cases hr : m.returns with
          | nil =>
              have hrel := rel.returns; rw [hr] at hrel
              simp only [hr] at tsafe
              rw [hrel.nil_inv, rel.readReg]
              exact tsafe
          | cons f fs =>
              have hrel := rel.returns; rw [hr] at hrel
              obtain ⟨f', fs', hr', head, _⟩ := hrel.cons_inv
              simp only [hr] at tsafe
              obtain ⟨hsp, hread, hmatch⟩ := tsafe
              have tok := rel.tokens f' (by simp [hr'])
              rw [head.slot] at tok
              rw [hr']
              refine ⟨by simp [rel.readReg, hsp, head.slot], ?_, ?_⟩
              · rw [head.slot]; exact read64?_tokens rel.readable hread tok
              · rw [calleeSavedMatch_registers regs, head.saved]; exact hmatch
      | externBlob k =>
          have hdt := clearReachTerm_eq_externBlob (k := k) hterm (by rw [ht]; rfl)
          simp only [ht] at tsafe
          simp only [hdt, hdst_sz, position, terminatorHoles, rel.kernel]
          refine ⟨⟨trivial, ?_⟩, ?_⟩
          · by_cases hret : ((m.kernel.getD { relRip := 0 }).relRip.toNat == k.retOffset) = true
            · simp only [hret, ↓reduceIte] at tsafe ⊢
              cases hr : m.returns with
              | nil =>
                  have hrel := rel.returns; rw [hr] at hrel
                  simp only [hr] at tsafe
                  rw [hrel.nil_inv, rel.readReg]
                  exact tsafe
              | cons f fs =>
                  have hrel := rel.returns; rw [hr] at hrel
                  obtain ⟨f', fs', hr', head, _⟩ := hrel.cons_inv
                  simp only [hr] at tsafe
                  obtain ⟨hsp, hread, hmatch⟩ := tsafe
                  have tok := rel.tokens f' (by simp [hr'])
                  rw [head.slot] at tok
                  rw [hr']
                  refine ⟨by simp [rel.readReg, hsp, head.slot], ?_, ?_⟩
                  · rw [head.slot]; exact read64?_tokens rel.readable hread tok
                  · rw [calleeSavedMatch_registers regs, head.saved]; exact hmatch
            · simp only [hret] at tsafe ⊢
              refine ⟨tsafe.1, tsafe.2.1, ?_, ?_⟩
              · rw [byteStepReads_registers regs]; exact tsafe.2.2.1
              · rw [byteStepWrites_registers regs]
                exact fun acc hacc => rel.returns.disjoint (tsafe.2.2.2 acc hacc)
          · split
            · rfl
            · exact byteStepHoles_registers regs _ _ _
      | branch producer args c yes no reach =>
          obtain ⟨r', hdt⟩ := clearReachTerm_eq_branch (by simpa [ht, remapTerm] using hterm)
          simp only [ht] at tsafe
          simp only [hdt, hdst_sz, position, terminatorHoles]
          exact ⟨⟨trivial, opSafe_transfer tsafe regs rel.returns⟩, nextHoles_registers regs⟩

/-- Lock-step simulation of one safe machine step under `checkSharing p q map = true`. -/
theorem sharing_step {runtime : Runtime} {cp cq : Checked} (hp : cp.program = p) (hq : cq.program = q)
    (setup : SharingSetup p q map) {holes : Holes} {m m' : Machine}
    (rel : SRel p map holes m m') (safe : SafeAt p holes m) :
    SRel p map (holeStep p m holes) (step runtime cp m) (step runtime cq m') := by
  obtain ⟨src, dst, hsrc, _, hdst, hins, hterm⟩ := setup.block rel.inBounds
  have regs := rel.registers
  have hpc := rel.pc
  have hdst_get : ∀ (k : Nat), dst.instructions[k]? = (src.instructions[k]?).map (remapInstr map) := by
    intro k; rw [hins, Array.getElem?_map]
  have hdst_sz : dst.instructions.size = src.instructions.size := by
    rw [hins, Array.size_map]
  cases hs : m.status with
  | halted v =>
      have hs' := rel.halted hs
      rw [step_of_not_running _ _ _ (by simp [hs]), step_of_not_running _ _ _ (by simp [hs'])]
      obtain ⟨blk₀, found₀, pos, term⟩ := rel.atRet v hs
      have : holeStep p m holes = holes := by
        rcases term with hret | ⟨k, hk, hatRet⟩
        · simp [holeStep, found₀, pos, hret, terminatorHoles]
        · have hbeq : ((m.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
            beq_iff_eq.mpr hatRet
          simp [holeStep, found₀, pos, hk, terminatorHoles, hbeq]
      rw [this]
      exact rel
  | trapped f =>
      obtain ⟨f', hs'⟩ := rel.trapped hs
      rw [step_of_not_running _ _ _ (by simp [hs]), step_of_not_running _ _ _ (by simp [hs'])]
      exact SRel.ofTrapped hs hs' rel.registers rel.xmms rel.zmms rel.readable rel.writable rel.pc rel.inBounds
        rel.returns rel.kernel rel.tokens
  | running =>
  have hs' := rel.running hs
  have notTrapped : ∀ f, m.status ≠ .trapped f := by simp [hs]
  have mem := rel.memory notTrapped
  unfold SafeAt at safe
  simp only [hsrc] at safe
  cases hi : src.instructions[m.pc.offset.toNat]? with
  | some ins =>
      simp only [hi] at safe
      have s₁ : step runtime cp m = executeInstr runtime cp ins m := by
        simp [step, hs, hp, hsrc, hi]
      have s₂ : step runtime cq m' = executeInstr runtime cq (remapInstr map ins) m' := by
        simp [step, hs', hq, hpc, hdst, hdst_get, hi]
      rw [s₁, s₂]
      cases ins with
      | op o args =>
          have hh : holeStep p m holes = nextHoles holes (.op o args) m.core := by
            simp [holeStep, hsrc, hi, Encode.instructionOperation]
          rw [hh]
          simp only [remapInstr, executeInstr]
          refine afterRow_srel rel hs (exec_pair regs rel.xmms rel.zmms mem o args {} safe) ?_
          intro c f h
          exact TokensAt.exec rel.tokens h (opSafe_transfer safe regs rel.returns).2
      | fused producer pargs consumer cargs =>
          have only := fused_flagsOnly' setup.wf hsrc hi
          have hh : holeStep p m holes = nextHoles holes (.op consumer cargs) m.core := by
            simp [holeStep, hsrc, hi]
          rw [hh]
          simp only [remapInstr, executeInstr]
          have pair := exec_pair regs rel.xmms rel.zmms mem producer pargs {} safe.1
          rw [nextHoles_flagsOnly only] at pair
          cases hx : producer.exec pargs m.core {} with
          | error e =>
              cases hx' : producer.exec pargs m'.core {} with
              | ok _ => simp [hx, hx', ExecPair] at pair
              | error e' =>
                  simp only [hx, hx'] at pair
                  exact afterRow_srel rel hs (r := .error e) (r' := .error e') pair (fun _ _ h => by cases h)
          | ok res =>
              cases hx' : producer.exec pargs m'.core {} with
              | error _ => simp [hx, hx', ExecPair] at pair
              | ok res' =>
                  obtain ⟨c, fl⟩ := res
                  obtain ⟨c', fl'⟩ := res'
                  simp only [hx, hx', ExecPair] at pair
                  obtain ⟨hfl, -, -, -, -⟩ := pair
                  subst fl'
                  have hc := exec_flagsOnly only hx
                  have hc' := exec_flagsOnly only hx'
                  subst hc hc'
                  refine afterRow_srel rel hs (exec_pair regs rel.xmms rel.zmms mem consumer cargs fl safe.2) ?_
                  intro c₁ f₁ h
                  exact TokensAt.exec rel.tokens h (opSafe_transfer safe.2 regs rel.returns).2
      | chain first rest =>
          have rows := chain_rows' setup.wf hsrc hi
          have hh : holeStep p m holes = holes := by simp [holeStep, hsrc, hi]
          rw [hh]
          simp only [remapInstr, executeInstr]
          refine afterRow_srel rel hs (execChain_pair (first :: rest) {} regs rel.xmms rel.zmms mem rows) ?_
          intro c f h
          exact TokensAt.execChain (first :: rest) rel.tokens h rows
      | unwind source =>
          have hh : holeStep p m holes = nextHoles holes (.op unwindRow [.reg .rsp, .mem source]) m.core := by
            simp [holeStep, hsrc, hi, Encode.instructionOperation]
          rw [hh]
          simp only [remapInstr, executeInstr]
          have pair := exec_pair regs rel.xmms rel.zmms mem unwindRow [.reg .rsp, .mem source] {} safe
          have safe' := opSafe_transfer safe regs rel.returns
          cases hx : unwindRow.exec [.reg .rsp, .mem source] m.core {} with
          | error e =>
              cases hx' : unwindRow.exec [.reg .rsp, .mem source] m'.core {} with
              | ok _ => simp [hx, hx', ExecPair] at pair
              | error e' =>
                  simp only [hx, hx'] at pair
                  exact afterRow_srel rel hs (r := .error e) (r' := .error e') pair (fun _ _ h => by cases h)
          | ok res =>
              cases hx' : unwindRow.exec [.reg .rsp, .mem source] m'.core {} with
              | error _ => simp [hx, hx', ExecPair] at pair
              | ok res' =>
                  obtain ⟨c, fl⟩ := res
                  obtain ⟨c', fl'⟩ := res'
                  simp only [hx, hx', ExecPair] at pair
                  obtain ⟨-, regs₁, xmms₁, zmms₁, mem₁⟩ := pair
                  have tokens₁ := TokensAt.exec rel.tokens hx' safe'.2
                  have sp : c'.readReg .rsp = c.readReg .rsp := by simp [Core.readReg, regs₁]
                  simp only
                  rw [sp]
                  rcases rel.returns.cutAt (c.readReg .rsp) with ⟨h₁, h₂⟩ | ⟨rest, rest', h₁, h₂, hrest⟩
                  · rw [h₁, h₂]
                    exact rel.trap _ _
                  · rw [h₁, h₂]
                    have suffix' := cutAt_suffix h₂
                    simp only [Machine.advanceWith]
                    rw [rel.pc, PC.next?_rename]
                    cases hn : m.pc.next? with
                    | none =>
                        exact SRel.ofTrapped rfl rfl rel.registers rel.xmms rel.zmms rel.readable rel.writable
                          rel.pc rel.inBounds hrest rel.kernel (rel.tokens.suffix suffix')
                    | some n =>
                        have hb := PC.next?_block hn
                        exact {
                          registers := regs₁
                          xmms := xmms₁
                          zmms := zmms₁
                          readable := mem₁.readable.symm
                          writable := mem₁.writable.symm
                          bytes := fun _ a ha => (mem₁.bytes a ha).symm
                          pc := rfl
                          inBounds := by rw [hb]; exact rel.inBounds
                          returns := hrest
                          status := by simp only [hs, hs']; trivial
                          kernel := rel.kernel
                          tokens := tokens₁.suffix suffix'
                          atRet := fun v h => by simp only [hs] at h; cases h }
      | callRuntime r => exact absurd safe id
      | call t =>
          obtain ⟨aligned, allowed, disjoint⟩ := safe
          have inBoundsT : t.toNat < p.blocks.size := setup.target hsrc (call_target hi)
          have hh : holeStep p m holes = addRange holes (m.core.readReg .rsp - 8) 8 := by
            simp [holeStep, hsrc, hi]
          rw [hh]
          simp only [remapInstr, executeInstr, rel.readReg, aligned, Bool.not_true, Bool.false_eq_true, ite_false,
            hp, hq, setup.hasBlock_source inBoundsT, setup.hasBlock inBoundsT, ite_true]
          rw [rel.pc, PC.next?_rename]
          cases hn : m.pc.next? with
          | none => exact rel.trap _ _
          | some n =>
              have hb := PC.next?_block hn
              simp only [Option.map_some]
              have w₁ : m.core.memory.write64? (m.core.readReg .rsp - 8) n.encode =
                  .ok (m.core.memory.write64 (m.core.readReg .rsp - 8) n.encode) := by
                simp [Memory.write64?, Memory.write?, Width.bytes, allowed, Memory.write64]
              have w₂ : m'.core.memory.write64? (m.core.readReg .rsp - 8)
                  (⟨remapBlockId map n.block, n.offset⟩ : PC).encode =
                  .ok (m'.core.memory.write64 (m.core.readReg .rsp - 8)
                    (⟨remapBlockId map n.block, n.offset⟩ : PC).encode) := by
                simp [Memory.write64?, Memory.write?, Width.bytes, rel.writable, allowed, Memory.write64]
              rw [w₁, w₂]
              dsimp only
              exact {
                registers := by simp [Core.setReg, regs]
                xmms := rel.xmms
                zmms := rel.zmms
                readable := by simp [rel.readable]
                writable := by simp [rel.writable]
                bytes := fun _ a ha => by
                  simp only [addRange, not_or] at ha
                  rw [write64_bytes_outside' ha.2, write64_bytes_outside' ha.2]
                  exact rel.bytes notTrapped a ha.1
                pc := rfl
                inBounds := inBoundsT
                returns := .cons ⟨rfl, by rw [hb]; exact rel.inBounds, rfl,
                  calleeSavedSnapshot_registers regs⟩ rel.returns
                status := by rw [hs, hs']; trivial
                kernel := rel.kernel
                tokens := by
                  intro frame member
                  simp only [List.mem_cons] at member
                  rcases member with rfl | member
                  · exact Memory.read64_write64 _ _ _
                  · have tok := rel.tokens frame member
                    rw [← tok]
                    apply Memory.readLittle_congr
                    intro k hk
                    apply write64_bytes_outside'
                    rintro ⟨j, hj, e⟩
                    exact rel.returns.disjoint disjoint frame member k hk j hj e
                atRet := fun v h => by simp only [hs] at h; cases h }
  | none =>
      simp only [hi] at safe
      obtain ⟨position, tsafe⟩ := safe
      have s₁ : step runtime cp m = executeTerminator cp src.terminator m := by
        simp [step, hs, hp, hsrc, position]
      have s₂ : step runtime cq m' = executeTerminator cq dst.terminator m' := by
        simp [step, hs', hq, hpc, hdst, hdst_sz, position]
      have hh : holeStep p m holes = terminatorHoles holes src.terminator m.core m.kernel := by
        simp [holeStep, hsrc, hi]
      rw [s₁, s₂, hh]
      have targets : ∀ t ∈ src.targets, t.toNat < p.blocks.size := fun t ht => setup.target hsrc ht
      cases ht : src.terminator with
      | jump t =>
          have inBoundsT : t.toNat < p.blocks.size := targets t (by simp [Block.targets, ht])
          have hdt := clearReachTerm_eq_jump (u := remapBlockId map t) hterm (by simp [ht, remapTerm])
          simp only [hdt, executeTerminator, terminatorHoles]
          rw [goto_valid (c := cp) (by rw [hp]; exact setup.hasBlock_source inBoundsT),
            goto_valid (c := cq) (by rw [hq]; exact setup.hasBlock inBoundsT)]
          exact { rel with pc := rfl, inBounds := inBoundsT, atRet := fun v h => by simp [hs] at h }
      | tailCall t =>
          have inBoundsT : t.toNat < p.blocks.size := targets t (by simp [Block.targets, ht])
          have hdt := clearReachTerm_eq_tailCall (u := remapBlockId map t) hterm (by simp [ht, remapTerm])
          simp only [hdt, executeTerminator, terminatorHoles]
          rw [goto_valid (c := cp) (by rw [hp]; exact setup.hasBlock_source inBoundsT),
            goto_valid (c := cq) (by rw [hq]; exact setup.hasBlock inBoundsT)]
          exact { rel with pc := rfl, inBounds := inBoundsT, atRet := fun v h => by simp [hs] at h }
      | ret =>
          have hdt := clearReachTerm_eq_ret hterm (by simp [ht, remapTerm])
          simp only [ht] at tsafe
          simp only [hdt, executeTerminator, terminatorHoles]
          cases hr : m.returns with
          | nil =>
              have hr' : m'.returns = [] := by
                have hrel := rel.returns
                rw [hr] at hrel
                exact hrel.nil_inv
              simp only [hr']
              exact {
                registers := regs
                xmms := rel.xmms
                zmms := rel.zmms
                readable := rel.readable
                writable := rel.writable
                bytes := fun _ => rel.bytes notTrapped
                pc := rel.pc
                inBounds := rel.inBounds
                returns := .nil
                status := by simp only [StatusRel, rel.readReg]
                kernel := rel.kernel
                tokens := fun _ h => by cases h
                atRet := fun v h => ⟨src, hsrc, position, .inl ht⟩ }
          | cons f fs =>
              have hrel := rel.returns
              rw [hr] at hrel
              obtain ⟨f', fs', hr', head, tail⟩ := hrel.cons_inv
              simp only [hr] at tsafe
              obtain ⟨hsp, hread, hmatch⟩ := tsafe
              have tok := rel.tokens f' (by simp [hr'])
              rw [head.slot] at tok
              have hread' := read64?_tokens rel.readable hread tok
              have hmatch' : m'.core.calleeSavedMatch f'.calleeSaved = true := by
                rw [calleeSavedMatch_registers regs, head.saved]
                exact hmatch
              simp only [hr', rel.readReg, hsp, head.slot, bne_self_eq_false, Bool.false_eq_true, ite_false,
                hread, hread', hmatch, hmatch', Bool.not_true]
              exact {
                registers := by simp [Core.setReg, regs]
                xmms := rel.xmms
                zmms := rel.zmms
                readable := rel.readable
                writable := rel.writable
                bytes := fun _ => rel.bytes notTrapped
                pc := by rw [head.continuation]
                inBounds := head.inBounds
                returns := tail
                status := by simp only [hs, hs']; trivial
                kernel := rel.kernel
                tokens := rel.tokens.suffix (by rw [hr']; exact List.suffix_cons _ _)
                atRet := fun v h => by simp [hs] at h }
      | externBlob k =>
          have hdt := clearReachTerm_eq_externBlob (k := k) hterm (by rw [ht]; rfl)
          simp only [ht] at tsafe
          simp only [hdt, executeTerminator, terminatorHoles, rel.kernel]
          by_cases hatRet : (m.kernel.getD { relRip := 0, flags := {} }).relRip.toNat = k.retOffset
          · have hbeq : ((m.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
              beq_iff_eq.mpr hatRet
            simp only [hbeq, ↓reduceIte] at tsafe ⊢
            cases hr : m.returns with
            | nil =>
                have hr' : m'.returns = [] := by
                  have hrel := rel.returns
                  rw [hr] at hrel
                  exact hrel.nil_inv
                simp only [hr']
                exact {
                  registers := regs
                  xmms := rel.xmms
                  zmms := rel.zmms
                  readable := rel.readable
                  writable := rel.writable
                  bytes := fun _ => rel.bytes notTrapped
                  pc := rel.pc
                  inBounds := rel.inBounds
                  returns := .nil
                  status := by simp only [StatusRel, rel.readReg]
                  kernel := rfl
                  tokens := fun _ h => by cases h
                  atRet := fun v h => ⟨src, hsrc, position, .inr ⟨k, ht, hatRet⟩⟩ }
            | cons f fs =>
                have hrel := rel.returns
                rw [hr] at hrel
                obtain ⟨f', fs', hr', head, tail⟩ := hrel.cons_inv
                simp only [hr] at tsafe
                obtain ⟨hsp, hread, hmatch⟩ := tsafe
                have tok := rel.tokens f' (by simp [hr'])
                rw [head.slot] at tok
                have hread' := read64?_tokens rel.readable hread tok
                have hmatch' : m'.core.calleeSavedMatch f'.calleeSaved = true := by
                  rw [calleeSavedMatch_registers regs, head.saved]
                  exact hmatch
                simp only [hr', rel.readReg, hsp, head.slot, bne_self_eq_false, Bool.false_eq_true, ite_false,
                  hread, hread', hmatch, hmatch', Bool.not_true]
                exact {
                  registers := by simp [Core.setReg, regs]
                  xmms := rel.xmms
                  zmms := rel.zmms
                  readable := rel.readable
                  writable := rel.writable
                  bytes := fun _ => rel.bytes notTrapped
                  pc := by rw [head.continuation]
                  inBounds := head.inBounds
                  returns := tail
                  status := by simp only [hs, hs']; trivial
                  kernel := rfl
                  tokens := rel.tokens.suffix (by rw [hr']; exact List.suffix_cons _ _)
                  atRet := fun v h => by simp [hs] at h }
          · have hbeq : ((m.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = false :=
              beq_false_of_ne hatRet
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at tsafe ⊢
            have hrelCore : ByteCoreRel holes m.core m'.core :=
              ⟨regs.symm, rel.xmms.symm, rel.zmms.symm, mem⟩
            have hwf : k.wellFormed = true := cp.externBlob_wf (by rw [hp]; exact hsrc) ht
            have hpair := byteStep_pair hwf hrelCore tsafe (fl := (m.kernel.getD { relRip := 0, flags := {} }).flags)
            cases hx : ByteEval.step k.bytes 0
                ⟨m.core, (m.kernel.getD { relRip := 0, flags := {} }).relRip,
                  (m.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
            | error e =>
                cases hx' : ByteEval.step k.bytes 0
                    ⟨m'.core, (m.kernel.getD { relRip := 0, flags := {} }).relRip,
                      (m.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
                | ok _ => simp [hx, hx'] at hpair
                | error e' =>
                    cases e <;> cases e' <;> exact rel.trap _ _
            | ok lNext =>
                cases hx' : ByteEval.step k.bytes 0
                    ⟨m'.core, (m.kernel.getD { relRip := 0, flags := {} }).relRip,
                      (m.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
                | error _ => simp [hx, hx'] at hpair
                | ok pNext =>
                    simp only [hx, hx'] at hpair
                    obtain ⟨hripEq, hflEq, hcoreRel, hout⟩ := hpair
                    exact {
                      registers := hcoreRel.registers.symm
                      xmms := hcoreRel.xmms.symm
                      zmms := hcoreRel.zmms.symm
                      readable := hcoreRel.memory.readable.symm
                      writable := hcoreRel.memory.writable.symm
                      bytes := fun _ a ha => (hcoreRel.memory.bytes a ha).symm
                      pc := rel.pc
                      inBounds := rel.inBounds
                      returns := rel.returns
                      status := by simp only [hs, hs']; trivial
                      kernel := by simp [hripEq, hflEq]
                      tokens := rel.tokens.bytes fun frame member i hi =>
                        hout (frame.returnSlot + UInt64.ofNat i) fun acc hacc j hj =>
                          rel.returns.disjoint (tsafe.2.2.2 acc hacc) frame member i hi j hj
                      atRet := fun v h => by simp [hs] at h }
      | branch producer args c yes no reach =>
          have inBoundsY : yes.toNat < p.blocks.size := targets yes (by simp [Block.targets, ht])
          have inBoundsN : no.toNat < p.blocks.size := targets no (by simp [Block.targets, ht])
          obtain ⟨r', hdt⟩ := clearReachTerm_eq_branch (by simpa [ht, remapTerm] using hterm)
          simp only [ht] at tsafe
          simp only [hdt, terminatorHoles, executeTerminator]
          have pair := exec_pair regs rel.xmms rel.zmms mem producer args {} tsafe
          have safe' := opSafe_transfer tsafe regs rel.returns
          cases hx : producer.exec args m.core {} with
          | error e =>
              cases hx' : producer.exec args m'.core {} with
              | ok _ => simp [hx, hx', ExecPair] at pair
              | error e' =>
                  simp only [hx, hx'] at pair
                  exact afterRow_srel rel hs (r := .error e) (r' := .error e') pair (fun _ _ h => by cases h)
          | ok res =>
              cases hx' : producer.exec args m'.core {} with
              | error _ => simp [hx, hx', ExecPair] at pair
              | ok res' =>
                  obtain ⟨c₁, fl⟩ := res
                  obtain ⟨c₁', fl'⟩ := res'
                  simp only [hx, hx', ExecPair] at pair
                  obtain ⟨hfl, regs₁, xmms₁, zmms₁, mem₁⟩ := pair
                  subst fl'
                  have tokens₁ := TokensAt.exec rel.tokens hx' safe'.2
                  simp only
                  have related : ∀ (target : BlockId), target.toNat < p.blocks.size →
                      SRel p map (nextHoles holes (.op producer args) m.core)
                        ({ m with core := c₁ }.goto cp target)
                        ({ m' with core := c₁' }.goto cq (remapBlockId map target)) := by
                    intro target inBoundsT
                    rw [goto_valid (c := cp) (by rw [hp]; exact setup.hasBlock_source inBoundsT),
                      goto_valid (c := cq) (by rw [hq]; exact setup.hasBlock inBoundsT)]
                    exact {
                      registers := regs₁
                      xmms := xmms₁
                      zmms := zmms₁
                      readable := mem₁.readable.symm
                      writable := mem₁.writable.symm
                      bytes := fun _ a ha => (mem₁.bytes a ha).symm
                      pc := rfl
                      inBounds := inBoundsT
                      returns := rel.returns
                      status := by simp only [hs, hs']; trivial
                      kernel := rel.kernel
                      tokens := tokens₁
                      atRet := fun v h => by simp [hs] at h }
                  cases htest : fl.test c with
                  | none => exact rel.trap _ _
                  | some taken =>
                      simp only
                      cases taken
                      · exact related no inBoundsN
                      · exact related yes inBoundsY

/-- Multi-step `SafeSteps` transfer: exact same step count `n` and identical masks. -/
theorem sharing_safeSteps {runtime : Runtime} {cp cq : Checked} (hp : cp.program = p) (hq : cq.program = q)
    (setup : SharingSetup p q map) {n : Nat} {holes holes' : Holes} {m m₁ : Machine}
    (steps : SafeSteps runtime cp n holes m holes' m₁) :
    ∀ {m' : Machine}, SRel p map holes m m' →
      ∃ m₁', SafeSteps runtime cq n holes m' holes' m₁' ∧ SRel p map holes' m₁ m₁' := by
  induction steps with
  | refl holes m => intro m' rel; exact ⟨m', .refl _ _, rel⟩
  | @cons before middle after holes finalHoles count safe first rest ih =>
      intro m' rel
      rw [hp] at safe
      obtain ⟨safe', holesEq⟩ := sharing_safe setup rel safe
      have rel' := sharing_step (runtime := runtime) hp hq setup rel safe
      rw [first] at rel'
      have rel'' : SRel p map (holeStep cp.program before holes) middle (step runtime cq m') := by
        rw [hp]
        exact rel'
      obtain ⟨m₁', steps', rel₁⟩ := ih rel''
      refine ⟨m₁', .cons (by rw [hq]; exact safe') rfl ?_, rel₁⟩
      rw [hq, holesEq, ← hp]
      exact steps'

/-- Initial machines of `cp` and `cq` satisfy `SRel` under any mask. -/
theorem sharing_initial {cp cq : Checked} (hp : cp.program = p) (hq : cq.program = q)
    (setup : SharingSetup p q map) (core : Core) (holes : Holes) :
    SRel p map holes (Machine.initial cp core) (Machine.initial cq core) where
  registers := rfl
  xmms := rfl
  zmms := rfl
  readable := rfl
  writable := rfl
  bytes _ _ _ := rfl
  pc := by simp [Machine.initial, hp, hq, setup.entryEq]
  inBounds := by simpa [Machine.initial, hp] using setup.entryBound
  returns := .nil
  status := trivial
  kernel := rfl
  tokens _ h := by cases h
  atRet _ h := by cases h

/-- **Main certified block-sharing simulation theorem (`sharing_run`)**:
any `SafeSteps` run of `cp` from its initial machine transfers step-for-step (zero step
overhead) to a `SafeSteps` run of `cq` whenever `checkSharing cp.program cq.program map = true`. -/
theorem sharing_run {runtime : Runtime} {cp cq : Checked} {map : Array Nat}
    (hcheck : checkSharing cp.program cq.program map = true)
    {n : Nat} {holes holes' : Holes} {core : Core} {m₁ : Machine}
    (steps : SafeSteps runtime cp n holes (Machine.initial cp core) holes' m₁) :
    ∃ m₁', SafeSteps runtime cq n holes (Machine.initial cq core) holes' m₁' ∧
      SRel cp.program map holes' m₁ m₁' := by
  have setup := checkSharing_sound cp.valid hcheck
  exact sharing_safeSteps rfl rfl setup steps (sharing_initial rfl rfl setup core holes)

/-- `Exit`, `.running`, `.halted`, and registers transfer across `SRel`. -/
theorem SRel.exit {holes : Holes} {m m' : Machine} (rel : SRel p map holes m m') {core₀ : Core}
    {retAddr st val : Word} (exit : Exit core₀ retAddr st val m)
    (data : ReadableData holes (m.core.readReg .rsp) 8) : Exit core₀ retAddr st val m' := by
  obtain ⟨halted, value, saved, rsp, slot⟩ := exit
  have notTrapped : ∀ f, m.status ≠ .trapped f := by simp [halted]
  have mem := rel.memory notTrapped
  refine ⟨rel.halted halted, by rw [rel.readReg]; exact value,
    fun r hr => by rw [rel.readReg]; exact saved r hr,
    by rw [rel.readReg]; exact rsp, ?_⟩
  rw [rel.readReg, ← slot]
  exact (mem.read? .w64 _ data).symm

theorem sharing_end {holes : Holes} {m₁ m₁' : Machine} (rel : SRel p map holes m₁ m₁') :
    (m₁.status = .running → m₁'.status = .running) ∧
      (∀ v, m₁.status = .halted v → m₁'.status = .halted v) ∧
      (∀ {core₀ : Core} {retAddr st val : Word}, Exit core₀ retAddr st val m₁ →
        ReadableData holes (m₁.core.readReg .rsp) 8 → Exit core₀ retAddr st val m₁') ∧
      m₁'.core.registers = m₁.core.registers :=
  ⟨rel.running, fun _ => rel.halted, fun exit data => rel.exit exit data, rel.registers⟩

/-- Lift a final-memory predicate across `Stream.MemoryRelated`. -/
def SharedFinal {V : Type} (Final : V → Word → Memory → Holes → Prop)
    (v : V) (w : Word) (m : Memory) (holes : Holes) : Prop :=
  ∃ m₀, Final v w m₀ holes ∧ MemoryRelated holes m₀ m

/-- **End-to-end `ObjectEval.Ends` transport (`sharing_ends`)**:
transports a safe typed conclusion (with caller return-slot readability, matching
`Stacking.Proof.stacked_ends`) from `cp` to `cq` with the **exact same clock bound** `bound`
whenever `checkSharing cp.program cq.program map = true`. Composes directly with
`ObjectEval.sim_of_ends_compact` for compact-encoded ELF objects. -/
theorem sharing_ends {V : Type} {cp cq : Checked} {map : Array Nat}
    (hcheck : checkSharing cp.program cq.program map = true)
    {core₀ : Core} {retAddr : Word} {Final : V → Word → Memory → Holes → Prop}
    {bound : Nat} {outcome : IxCC.Sem.Result V}
    (hsrc : ∃ n holes after,
      SafeSteps Runtime.rejecting cp n (fun _ => False) (Machine.initial cp core₀) holes after ∧
      ((∃ val, Exit core₀ retAddr 2 val after ∧ ReadableData holes (after.core.readReg .rsp) 8) ∨
        match outcome with
        | .ok v => ∃ val, Exit core₀ retAddr 0 val after ∧ Final v val after.core.memory holes ∧
            ReadableData holes (after.core.readReg .rsp) 8
        | .timeout => bound ≤ n ∧ after.status = .running
        | .resource r => ∃ val, Exit core₀ retAddr (ObjectEval.Resource.code r) val after ∧
            ReadableData holes (after.core.readReg .rsp) 8
        | .trap => ∃ val, Exit core₀ retAddr 4 val after ∧
            ReadableData holes (after.core.readReg .rsp) 8
        | .stuck => True)) :
    ObjectEval.Ends cq core₀ retAddr (SharedFinal Final) bound outcome := by
  obtain ⟨n, holes, after, steps, out⟩ := hsrc
  obtain ⟨after', steps', rel⟩ := sharing_run hcheck steps
  obtain ⟨hrun, -, hexit, -⟩ := sharing_end rel
  refine ⟨n, holes, after', steps', ?_⟩
  rcases out with ⟨val, ex, hd⟩ | out
  · exact .inl ⟨val, hexit ex hd⟩
  · right
    cases outcome with
    | ok v =>
        obtain ⟨val, ex, hfin, hd⟩ := out
        exact ⟨val, hexit ex hd, after.core.memory, hfin, rel.memory (by simp [ex.halted])⟩
    | timeout =>
        exact ⟨out.1, hrun out.2⟩
    | resource r =>
        obtain ⟨val, ex, hd⟩ := out
        exact ⟨val, hexit ex hd⟩
    | trap =>
        obtain ⟨val, ex, hd⟩ := out
        exact ⟨val, hexit ex hd⟩
    | stuck => exact trivial

end IxCC.X86.Proof.BackendSharing
