import IxCC.Xv.Stacking.Proof.Call

/-!
# What a call needs

A function's facts (`Func.facts`) count its incoming arguments from its
parameters (`facts_inArgs`), record that it calls (`facts_calls`), and
bound the outgoing cells it names (`facts_outArgs`). A callee starts with
its register arguments in the convention's registers (`entryRegs_get`), its
stacked call is a `call` to its first block (`inst_call`), and its prologue
runs as checked steps (`prologue_steps`).
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-! ## Facts kept and gained -/

section
variable (P : Facts → Prop) (hloc : ∀ a l, P a → P (a.noteLoc l)) (hdef : ∀ a l, P a → P (a.noteDef l))
  (hcall : ∀ a, P a → P { a with calls := true })
include hloc hdef hcall

theorem inst_keep (a : Facts) (i : Inst Loc) (h : P a) : P (a.inst i) := by
  have h₁ := foldl_keeps P Facts.noteLoc hloc i.uses a h
  have h₂ := foldl_keeps P Facts.noteDef hdef i.defs _ h₁
  unfold Facts.inst
  cases i <;> first | exact h₂ | exact hcall _ h₂

theorem term_keep (a : Facts) (t : Term Loc) (h : P a) : P (a.term t) := by
  unfold Facts.term
  exact foldl_keeps P Facts.noteDef hdef _ _ (foldl_keeps P Facts.noteLoc hloc _ _ h)

theorem block_keep (a : Facts) (b : Block Loc) (h : P a) : P (a.block b) := by
  unfold Facts.block
  exact term_keep P hloc hdef hcall _ _ (foldl_keeps P Facts.inst (fun a i h => inst_keep P hloc hdef hcall a i h) _ _
    (foldl_keeps P Facts.noteDef hdef _ _ h))

/-- A fact every step keeps holds of a function if it holds initially. -/
theorem facts_keep (f : Func Loc) (h : P { inArgs := f.params.length - Xl.nArgRegs }) : P f.facts := by
  unfold Func.facts
  exact foldl_keeps P Facts.block (fun a b h => block_keep P hloc hdef hcall a b h) _ _ h

/-- A fact some instruction gains and every step keeps holds of the function. -/
theorem facts_gets (f : Func Loc) {b : Block Loc} (hb : b ∈ f.blocks.toList) {i : Inst Loc} (hi : i ∈ b.body.toList)
    (hgain : ∀ a : Facts, P (a.inst i)) : P f.facts := by
  unfold Func.facts
  refine foldl_gets P Facts.block (fun a b h => block_keep P hloc hdef hcall a b h) (fun a => ?_) _ _ hb
  unfold Facts.block
  exact term_keep P hloc hdef hcall _ _ (foldl_gets P Facts.inst (fun a i h => inst_keep P hloc hdef hcall a i h)
    hgain _ _ hi)

end

theorem facts_inArgs (f : Func Loc) : f.facts.inArgs = f.params.length - Xl.nArgRegs :=
  facts_keep (fun a => a.inArgs = f.params.length - Xl.nArgRegs)
    (fun a l h => by cases l <;> simpa [Facts.noteLoc] using h)
    (fun a l h => by
      cases l with
      | reg r => simp only [Facts.noteDef]; split <;> simpa using h
      | _ => simpa [Facts.noteDef, Facts.noteLoc] using h)
    (fun a h => h) f rfl

theorem facts_calls {f : Func Loc} {b : Block Loc} (hb : b ∈ f.blocks.toList) {g : Lir.FunId} {args rets : List Loc}
    (hi : Inst.call g args rets ∈ b.body.toList) : f.facts.calls = true :=
  facts_gets (fun a => a.calls = true)
    (fun a l h => by cases l <;> simpa [Facts.noteLoc] using h)
    (fun a l h => by
      cases l with
      | reg r => simp only [Facts.noteDef]; split <;> simpa using h
      | _ => simpa [Facts.noteDef, Facts.noteLoc] using h)
    (fun a _ => rfl) f hb hi (fun a => rfl)

theorem noteLoc_outArgs_le (a : Facts) (l : Loc) : a.outArgs ≤ (a.noteLoc l).outArgs := by
  cases l <;> simp [Facts.noteLoc] <;> omega

theorem facts_outArgs {f : Func Loc} {b : Block Loc} (hb : b ∈ f.blocks.toList) {i : Inst Loc}
    (hi : i ∈ b.body.toList) {k : Nat} (hk : Loc.outArg k ∈ i.uses) : k + 1 ≤ f.facts.outArgs := by
  have hmono : ∀ (a : Facts) (l : Loc), k + 1 ≤ a.outArgs → k + 1 ≤ (a.noteLoc l).outArgs := fun a l h =>
    Nat.le_trans h (noteLoc_outArgs_le a l)
  have hmonoDef : ∀ (a : Facts) (l : Loc), k + 1 ≤ a.outArgs → k + 1 ≤ (a.noteDef l).outArgs := fun a l h => by
    cases l with
    | reg r => simp only [Facts.noteDef]; split <;> simpa using h
    | _ => exact hmono a _ h
  refine facts_gets (fun a => k + 1 ≤ a.outArgs) hmono hmonoDef (fun a h => h) f hb hi (fun a => ?_)
  have h₁ : k + 1 ≤ (i.uses.foldl Facts.noteLoc a).outArgs :=
    foldl_gets (fun a : Facts => k + 1 ≤ a.outArgs) Facts.noteLoc hmono
      (fun a => by simp [Facts.noteLoc]; omega) _ _ hk
  have h₂ := foldl_keeps (fun a : Facts => k + 1 ≤ a.outArgs) Facts.noteDef hmonoDef i.defs _ h₁
  unfold Facts.inst
  cases i <;> exact h₂

/-! ## Entry registers -/

theorem foldl_set_get {rs : Xl.Regs} (hs : rs.size = 16) :
    ∀ (L : List (GPR × Word)) {r : GPR} {v : Word},
      (L.foldl (fun rs (p : GPR × Word) => rs.set p.1 (some p.2)) rs).get r = some v →
        (r, v) ∈ L ∨ rs.get r = some v
  | [], _, _, h => .inr h
  | (q, w) :: L, r, v, h => by
      rcases foldl_set_get (by rw [Xl.Regs.size_set, hs]) L h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rw [Xl.Regs.get_set _ hs] at h
        split at h
        · rename_i e; subst e; cases h; exact .inl List.mem_cons_self
        · exact .inr h

theorem foldl_set_size {rs : Xl.Regs} (hs : rs.size = 16) :
    ∀ (L : List (GPR × Word)), (L.foldl (fun rs (p : GPR × Word) => rs.set p.1 (some p.2)) rs).size = 16
  | [] => hs
  | _ :: L => foldl_set_size (by rw [Xl.Regs.size_set, hs]) L

theorem entryRegs_size (vals : List Word) : (Xl.entryRegs vals).size = 16 :=
  foldl_set_size Xl.Regs.empty_size _

/-- A callee's registers: each argument register holds its argument. -/
theorem entryRegs_get {vals : List Word} {r : GPR} {v : Word} (h : (Xl.entryRegs vals).get r = some v) :
    ∃ i : Nat, Lir.Conv.argRegs[i]? = some r ∧ vals[i]? = some v := by
  rcases foldl_set_get Xl.Regs.empty_size _ h with h | h
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    rw [List.getElem?_zip_eq_some] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rw [Xl.Regs.get_empty] at h; cases h

/-! ## Reading arguments -/

theorem readAll_get {regs : Xl.Regs} {fr : Xl.Frame} :
    ∀ {ls : List Loc} {vs : List Word}, Xl.readAll regs fr ls = some vs →
      vs.length = ls.length ∧ ∀ (i : Nat) (l : Loc), ls[i]? = some l → ∃ v, vs[i]? = some v ∧ Xl.read regs fr l = some v
  | [], vs, h => by
      simp only [Xl.readAll, List.mapM_nil, pure, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ _ h => by simp at h⟩
  | l :: ls, vs, h => by
      simp only [Xl.readAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨v, hv, vs', hvs', rfl⟩ := h
      obtain ⟨hlen, hget⟩ := readAll_get (ls := ls) hvs'
      refine ⟨by simp [hlen], fun i l' hl' => ?_⟩
      cases i with
      | zero => simp at hl'; subst hl'; exact ⟨v, rfl, hv⟩
      | succ i => exact hget i l' (by simpa using hl')

theorem conventionArgs_get {args : List Loc} (h : Xl.conventionArgs args = true) {i : Nat} (hi : i < args.length) :
    args[i]? = some (Xl.argLoc i) := by
  simp only [Xl.conventionArgs, beq_iff_eq] at h
  rw [h]
  simp [hi]

theorem argLoc_reg {i : Nat} {r : GPR} (h : Lir.Conv.argRegs[i]? = some r) : Xl.argLoc i = .reg r := by
  simp [Xl.argLoc, h]

theorem argLoc_out {i : Nat} (h : Xl.nArgRegs ≤ i) : Xl.argLoc i = .outArg (i - Xl.nArgRegs) := by
  have : Lir.Conv.argRegs[i]? = none := List.getElem?_eq_none (by simpa [Xl.nArgRegs] using h)
  simp [Xl.argLoc, this]

theorem nArgRegs_eq : Xl.nArgRegs = 7 := rfl

/-! ## The stacked call -/

/-- A call's stacked code: a `call` to the callee's first block. -/
theorem inst_call {c : FnCtx} {g : Lir.FunId} {args rets : List Loc} {code : List Instr}
    (h : c.inst (.call g args rets) = .ok code) :
    ∃ entry arity, c.funcs.get? g = some (entry, arity) ∧ args.length = arity ∧
      code = [.call (UInt32.ofNat entry)] := by
  cases hg : c.funcs.get? g with
  | none =>
    rw [Std.TreeMap.get?_eq_getElem?] at hg
    simp [FnCtx.inst, FnCtx.callee, hg, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h <;> simp at h
  | some ea =>
    obtain ⟨entry, arity⟩ := ea
    refine ⟨entry, arity, rfl, ?_⟩
    rw [Std.TreeMap.get?_eq_getElem?] at hg
    simp [FnCtx.inst, FnCtx.callee, hg, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    split at h
    · split at h
      · rename_i hl
        simp only [Except.ok.injEq] at h
        exact ⟨hl, h.symm⟩
      · simp at h
    · simp at h

/-! ## Frames and return slots -/

/-- Writes below every live return slot keep them. -/
theorem disjoint_below {frames : List ReturnFrame} {addr : Word} {count : Nat} {B : Nat}
    (hf : ∀ frame ∈ frames, ∀ i < 8, B ≤ (frame.returnSlot + UInt64.ofNat i).toNat)
    (ha : ∀ j < count, (addr + UInt64.ofNat j).toNat < B) : FramesDisjoint frames addr count := by
  intro frame hfr i hi j hj e
  have h₁ := hf frame hfr i hi
  have h₂ := ha j hj
  rw [e] at h₁
  omega

/-! ## The prologue -/

theorem saved_ne_rsp {l : FrameLayout} {a : Facts} (hs : l.Sound a) {r : GPR} (hr : r ∈ l.saved) : r ≠ .rsp := by
  have := (hs.savesExact r).1 hr
  simp only [saves, List.mem_filter] at this
  intro e; subst e
  simp [calleeSaved] at this

theorem saveOff_mem {l : FrameLayout} {r : GPR} {o : Nat} (h : (r, o) ∈ l.saveOff) : r ∈ l.saved :=
  List.mem_map.2 ⟨(r, o), h, rfl⟩

theorem frameless_saveOff {l : FrameLayout} {a : Facts} (hs : l.Sound a) (hz : l.size = 0) : l.saveOff = [] := by
  cases hl : l.saveOff with
  | nil => rfl
  | cons p ps =>
    have := (save_range hs (r := p.1) (o := p.2) (by rw [hl]; exact List.mem_cons_self)).2.2
    omega

theorem prologue_map (l : FrameLayout) :
    (l.saveOff.map fun (r, o) => Instr.store .w64 (rspAt o) r) =
      l.saveOff.map fun p => Instr.store .w64 (rspAt p.2) p.1 := by
  congr 1

theorem setReg_self (core : Core) (r : GPR) : core.setReg r (core.readReg r) = core := by
  obtain ⟨regs, mem⟩ := core
  simp only [Core.setReg, Core.readReg, Core.mk.injEq, and_true]
  funext q
  by_cases h : q = r <;> simp [Registers.set, h]

private theorem setReg_setReg_same (core : Core) (r : GPR) (v₁ v₂ : Word) :
    (core.setReg r v₁).setReg r v₂ = core.setReg r v₂ := by
  obtain ⟨regs, mem⟩ := core
  simp only [Core.setReg, Core.mk.injEq, and_true]
  funext q
  by_cases h : q = r <;> simp [Registers.set, h]

private theorem sub_ofNat_toNat' {x : Word} {n : Nat} (h : n ≤ x.toNat) :
    (x - UInt64.ofNat n).toNat = x.toNat - n := by
  have hlt : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; exact h), hn]

private theorem word_sub_sub' (x : Word) (a b : Nat) :
    x - UInt64.ofNat a - UInt64.ofNat b = x - UInt64.ofNat (a + b) := by
  apply UInt64.toBitVec_inj.mp
  simp [BitVec.sub_sub]

/-- A run of `push` instructions from `rsp = Q`, with arbitrary live return frames
and holes: each register lands 8 bytes below the previous, `rsp` moves down by
`8 * L.length`, no byte outside `[Q - 8 * L.length, Q)` changes, and every
pushed slot is cleared from `holes`. -/
theorem pushes_safe {cs : Checked} {blk : BlockId} {returns : List ReturnFrame} :
    ∀ (L : List GPR) {o : Nat} {holes : Holes} {core : Core} {Q : Word},
      Straight.Segment cs blk o (L.map Instr.push) → o + L.length < UInt32.size → GPR.rsp ∉ L →
      core.readReg .rsp = Q → 8 * L.length ≤ Q.toNat →
      (∀ x : Word, Q.toNat - 8 * L.length ≤ x.toNat → x.toNat < Q.toNat → core.memory.writable x = true) →
      (∀ frame ∈ returns, ∀ i < 8, Q.toNat ≤ (frame.returnSlot + UInt64.ofNat i).toNat) →
      ∃ mem' holes', SafeSteps Runtime.rejecting cs L.length holes (inFrame core blk o returns) holes'
          (inFrame { core.setReg .rsp (Q - UInt64.ofNat (8 * L.length)) with memory := mem' } blk (o + L.length) returns) ∧
        mem'.readable = core.memory.readable ∧ mem'.writable = core.memory.writable ∧
        (∀ x : Word, ¬(Q.toNat - 8 * L.length ≤ x.toNat ∧ x.toNat < Q.toNat) → mem'.bytes x = core.memory.bytes x) ∧
        (∀ i r, L[i]? = some r → mem'.read64 (Q - UInt64.ofNat (8 * (i + 1))) = core.readReg r) ∧
        (∀ x, holes' x → holes x) ∧
        (∀ i < L.length, ReadableData holes' (Q - UInt64.ofNat (8 * (i + 1))) 8)
  | [], o, holes, core, Q, _, _, _, hQ, _, _, _ => by
      refine ⟨core.memory, holes, ?_, rfl, rfl, fun _ _ => rfl, by simp, fun _ h => h, by simp⟩
      simp only [List.length_nil]
      have hc : ({ core.setReg .rsp (Q - UInt64.ofNat (8 * 0)) with memory := core.memory } : Core) = core := by
        rw [show UInt64.ofNat (8 * 0) = 0 from rfl, UInt64.sub_zero, ← hQ, setReg_self]
      rw [hc]
      simpa using SafeSteps.refl holes (inFrame core blk o returns)
  | r :: L, o, holes, core, Q, seg, fits, hnr, hQ, hroom, hw, hdis => by
      simp only [List.mem_cons, not_or] at hnr
      simp only [List.length_cons] at fits hroom hw ⊢
      have hlt : Q.toNat < 2 ^ 64 := Q.toBitVec.isLt
      have hQ8 : (Q - 8).toNat = Q.toNat - 8 := sub_ofNat_toNat' (n := 8) (by omega)
      have hb8 : ∀ j < 8, (Q - 8 + UInt64.ofNat j).toNat = Q.toNat - 8 + j :=
        fun j hj => by rw [addr_toNat (by rw [hQ8]; omega), hQ8]
      have hwr : core.memory.write64? (Q - 8) (core.readReg r) = .ok (core.memory.write64 (Q - 8) (core.readReg r)) := by
        have h := (rangeAllowed_iff core.memory.writable (Q - 8) 8).2
          (fun j hj => hw _ (by rw [hb8 j hj]; omega) (by rw [hb8 j hj]; omega))
        simp [Memory.write64?, Memory.write?, w64_bytes, h, Memory.write64]
      let core₁ : Core := { core.setReg .rsp (Q - 8) with memory := core.memory.write64 (Q - 8) (core.readReg r) }
      have seg' : Straight.Segment cs blk o ([Instr.push r] ++ L.map Instr.push) := by simpa using seg
      have hfp := footprint_push r core
      have hsafe : OperationSafe holes returns (Encode.instructionOperation (Instr.push r)) core := by
        refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
        · rw [hfp.1] at hacc; simp at hacc
        · rw [hfp.2] at hacc
          simp only [List.mem_singleton] at hacc
          subst hacc
          rw [hQ]
          exact disjoint_below (B := Q.toNat) hdis (fun j hj => by
            have hj' : j < 8 := hj
            rw [hb8 j hj']; omega)
      have hone := seg'.left.safe_exec (by omega) (fun _ => nofun) (fun _ => nofun) rfl Runtime.rejecting
        (core' := core₁) hsafe rfl (by rw [executeInstr_push]; simp only [inFrame, hQ, hwr]; rfl)
      have hnext : Stream.nextHoles holes (Encode.instructionOperation (Instr.push r)) core =
          clearRange holes (Q - 8) 8 := by
        simp [Stream.nextHoles, hfp.2, Stream.clearAccesses, hQ]
      rw [hnext] at hone
      have hrsp₁ : core₁.readReg .rsp = Q - 8 := by simp [core₁, Core.readReg, Core.setReg, Registers.set]
      obtain ⟨mem', holes', hrest, hr', hw', hb', hv', hh', hd'⟩ := pushes_safe L (o := o + 1)
        (holes := clearRange holes (Q - 8) 8) (core := core₁) (Q := Q - 8)
        (by simpa using seg'.right) (by omega) hnr.2 hrsp₁ (by rw [hQ8]; omega)
        (fun x h₁ h₂ => by
          show (core.memory.write64 _ _).writable x = true
          rw [Memory.write64_writable]
          rw [hQ8] at h₁ h₂
          exact hw x (by omega) (by omega))
        (fun frame hfr i hi => by have := hdis frame hfr i hi; rw [hQ8]; omega)
      have hcoreEq : ({ core₁.setReg .rsp (Q - 8 - UInt64.ofNat (8 * L.length)) with memory := mem' } : Core) =
          { core.setReg .rsp (Q - UInt64.ofNat (8 * (L.length + 1))) with memory := mem' } := by
        have hsub : Q - 8 - UInt64.ofNat (8 * L.length) = Q - UInt64.ofNat (8 * (L.length + 1)) := by
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub']
          congr 2; omega
        rw [hsub]
        change ({ (core.setReg .rsp (Q - 8)).setReg .rsp _ with memory := mem' } : Core) = _
        rw [setReg_setReg_same]
      refine ⟨mem', holes', ?_, by rw [hr']; show (core.memory.write64 _ _).readable = _; simp,
        by rw [hw']; show (core.memory.write64 _ _).writable = _; simp,
        fun x hx => ?_, fun i q hq => ?_, fun x hx => (hh' x hx).1, fun i hi => ?_⟩
      · have := hone.append hrest
        rw [hcoreEq, show o + 1 + L.length = o + (L.length + 1) by omega,
          show 1 + L.length = L.length + 1 by omega] at this
        exact this
      · rw [hb' x (fun ⟨h₁, h₂⟩ => hx ⟨by rw [hQ8] at h₁; omega, by rw [hQ8] at h₂; omega⟩)]
        show (core.memory.write64 _ _).bytes x = _
        exact Memory.write64_bytes_outside _ _ _ _ fun j hj e =>
          hx ⟨by rw [e, hb8 j hj]; omega, by rw [e, hb8 j hj]; omega⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          have e : Q - UInt64.ofNat (8 * (0 + 1)) = Q - 8 := rfl
          rw [e]
          have hkeep : mem'.read64 (Q - 8) = core₁.memory.read64 (Q - 8) :=
            read64_congr fun j hj => hb' _ fun ⟨_, h₂⟩ => by rw [hb8 j hj] at h₂; rw [hQ8] at h₂; omega
          rw [hkeep]
          exact Memory.read64_write64 _ _ _
        | succ i =>
          have := hv' i q (by simpa using hq)
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub'] at this
          rw [show 8 * (i + 1 + 1) = 8 + 8 * (i + 1) by omega, this]
          have hq' : q ≠ .rsp := fun e => hnr.2 (e ▸ List.mem_of_getElem? (by simpa using hq))
          simp [core₁, Core.readReg, Core.setReg, Registers.set, hq']
      · cases i with
        | zero =>
          intro j hj hx
          have e : Q - UInt64.ofNat (8 * (0 + 1)) = Q - 8 := rfl
          rw [e] at hx
          exact (hh' _ hx).2 ⟨j, hj, rfl⟩
        | succ i =>
          have := hd' i (by omega)
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, word_sub_sub'] at this
          rwa [show 8 * (i + 1 + 1) = 8 + 8 * (i + 1) by omega]

/-- The prologue from `rsp = Q`: `sub rsp, size` then a store per saved
register (or `push`es plus `sub rsp, extra` when `l.topSaves`), as checked steps. -/
theorem prologue_steps {cs : Checked} {blk : BlockId} {l : FrameLayout} {a : Facts} (hs : l.Sound a)
    {returns : List ReturnFrame} {holes : Holes} {core : Core} {Q : Word}
    (hseg : Straight.Segment cs blk 0 (prologue l)) (hfits : (prologue l).length < UInt32.size)
    (hQ : core.readReg .rsp = Q) (hQn : l.size ≤ Q.toNat)
    (hw : ∀ x, (Q - UInt64.ofNat l.size).toNat ≤ x.toNat → x.toNat < Q.toNat → core.memory.writable x = true)
    (hdis : ∀ frame ∈ returns, ∀ i < 8, Q.toNat ≤ (frame.returnSlot + UInt64.ofNat i).toNat) :
    ∃ mem' holes', SafeSteps Runtime.rejecting cs (prologue l).length holes (inFrame core blk 0 returns) holes'
        (inFrame { core.setReg .rsp (Q - UInt64.ofNat l.size) with memory := mem' } blk (prologue l).length returns) ∧
      mem'.readable = core.memory.readable ∧ mem'.writable = core.memory.writable ∧
      (∀ x, ¬((Q - UInt64.ofNat l.size).toNat ≤ x.toNat ∧ x.toNat < Q.toNat) → mem'.bytes x = core.memory.bytes x) ∧
      (∀ r o, (r, o) ∈ l.saveOff → mem'.read64 (Q - UInt64.ofNat l.size + UInt64.ofNat o) = core.readReg r) ∧
      (∀ x, holes' x → holes x) ∧
      (∀ r o, (r, o) ∈ l.saveOff → ReadableData holes' (Q - UInt64.ofNat l.size + UInt64.ofNat o) 8) := by
  have hbd := hs.bounded
  have hQs : (Q - UInt64.ofNat l.size).toNat = Q.toNat - l.size := sub_ofNat_toNat' hQn
  -- A save cell's bytes
  have hcellB : ∀ r o, (r, o) ∈ l.saveOff → ∀ i < 8,
      (Q - UInt64.ofNat l.size + UInt64.ofNat o + UInt64.ofNat i).toNat = Q.toNat - l.size + o + i := by
    intro r o hro i hi
    have hsr := save_range hs hro
    have hq : Q.toNat < 2 ^ 64 := Q.toBitVec.isLt
    have h1 : (Q - UInt64.ofNat l.size + UInt64.ofNat o).toNat = Q.toNat - l.size + o := by
      rw [addr_toNat (by rw [hQs]; omega), hQs]
    rw [addr_toNat (by rw [h1]; omega), h1]
  cases htop : l.topSaves with
  | true =>
    obtain ⟨hne, hle, hspec⟩ := l.topSaves_spec htop
    let k := l.saveOff.length
    let extra := l.size - 8 * k
    let L := l.saveOff.reverse.map Prod.fst
    have hLlen : L.length = k := by simp [L, k]
    have hLmap : l.saveOff.reverse.map (fun (r, _) => Instr.push r) = L.map Instr.push := by
      simp only [L, List.map_map]; rfl
    have hpro : prologue l = L.map Instr.push ++ (if extra == 0 then [] else [subRsp extra]) := by
      simp only [prologue, htop, ↓reduceIte, hLmap, extra, k]
    rw [hpro] at hseg hfits ⊢
    have hnr : GPR.rsp ∉ L := by
      intro hmem
      simp only [L, List.mem_map, List.mem_reverse] at hmem
      obtain ⟨⟨r, o⟩, hro, rfl⟩ := hmem
      exact saved_ne_rsp hs (saveOff_mem hro) rfl
    obtain ⟨mem', holes', hpush, hr', hw', hb', hv', hh', hd'⟩ := pushes_safe L (o := 0) (holes := holes)
      (core := core) (Q := Q) hseg.left (by simp at hfits ⊢; omega) hnr hQ (by rw [hLlen]; omega)
      (fun x h₁ h₂ => hw x (by rw [hLlen] at h₁; rw [hQs]; omega) h₂) hdis
    have haddr : ∀ r o, (r, o) ∈ l.saveOff → ∃ m < k, L[m]? = some r ∧
        Q - UInt64.ofNat l.size + UInt64.ofNat o = Q - UInt64.ofNat (8 * (m + 1)) := by
      intro r o hro
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hro
      have hilt : i < k := (List.getElem?_eq_some_iff.1 hi).1
      have ho := hspec i (r, o) hi
      refine ⟨k - 1 - i, by omega, ?_, ?_⟩
      · simp only [L, List.getElem?_map, List.getElem?_reverse (by omega : k - 1 - i < l.saveOff.length)]
        rw [show l.saveOff.length - 1 - (k - 1 - i) = i by omega, hi]
        rfl
      · apply UInt64.toNat_inj.mp
        have h1 : (Q - UInt64.ofNat l.size + UInt64.ofNat o).toNat = Q.toNat - l.size + o := by
          have hsr := save_range hs hro
          have hq : Q.toNat < 2 ^ 64 := Q.toBitVec.isLt
          rw [addr_toNat (by rw [hQs]; omega), hQs]
        rw [h1, sub_ofNat_toNat' (by omega)]
        omega
    have hsaveVal : ∀ r o, (r, o) ∈ l.saveOff →
        mem'.read64 (Q - UInt64.ofNat l.size + UInt64.ofNat o) = core.readReg r := by
      intro r o hro
      obtain ⟨m, _, hm, heq⟩ := haddr r o hro
      rw [heq]; exact hv' m r hm
    have hsaveData : ∀ r o, (r, o) ∈ l.saveOff →
        ReadableData holes' (Q - UInt64.ofNat l.size + UInt64.ofNat o) 8 := by
      intro r o hro
      obtain ⟨m, hmlt, _, heq⟩ := haddr r o hro
      rw [heq]; exact hd' m (by rw [hLlen]; exact hmlt)
    have hbytes : ∀ x, ¬((Q - UInt64.ofNat l.size).toNat ≤ x.toNat ∧ x.toNat < Q.toNat) →
        mem'.bytes x = core.memory.bytes x := fun x hx =>
      hb' x fun ⟨h₁, h₂⟩ => hx ⟨by rw [hLlen] at h₁; rw [hQs]; omega, h₂⟩
    by_cases hex : extra = 0
    · have hsz : 8 * L.length = l.size := by rw [hLlen]; omega
      refine ⟨mem', holes', ?_, hr', hw', hbytes, hsaveVal, hh', hsaveData⟩
      simpa [hex, hsz] using hpush
    · have hexlt : extra < 2 ^ 31 := by simp only [maxFrame, slack] at hbd; omega
      have hseg₂ := hseg.right
      simp only [beq_iff_eq, hex, ↓reduceIte, List.length_map, Nat.zero_add] at hseg₂
      let core₁ : Core := { core.setReg .rsp (Q - UInt64.ofNat (8 * L.length)) with memory := mem' }
      have hsub := seg_safe_reg hseg₂ (by simp [hex] at hfits ⊢; omega)
        (fun _ => by simp [subRsp, Instr.ofRow, aluImmRow])
        (fun _ => by simp [subRsp, Instr.ofRow, aluImmRow])
        (by simp [subRsp, Instr.ofRow, aluImmRow]; split <;> rfl)
        Runtime.rejecting (holes := holes') (R := returns) (core := core₁)
        (core' := core₁.setReg .rsp (Q - UInt64.ofNat l.size))
        (subRsp_footprint extra core₁) (by
          rw [exec_subRsp hexlt]
          have hrsp₁ : core₁.readReg .rsp = Q - UInt64.ofNat (8 * L.length) := by
            simp [core₁, Core.readReg, Core.setReg, Registers.set]
          simp only [inFrame, hrsp₁, word_sub_sub', show 8 * L.length + extra = l.size by rw [hLlen]; omega])
      have hcoreEq : core₁.setReg .rsp (Q - UInt64.ofNat l.size) =
          { core.setReg .rsp (Q - UInt64.ofNat l.size) with memory := mem' } := by
        change ({ (core.setReg .rsp _).setReg .rsp _ with memory := mem' } : Core) = _
        rw [setReg_setReg_same]
      refine ⟨mem', holes', ?_, hr', hw', hbytes, hsaveVal, hh', hsaveData⟩
      simp only [Nat.zero_add] at hpush
      have := hpush.append hsub
      rw [hcoreEq] at this
      simpa [hex] using this
  | false =>
    by_cases hz : l.size = 0
    · have hso := frameless_saveOff hs hz
      have hpro : prologue l = [] := by simp [prologue, htop, hz, hso]
      refine ⟨core.memory, holes, ?_, rfl, rfl, fun _ _ => rfl, fun r o h => by simp [hso] at h, fun _ h => h,
        fun r o h => by simp [hso] at h⟩
      have hcore : ({ core.setReg .rsp (Q - UInt64.ofNat l.size) with memory := core.memory } : Core) = core := by
        rw [hz, show UInt64.ofNat 0 = 0 from rfl, UInt64.sub_zero, ← hQ, setReg_self]
      rw [hcore, hpro]
      exact SafeSteps.refl _ _
    · have hpro : prologue l = subRsp l.size :: l.saveOff.map fun p => Instr.store .w64 (rspAt p.2) p.1 := by
        simp only [prologue, htop, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, List.singleton_append, prologue_map]
      rw [hpro] at hseg hfits ⊢
      have hseg' : Straight.Segment cs blk 0
          ([subRsp l.size] ++ l.saveOff.map fun p => Instr.store .w64 (rspAt p.2) p.1) := hseg
      have hsize : l.size < 2 ^ 31 := by simp only [maxFrame, slack] at hbd; omega
      have hsub := seg_safe_reg hseg'.left (by simp at hfits ⊢; omega) (fun _ => nofun) (fun _ => nofun) rfl
        Runtime.rejecting (holes := holes) (R := returns) (core := core)
        (core' := core.setReg .rsp (Q - UInt64.ofNat l.size)) (subRsp_footprint _ core) (by
          rw [exec_subRsp hsize]; exact congrArg _ (congrArg _ (by rw [← hQ]; rfl)))
      have hrsp₁ : (core.setReg .rsp (Q - UInt64.ofNat l.size)).readReg .rsp = Q - UInt64.ofNat l.size := by
        simp [Validate.readReg_setReg]
      have hnd : (l.saveOff.map Prod.snd).Nodup := (List.nodup_append.1 hs.distinct).2.1
      have hpw : l.saveOff.Pairwise (fun p q => ∀ i < 8, ∀ j < 8,
          (core.setReg .rsp (Q - UInt64.ofNat l.size)).readReg .rsp + UInt64.ofNat p.2 + UInt64.ofNat i ≠
            (core.setReg .rsp (Q - UInt64.ofNat l.size)).readReg .rsp + UInt64.ofNat q.2 + UInt64.ofNat j) := by
        refine (List.pairwise_map.1 hnd).imp_of_mem fun {p q} hp hq hne => ?_
        intro i hi j hj e
        rw [hrsp₁] at e
        have := congrArg UInt64.toNat e
        rw [hcellB p.1 p.2 hp i hi, hcellB q.1 q.2 hq j hj] at this
        have h1 := save_range hs hp
        have h2 := save_range hs hq
        omega
      obtain ⟨mem', holes', hst, hr', hw', hb', hv', hh', hd'⟩ := stores_steps l.saveOff (off := 0 + 1)
        (holes := holes) (core := core.setReg .rsp (Q - UInt64.ofNat l.size)) hseg'.right
        (by simp at hfits ⊢; omega)
        (fun p hp => by have := save_range hs hp; simp only [maxFrame, slack] at hbd; omega)
        (fun p hp i hi => by
          rw [hrsp₁]
          have hb := hcellB p.1 p.2 hp i hi
          have hsr := save_range hs hp
          exact hw _ (by rw [hb, hQs]; omega) (by rw [hb]; omega))
        (fun p hp => disjoint_below (B := Q.toNat) hdis (fun j hj => by
          rw [hrsp₁, hcellB p.1 p.2 hp j hj]; have := save_range hs hp; omega)) hpw
      refine ⟨mem', holes', ?_, by rw [hr']; rfl, by rw [hw']; rfl, fun x hx => ?_, fun r o hro => ?_,
        hh', fun r o hro => ?_⟩
      · have := hsub.append hst
        simpa [Nat.add_comm] using this
      · rw [hb' x (fun p hp i hi e => hx (by
          have hb := hcellB p.1 p.2 hp i hi
          have hsr := save_range hs hp
          rw [hrsp₁] at e
          rw [e, hb, hQs]; omega))]
        rfl
      · have := hv' (r, o) hro
        rw [hrsp₁] at this
        rw [this, Validate.readReg_setReg, if_neg (saved_ne_rsp hs (saveOff_mem hro))]
      · have := hd' (r, o) hro
        rwa [hrsp₁] at this

end IxCC.Xv.Stacking.Proof
