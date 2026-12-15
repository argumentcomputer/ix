import IxCC.X86.Ct.Check
import IxCC.X86.Memory

/-!
# Low-Equivalence, Memory, Register, and Slot Soundness Lemmas

Foundation lemmas for `IxCC.X86.Ct.Proof`:
- `RegMap` / `FlagMap` / modular `Word` algebra,
- `CoreLowEquiv`, `LowEquiv`, `lowEquiv_of_initial`, `lowEquiv_mono`,
- memory address evaluation, byte-range reads & writes (`MemWriteRel`),
  `writeStackMem`, `writeGeneralMem`, `writeGpr`, `writeXmm`,
- `readSlots`, `readVecSlots`, `writeSlots`, `writeVecSlots`, `readImplicits`,
  and `writeImplicits` soundness.
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## `RegMap`, `FlagMap`, and Modular `Word` Lemmas -/

namespace RegMap

@[simp] theorem getGpr_const (v : α) (r : GPR) : (const v).getGpr r = v := by
  cases r <;> rfl

@[simp] theorem getGpr_ofGpr (f : GPR → α) (r : GPR) : (ofGpr f).getGpr r = f r := by
  cases r <;> rfl

@[simp] theorem getGpr_setGpr_same (m : RegMap α) (r : GPR) (v : α) :
    (m.setGpr r v).getGpr r = v := by
  cases r <;> rfl

theorem getGpr_setGpr_ne (m : RegMap α) {r r' : GPR} (v : α) (hne : r' ≠ r) :
    (m.setGpr r v).getGpr r' = m.getGpr r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

theorem all2_getGpr {p : α → α → Bool} {a b : RegMap α} (h : all2 p a b = true) (r : GPR) :
    p (a.getGpr r) (b.getGpr r) = true := by
  simp only [all2, Bool.and_eq_true] at h
  cases r <;> simp [getGpr, h]

@[simp] theorem getXmm_ofXmm (f : XMM → α) (x : XMM) : (ofXmm f).getXmm x = f x := by
  cases x <;> rfl

@[simp] theorem getXmm_setXmm_same (m : RegMap α) (x : XMM) (v : α) :
    (m.setXmm x v).getXmm x = v := by
  cases x <;> rfl

theorem getXmm_setXmm_ne (m : RegMap α) {x x' : XMM} (v : α) (hne : x' ≠ x) :
    (m.setXmm x v).getXmm x' = m.getXmm x' := by
  cases x <;> cases x' <;> first | exact absurd rfl hne | rfl

theorem all2_getXmm {p : α → α → Bool} {a b : RegMap α} (h : all2 p a b = true) (x : XMM) :
    p (a.getXmm x) (b.getXmm x) = true := by
  simp only [all2, Bool.and_eq_true] at h
  cases x <;> simp [getXmm, h]

end RegMap

namespace FlagMap

@[simp] theorem get_ofFlag (f : Flag → α) (fl : Flag) : (ofFlag f).get fl = f fl := by
  cases fl <;> rfl

@[simp] theorem get_set_same (m : FlagMap α) (fl : Flag) (v : α) :
    (m.set fl v).get fl = v := by
  cases fl <;> rfl

theorem get_set_ne (m : FlagMap α) {fl fl' : Flag} (v : α) (hne : fl' ≠ fl) :
    (m.set fl v).get fl' = m.get fl' := by
  cases fl <;> cases fl' <;> first | exact absurd rfl hne | rfl

theorem all2_get {p : α → α → Bool} {a b : FlagMap α} (h : all2 p a b = true) (fl : Flag) :
    p (a.get fl) (b.get fl) = true := by
  simp only [all2, Bool.and_eq_true] at h
  cases fl <;> simp [get, h]

end FlagMap

theorem word_add_assoc (a b c : Word) : a + b + c = a + (b + c) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, BitVec.add_assoc]

theorem word_add_sub_cancel_left (a b : Word) : (a + b) - a = b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem word_add_sub_cancel_right (a b : Word) : b + (a - b) = a := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem word_add_sub_assoc (a b c : Word) : (a + b) - c = a + (b - c) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  have hc := c.toBitVec.isLt
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem word_add_left_cancel {a b c : Word} (h : a + b = a + c) : b = c := by
  have := congrArg (fun x => x - a) h
  simpa only [word_add_sub_cancel_left] using this

theorem word_ofNat_add (m n : Nat) :
    UInt64.ofNat (m + n) = UInt64.ofNat m + UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_mod]

theorem word_ofNat_toNat (w : Word) : UInt64.ofNat w.toNat = w := by
  apply UInt64.toNat_inj.mp; simp

theorem word_add_zero (a : Word) : a + 0 = a := by
  apply UInt64.toNat_inj.mp; simp

theorem word_sub_zero (a : Word) : a - 0 = a := by
  apply UInt64.toNat_inj.mp; simp

theorem word_add_zero_sub (a b : Word) : a + (0 - b) = a - b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  have h0 : (0 : Word).toBitVec.toNat = 0 := rfl
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, BitVec.toNat_add, BitVec.toNat_sub, h0]
  omega

theorem inStackReserve_eq {stackReserve : Nat} {rsp₀ off : Word}
    (h : inStackReserve stackReserve off = true) :
    ∃ j < stackReserve + 8, rsp₀ + off = (rsp₀ - UInt64.ofNat stackReserve) + UInt64.ofNat j := by
  simp only [inStackReserve, inByteRange, decide_eq_true_eq] at h
  refine ⟨(off - (0 - UInt64.ofNat stackReserve)).toNat, h, ?_⟩
  rw [word_ofNat_toNat, ← word_add_zero_sub, word_add_assoc, word_add_sub_cancel_right]

theorem word_add_8_ofNat (a : Word) (i : Nat) :
    (a + 8) + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
  rw [word_add_assoc, word_ofNat_add]
  rfl

theorem word_toNat_ofNat_lt {n : Nat} (hn : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := by
  simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem not_inByteRange_direct_ne {addr a : Word} {len j : Nat}
    (hout : inByteRange addr len a = false) (hj : j < len) (hlen : len < UInt64.size) :
    a ≠ addr + UInt64.ofNat j := by
  intro heq
  subst heq
  simp only [inByteRange, word_add_sub_cancel_left, word_toNat_ofNat_lt (Nat.lt_trans hj hlen),
    decide_eq_false_iff_not] at hout
  exact hout hj

theorem not_inByteRange_ne {rsp₀ off x : Word} {len j : Nat}
    (hout : inByteRange off len x = false) (hj : j < len) (hlen : len < UInt64.size) :
    rsp₀ + x ≠ (rsp₀ + off) + UInt64.ofNat j := by
  intro heq
  rw [word_add_assoc] at heq
  have hx : x = off + UInt64.ofNat j := word_add_left_cancel heq
  have hsub : x - off = UInt64.ofNat j := by
    rw [hx, word_add_sub_cancel_left]
  simp only [inByteRange, hsub, word_toNat_ofNat_lt (Nat.lt_trans hj hlen),
    decide_eq_false_iff_not] at hout
  exact hout hj

theorem rangesDisjoint_ne {rsp₀ a b : Word} {na nb i j : Nat}
    (hdisj : rangesDisjoint a na b nb = true) (hi : i < na) (hj : j < nb)
    (hnb : nb < UInt64.size) :
    (rsp₀ + a) + UInt64.ofNat i ≠ (rsp₀ + b) + UInt64.ofNat j := by
  simp only [rangesDisjoint, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hdisj
  have hnot := hdisj i hi
  rw [word_add_assoc]
  exact not_inByteRange_ne hnot hj hnb

/-! ## `CoreLowEquiv`, `LowEquiv`, Initialization, and Monotonicity -/

/-- Concrete target `rip` denoted by a tracked return-slot entry. -/
def targetRip (textBase returnRip : Word) : Option Nat → Word
  | none => returnRip
  | some off => textBase + UInt64.ofNat off

/-- Low-equivalence of two architectural machine cores `c₁, c₂` under abstract state `abs`. -/
structure CoreLowEquiv (abs : AbsState) (textBase returnRip rsp₀ : Word)
    (c₁ c₂ : Core) : Prop where
  gpr : ∀ r : GPR, abs.gpr.getGpr r = .pub → c₁.readReg r = c₂.readReg r
  spOff : ∀ (r : GPR) (off : Word), abs.spOff.getGpr r = some off →
    c₁.readReg r = rsp₀ + off ∧ c₂.readReg r = rsp₀ + off
  bufOff : ∀ (r : GPR) (off : Word) (sz : Nat), abs.bufOff.getGpr r = some (off, sz) →
    ∃ b : Word,
      c₁.readReg r = b + off ∧
      c₂.readReg r = b + off ∧
      sz < UInt64.size ∧
      ∀ i < sz, ∀ j < abs.stackReserve + 8,
        b + UInt64.ofNat i ≠ (rsp₀ - UInt64.ofNat abs.stackReserve) + UInt64.ofNat j
  xmm : ∀ x : XMM, abs.xmm.getXmm x = .pub → c₁.readXmm x = c₂.readXmm x
  readable : c₁.memory.readable = c₂.memory.readable
  writable : c₁.memory.writable = c₂.memory.writable
  roMem : abs.roMem = .pub →
    ∀ a : Word, c₁.memory.writable a = false → c₁.memory.bytes a = c₂.memory.bytes a
  rwMem : abs.rwMem = .pub →
    ∀ a : Word, c₁.memory.writable a = true → c₁.memory.bytes a = c₂.memory.bytes a
  pubStack : ∀ off ∈ abs.pubStack,
    c₁.memory.bytes (rsp₀ + off) = c₂.memory.bytes (rsp₀ + off)
  pubRegions : ∀ reg ∈ abs.pubRegions,
    ∀ a : Word, inByteRange reg.1 reg.2 a = true → c₁.memory.bytes a = c₂.memory.bytes a
  retSlots : ∀ entry ∈ abs.retSlots,
    c₁.memory.read64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2 ∧
    c₂.memory.read64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2

/-- Full machine-state low-equivalence under abstract state `abs`. -/
structure LowEquiv (abs : AbsState) (textBase returnRip rsp₀ : Word)
    (s₁ s₂ : ByteEval.State) : Prop where
  rip : s₁.rip = s₂.rip
  core : CoreLowEquiv abs textBase returnRip rsp₀ s₁.core s₂.core
  flagDef : FlagsSameDefined s₁.flags s₂.flags
  flagPub : ∀ fl : Flag, abs.flag.get fl = .pub → s₁.flags.get fl = s₂.flags.get fl

private theorem mem_insertDedup {α : Type} [BEq α] [LawfulBEq α] {x y : α} {xs : List α}
    (h : y ∈ insertDedup x xs) : y = x ∨ y ∈ xs := by
  unfold insertDedup at h
  split at h
  · exact Or.inr h
  · exact List.mem_cons.mp h

private theorem foldl_insertDedup_mem {ys acc : List Word} {P : Word → Prop}
    (hacc : ∀ w ∈ acc, P w) (hys : ∀ w ∈ ys, P w) :
    ∀ w ∈ ys.foldl (fun s o => insertDedup o s) acc, P w := by
  induction ys generalizing acc with
  | nil => exact hacc
  | cons y rest ih =>
      apply ih
      · intro w hw
        rcases mem_insertDedup hw with rfl | hmem
        · exact hys w (List.mem_cons_self ..)
        · exact hacc w hmem
      · intro w hw
        exact hys w (List.mem_cons_of_mem _ hw)

private theorem mem_byteOffsets {base w : Word} {len : Nat}
    (h : w ∈ byteOffsets base len) : ∃ i < len, w = base + UInt64.ofNat i := by
  simp only [byteOffsets, List.mem_map, List.mem_range] at h
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, hi, rfl⟩

/-- Initial low-equivalence implies `LowEquiv` for `AbsState.ofPolicy policy`. -/
theorem lowEquiv_of_initial {policy : CtPolicy} {textBase : Word} {entryOff : Nat}
    {returnRip rsp₀ : Word} {s₁ s₂ : ByteEval.State}
    (hinit : InitialLowEquiv policy textBase entryOff returnRip rsp₀ s₁ s₂) :
    LowEquiv (AbsState.ofPolicy policy) textBase returnRip rsp₀ s₁ s₂ where
  rip := by rw [hinit.rip₁, hinit.rip₂]
  core := {
    gpr := fun r hr => by
      simp only [AbsState.ofPolicy] at hr
      by_cases hrsp : r = .rsp
      · subst hrsp; rw [hinit.rsp₁, hinit.rsp₂]
      · rw [RegMap.getGpr_setGpr_ne _ _ hrsp, RegMap.getGpr_ofGpr] at hr
        exact hinit.gpr r hr
    spOff := fun r off hoff => by
      simp only [AbsState.ofPolicy] at hoff
      by_cases hrsp : r = .rsp
      · subst hrsp
        rw [RegMap.getGpr_setGpr_same] at hoff
        cases hoff
        simp [hinit.rsp₁, hinit.rsp₂]
      · rw [RegMap.getGpr_setGpr_ne _ _ hrsp, RegMap.getGpr_const] at hoff
        cases hoff
    bufOff := by
      simp only [AbsState.ofPolicy, initBufOff]
      suffices hgen : ∀ (bufs : List DisjointBuffer) (acc : RegMap (Option (Word × Nat))),
          (∀ (r : GPR) (off : Word) (sz : Nat), acc.getGpr r = some (off, sz) →
            ∃ b : Word,
              s₁.core.readReg r = b + off ∧ s₂.core.readReg r = b + off ∧
              sz < UInt64.size ∧
              ∀ i < sz, ∀ j < policy.stackReserve + 8,
                b + UInt64.ofNat i ≠ (rsp₀ - UInt64.ofNat policy.stackReserve) + UInt64.ofNat j) →
          (∀ buf ∈ bufs, ∀ i < buf.size, ∀ j < policy.stackReserve + 8,
            s₁.core.readReg buf.reg + UInt64.ofNat i ≠
              (rsp₀ - UInt64.ofNat policy.stackReserve) + UInt64.ofNat j) →
          ∀ (r : GPR) (off : Word) (sz : Nat),
            (bufs.foldl (init := acc) fun acc buf =>
              if buf.reg != .rsp && policy.gpr buf.reg == .pub && decide (buf.size < UInt64.size) then
                acc.setGpr buf.reg (some (0, buf.size))
              else acc).getGpr r = some (off, sz) →
            ∃ b : Word,
              s₁.core.readReg r = b + off ∧ s₂.core.readReg r = b + off ∧
              sz < UInt64.size ∧
              ∀ i < sz, ∀ j < policy.stackReserve + 8,
                b + UInt64.ofNat i ≠ (rsp₀ - UInt64.ofNat policy.stackReserve) + UInt64.ofNat j by
        exact hgen policy.disjointBuffers (RegMap.const none)
          (fun _ _ _ h => by simp at h) hinit.disjointBufs
      intro bufs
      induction bufs with
      | nil => intro acc hacc _; exact hacc
      | cons buf rest ih =>
          intro acc hacc hbufs
          dsimp only [List.foldl_cons]
          apply ih
          · split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              obtain ⟨⟨_, hpub⟩, hsz⟩ := hcond
              intro r off sz hget
              by_cases hr : r = buf.reg
              · subst hr
                rw [RegMap.getGpr_setGpr_same] at hget
                cases hget
                refine ⟨s₁.core.readReg buf.reg, (word_add_zero _).symm, ?_, hsz,
                  hbufs buf (List.mem_cons_self ..)⟩
                rw [word_add_zero]
                exact (hinit.gpr buf.reg hpub).symm
              · rw [RegMap.getGpr_setGpr_ne _ _ hr] at hget
                exact hacc r off sz hget
            · exact hacc
          · intro b hb; exact hbufs b (List.mem_cons_of_mem _ hb)
    xmm := fun x hx => by
      simp only [AbsState.ofPolicy, RegMap.getXmm_ofXmm] at hx
      exact hinit.xmm x hx
    readable := hinit.readable
    writable := hinit.writable
    roMem := hinit.roMem
    rwMem := hinit.rwMem
    pubStack := by
      simp only [AbsState.ofPolicy, initPubStack]
      have hbase : ∀ off ∈ byteOffsets 0 8,
          s₁.core.memory.bytes (rsp₀ + off) = s₂.core.memory.bytes (rsp₀ + off) := by
        intro off hoff
        rcases mem_byteOffsets hoff with ⟨i, hi, rfl⟩
        simpa using hinit.retSlotBytes i hi
      suffices hgen : ∀ (slots : List (Word × Nat × Sec)) (acc : List Word),
          (∀ off ∈ acc, s₁.core.memory.bytes (rsp₀ + off) = s₂.core.memory.bytes (rsp₀ + off)) →
          (∀ slot ∈ slots, slot.2.2 = .pub → ∀ i < slot.2.1,
            s₁.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i)) =
              s₂.core.memory.bytes (rsp₀ + (slot.1 + UInt64.ofNat i))) →
          ∀ off ∈ slots.foldl (init := acc) (fun acc slot =>
            if slot.2.2 == .pub then
              (byteOffsets slot.1 slot.2.1).foldl (fun s o => insertDedup o s) acc
            else acc),
            s₁.core.memory.bytes (rsp₀ + off) = s₂.core.memory.bytes (rsp₀ + off) by
        exact hgen policy.stackSlots (byteOffsets 0 8) hbase hinit.stackPub
      intro slots
      induction slots with
      | nil => intro acc hacc _; exact hacc
      | cons slot rest ih =>
          intro acc hacc hslots
          dsimp only [List.foldl_cons]
          apply ih
          · split
            · rename_i hpub
              have hpubEq : slot.2.2 = .pub := beq_iff_eq.mp hpub
              apply foldl_insertDedup_mem hacc
              intro w hw
              rcases mem_byteOffsets hw with ⟨i, hi, rfl⟩
              exact hslots slot (List.mem_cons_self ..) hpubEq i hi
            · exact hacc
          · intro s hs; exact hslots s (List.mem_cons_of_mem _ hs)
    pubRegions := by
      simp only [AbsState.ofPolicy, initPubRegions]
      intro reg hreg a ha
      rw [List.mem_filterMap] at hreg
      rcases hreg with ⟨r, hr, hsome⟩
      split at hsome
      · rename_i hsec
        cases hsome
        exact hinit.regionPub r hr (beq_iff_eq.mp hsec) a ha
      · cases hsome
    retSlots := by
      intro entry hentry
      simp only [AbsState.ofPolicy, List.mem_singleton] at hentry
      subst hentry
      simp [targetRip, hinit.retSlot₁, hinit.retSlot₂]
  }
  flagDef := hinit.flagDef
  flagPub := fun fl hfl => by
    simp only [AbsState.ofPolicy, FlagMap.get_ofFlag] at hfl
    exact hinit.flagPub fl hfl

/-- Subsumption / monotonicity: weakening an abstract state preserves `LowEquiv`. -/
theorem lowEquiv_mono {a b : AbsState} {textBase returnRip rsp₀ : Word}
    {s₁ s₂ : ByteEval.State} (hle : AbsState.le a b = true)
    (heq : LowEquiv a textBase returnRip rsp₀ s₁ s₂) :
    LowEquiv b textBase returnRip rsp₀ s₁ s₂ := by
  simp only [AbsState.le, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at hle
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgpr, hxmm⟩, hflag⟩, hsp⟩, hbuf⟩, hstack⟩, hreg⟩, hro⟩, hrw⟩, hret⟩, hres⟩ := hle
  refine ⟨heq.rip, ?_, heq.flagDef, ?_⟩
  · exact {
      gpr := fun r hr =>
        heq.core.gpr r (Sec.eq_pub_of_le_pub (RegMap.all2_getGpr hgpr r) hr)
      spOff := fun r off hoff => by
        have h := RegMap.all2_getGpr hsp r
        rw [hoff] at h
        cases ha : a.spOff.getGpr r with
        | none => simp [ha, optWordLe] at h
        | some offA =>
            rw [ha] at h
            simp only [optWordLe, beq_iff_eq] at h
            subst h
            exact heq.core.spOff r offA ha
      bufOff := fun r off sz hbo => by
        have h := RegMap.all2_getGpr hbuf r
        rw [hbo] at h
        cases ha : a.bufOff.getGpr r with
        | none => simp [ha, optBufLe] at h
        | some pA =>
            rw [ha] at h
            simp only [optBufLe, beq_iff_eq] at h
            subst h
            rw [← hres]
            exact heq.core.bufOff r off sz ha
      xmm := fun x hx =>
        heq.core.xmm x (Sec.eq_pub_of_le_pub (RegMap.all2_getXmm hxmm x) hx)
      readable := heq.core.readable
      writable := heq.core.writable
      roMem := fun h => heq.core.roMem (Sec.eq_pub_of_le_pub hro h)
      rwMem := fun h => heq.core.rwMem (Sec.eq_pub_of_le_pub hrw h)
      pubStack := fun off hoff => heq.core.pubStack off (hstack off hoff)
      pubRegions := fun reg hregMem => heq.core.pubRegions reg (hreg reg hregMem)
      retSlots := fun entry hentry => heq.core.retSlots entry (hret entry hentry)
    }
  · intro fl hfl
    exact heq.flagPub fl (Sec.eq_pub_of_le_pub (FlagMap.all2_get hflag fl) hfl)

/-! ## Memory Address, Load, Store, and Register Transfer Lemmas -/

theorem memAddr_eval_eq {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {addr : MemAddr} (hpub : abs.memAddrSec addr = .pub) :
    addr.eval c₁ = addr.eval c₂ := by
  unfold AbsState.memAddrSec at hpub
  have ⟨hBase, hIdx⟩ := Sec.join_eq_pub hpub
  unfold MemAddr.eval
  cases hb : addr.base <;> cases hi : addr.index <;> simp only [hb, hi] at hBase hIdx ⊢
  · rename_i idx; rw [hc.gpr idx.gpr hIdx]
  · rename_i b; rw [hc.gpr b hBase]
  · rename_i b idx; rw [hc.gpr b hBase, hc.gpr idx.gpr hIdx]

theorem memAddrStackOff_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {addr : MemAddr} {off : Word} (h : abs.memAddrStackOff addr = some off) :
    addr.eval c₁ = rsp₀ + off ∧ addr.eval c₂ = rsp₀ + off := by
  unfold AbsState.memAddrStackOff at h
  cases hb : addr.base <;> cases hi : addr.index <;> simp only [hb, hi] at h
  · cases h
  · cases h
  · rename_i b
    cases hsp : abs.spOff.getGpr b with
    | none => simp [hsp] at h
    | some baseOff =>
        rw [hsp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        obtain ⟨h₁, h₂⟩ := hc.spOff b baseOff hsp
        subst h
        simp only [MemAddr.eval, hb, hi, h₁, h₂, word_add_zero, word_add_assoc, and_self]
  · cases h

theorem memAddrConst_sound {addr : MemAddr} {c : Word} (h : AbsState.memAddrConst addr = some c)
    (core : Core) : addr.eval core = c := by
  unfold AbsState.memAddrConst at h
  cases hb : addr.base <;> cases hi : addr.index <;> simp only [hb, hi] at h
  · cases h
    simp [MemAddr.eval, hb, hi]
  · cases h
  · cases h
  · cases h

theorem bytes_eq_of_anyMemSec {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hpub : abs.anyMemSec = .pub) (a : Word) :
    c₁.memory.bytes a = c₂.memory.bytes a := by
  have ⟨hro, hrw⟩ := Sec.join_eq_pub hpub
  cases hw : c₁.memory.writable a with
  | false => exact hc.roMem hro a hw
  | true => exact hc.rwMem hrw a hw

theorem bytes_eq_of_readStackSec {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {off : Word} {len : Nat} (hpub : abs.readStackSec off len = .pub) :
    ∀ i < len, c₁.memory.bytes ((rsp₀ + off) + UInt64.ofNat i) =
               c₂.memory.bytes ((rsp₀ + off) + UInt64.ofNat i) := by
  unfold AbsState.readStackSec at hpub
  split at hpub
  · rename_i hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    intro i _
    exact bytes_eq_of_anyMemSec hc (by simp [AbsState.anyMemSec, hall.1, hall.2]) _
  · split at hpub
    · rename_i hstk
      simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem] at hstk
      intro i hi
      rw [word_add_assoc]
      exact hc.pubStack _ (hstk i hi)
    · cases hpub

theorem bytes_eq_of_readMemSec {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    {addr : MemAddr} {len : Nat}
    (hpub : abs.readMemSec addr len = .pub) :
    ∀ i < len, c₁.memory.bytes (addr.eval c₁ + UInt64.ofNat i) =
               c₂.memory.bytes (addr.eval c₁ + UInt64.ofNat i) := by
  unfold AbsState.readMemSec at hpub
  cases hstk : abs.memAddrStackOff addr with
  | some off =>
      rw [hstk] at hpub
      obtain ⟨he₁, _⟩ := memAddrStackOff_sound hc hstk
      rw [he₁]
      exact bytes_eq_of_readStackSec hc hpub
  | none =>
      rw [hstk] at hpub
      cases hconst : AbsState.memAddrConst addr with
      | some c =>
          rw [hconst] at hpub
          rw [memAddrConst_sound hconst]
          dsimp only at hpub
          unfold AbsState.readConstAddrSec at hpub
          split at hpub
          · rename_i hall
            simp only [Bool.and_eq_true, beq_iff_eq] at hall
            intro i _
            exact bytes_eq_of_anyMemSec hc (by simp [AbsState.anyMemSec, hall.1, hall.2]) _
          · split at hpub
            · rename_i hreg
              simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at hreg
              rcases hreg with ⟨r, hr, hin⟩
              intro i hi
              exact hc.pubRegions r hr _ (hin i hi)
            · cases hpub
      | none =>
          rw [hconst] at hpub
          intro i _
          exact bytes_eq_of_anyMemSec hc hpub _

theorem read128_congr {m₁ m₂ : Memory} {addr : Word}
    (h : ∀ i < 16, m₁.bytes (addr + UInt64.ofNat i) = m₂.bytes (addr + UInt64.ofNat i)) :
    m₁.read128 addr = m₂.read128 addr := by
  unfold Memory.read128 Memory.read64 Memory.read Width.bytes
  congr 1
  · exact Memory.readLittle_congr m₁ m₂ addr 8 (fun i hi => h i (by omega))
  · apply Memory.readLittle_congr m₁ m₂ (addr + 8) 8
    intro i hi
    rw [word_add_8_ofNat]
    exact h (8 + i) (by omega)

/-- Unified specification of a successful byte-range memory write (covering both
scalar `Memory.write?` of 1/2/4/8 bytes and vector `Memory.write128?` of 16 bytes). -/
structure MemWriteRel (m₁ m₂ m₁' m₂' : Memory) (addr : Word) (len : Nat) (valSec : Sec) : Prop where
  readable₁ : m₁'.readable = m₁.readable
  readable₂ : m₂'.readable = m₂.readable
  writable₁ : m₁'.writable = m₁.writable
  writable₂ : m₂'.writable = m₂.writable
  allowed : ∀ j < len, m₁.writable (addr + UInt64.ofNat j) = true
  outside : ∀ a : Word, (∀ j < len, a ≠ addr + UInt64.ofNat j) →
    m₁'.bytes a = m₁.bytes a ∧ m₂'.bytes a = m₂.bytes a
  insidePub : valSec = .pub → ∀ j < len,
    m₁'.bytes (addr + UInt64.ofNat j) = m₂'.bytes (addr + UInt64.ofNat j)
  lenLt : len < UInt64.size

private theorem rangeAllowed_mem {perm : Word → Bool} {addr : Word} {len : Nat}
    (h : Memory.rangeAllowed perm addr len = true) :
    ∀ j < len, perm (addr + UInt64.ofNat j) = true := by
  induction len with
  | zero => intro j hj; omega
  | succ n ih =>
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      intro j hj
      by_cases hjn : j = n
      · subst hjn; exact h.2
      · exact ih h.1 j (by omega)

private theorem writeLittle_readable (m : Memory) (addr val : Word) (n : Nat) :
    (m.writeLittle addr val n).readable = m.readable := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem writeLittle_writable (m : Memory) (addr val : Word) (n : Nat) :
    (m.writeLittle addr val n).writable = m.writable := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem writeLittle_inside_eq (m₁ m₂ : Memory) (addr val : Word) {n : Nat}
    (hn : n ≤ 8) :
    ∀ j < n, (m₁.writeLittle addr val n).bytes (addr + UInt64.ofNat j) =
             (m₂.writeLittle addr val n).bytes (addr + UInt64.ofNat j) := by
  intro j hj
  rw [Memory.writeLittle_bytes m₁ addr val hn hj, Memory.writeLittle_bytes m₂ addr val hn hj]

theorem width_bytes_le_8 (w : Width) : w.bytes ≤ 8 := by
  cases w <;> decide

theorem width_bytes_lt_u64 (w : Width) : w.bytes < UInt64.size := by
  cases w <;> decide

theorem write?_memWriteRel {m₁ m₂ m₁' m₂' : Memory} {w : Width} {addr v₁ v₂ : Word}
    {valSec : Sec} (hw : m₁.writable = m₂.writable)
    (h₁ : m₁.write? w addr v₁ = .ok m₁') (h₂ : m₂.write? w addr v₂ = .ok m₂')
    (hpub : valSec = .pub → v₁ = v₂) :
    MemWriteRel m₁ m₂ m₁' m₂' addr w.bytes valSec := by
  unfold Memory.write? at h₁ h₂
  split at h₁
  · rename_i hall
    rw [← hw] at h₂
    simp only [hall, ↓reduceIte, Except.ok.injEq] at h₁ h₂
    subst h₁; subst h₂
    exact {
      readable₁ := writeLittle_readable ..
      readable₂ := writeLittle_readable ..
      writable₁ := writeLittle_writable ..
      writable₂ := writeLittle_writable ..
      allowed := rangeAllowed_mem hall
      outside := fun a hout =>
        ⟨Memory.writeLittle_bytes_outside m₁ addr v₁ a w.bytes hout,
         Memory.writeLittle_bytes_outside m₂ addr v₂ a w.bytes hout⟩
      insidePub := fun hp j hj => by
        rw [hpub hp]
        exact writeLittle_inside_eq m₁ m₂ addr v₂ (width_bytes_le_8 w) j hj
      lenLt := width_bytes_lt_u64 w
    }
  · cases h₁

theorem write128?_memWriteRel {m₁ m₂ m₁' m₂' : Memory} {addr : Word} {v₁ v₂ : Vec128}
    {valSec : Sec} (hw : m₁.writable = m₂.writable)
    (h₁ : m₁.write128? addr v₁ = .ok m₁') (h₂ : m₂.write128? addr v₂ = .ok m₂')
    (hpub : valSec = .pub → v₁ = v₂) :
    MemWriteRel m₁ m₂ m₁' m₂' addr 16 valSec := by
  unfold Memory.write128? at h₁ h₂
  split at h₁
  · rename_i hall
    rw [← hw] at h₂
    simp only [hall, ↓reduceIte, Except.ok.injEq] at h₁ h₂
    subst h₁; subst h₂
    have houtside : ∀ (m : Memory) (v : Vec128) (a : Word),
        (∀ j < 16, a ≠ addr + UInt64.ofNat j) → (m.write128 addr v).bytes a = m.bytes a := by
      intro m v a hout
      unfold Memory.write128 Memory.write64 Memory.write Width.bytes
      rw [Memory.writeLittle_bytes_outside]
      · exact Memory.writeLittle_bytes_outside _ _ _ _ 8 (fun j hj => hout j (by omega))
      · intro k hk
        change k < 8 at hk
        rw [word_add_8_ofNat]
        exact hout (8 + k) (by omega)
    exact {
      readable₁ := by simp [Memory.write128]
      readable₂ := by simp [Memory.write128]
      writable₁ := by simp [Memory.write128]
      writable₂ := by simp [Memory.write128]
      allowed := rangeAllowed_mem hall
      outside := fun a hout => ⟨houtside m₁ v₁ a hout, houtside m₂ v₂ a hout⟩
      insidePub := fun hp j hj => by
        rw [hpub hp]
        by_cases hlt : j < 8
        · have hne : ∀ k < 8, addr + UInt64.ofNat j ≠ (addr + 8) + UInt64.ofNat k := by
            intro k hk heq
            rw [word_add_8_ofNat] at heq
            have hjk := word_add_left_cancel heq
            have hnat := congrArg UInt64.toNat hjk
            have hsize : UInt64.size = 2 ^ 64 := rfl
            rw [word_toNat_ofNat_lt (by omega), word_toNat_ofNat_lt (by omega)] at hnat
            omega
          simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
          rw [Memory.writeLittle_bytes_outside _ _ _ _ 8 hne,
              Memory.writeLittle_bytes_outside _ _ _ _ 8 hne]
          exact writeLittle_inside_eq m₁ m₂ addr v₂.lo (by omega) j hlt
        · have hj' : j - 8 < 8 := by omega
          have haddr : addr + UInt64.ofNat j = (addr + 8) + UInt64.ofNat (j - 8) := by
            rw [word_add_8_ofNat]
            have hjeq : 8 + (j - 8) = j := by omega
            rw [hjeq]
          rw [haddr]
          simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
          exact writeLittle_inside_eq _ _ (addr + 8) v₂.hi (by omega) (j - 8) hj'
      lenLt := by decide
    }
  · cases h₁

theorem memWriteRel_preserves_ro {m₁ m₂ m₁' m₂' : Memory} {addr : Word} {len : Nat}
    {valSec : Sec} (hrel : MemWriteRel m₁ m₂ m₁' m₂' addr len valSec)
    {a : Word} (hro : m₁.writable a = false) :
    m₁'.bytes a = m₁.bytes a ∧ m₂'.bytes a = m₂.bytes a := by
  apply hrel.outside
  intro j hj heq
  subst heq
  have htrue := hrel.allowed j hj
  rw [hro] at htrue
  cases htrue

theorem memWriteRel_bytes_eq_of_pub {m₁ m₂ m₁' m₂' : Memory} {addr : Word} {len : Nat}
    (hrel : MemWriteRel m₁ m₂ m₁' m₂' addr len .pub)
    {a : Word} (hbefore : m₁.bytes a = m₂.bytes a) :
    m₁'.bytes a = m₂'.bytes a := by
  cases hin : inByteRange addr len a with
  | true =>
      simp only [inByteRange, decide_eq_true_eq] at hin
      have haddr : a = addr + UInt64.ofNat (a - addr).toNat := by
        rw [word_ofNat_toNat, word_add_sub_cancel_right]
      rw [haddr]
      exact hrel.insidePub rfl _ hin
  | false =>
      obtain ⟨h1, h2⟩ := hrel.outside a (fun j hj => not_inByteRange_direct_ne hin hj hrel.lenLt)
      rw [h1, h2, hbefore]

theorem writeStackMem_of_memWriteRel {abs : AbsState} {textBase returnRip rsp₀ off : Word}
    {len : Nat} {valSec : Sec} {c₁ c₂ : Core} {m₁' m₂' : Memory}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hrel : MemWriteRel c₁.memory c₂.memory m₁' m₂' (rsp₀ + off) len valSec) :
    CoreLowEquiv (abs.writeStackMem off len valSec) textBase returnRip rsp₀
      { c₁ with memory := m₁' } { c₂ with memory := m₂' } := by
  refine {
    gpr := hc.gpr
    spOff := hc.spOff
    bufOff := hc.bufOff
    xmm := hc.xmm
    readable := by rw [hrel.readable₁, hrel.readable₂, hc.readable]
    writable := by rw [hrel.writable₁, hrel.writable₂, hc.writable]
    roMem := fun hro a hwa => by
      rw [hrel.writable₁] at hwa
      obtain ⟨h1, h2⟩ := memWriteRel_preserves_ro hrel hwa
      rw [h1, h2]
      exact hc.roMem hro a hwa
    rwMem := fun hrw a hwa => by
      simp only [AbsState.writeStackMem] at hrw
      obtain ⟨hrw0, hvp⟩ := Sec.join_eq_pub hrw
      subst hvp
      rw [hrel.writable₁] at hwa
      exact memWriteRel_bytes_eq_of_pub hrel (hc.rwMem hrw0 a hwa)
    pubStack := by
      simp only [AbsState.writeStackMem]
      cases valSec with
      | pub =>
          apply foldl_insertDedup_mem
          · intro w hw
            exact memWriteRel_bytes_eq_of_pub hrel (hc.pubStack w hw)
          · intro w hw
            rcases mem_byteOffsets hw with ⟨i, hi, rfl⟩
            rw [← word_add_assoc]
            exact hrel.insidePub rfl i hi
      | secret =>
          intro w hw
          simp only [List.mem_filter, Bool.not_eq_true'] at hw
          obtain ⟨hmem, hout⟩ := hw
          obtain ⟨h1, h2⟩ := hrel.outside (rsp₀ + w) (fun j hj => not_inByteRange_ne hout hj hrel.lenLt)
          rw [h1, h2]
          exact hc.pubStack w hmem
    pubRegions := by
      simp only [AbsState.writeStackMem]
      cases valSec with
      | pub =>
          intro reg hreg a ha
          exact memWriteRel_bytes_eq_of_pub hrel (hc.pubRegions reg hreg a ha)
      | secret =>
          intro reg hreg
          cases hreg
    retSlots := by
      intro entry hentry
      simp only [AbsState.writeStackMem, List.mem_filter] at hentry
      obtain ⟨hmem, hdisj⟩ := hentry
      obtain ⟨hr₁, hr₂⟩ := hc.retSlots entry hmem
      have hbytes₁ : ∀ i < 8, m₁'.bytes ((rsp₀ + entry.1) + UInt64.ofNat i) =
          c₁.memory.bytes ((rsp₀ + entry.1) + UInt64.ofNat i) := fun i hi =>
        (hrel.outside _ (fun j hj => rangesDisjoint_ne hdisj hi hj hrel.lenLt)).1
      have hbytes₂ : ∀ i < 8, m₂'.bytes ((rsp₀ + entry.1) + UInt64.ofNat i) =
          c₂.memory.bytes ((rsp₀ + entry.1) + UInt64.ofNat i) := fun i hi =>
        (hrel.outside _ (fun j hj => rangesDisjoint_ne hdisj hi hj hrel.lenLt)).2
      exact ⟨by rw [Memory.read64, Memory.read, Width.bytes,
                    Memory.readLittle_congr m₁' c₁.memory _ 8 hbytes₁]; exact hr₁,
             by rw [Memory.read64, Memory.read, Width.bytes,
                    Memory.readLittle_congr m₂' c₂.memory _ 8 hbytes₂]; exact hr₂⟩
  }

theorem memAddrInDisjointBuf_disjoint {before : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ : Core} {addr : MemAddr} {len : Nat}
    (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    (hbuf : before.memAddrInDisjointBuf addr len = true) :
    ∀ k < len, ∀ j < before.stackReserve + 8,
      addr.eval bc₁ + UInt64.ofNat k ≠
        (rsp₀ - UInt64.ofNat before.stackReserve) + UInt64.ofNat j := by
  unfold AbsState.memAddrInDisjointBuf at hbuf
  cases hb : addr.base with
  | none => simp [hb] at hbuf
  | some baseReg =>
      cases hi : addr.index with
      | some _ => simp [hb, hi] at hbuf
      | none =>
          simp only [hb, hi] at hbuf
          cases hget : before.bufOff.getGpr baseReg with
          | none => simp [hget] at hbuf
          | some p =>
              rcases p with ⟨off, sz⟩
              rw [hget] at hbuf
              simp only [decide_eq_true_eq] at hbuf
              obtain ⟨b, hb₁, _, hsz, hdisj⟩ := hbc.bufOff baseReg off sz hget
              intro k hk j hj
              have heval : addr.eval bc₁ = b + (off + signExtend32 addr.displacement) := by
                simp only [MemAddr.eval, hb, hi, hb₁, word_add_zero, word_add_assoc]
              rw [heval, word_add_assoc]
              have hsum : (off + signExtend32 addr.displacement) + UInt64.ofNat k =
                  UInt64.ofNat ((off + signExtend32 addr.displacement).toNat + k) := by
                rw [word_ofNat_add, word_ofNat_toNat]
              rw [hsum]
              exact hdisj _ (by omega) j hj

theorem writeDisjointBufMem_of_memWriteRel {abs : AbsState} {textBase returnRip rsp₀ addr : Word}
    {len : Nat} {valSec : Sec} {c₁ c₂ : Core} {m₁' m₂' : Memory}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hrel : MemWriteRel c₁.memory c₂.memory m₁' m₂' addr len valSec)
    (hdisj : ∀ k < len, ∀ j < abs.stackReserve + 8,
      addr + UInt64.ofNat k ≠ (rsp₀ - UInt64.ofNat abs.stackReserve) + UInt64.ofNat j) :
    CoreLowEquiv (abs.writeDisjointBufMem valSec) textBase returnRip rsp₀
      { c₁ with memory := m₁' } { c₂ with memory := m₂' } := by
  have houtsideRes : ∀ (w : Word), inStackReserve abs.stackReserve w = true →
      m₁'.bytes (rsp₀ + w) = c₁.memory.bytes (rsp₀ + w) ∧
      m₂'.bytes (rsp₀ + w) = c₂.memory.bytes (rsp₀ + w) := by
    intro w hw
    obtain ⟨j, hj, heq⟩ := inStackReserve_eq hw
    apply hrel.outside
    intro k hk hcontra
    rw [heq] at hcontra
    exact hdisj k hk j hj hcontra.symm
  have hkeptRet : ∀ entry ∈ abs.retSlots.filter (fun e => slotInStackReserve abs.stackReserve e.1),
      m₁'.read64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2 ∧
      m₂'.read64 (rsp₀ + entry.1) = targetRip textBase returnRip entry.2 := by
    intro entry hentry
    simp only [List.mem_filter, slotInStackReserve, List.all_eq_true, List.mem_range] at hentry
    obtain ⟨hmem, hslot⟩ := hentry
    obtain ⟨hr₁, hr₂⟩ := hc.retSlots entry hmem
    have hbytes₁ : ∀ k < 8, m₁'.bytes ((rsp₀ + entry.1) + UInt64.ofNat k) =
        c₁.memory.bytes ((rsp₀ + entry.1) + UInt64.ofNat k) := by
      intro k hk
      rw [word_add_assoc]
      exact (houtsideRes (entry.1 + UInt64.ofNat k) (hslot k hk)).1
    have hbytes₂ : ∀ k < 8, m₂'.bytes ((rsp₀ + entry.1) + UInt64.ofNat k) =
        c₂.memory.bytes ((rsp₀ + entry.1) + UInt64.ofNat k) := by
      intro k hk
      rw [word_add_assoc]
      exact (houtsideRes (entry.1 + UInt64.ofNat k) (hslot k hk)).2
    exact ⟨by rw [Memory.read64, Memory.read, Width.bytes,
                  Memory.readLittle_congr m₁' c₁.memory _ 8 hbytes₁]; exact hr₁,
           by rw [Memory.read64, Memory.read, Width.bytes,
                  Memory.readLittle_congr m₂' c₂.memory _ 8 hbytes₂]; exact hr₂⟩
  cases valSec with
  | pub =>
      exact {
        gpr := hc.gpr
        spOff := hc.spOff
        bufOff := hc.bufOff
        xmm := hc.xmm
        readable := by rw [hrel.readable₁, hrel.readable₂, hc.readable]
        writable := by rw [hrel.writable₁, hrel.writable₂, hc.writable]
        roMem := fun hro a hwa => by
          rw [hrel.writable₁] at hwa
          exact memWriteRel_bytes_eq_of_pub hrel (hc.roMem hro a hwa)
        rwMem := fun hrw a hwa => by
          rw [hrel.writable₁] at hwa
          exact memWriteRel_bytes_eq_of_pub hrel (hc.rwMem hrw a hwa)
        pubStack := fun off hoff =>
          memWriteRel_bytes_eq_of_pub hrel (hc.pubStack off hoff)
        pubRegions := fun reg hreg a ha =>
          memWriteRel_bytes_eq_of_pub hrel (hc.pubRegions reg hreg a ha)
        retSlots := hkeptRet
      }
  | secret =>
      exact {
        gpr := hc.gpr
        spOff := hc.spOff
        bufOff := hc.bufOff
        xmm := hc.xmm
        readable := by rw [hrel.readable₁, hrel.readable₂, hc.readable]
        writable := by rw [hrel.writable₁, hrel.writable₂, hc.writable]
        roMem := fun hro a hwa => by
          rw [hrel.writable₁] at hwa
          obtain ⟨h1, h2⟩ := memWriteRel_preserves_ro hrel hwa
          rw [h1, h2]
          exact hc.roMem hro a hwa
        rwMem := fun hrw => by simp [AbsState.writeDisjointBufMem] at hrw
        pubStack := by
          intro off hoff
          simp only [AbsState.writeDisjointBufMem, List.mem_filter] at hoff
          obtain ⟨hmem, hres⟩ := hoff
          obtain ⟨h1, h2⟩ := houtsideRes off hres
          rw [h1, h2]
          exact hc.pubStack off hmem
        pubRegions := fun reg hreg => by simp [AbsState.writeDisjointBufMem] at hreg
        retSlots := hkeptRet
      }

theorem writeGeneralMem_of_memWriteRel {abs : AbsState} {textBase returnRip rsp₀ addr : Word}
    {len : Nat} {valSec : Sec} {c₁ c₂ : Core} {m₁' m₂' : Memory}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hrel : MemWriteRel c₁.memory c₂.memory m₁' m₂' addr len valSec) :
    CoreLowEquiv (abs.writeGeneralMem valSec) textBase returnRip rsp₀
      { c₁ with memory := m₁' } { c₂ with memory := m₂' } := by
  cases valSec with
  | pub =>
      exact {
        gpr := hc.gpr
        spOff := hc.spOff
        bufOff := hc.bufOff
        xmm := hc.xmm
        readable := by rw [hrel.readable₁, hrel.readable₂, hc.readable]
        writable := by rw [hrel.writable₁, hrel.writable₂, hc.writable]
        roMem := fun hro a hwa => by
          rw [hrel.writable₁] at hwa
          exact memWriteRel_bytes_eq_of_pub hrel (hc.roMem hro a hwa)
        rwMem := fun hrw a hwa => by
          rw [hrel.writable₁] at hwa
          exact memWriteRel_bytes_eq_of_pub hrel (hc.rwMem hrw a hwa)
        pubStack := fun off hoff =>
          memWriteRel_bytes_eq_of_pub hrel (hc.pubStack off hoff)
        pubRegions := fun reg hreg a ha =>
          memWriteRel_bytes_eq_of_pub hrel (hc.pubRegions reg hreg a ha)
        retSlots := fun _ h => by cases h
      }
  | secret =>
      exact {
        gpr := hc.gpr
        spOff := hc.spOff
        bufOff := hc.bufOff
        xmm := hc.xmm
        readable := by rw [hrel.readable₁, hrel.readable₂, hc.readable]
        writable := by rw [hrel.writable₁, hrel.writable₂, hc.writable]
        roMem := fun hro a hwa => by
          rw [hrel.writable₁] at hwa
          obtain ⟨h1, h2⟩ := memWriteRel_preserves_ro hrel hwa
          rw [h1, h2]
          exact hc.roMem hro a hwa
        rwMem := fun hrw => by simp [AbsState.writeGeneralMem] at hrw
        pubStack := fun _ h => by cases h
        pubRegions := fun _ h => by cases h
        retSlots := fun _ h => by cases h
      }

theorem writeGpr_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (w : Width) (r : GPR) {valSec : Sec} {v₁ v₂ : Word}
    (hpub : valSec = .pub → v₁ = v₂) :
    CoreLowEquiv (abs.writeGpr w r valSec) textBase returnRip rsp₀
      (c₁.writeReg w r v₁) (c₂.writeReg w r v₂) := by
  have hreadNe : ∀ (c : Core) (r' : GPR) (v : Word), r' ≠ r → (c.writeReg w r v).readReg r' = c.readReg r' := by
    intro c r' v hne
    cases w <;> simp [Core.writeReg, Core.setReg, Core.readReg, Registers.set, hne]
  have hmem : ∀ (c : Core) (v : Word), (c.writeReg w r v).memory = c.memory := by
    intro c v; cases w <;> rfl
  have hxmm : ∀ (c : Core) (v : Word) (x : XMM), (c.writeReg w r v).readXmm x = c.readXmm x := by
    intro c v x; cases w <;> rfl
  exact {
    gpr := fun r' hr' => by
      by_cases heq : r' = r
      · subst heq
        simp only [AbsState.writeGpr, RegMap.getGpr_setGpr_same] at hr'
        cases w with
        | w64 =>
            simp only [Core.writeReg, Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
            exact hpub hr'
        | w32 =>
            simp only [Core.writeReg, Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
            rw [hpub hr']
        | w16 =>
            obtain ⟨hold, hnew⟩ := Sec.join_eq_pub hr'
            have hreg : c₁.readReg r' = c₂.readReg r' := hc.gpr r' hold
            have hval : v₁ = v₂ := hpub hnew
            simp only [Core.writeReg, Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
            simp only [Core.readReg] at hreg
            rw [hreg, hval]
        | w8 =>
            obtain ⟨hold, hnew⟩ := Sec.join_eq_pub hr'
            have hreg : c₁.readReg r' = c₂.readReg r' := hc.gpr r' hold
            have hval : v₁ = v₂ := hpub hnew
            simp only [Core.writeReg, Core.setReg, Core.readReg, Registers.set, beq_self_eq_true, ↓reduceIte]
            simp only [Core.readReg] at hreg
            rw [hreg, hval]
      · simp only [AbsState.writeGpr] at hr'
        rw [RegMap.getGpr_setGpr_ne _ _ heq] at hr'
        rw [hreadNe c₁ r' v₁ heq, hreadNe c₂ r' v₂ heq]
        exact hc.gpr r' hr'
    spOff := fun r' off hoff => by
      by_cases heq : r' = r
      · subst heq
        simp [AbsState.writeGpr] at hoff
      · simp only [AbsState.writeGpr] at hoff
        rw [RegMap.getGpr_setGpr_ne _ _ heq] at hoff
        rw [hreadNe c₁ r' v₁ heq, hreadNe c₂ r' v₂ heq]
        exact hc.spOff r' off hoff
    bufOff := fun r' off sz hbo => by
      by_cases heq : r' = r
      · subst heq
        simp [AbsState.writeGpr] at hbo
      · simp only [AbsState.writeGpr] at hbo
        rw [RegMap.getGpr_setGpr_ne _ _ heq] at hbo
        rw [hreadNe c₁ r' v₁ heq, hreadNe c₂ r' v₂ heq]
        exact hc.bufOff r' off sz hbo
    xmm := fun x hx => by
      rw [hxmm, hxmm]
      exact hc.xmm x hx
    readable := by rw [hmem, hmem]; exact hc.readable
    writable := by rw [hmem, hmem]; exact hc.writable
    roMem := by rw [hmem, hmem]; exact hc.roMem
    rwMem := by rw [hmem, hmem]; exact hc.rwMem
    pubStack := by rw [hmem, hmem]; exact hc.pubStack
    pubRegions := by rw [hmem, hmem]; exact hc.pubRegions
    retSlots := by rw [hmem, hmem]; exact hc.retSlots
  }

theorem writeXmm_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (x : XMM) {valSec : Sec} {v₁ v₂ : Vec128}
    (hpub : valSec = .pub → v₁ = v₂) :
    CoreLowEquiv (abs.writeXmm x valSec) textBase returnRip rsp₀
      (c₁.setXmm x v₁) (c₂.setXmm x v₂) := {
  gpr := hc.gpr
  spOff := hc.spOff
  bufOff := hc.bufOff
  xmm := fun x' hx' => by
    by_cases heq : x' = x
    · subst heq
      simp only [AbsState.writeXmm, RegMap.getXmm_setXmm_same] at hx'
      simp only [Core.setXmm, Core.readXmm, XMMRegisters.set, beq_self_eq_true, ↓reduceIte]
      exact hpub hx'
    · simp only [AbsState.writeXmm] at hx'
      rw [RegMap.getXmm_setXmm_ne _ _ heq] at hx'
      simp only [Core.setXmm, Core.readXmm, XMMRegisters.set, beq_iff_eq, heq, ↓reduceIte]
      exact hc.xmm x' hx'
  readable := hc.readable
  writable := hc.writable
  roMem := hc.roMem
  rwMem := hc.rwMem
  pubStack := hc.pubStack
  pubRegions := hc.pubRegions
  retSlots := hc.retSlots
}

/-! ## Slot & Implicit Read/Write Lemmas -/

theorem slotReads_eq {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg),
      checkSlotAddresses abs slots args = none →
      slotReads c₁ slots args = slotReads c₂ slots args
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | slot :: slots, arg :: args, hchk => by
      unfold checkSlotAddresses at hchk
      unfold slotReads
      cases hr : slot.role with
      | read =>
          cases arg with
          | mem addr =>
              simp only [hr] at hchk ⊢
              split at hchk
              · rename_i hpub
                rw [Arg.accessBytes, Arg.accessBytes, memAddr_eval_eq hc (beq_iff_eq.mp hpub),
                    slotReads_eq hc slots args hchk]
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, Arg.accessBytes, List.nil_append] at hchk ⊢
              exact slotReads_eq hc slots args hchk
      | write =>
          cases arg with
          | mem addr =>
              simp only [hr, List.nil_append] at hchk ⊢
              split at hchk
              · exact slotReads_eq hc slots args hchk
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, List.nil_append] at hchk ⊢
              exact slotReads_eq hc slots args hchk
      | readWrite =>
          cases arg with
          | mem addr =>
              simp only [hr] at hchk ⊢
              split at hchk
              · rename_i hpub
                rw [Arg.accessBytes, Arg.accessBytes, memAddr_eval_eq hc (beq_iff_eq.mp hpub),
                    slotReads_eq hc slots args hchk]
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, Arg.accessBytes, List.nil_append] at hchk ⊢
              exact slotReads_eq hc slots args hchk
      | address =>
          simp only [hr, List.nil_append] at hchk ⊢
          exact slotReads_eq hc slots args (by cases arg <;> exact hchk)

theorem slotWrites_eq {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg),
      checkSlotAddresses abs slots args = none →
      slotWrites c₁ slots args = slotWrites c₂ slots args
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | slot :: slots, arg :: args, hchk => by
      unfold checkSlotAddresses at hchk
      unfold slotWrites
      cases hr : slot.role with
      | read =>
          cases arg with
          | mem addr =>
              simp only [hr, List.nil_append] at hchk ⊢
              split at hchk
              · exact slotWrites_eq hc slots args hchk
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, List.nil_append] at hchk ⊢
              exact slotWrites_eq hc slots args hchk
      | write =>
          cases arg with
          | mem addr =>
              simp only [hr] at hchk ⊢
              split at hchk
              · rename_i hpub
                rw [Arg.accessBytes, Arg.accessBytes, memAddr_eval_eq hc (beq_iff_eq.mp hpub),
                    slotWrites_eq hc slots args hchk]
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, Arg.accessBytes, List.nil_append] at hchk ⊢
              exact slotWrites_eq hc slots args hchk
      | readWrite =>
          cases arg with
          | mem addr =>
              simp only [hr] at hchk ⊢
              split at hchk
              · rename_i hpub
                rw [Arg.accessBytes, Arg.accessBytes, memAddr_eval_eq hc (beq_iff_eq.mp hpub),
                    slotWrites_eq hc slots args hchk]
              · cases hchk
          | reg _ | xmm _ | imm _ =>
              simp only [hr, Arg.accessBytes, List.nil_append] at hchk ⊢
              exact slotWrites_eq hc slots args hchk
      | address =>
          simp only [hr, List.nil_append] at hchk ⊢
          exact slotWrites_eq hc slots args (by cases arg <;> exact hchk)

/-- Predicate asserting that a memory operand's effective address is public. -/
def ArgAddrPub (abs : AbsState) : Arg → Prop
  | .mem addr => abs.memAddrSec addr = .pub
  | _ => True

/-- Pairwise relational agreement of `Except MemoryFault α`: either both fail with
the exact same `MemoryFault`, or both succeed and agree whenever `sec = .pub`. -/
def ExceptMemRel {α : Type} (sec : Sec) : Except MemoryFault α → Except MemoryFault α → Prop
  | .error f₁, .error f₂ => f₁ = f₂
  | .ok v₁, .ok v₂ => sec = .pub → v₁ = v₂
  | _, _ => False

private def argReadSec (abs : AbsState) (slot : Slot) : Arg → Sec
  | .reg r => abs.gpr.getGpr r
  | .xmm x => abs.xmm.getXmm x
  | .mem addr => abs.readMemSec addr slot.bytes
  | .imm _ => .pub

private theorem argLoad_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (slot : Slot) (arg : Arg) (haddr : ArgAddrPub abs arg) :
    ExceptMemRel (argReadSec abs slot arg) (arg.load c₁ slot.width) (arg.load c₂ slot.width) := by
  cases arg with
  | reg r => intro hp; exact hc.gpr r hp
  | xmm _ => intro _; rfl
  | imm _ => intro _; rfl
  | mem addr =>
      have haddrEq := memAddr_eval_eq hc haddr
      simp only [Arg.load, Memory.read?, haddrEq, hc.readable]
      split
      · intro hpub
        rw [Memory.read, Memory.read]
        apply Memory.readLittle_congr
        intro i hi
        have hbytes := bytes_eq_of_readMemSec hc hpub i
        have hle : slot.width.bytes ≤ slot.bytes := by
          unfold Slot.bytes; split
          · exact Nat.le_trans (width_bytes_le_8 slot.width) (by decide)
          · exact Nat.le_refl _
        rw [← haddrEq]
        exact hbytes (Nat.lt_of_lt_of_le hi hle)
      · rfl

private theorem argLoadVec_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (slot : Slot) (arg : Arg) (haddr : ArgAddrPub abs arg) :
    ExceptMemRel (argReadSec abs slot arg) (arg.loadVec c₁ slot) (arg.loadVec c₂ slot) := by
  cases arg with
  | reg r => intro hp; simp only [hc.gpr r hp]
  | xmm x => intro hp; simp only [hc.xmm x hp]
  | imm _ => intro _; rfl
  | mem addr =>
      have haddrEq := memAddr_eval_eq hc haddr
      simp only [Arg.loadVec, haddrEq]
      cases hv : slot.vec with
      | true =>
          simp only [↓reduceIte, Memory.read128?, hc.readable]
          cases hallow : Memory.rangeAllowed c₂.memory.readable (addr.eval c₂) 16 with
          | true =>
              simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, ExceptMemRel]
              intro hpub
              congr 1
              apply read128_congr
              intro i hi
              have hbytes := bytes_eq_of_readMemSec hc hpub i
              simp only [Slot.bytes, hv, ↓reduceIte] at hbytes
              rw [← haddrEq]
              exact hbytes hi
          | false =>
              simp [Functor.map, Except.map, ExceptMemRel]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Memory.read?, hc.readable]
          cases hallow : Memory.rangeAllowed c₂.memory.readable (addr.eval c₂) slot.width.bytes with
          | true =>
              simp only [↓reduceIte, bind, Except.bind, pure, Except.pure, ExceptMemRel]
              intro hpub
              congr 1
              rw [Memory.read, Memory.read]
              apply Memory.readLittle_congr
              intro i hi
              have hbytes := bytes_eq_of_readMemSec hc hpub i
              simp only [Slot.bytes, hv, Bool.false_eq_true, ↓reduceIte] at hbytes
              rw [← haddrEq]
              exact hbytes hi
          | false =>
              simp [Functor.map, Except.map, ExceptMemRel]

private theorem checkSlotAddresses_cons {abs : AbsState} {slot : Slot} {slots : List Slot}
    {arg : Arg} {args : List Arg}
    (hchk : checkSlotAddresses abs (slot :: slots) (arg :: args) = none) :
    ((slot.role = .read ∨ slot.role = .write ∨ slot.role = .readWrite) → ArgAddrPub abs arg) ∧
    checkSlotAddresses abs slots args = none := by
  unfold checkSlotAddresses at hchk
  cases hr : slot.role with
  | address =>
      cases arg <;> simp only [hr] at hchk <;>
        exact ⟨fun h => (by rcases h with h | h | h <;> cases h), hchk⟩
  | read | write | readWrite =>
      cases arg with
      | reg _ | xmm _ | imm _ =>
          simp only [hr] at hchk
          exact ⟨fun _ => trivial, hchk⟩
      | mem addr =>
          simp only [hr] at hchk
          split at hchk
          · rename_i hp; exact ⟨fun _ => beq_iff_eq.mp hp, hchk⟩
          · cases hchk

theorem readSlots_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg),
      checkSlotAddresses abs slots args = none →
      ExceptMemRel (readSlotsSec abs slots args) (readSlots c₁ slots args) (readSlots c₂ slots args)
  | [], _, _ => by intro _; rfl
  | _ :: _, [], _ => by intro _; rfl
  | slot :: slots, arg :: args, hchk => by
      obtain ⟨haddrFn, hchk'⟩ := checkSlotAddresses_cons hchk
      have ih := readSlots_sound hc slots args hchk'
      unfold readSlots readSlotsSec
      cases hr : slot.role with
      | read =>
          have hl := argLoad_sound hc slot arg (haddrFn (Or.inl hr))
          simp only [bind, Except.bind, pure, Except.pure]
          cases ha1 : arg.load c₁ slot.width <;> cases ha2 : arg.load c₂ slot.width <;>
            simp only [ha1, ha2, ExceptMemRel] at hl ⊢
          · exact hl
          · cases hr1 : readSlots c₁ slots args <;> cases hr2 : readSlots c₂ slots args <;>
              simp only [hr1, hr2, ExceptMemRel] at ih ⊢
            · exact ih
            · intro hpub
              obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
              rw [hl hhead, ih htail]
      | write =>
          simpa only [Sec.join_pub_left] using ih
      | readWrite =>
          have hl := argLoad_sound hc slot arg (haddrFn (Or.inr (Or.inr hr)))
          simp only [bind, Except.bind, pure, Except.pure]
          cases ha1 : arg.load c₁ slot.width <;> cases ha2 : arg.load c₂ slot.width <;>
            simp only [ha1, ha2, ExceptMemRel] at hl ⊢
          · exact hl
          · cases hr1 : readSlots c₁ slots args <;> cases hr2 : readSlots c₂ slots args <;>
              simp only [hr1, hr2, ExceptMemRel] at ih ⊢
            · exact ih
            · intro hpub
              obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
              rw [hl hhead, ih htail]
      | address =>
          simp only [bind, Except.bind, pure, Except.pure]
          cases hr1 : readSlots c₁ slots args <;> cases hr2 : readSlots c₂ slots args <;>
            simp only [hr1, hr2, ExceptMemRel] at ih ⊢
          · exact ih
          · intro hpub
            obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
            rw [ih htail]
            congr 1
            cases arg with
            | mem addr => exact memAddr_eval_eq hc hhead
            | reg r => exact hc.gpr r hhead
            | xmm _ => rfl
            | imm _ => rfl

theorem readVecSlots_sound {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg),
      checkSlotAddresses abs slots args = none →
      ExceptMemRel (readSlotsSec abs slots args) (readVecSlots c₁ slots args) (readVecSlots c₂ slots args)
  | [], _, _ => by intro _; rfl
  | _ :: _, [], _ => by intro _; rfl
  | slot :: slots, arg :: args, hchk => by
      obtain ⟨haddrFn, hchk'⟩ := checkSlotAddresses_cons hchk
      have ih := readVecSlots_sound hc slots args hchk'
      unfold readVecSlots readSlotsSec
      cases hr : slot.role with
      | read =>
          have hl := argLoadVec_sound hc slot arg (haddrFn (Or.inl hr))
          simp only [bind, Except.bind, pure, Except.pure]
          cases ha1 : arg.loadVec c₁ slot <;> cases ha2 : arg.loadVec c₂ slot <;>
            simp only [ha1, ha2, ExceptMemRel] at hl ⊢
          · exact hl
          · cases hr1 : readVecSlots c₁ slots args <;> cases hr2 : readVecSlots c₂ slots args <;>
              simp only [hr1, hr2, ExceptMemRel] at ih ⊢
            · exact ih
            · intro hpub
              obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
              rw [hl hhead, ih htail]
      | write =>
          simpa only [Sec.join_pub_left] using ih
      | readWrite =>
          have hl := argLoadVec_sound hc slot arg (haddrFn (Or.inr (Or.inr hr)))
          simp only [bind, Except.bind, pure, Except.pure]
          cases ha1 : arg.loadVec c₁ slot <;> cases ha2 : arg.loadVec c₂ slot <;>
            simp only [ha1, ha2, ExceptMemRel] at hl ⊢
          · exact hl
          · cases hr1 : readVecSlots c₁ slots args <;> cases hr2 : readVecSlots c₂ slots args <;>
              simp only [hr1, hr2, ExceptMemRel] at ih ⊢
            · exact ih
            · intro hpub
              obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
              rw [hl hhead, ih htail]
      | address =>
          simp only [bind, Except.bind, pure, Except.pure]
          cases hr1 : readVecSlots c₁ slots args <;> cases hr2 : readVecSlots c₂ slots args <;>
            simp only [hr1, hr2, ExceptMemRel] at ih ⊢
          · exact ih
          · intro hpub
            obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
            rw [ih htail]
            congr 2
            cases arg with
            | mem addr => exact memAddr_eval_eq hc hhead
            | reg r => exact hc.gpr r hhead
            | xmm _ => rfl
            | imm _ => rfl

theorem readImplicits_eq {abs : AbsState} {textBase returnRip rsp₀ : Word} {c₁ c₂ : Core}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂) :
    ∀ (imps : List Implicit), readImplicitsSec abs imps = .pub →
      readImplicits c₁ imps = readImplicits c₂ imps
  | [], _ => rfl
  | imp :: imps, hpub => by
      simp only [readImplicitsSec] at hpub
      obtain ⟨hhead, htail⟩ := Sec.join_eq_pub hpub
      unfold readImplicits
      simp only [List.filterMap_cons]
      cases hreads : imp.role.reads with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact readImplicits_eq hc imps htail
      | true =>
          simp only [hreads, ↓reduceIte] at hhead
          simp only [↓reduceIte, hc.gpr imp.reg hhead]
          congr 1
          exact readImplicits_eq hc imps htail

/-- Relational agreement of `Except MemoryFault Core` against a post abstract state. -/
def ExceptCoreRel (abs : AbsState) (textBase returnRip rsp₀ : Word) :
    Except MemoryFault Core → Except MemoryFault Core → Prop
  | .error f₁, .error f₂ => f₁ = f₂
  | .ok c₁, .ok c₂ => CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂
  | _, _ => False

theorem writeMem_sound {before abs : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ c₁ c₂ : Core} {addr : MemAddr} {len : Nat} {valSec : Sec}
    {m₁' m₂' : Memory}
    (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hrel : MemWriteRel c₁.memory c₂.memory m₁' m₂' (addr.eval bc₁) len valSec) :
    CoreLowEquiv (before.writeMem abs addr len valSec) textBase returnRip rsp₀
      { c₁ with memory := m₁' } { c₂ with memory := m₂' } := by
  unfold AbsState.writeMem
  cases hstk : before.memAddrStackOff addr with
  | some off =>
      obtain ⟨he₁, _⟩ := memAddrStackOff_sound hbc hstk
      rw [he₁] at hrel
      exact writeStackMem_of_memWriteRel hc hrel
  | none =>
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hbuf, hres⟩ := hcond
        have hdisj := memAddrInDisjointBuf_disjoint hbc hbuf
        rw [hres] at hdisj
        exact writeDisjointBufMem_of_memWriteRel hc hrel hdisj
      · exact writeGeneralMem_of_memWriteRel hc hrel

private def writeScalarArgAbs (before abs : AbsState) (slot : Slot) (outSec : Sec) : Arg → AbsState
  | .reg r => abs.writeGpr slot.width r outSec
  | .mem addr => before.writeMem abs addr slot.width.bytes outSec
  | .xmm _ | .imm _ => abs

theorem argStore_sound {before abs : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ c₁ c₂ : Core} {slot : Slot} {arg : Arg} {outSec : Sec} {v₁ v₂ : Word}
    (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (haddr : ArgAddrPub before arg)
    (hv : outSec = .pub → v₁ = v₂) :
    ExceptCoreRel (writeScalarArgAbs before abs slot outSec arg)
      textBase returnRip rsp₀
      (arg.store bc₁ slot.width v₁ c₁) (arg.store bc₂ slot.width v₂ c₂) := by
  cases arg with
  | reg r => exact writeGpr_sound hc slot.width r hv
  | xmm _ => exact hc
  | imm _ => exact hc
  | mem addr =>
      have haddrEq := memAddr_eval_eq hbc haddr
      simp only [Arg.store, writeScalarArgAbs, bind, Except.bind, pure, Except.pure]
      cases hw₁ : c₁.memory.write? slot.width (addr.eval bc₁) v₁ with
      | error f₁ =>
          cases hw₂ : c₂.memory.write? slot.width (addr.eval bc₂) v₂ with
          | error f₂ =>
              unfold Memory.write? at hw₁ hw₂
              rw [← haddrEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all [ExceptCoreRel]
          | ok m₂' =>
              unfold Memory.write? at hw₁ hw₂
              rw [← haddrEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all
      | ok m₁' =>
          cases hw₂ : c₂.memory.write? slot.width (addr.eval bc₂) v₂ with
          | error f₂ =>
              unfold Memory.write? at hw₁ hw₂
              rw [← haddrEq, ← hc.writable] at hw₂
              split at hw₁ <;> simp_all
          | ok m₂' =>
              rw [← haddrEq] at hw₂
              exact writeMem_sound hbc hc (write?_memWriteRel hc.writable hw₁ hw₂ hv)

theorem writeSlots_sound {before : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ : Core} (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    {outSec : Sec} :
    ∀ (abs : AbsState) (c₁ c₂ : Core) (slots : List Slot) (args : List Arg) (res₁ res₂ : List Word),
      CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂ →
      checkSlotAddresses before slots args = none →
      (outSec = .pub → res₁ = res₂) →
      ExceptCoreRel (writeScalarSlotsAbs before outSec abs slots args) textBase returnRip rsp₀
        (writeSlots bc₁ c₁ slots args res₁) (writeSlots bc₂ c₂ slots args res₂)
  | abs, c₁, c₂, [], _, _, _, hc, _, _ => hc
  | abs, c₁, c₂, _ :: _, [], _, _, hc, _, _ => hc
  | abs, c₁, c₂, slot :: slots, arg :: args, res₁, res₂, hc, hchk, hres => by
      obtain ⟨haddrFn, hchk'⟩ := checkSlotAddresses_cons hchk
      unfold writeSlots writeScalarSlotsAbs
      have hhead : outSec = .pub → res₁.headD 0 = res₂.headD 0 := fun hp => by rw [hres hp]
      have htail : outSec = .pub → res₁.tail = res₂.tail := fun hp => by rw [hres hp]
      cases hr : slot.role with
      | read =>
          exact writeSlots_sound hbc abs c₁ c₂ slots args res₁ res₂ hc hchk' hres
      | write =>
          have hst := argStore_sound hbc hc (haddrFn (Or.inr (Or.inl hr))) hhead (slot := slot)
          simp only [bind, Except.bind]
          cases h1 : arg.store bc₁ slot.width (res₁.headD 0) c₁ <;>
            cases h2 : arg.store bc₂ slot.width (res₂.headD 0) c₂ <;>
            simp only [h1, h2, ExceptCoreRel] at hst ⊢
          · exact hst
          · exact writeSlots_sound hbc (writeScalarArgAbs before abs slot outSec arg)
              _ _ slots args res₁.tail res₂.tail hst hchk' htail
      | readWrite =>
          have hst := argStore_sound hbc hc (haddrFn (Or.inr (Or.inr hr))) hhead (slot := slot)
          simp only [bind, Except.bind]
          cases h1 : arg.store bc₁ slot.width (res₁.headD 0) c₁ <;>
            cases h2 : arg.store bc₂ slot.width (res₂.headD 0) c₂ <;>
            simp only [h1, h2, ExceptCoreRel] at hst ⊢
          · exact hst
          · exact writeSlots_sound hbc (writeScalarArgAbs before abs slot outSec arg)
              _ _ slots args res₁.tail res₂.tail hst hchk' htail
      | address =>
          exact writeSlots_sound hbc abs c₁ c₂ slots args res₁ res₂ hc hchk' hres

private def writeVecArgAbs (before abs : AbsState) (slot : Slot) (outSec : Sec) : Arg → AbsState
  | .reg r => abs.writeGpr slot.width r outSec
  | .xmm x => abs.writeXmm x outSec
  | .mem addr => before.writeMem abs addr slot.bytes outSec
  | .imm _ => abs

theorem argStoreVec_sound {before abs : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ c₁ c₂ : Core} {slot : Slot} {arg : Arg} {outSec : Sec} {v₁ v₂ : RegVal}
    (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (haddr : ArgAddrPub before arg)
    (hv : outSec = .pub → v₁ = v₂) :
    ExceptCoreRel (writeVecArgAbs before abs slot outSec arg)
      textBase returnRip rsp₀
      (arg.storeVec bc₁ slot v₁ c₁) (arg.storeVec bc₂ slot v₂ c₂) := by
  cases arg with
  | reg r => exact writeGpr_sound hc slot.width r (fun hp => by rw [hv hp])
  | xmm x => exact writeXmm_sound hc x (fun hp => by rw [hv hp])
  | imm _ => exact hc
  | mem addr =>
      have haddrEq := memAddr_eval_eq hbc haddr
      simp only [Arg.storeVec, writeVecArgAbs, Slot.bytes, bind, Except.bind, pure, Except.pure]
      cases hvec : slot.vec with
      | true =>
          simp only [↓reduceIte]
          cases hw₁ : c₁.memory.write128? (addr.eval bc₁) v₁.asVec with
          | error f₁ =>
              cases hw₂ : c₂.memory.write128? (addr.eval bc₂) v₂.asVec with
              | error f₂ =>
                  unfold Memory.write128? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all [ExceptCoreRel]
              | ok m₂' =>
                  unfold Memory.write128? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all
          | ok m₁' =>
              cases hw₂ : c₂.memory.write128? (addr.eval bc₂) v₂.asVec with
              | error f₂ =>
                  unfold Memory.write128? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all
              | ok m₂' =>
                  rw [← haddrEq] at hw₂
                  exact writeMem_sound hbc hc
                    (write128?_memWriteRel hc.writable hw₁ hw₂ (fun hp => by rw [hv hp]))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hw₁ : c₁.memory.write? slot.width (addr.eval bc₁) v₁.asWord with
          | error f₁ =>
              cases hw₂ : c₂.memory.write? slot.width (addr.eval bc₂) v₂.asWord with
              | error f₂ =>
                  unfold Memory.write? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all [ExceptCoreRel]
              | ok m₂' =>
                  unfold Memory.write? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all
          | ok m₁' =>
              cases hw₂ : c₂.memory.write? slot.width (addr.eval bc₂) v₂.asWord with
              | error f₂ =>
                  unfold Memory.write? at hw₁ hw₂
                  rw [← haddrEq, ← hc.writable] at hw₂
                  split at hw₁ <;> simp_all
              | ok m₂' =>
                  rw [← haddrEq] at hw₂
                  exact writeMem_sound hbc hc
                    (write?_memWriteRel hc.writable hw₁ hw₂ (fun hp => by rw [hv hp]))

theorem writeVecSlots_sound {before : AbsState} {textBase returnRip rsp₀ : Word}
    {bc₁ bc₂ : Core} (hbc : CoreLowEquiv before textBase returnRip rsp₀ bc₁ bc₂)
    {outSec : Sec} :
    ∀ (abs : AbsState) (c₁ c₂ : Core) (slots : List Slot) (args : List Arg) (res₁ res₂ : List RegVal),
      CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂ →
      checkSlotAddresses before slots args = none →
      (outSec = .pub → res₁ = res₂) →
      ExceptCoreRel (writeVecSlotsAbs before outSec abs slots args) textBase returnRip rsp₀
        (writeVecSlots bc₁ c₁ slots args res₁) (writeVecSlots bc₂ c₂ slots args res₂)
  | abs, c₁, c₂, [], _, _, _, hc, _, _ => hc
  | abs, c₁, c₂, _ :: _, [], _, _, hc, _, _ => hc
  | abs, c₁, c₂, slot :: slots, arg :: args, res₁, res₂, hc, hchk, hres => by
      obtain ⟨haddrFn, hchk'⟩ := checkSlotAddresses_cons hchk
      unfold writeVecSlots writeVecSlotsAbs
      have hhead : outSec = .pub → res₁.headD (.vec 0) = res₂.headD (.vec 0) :=
        fun hp => by rw [hres hp]
      have htail : outSec = .pub → res₁.tail = res₂.tail := fun hp => by rw [hres hp]
      cases hr : slot.role with
      | read =>
          exact writeVecSlots_sound hbc abs c₁ c₂ slots args res₁ res₂ hc hchk' hres
      | write =>
          have hst := argStoreVec_sound hbc hc (haddrFn (Or.inr (Or.inl hr))) hhead (slot := slot)
          simp only [bind, Except.bind]
          cases h1 : arg.storeVec bc₁ slot (res₁.headD (.vec 0)) c₁ <;>
            cases h2 : arg.storeVec bc₂ slot (res₂.headD (.vec 0)) c₂ <;>
            simp only [h1, h2, ExceptCoreRel] at hst ⊢
          · exact hst
          · exact writeVecSlots_sound hbc (writeVecArgAbs before abs slot outSec arg)
              _ _ slots args res₁.tail res₂.tail hst hchk' htail
      | readWrite =>
          have hst := argStoreVec_sound hbc hc (haddrFn (Or.inr (Or.inr hr))) hhead (slot := slot)
          simp only [bind, Except.bind]
          cases h1 : arg.storeVec bc₁ slot (res₁.headD (.vec 0)) c₁ <;>
            cases h2 : arg.storeVec bc₂ slot (res₂.headD (.vec 0)) c₂ <;>
            simp only [h1, h2, ExceptCoreRel] at hst ⊢
          · exact hst
          · exact writeVecSlots_sound hbc (writeVecArgAbs before abs slot outSec arg)
              _ _ slots args res₁.tail res₂.tail hst hchk' htail
      | address =>
          exact writeVecSlots_sound hbc abs c₁ c₂ slots args res₁ res₂ hc hchk' hres

theorem writeImplicits_sound {textBase returnRip rsp₀ : Word} {outSec : Sec} :
    ∀ (abs : AbsState) (c₁ c₂ : Core) (imps : List Implicit) (res₁ res₂ : List Word),
      CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂ →
      (outSec = .pub → res₁ = res₂) →
      CoreLowEquiv (writeImplicitsAbs outSec abs imps) textBase returnRip rsp₀
        (writeImplicits c₁ imps res₁) (writeImplicits c₂ imps res₂)
  | abs, c₁, c₂, [], _, _, hc, _ => hc
  | abs, c₁, c₂, imp :: imps, res₁, res₂, hc, hres => by
      unfold writeImplicits writeImplicitsAbs
      cases hw : imp.role.writes with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact writeImplicits_sound abs c₁ c₂ imps res₁ res₂ hc hres
      | true =>
          simp only [↓reduceIte]
          exact writeImplicits_sound (abs.writeGpr imp.width imp.reg outSec)
            (c₁.writeReg imp.width imp.reg (res₁.headD 0))
            (c₂.writeReg imp.width imp.reg (res₂.headD 0))
            imps res₁.tail res₂.tail
            (writeGpr_sound hc imp.width imp.reg (fun hp => by rw [hres hp]))
            (fun hp => by rw [hres hp])

end IxCC.X86.Ct
