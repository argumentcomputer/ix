import IxCC.X86.Exe.Cells.Proof.PlaceCell
import IxCC.X86.Exe.Plain.Proof.SpecBig
import IxCC.X86.Linked

/-! # The cells shell's placement (`place_run`)

Blocks `place0`–`placeNext` of the cells shell against `X86.placeArgs`: the bump pointer and the
limit read from the region's context block and checked as the model checks them, then each
argument's slot visited in turn. A slot holding a tagged word is kept; a zero slot (an argument of
at least `2^63`) gets the address of a leaf cell placed at the bump pointer (`cell_run`). Every
failed check and every cell without room reports heap exhaustion.

The machine's bytes agree with the model's memory except at the five argument slots, which the
shell keeps on its stack and the model does not have; outside the region the model's memory is the
machine's at `place0`. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Cells

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (parseDigitsAux parseArgBytesBig parseArgsListBig)
open IxCC.Rt.Rc (classWords classBytes maxClass)
open SB CB ShellAt

/-- The bytes of the five argument slots. -/
def SlotByte (L : Layout) (a : Word) : Prop :=
  ∃ i < 5, ∃ j < 8, a = UInt64.ofNat (L.stackTop + 8 * i) + UInt64.ofNat j

/-- Outside the region. -/
def OffRegion (L : Layout) (a : Word) : Prop := a.toNat < L.regionStart ∨ L.regionStart + L.region ≤ a.toNat

/-! ## Arguments -/

theorem parse_digits : ∀ (a : List Nat) (acc n : Nat), parseDigitsAux acc a = some n →
    Digits a ∧ n = digVal acc a
  | [], acc, n, h => by
    refine ⟨fun x hx => by simp at hx, ?_⟩
    simp only [parseDigitsAux, Option.some.injEq] at h
    rw [← h]; rfl
  | b :: rest, acc, n, h => by
    simp only [parseDigitsAux] at h
    by_cases hb : 48 ≤ b ∧ b ≤ 57
    · simp only [hb, and_self, ↓reduceIte] at h
      obtain ⟨hd, hv⟩ := parse_digits rest _ n h
      refine ⟨fun x hx => ?_, hv⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hd x hx
    · simp only [hb, ↓reduceIte] at h
      cases h

theorem parse_list : ∀ (args : List (List Nat)) (ns : List Nat), parseArgsListBig args = .ok ns →
    ns.length = args.length ∧ ∀ (k : Nat) a, args[k]? = some a → Digits a ∧ ns[k]? = some (digVal 0 a)
  | [], ns, h => by
    simp only [parseArgsListBig, Plain.ParseArgsBig.ok.injEq] at h
    subst h
    exact ⟨rfl, fun k a h => by simp at h⟩
  | a :: rest, ns, h => by
    simp only [parseArgsListBig] at h
    split at h
    · rename_i n hn
      split at h
      · rename_i ns' hns
        simp only [Plain.ParseArgsBig.ok.injEq] at h
        subst h
        obtain ⟨hl, hk⟩ := parse_list rest ns' hns
        have hd : Digits a ∧ n = digVal 0 a := by
          unfold parseArgBytesBig at hn
          split at hn
          · cases hn
          · split at hn
            · cases hn
            · rename_i hp
              simp only [Plain.ParseBig.ok.injEq] at hn
              subst hn
              exact parse_digits _ 0 _ hp
        refine ⟨by simp [hl], fun k b hb => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          exact ⟨hd.1, by rw [hd.2]; rfl⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at hb ⊢
          exact hk k b hb
      · cases h
    · cases h

/-! ## Addresses -/

theorem bumpAddress_ctx (r : Word) : Rt.Rc.Procs.bumpAddress (r + 64) = r + UInt64.ofNat 24 := by
  unfold Rt.Rc.Procs.bumpAddress
  rw [UInt64.add_assoc]
  exact congrArg (r + ·) (by decide)

theorem limitAddress_ctx (r : Word) : Rt.Rc.Procs.limitAddress (r + 64) = r + UInt64.ofNat 32 := by
  unfold Rt.Rc.Procs.limitAddress
  rw [UInt64.add_assoc]
  exact congrArg (r + ·) (by decide)

theorem read64_same {m1 m2 : Memory} {a : Word} (h : ∀ o < 8, m1.bytes (a + UInt64.ofNat o) = m2.bytes (a + UInt64.ofNat o)) :
    m1.read64 a = m2.read64 a :=
  Memory.readLittle_congr _ _ _ _ h

section Cells

variable {input : X86.Exe.Input} (ce : Certified input)
include ce

/-- The layout's numbers the placement uses. -/
theorem lay :
    input.layout.stackTop + 40 + 0x1000 ≤ input.layout.regionStart ∧
    dataBase ≤ input.layout.stackTop ∧
    input.layout.stackTop + 40 ≤ dataBase + input.layout.stackArea ∧
    input.layout.regionStart = dataBase + input.layout.stackArea + 0x1000 ∧
    input.layout.region ≤ input.layout.regionArea ∧
    input.layout.regionStart + input.layout.regionArea ≤ 2 ^ 47 ∧
    fileBase + ce.bytes.size ≤ dataBase ∧
    input.arity ≤ 5 := by
  have hE := cellsExeAt ce
  obtain ⟨h256, -, hst, -, hrs, hra, hre, -⟩ := hE.numbers
  have e : (cellsSpec ce).layout = input.layout := rfl
  rw [e] at h256 hst hrs hra hre
  have hb : fileBase + ce.bytes.size ≤ dataBase := hE.below
  have ha : input.arity ≤ 5 := hE.arity
  refine ⟨by omega, by omega, by omega, hrs, hra, hre, hb, ha⟩

theorem slot_toNat {i j : Nat} (hi : i < 5) (hj : j < 8) :
    (UInt64.ofNat (input.layout.stackTop + 8 * i) + UInt64.ofNat j).toNat = input.layout.stackTop + 8 * i + j := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := lay ce
  rw [toNat_add_small _ _ (by rw [toNat_small (by omega)]; omega), toNat_small (by omega)]

theorem slot_range {y : Word} (h : SlotByte input.layout y) :
    input.layout.stackTop ≤ y.toNat ∧ y.toNat < input.layout.stackTop + 40 := by
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  rw [slot_toNat ce hi hj]
  omega

theorem not_slot {y : Word} (h : y.toNat < input.layout.stackTop ∨ input.layout.stackTop + 40 ≤ y.toNat) :
    ¬ SlotByte input.layout y := fun hs => by
  have := slot_range ce hs
  omega

theorem apart_off {y : Word} (h : OutsideSegments (cellsSpec ce).layout.segments y) :
    ¬ SlotByte input.layout y ∧ OffRegion input.layout y ∧
      (y.toNat < input.layout.regionStart ∨ input.layout.regionStart + input.layout.regionArea ≤ y.toNat) := by
  obtain ⟨hL1, hL2, hL3, -, hL5, -⟩ := lay ce
  have h1 := h (dataBase, input.layout.stackArea) (by simp [Layout.segments])
  have h2 := h (input.layout.regionStart, input.layout.regionArea) (by simp [Layout.segments])
  simp only at h1 h2
  exact ⟨not_slot ce (by omega), by unfold OffRegion; omega, h2⟩

theorem slot_ne {i j a b : Nat} (hi : i < 5) (hj : j < 5) (ha : a < 8) (hb : b < 8) (hij : i ≠ j) :
    UInt64.ofNat (input.layout.stackTop + 8 * i) + UInt64.ofNat a ≠
      UInt64.ofNat (input.layout.stackTop + 8 * j) + UInt64.ofNat b := fun e => by
  have := congrArg UInt64.toNat e
  rw [slot_toNat ce hi ha, slot_toNat ce hj hb] at this
  omega

/-- `placeHead`: past the last argument, the root's call. -/
theorem head_step (c : Core) {k : Nat} (hk : c.readReg .r15 = UInt64.ofNat k) (hk5 : k ≤ 5) :
    Goes (cellsAt ce) c ((cellsAt ce).addr 55 0) c
      ((cellsAt ce).addr (if input.arity ≤ k then 10 else 56) 0) := by
  have hb := cells_lt ce (b := 55)
  have k55 : blockAt (cellsAt ce).prog 55 = _ := CBk.block_placeHead (cellsSpec ce)
  have ha := (lay ce).2.2.2.2.2.2.2
  have har : (cellsSpec ce).arity = input.arity := rfl
  exact goes_cmpI' hb (j := 0) (by rw [k55]; try rfl) (by rw [k55]; try rfl) c (input.arity ≤ k)
    (by rw [holds_unsignedGe, sx_small (by omega), hk, toNat_small (by omega), toNat_small (by omega)])
    (by decide) (by decide)

/-- `placeSlot`: a nonzero slot is kept, a zero slot gets a cell. -/
theorem slot_step (c : Core) {k : Nat} {v : Word} (hk : c.readReg .r15 = UInt64.ofNat k)
    (hbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop)
    (hv : c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = v) :
    Goes (cellsAt ce) c ((cellsAt ce).addr 56 0) (c.setReg .rax v)
      ((cellsAt ce).addr (if v ≠ 0 then 57 else 58) 0) := by
  have hb := cells_lt ce (b := 56)
  have k56 : blockAt (cellsAt ce).prog 56 = _ := CBk.block_placeSlot (cellsSpec ce)
  have ev : (CB.atIdx .rbp 0 .r15 .eight).eval c = UInt64.ofNat (input.layout.stackTop + 8 * k) := by
    rw [eval_idx8 c (i := .r15) (by decide) hbp hk, ← UInt64.ofNat_add, Nat.zero_add]
  exact (goes_load64F hb (j := 0) (r := .rax) (a := CB.atIdx .rbp 0 .r15 .eight) (by rw [k56]; try rfl) c
    (by rw [ev]; exact hv)).trans
    (goes_ifNz' hb (j := 1) (by rw [k56]; try rfl) (by rw [k56]; try rfl) _ (v ≠ 0) (by simp only [rd_set, ↓reduceIte]; rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq])
      (by decide) (by decide))

/-- `placeNext`: the next argument. -/
theorem next_step (c : Core) {k : Nat} (hk : c.readReg .r15 = UInt64.ofNat k) :
    Goes (cellsAt ce) c ((cellsAt ce).addr 57 0) (c.setReg .r15 (UInt64.ofNat (k + 1)))
      ((cellsAt ce).addr 55 0) := by
  have hb := cells_lt ce (b := 57)
  have k57 : blockAt (cellsAt ce).prog 57 = _ := CBk.block_placeNext (cellsSpec ce)
  have g := (goes_alu hb (j := 0) (op := .add) (r := .r15) (src := .imm (UInt32.ofNat 1))
    (by rw [k57]; try rfl) c).trans (goes_jmp hb (by rw [k57]; try rfl) (by decide) (by rw [k57]; try rfl) _)
  simp only [AluOp.eval, AluSource.eval, hk, sx1, ← UInt64.ofNat_add] at g
  exact g

/-- **The slot loop** (`placeHead` on), from `acc.length` arguments placed: against
`Rt.placeNatArgs` on the model memory `m` for the remaining arguments. -/
theorem place_loop {D : Driver} (hDr : D.region = UInt64.ofNat input.layout.regionStart)
    {sp0 : Word} {args : List (List Nat)} {ns : List Nat} {core : Core}
    (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core) (hlenA : args.length = input.arity)
    (hlenN : ns.length = input.arity)
    (hpa : ∀ (k : Nat) a, args[k]? = some a → Digits a ∧ ns[k]? = some (digVal 0 a)) {lim : Nat}
    (hlimR : lim ≤ input.layout.regionStart + input.layout.region) :
    ∀ (t : Nat) (c : Core) (m : Memory) (acc : List Word), acc.length + t = input.arity →
      c.readReg .r15 = UInt64.ofNat acc.length → c.readReg .r9 = UInt64.ofNat lim →
      c.readReg .r8 = m.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24) →
      input.layout.regionStart + 640 ≤ (c.readReg .r8).toNat → (c.readReg .r8).toNat ≤ lim →
      m.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32) = UInt64.ofNat lim →
      (∀ r ∈ [GPR.r12, .r13, .r14, .rbp, .rsp], c.readReg r = core.readReg r) →
      (∀ y, ¬ SlotByte input.layout y → c.memory.bytes y = m.bytes y) →
      (∀ y, OffRegion input.layout y → m.bytes y = core.memory.bytes y) →
      (∀ j (hj : j < acc.length), c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) = acc[j]) →
      (∀ j, acc.length ≤ j → j < 5 → c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) =
        core.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j))) →
      match Rt.placeNatArgs D.ctx m (ns.drop acc.length) with
      | none => ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 55 0) c' ((cellsAt ce).addr 40 0) ∧
          ∀ y, OffRegion input.layout y → ¬ SlotByte input.layout y → c'.memory.bytes y = core.memory.bytes y
      | some (ws, m') => ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 55 0) c' ((cellsAt ce).addr 10 0) ∧
          (∀ r ∈ [GPR.r13, .r14, .rbp, .rsp], c'.readReg r = core.readReg r) ∧
          (∀ k < 5, c'.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = (acc ++ ws).getD k 0) ∧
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
    have g := head_step ce c h15 (by omega)
    rw [hk'] at g
    simp only [Nat.le_refl, ↓reduceIte] at g
    refine ⟨c, g, fun r hr => hregs r (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr ⊢
      rcases hr with h | h | h | h <;> simp [h]), fun k hk5 => ?_, hagree, hoff⟩
    rw [List.append_nil]
    by_cases hka : k < acc.length
    · rw [hdone k hka, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some]
    · rw [htodo k (by omega) hk5, hslots k hk5, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rfl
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
    have g0 := head_step ce c h15 (by omega)
    simp only [show ¬ input.arity ≤ acc.length by omega, ↓reduceIte] at g0
    have hbp : c.readReg .rbp = UInt64.ofNat input.layout.stackTop := by
      rw [hregs .rbp (by simp)]; exact hA.rbp
    have hsl : c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * acc.length)) = slotWord (digVal 0 a) := by
      rw [htodo _ (Nat.le_refl _) hk5, hslots _ hk5, List.getElem?_eq_getElem hkN, hnk]; rfl
    have g1 := slot_step ce c h15 hbp hsl
    have hD : D.ctx = D.region + 64 := rfl
    by_cases hsmall : digVal 0 a < 2 ^ 63
    · -- a tagged word: the slot is kept
      have hsw : slotWord (digVal 0 a) = UInt64.ofNat (2 * digVal 0 a + 1) := by
        simp only [slotWord, hsmall, ↓reduceIte]
      have hne : slotWord (digVal 0 a) ≠ 0 := by
        rw [hsw]; intro h
        have := congrArg UInt64.toNat h
        rw [toNat_small (by omega)] at this
        exact absurd this (by show 2 * digVal 0 a + 1 ≠ 0; omega)
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at g1
      have g2 := next_step ce (c.setReg .rax (slotWord (digVal 0 a))) (k := acc.length)
        (by rw [rd_set_ne c _ (by decide)]; exact h15)
      have hpna : Rt.placeNatArg D.ctx m (digVal 0 a) = some (UInt64.ofNat (2 * digVal 0 a + 1), m) := by
        simp only [Rt.placeNatArg, Rt.natWord, show digVal 0 a < Rt.natLimit from hsmall, ↓reduceIte]
      have hih := ih ((c.setReg .rax (slotWord (digVal 0 a))).setReg .r15 (UInt64.ofNat (acc.length + 1))) m
        (acc ++ [UInt64.ofNat (2 * digVal 0 a + 1)]) (by simp; omega)
        (by simp [rd_set]) (by simp [rd_set, h9]) (by simp [rd_set, h8]) (by simp [rd_set]; omega)
        (by simp [rd_set]; omega) hlimw
        (fun r hr => by
          have hne : r ≠ .r15 ∧ r ≠ .rax := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [rd_set_ne _ _ hne.1, rd_set_ne _ _ hne.2]
          exact hregs r hr)
        (fun y hy => hagree y hy) hoff
        (fun j hj => by
          simp only [List.length_append, List.length_singleton] at hj
          show c.memory.read64 _ = _
          by_cases hjk : j < acc.length
          · rw [List.getElem_append_left hjk]; exact hdone j hjk
          · have hje : j = acc.length := by omega
            subst hje
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            rw [hsl, hsw])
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
        rw [hsl' k hk, List.append_assoc]
        rfl
    · -- an argument of at least `2^63`: a leaf cell
      have hsw : slotWord (digVal 0 a) = 0 := by simp only [slotWord, hsmall, ↓reduceIte]
      simp only [hsw, ne_eq, not_true_eq_false, ↓reduceIte] at g1
      obtain ⟨argc, -, -, hcase, -, hargsB, hwords, hbytesA⟩ := hA.argv
      have hargc : argc = args.length + 1 := by
        rcases hcase with ⟨-, h⟩ | h
        · rw [h] at ha; simp at ha
        · exact h
      obtain ⟨-, hbA, hnulA⟩ := hargsB _ a ha
      have hcore : ∀ y, ¬ SlotByte input.layout y → OffRegion input.layout y →
          c.memory.bytes y = core.memory.bytes y :=
        fun y h1 h2 => (hagree y h1).trans (hoff y h2)
      have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
      have hbumpA : Rt.Rc.Procs.bumpAddress D.ctx = UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24 := by
        rw [hD, bumpAddress_ctx, hDr]
      have hbt : ∀ j < 8, (Rt.Rc.Procs.bumpAddress D.ctx + UInt64.ofNat j).toNat =
          input.layout.regionStart + 24 + j := fun j hj => by
        rw [hbumpA, UInt64.add_assoc, ← UInt64.ofNat_add, toNat_add_small _ _ (by rw [toNat_small hR0]; omega),
          toNat_small hR0]
        omega
      have hcell := cell_run ce (c.setReg .rax 0) (m := m) (ctx := D.ctx) (w := c.readReg .r8) (A := sp0 + 8)
        (p := core.memory.read64 (sp0 + UInt64.ofNat (8 * (acc.length + 2))))
        (lim := lim) (i := acc.length) (ds := a) (S := SlotByte input.layout)
        (by omega) hhi (by omega)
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
        (by
          show c.memory.read64 _ = core.memory.read64 _
          rw [show sp0 + 8 + UInt64.ofNat (8 + 8 * acc.length) = sp0 + UInt64.ofNat (8 * (acc.length + 2)) by
            rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
            exact congrArg (sp0 + UInt64.ofNat ·) (by omega)]
          apply read64_same
          intro o ho
          have hap := hwords (acc.length + 2) (by omega) o ho
          rw [UInt64.add_assoc, ← UInt64.ofNat_add]
          have hf := apart_off ce hap.1
          exact hcore _ hf.1 hf.2.1)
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
        (fun y hy => hagree y hy)
        (by rw [hbumpA]; exact h8.symm)
        (by rw [hD, limitAddress_ctx, hDr]; exact hlimw)
        (by rw [hbumpA, rd_set_ne c _ (by decide), hregs .r14 (by simp), hA.r14])
        (by rw [rd_set_ne c _ (by decide), hregs .r14 (by simp), hA.r14, toNat_small hR0]; omega)
        (fun y hy => .inl (by have := slot_range ce hy; omega))
        (fun j hj => not_slot ce (.inr (by rw [hbt j hj]; omega)))
        (fun j hj => ⟨acc.length, hk5, j, hj, by rw [rd_set_ne c _ (by decide), hbp, ← UInt64.ofNat_add]⟩)
      have hpna : Rt.placeNatArg D.ctx m (digVal 0 a) = Rt.placeLeaf D.ctx m (digVal 0 a) := by
        simp only [Rt.placeNatArg, Rt.natWord, show ¬ digVal 0 a < Rt.natLimit from hsmall, ↓reduceIte]
      simp only [Rt.placeNatArgs, hpna]
      rcases hpl : Rt.placeLeaf D.ctx m (digVal 0 a) with _ | ⟨w', m'⟩
      · simp only [hpl] at hcell ⊢
        obtain ⟨c', g', hfr⟩ := hcell
        refine ⟨c', g0.trans (g1.trans g'), fun y hy hs => ?_⟩
        rw [hfr y (by unfold OffRegion at hy; omega)]
        exact hcore y hs hy
      simp only [hpl] at hcell
      obtain ⟨c2, g2, hw', hag2, hsl2, hS2, hr82, hlo2, hhi2, hfrm, hk2⟩ := hcell
      subst hw'
      rw [rd_set_ne c _ (by decide), hbp, ← UInt64.ofNat_add] at hsl2 hS2
      have hr15 : c2.readReg .r15 = UInt64.ofNat acc.length := by
        rw [hk2 _ (by decide), rd_set_ne c _ (by decide)]; exact h15
      have g3 := next_step ce c2 hr15
      have hkeep : ∀ j, j < 5 → j ≠ acc.length →
          c2.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) =
            c.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * j)) := fun j hj5 hjk =>
        read64_same (fun o ho => hS2 _ ⟨j, hj5, o, ho, rfl⟩
          (fun o' ho' e => slot_ne ce hj5 hk5 ho ho' hjk e))
      have hih := ih (c2.setReg .r15 (UInt64.ofNat (acc.length + 1))) m' (acc ++ [c.readReg .r8])
        (by simp; omega) (by simp [rd_set])
        (by rw [rd_set_ne _ _ (by decide), hk2 _ (by decide), rd_set_ne c _ (by decide)]; exact h9)
        (by rw [rd_set_ne _ _ (by decide), hr82, hbumpA]; rfl)
        (by rw [rd_set_ne _ _ (by decide)]; omega)
        (by rw [rd_set_ne _ _ (by decide)]; exact hhi2)
        (by
          rw [← hlimw]
          apply read64_same
          intro o ho
          have ht : (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32 + UInt64.ofNat o).toNat =
              input.layout.regionStart + 32 + o := by
            rw [UInt64.add_assoc, ← UInt64.ofNat_add, toNat_add_small _ _ (by rw [toNat_small hR0]; omega),
              toNat_small hR0]
            omega
          apply hfrm _ (.inl (by rw [ht]; omega))
          intro j hj e
          have := congrArg UInt64.toNat e
          rw [ht, hbt j hj] at this
          omega)
        (fun r hr => by
          have hne : r ≠ .r15 ∧ r ∉ rCell ∧ r ≠ .rax := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [rd_set_ne _ _ hne.1, hk2 r hne.2.1, rd_set_ne c _ hne.2.2]
          exact hregs r hr)
        (fun y hy => hag2 y hy)
        (fun y hy => by
          rw [hfrm y (by unfold OffRegion at hy; omega) (fun j hj e => by
            have := congrArg UInt64.toNat e
            rw [hbt j hj] at this
            unfold OffRegion at hy
            omega)]
          exact hoff y hy)
        (fun j hj => by
          simp only [List.length_append, List.length_singleton] at hj
          show c2.memory.read64 _ = _
          by_cases hjk : j < acc.length
          · rw [List.getElem_append_left hjk, hkeep j (by omega) (by omega)]; exact hdone j hjk
          · have hje : j = acc.length := by omega
            subst hje
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            exact hsl2)
        (fun j hj hj5 => by
          simp only [List.length_append, List.length_singleton] at hj
          show c2.memory.read64 _ = _
          rw [hkeep j hj5 (by omega)]
          exact htodo j (by omega) hj5)
      simp only [List.length_append, List.length_singleton] at hih
      rcases hr : Rt.placeNatArgs D.ctx m' (List.drop (acc.length + 1) ns) with _ | ⟨ws, m''⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hfr⟩ := hih
        exact ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hfr⟩
      · simp only [hr] at hih ⊢
        obtain ⟨c', g', hr', hsl', hag', hoff'⟩ := hih
        refine ⟨c', g0.trans (g1.trans (g2.trans (g3.trans g'))), hr', fun k hk => ?_, hag', hoff'⟩
        rw [hsl' k hk, List.append_assoc]
        rfl



/-- `place0`–`placeInit`: the bump pointer and the limit read from the context block and checked
as `X86.placeArgs` checks them. -/
theorem checks_run (c : Core) {b l : Word} (hr14 : c.readReg .r14 = UInt64.ofNat input.layout.regionStart)
    (hb : c.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24) = b)
    (hl : c.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32) = l) :
    (¬ (b.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ b.toNat ∧ b.toNat ≤ l.toNat ∧
        l.toNat ≤ input.layout.regionStart + input.layout.region) →
      ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 50 0) c' ((cellsAt ce).addr 40 0) ∧ c'.memory = c.memory) ∧
    (b.toNat % 8 = 0 ∧ input.layout.regionStart + 640 ≤ b.toNat ∧ b.toNat ≤ l.toNat ∧
        l.toNat ≤ input.layout.regionStart + input.layout.region →
      ∃ c', Goes (cellsAt ce) c ((cellsAt ce).addr 50 0) c' ((cellsAt ce).addr 55 0) ∧ c'.memory = c.memory ∧
        c'.readReg .r8 = b ∧ c'.readReg .r9 = l ∧ c'.readReg .r15 = UInt64.ofNat 0 ∧
        ∀ r, r ∉ [GPR.rax, .r8, .r9, .r15] → c'.readReg r = c.readReg r) := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := lay ce
  have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
  have hb50 := cells_lt ce (b := 50)
  have k50 : blockAt (cellsAt ce).prog 50 = _ := CBk.block_place0 (cellsSpec ce)
  obtain ⟨d1, s1, a1, k1, m1⟩ := setStep (goes_load64F hb50 (j := 0) (r := .r8) (a := SB.at_ .r14 24) (v := b)
    (by rw [k50]; try rfl) c (by rw [eval_atd c .r14 (by decide), hr14]; exact hb))
  obtain ⟨d2, s2, a2, k2, m2⟩ := setStep (goes_load64F hb50 (j := 1) (r := .r9) (a := SB.at_ .r14 32) (v := l)
    (by rw [k50]; try rfl) d1 (by rw [eval_atd d1 .r14 (by decide), k1 _ (by decide), hr14, m1]; exact hl))
  obtain ⟨d3, s3, a3, k3, m3⟩ := setStep (goes_movR hb50 (j := 2) (d := .rax) (s := .r8)
    (by rw [k50]; try rfl) d2)
  rw [k2 _ (by decide), a1] at a3
  obtain ⟨d4, s4, a4, k4, m4⟩ := setStep (goes_alu hb50 (j := 3) (op := .and) (r := .rax)
    (src := .imm (UInt32.ofNat 7)) (by rw [k50]; try rfl) d3)
  simp only [AluOp.eval, AluSource.eval, a3, sx_small (show 7 < 2 ^ 31 by decide)] at a4
  have hand : (b &&& UInt64.ofNat 7).toNat = b.toNat % 8 := by
    rw [UInt64.toNat_and, toNat_small (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 3
  have r8_4 : d4.readReg .r8 = b := by rw [k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), a1]
  have r9_4 : d4.readReg .r9 = l := by rw [k4 _ (by decide), k3 _ (by decide), a2]
  have r14_4 : d4.readReg .r14 = UInt64.ofNat input.layout.regionStart := by
    rw [k4 _ (by decide), k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), hr14]
  have mem4 : d4.memory = c.memory := by rw [m4, m3, m2, m1]
  have g5 := goes_cmpI' hb50 (j := 4) (by rw [k50]; try rfl) (by rw [k50]; try rfl) d4 (b.toNat % 8 ≠ 0)
    (by
      rw [holds_ne, sx_small (by decide), a4, bne, beq_ofNat _ (by decide), hand]
      exact decide_not.symm)
    (by decide) (by decide)
  have g4 := s1.trans (s2.trans (s3.trans (s4.trans g5)))
  by_cases h1 : b.toNat % 8 ≠ 0
  · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte] at g4
    exact ⟨fun _ => ⟨d4, g4, mem4⟩, fun h => absurd h.1 h1⟩
  simp only [h1, ↓reduceIte] at g4
  have hb51 := cells_lt ce (b := 51)
  have k51 : blockAt (cellsAt ce).prog 51 = _ := CBk.block_place1 (cellsSpec ce)
  obtain ⟨d5, s5, a5, k5, m5⟩ := setStep (goes_lea hb51 (j := 0) (r := .rax) (a := SB.at_ .r14 640)
    (by rw [k51]; try rfl) d4)
  rw [eval_atd d4 .r14 (by decide), r14_4, ← UInt64.ofNat_add] at a5
  have g6 := goes_cmpR' hb51 (j := 1) (by rw [k51]; try rfl) (by rw [k51]; try rfl) d5
    (b.toNat < input.layout.regionStart + 640)
    (by rw [holds_unsignedLt, a5, k5 .r8 (by decide), r8_4, toNat_small (by omega)]) (by decide) (by decide)
  have g5' := g4.trans (s5.trans g6)
  by_cases h2 : b.toNat < input.layout.regionStart + 640
  · simp only [h2, ↓reduceIte] at g5'
    exact ⟨fun _ => ⟨d5, g5', by rw [m5, mem4]⟩, fun h => absurd h.2.1 (by omega)⟩
  simp only [h2, ↓reduceIte] at g5'
  have hb52 := cells_lt ce (b := 52)
  have k52 : blockAt (cellsAt ce).prog 52 = _ := CBk.block_place2 (cellsSpec ce)
  have g7 := goes_cmpR' hb52 (j := 0) (by rw [k52]; try rfl) (by rw [k52]; try rfl) d5 (l.toNat < b.toNat)
    (by rw [holds_unsignedGt, k5 .r8 (by decide), k5 .r9 (by decide), r8_4, r9_4]) (by decide) (by decide)
  have g6' := g5'.trans g7
  by_cases h3 : l.toNat < b.toNat
  · simp only [h3, ↓reduceIte] at g6'
    exact ⟨fun _ => ⟨d5, g6', by rw [m5, mem4]⟩, fun h => absurd h.2.2.1 (by omega)⟩
  simp only [h3, ↓reduceIte] at g6'
  have hb53 := cells_lt ce (b := 53)
  have k53 : blockAt (cellsAt ce).prog 53 = _ := CBk.block_place3 (cellsSpec ce)
  obtain ⟨d6, s6, a6, k6, m6⟩ := setStep (goes_movI hb53 (j := 0) (r := .rax)
    (v := input.layout.regionStart + input.layout.region) (by rw [k53]; try rfl) d5)
  have g8 := goes_cmpR' hb53 (j := 1) (by rw [k53]; try rfl) (by rw [k53]; try rfl) d6
    (input.layout.regionStart + input.layout.region < l.toNat)
    (by rw [holds_unsignedGt, a6, k6 .r9 (by decide), k5 .r9 (by decide), r9_4, toNat_small (by omega)])
    (by decide) (by decide)
  have g7' := g6'.trans (s6.trans g8)
  by_cases h4 : input.layout.regionStart + input.layout.region < l.toNat
  · simp only [h4, ↓reduceIte] at g7'
    exact ⟨fun _ => ⟨d6, g7', by rw [m6, m5, mem4]⟩, fun h => absurd h.2.2.2 (by omega)⟩
  simp only [h4, ↓reduceIte] at g7'
  have hb54 := cells_lt ce (b := 54)
  have k54 : blockAt (cellsAt ce).prog 54 = _ := CBk.block_placeInit (cellsSpec ce)
  obtain ⟨d7, s7, a7, k7, m7⟩ := setStep (goes_movI hb54 (j := 0) (r := .r15) (v := 0)
    (by rw [k54]; try rfl) d6)
  have g9 := goes_jmp hb54 (by rw [k54]; try rfl) (by decide) (by rw [k54]; try rfl) d7
  refine ⟨fun h => absurd ⟨by omega, by omega, by omega, by omega⟩ h, fun _ =>
    ⟨d7, g7'.trans (s7.trans g9), by rw [m7, m6, m5, mem4], ?_, ?_, a7, fun r hr => ?_⟩⟩
  · rw [k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), r8_4]
  · rw [k7 _ (by decide), k6 _ (by decide), k5 _ (by decide), r9_4]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
    rw [k7 r hr.2.2.2, k6 r hr.1, k5 r hr.1, k4 r hr.1, k3 r hr.1, k2 r hr.2.2.1, k1 r hr.2.1]

theorem off_of_inRegion {D : Driver} (hDr : D.region = UInt64.ofNat input.layout.regionStart)
    (hDs : D.size = UInt64.ofNat input.layout.region) {a : Word} (ha : D.inRegion a = false) :
    OffRegion input.layout a := by
  obtain ⟨-, -, -, -, hL5, hL6, -⟩ := lay ce
  unfold Driver.inRegion at ha
  rw [hDr, hDs, toNat_small (by omega), toNat_small (by omega)] at ha
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
  unfold OffRegion
  omega

omit ce in
theorem heap_eq : X86.Exe.B.message .heap = 40 := by decide

/-- **The placement** (`place0` to the root's call): against `X86.placeArgs` on the machine's
bytes. When the model places the arguments, the shell reaches the root's call with the frame and
region registers set, the slots holding the placed words, and its bytes those of the model's
memory except at the slots; the model's memory is the machine's outside the region. When the model
has no room, the shell reports heap exhaustion having moved no byte outside the region and the
slots. -/
theorem place_run {D : Driver} (hDr : D.region = UInt64.ofNat input.layout.regionStart)
    (hDs : D.size = UInt64.ofNat input.layout.region)
    {sp0 : Word} {args : List (List Nat)} (_hargs : ArgsOk args) {ns : List Nat}
    (hp : Plain.parseArgsListBig args = .ok ns) (hlen : args.length = input.arity)
    {core : Core} {fl : ByteEval.Flags} (hA : ArgsDone (cellsAt ce) (cellsSpec ce) sp0 args ns core) :
    (match X86.placeArgs D core.memory.bytes ns with
     | none => ∃ n core' fl',
        ByteEval.run ce.bytes fetchBase n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ =
          .ok ⟨core', (cellsAt ce).addr (X86.Exe.B.message .heap) 0, fl'⟩ ∧
        FileIn (cellsAt ce) core'.memory ∧
        ∀ a, D.inRegion a = false → ¬ SlotByte input.layout a → core'.memory.bytes a = core.memory.bytes a
     | some (ws, m) => ∃ n core' fl',
        ByteEval.run ce.bytes fetchBase n ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ =
          .ok ⟨core', (cellsAt ce).addr X86.Exe.B.callRoot 0, fl'⟩ ∧
        core'.readReg .rbp = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r13 = UInt64.ofNat input.layout.stackTop ∧
        core'.readReg .r14 = UInt64.ofNat input.layout.regionStart ∧
        core'.readReg .rsp = UInt64.ofNat input.layout.shellTop ∧
        (∀ k < 5, core'.memory.read64 (UInt64.ofNat (input.layout.stackTop + 8 * k)) = ws.getD k 0) ∧
        FileIn (cellsAt ce) core'.memory ∧
        (∀ a, ¬ SlotByte input.layout a → core'.memory.bytes a = m.bytes a) ∧
        ∀ a, D.inRegion a = false → m.bytes a = core.memory.bytes a) ∨
    ∃ m, FaultsWithin ce.bytes ⟨core, (cellsAt ce).addr B.place0 0, fl⟩ m := by
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8⟩ := lay ce
  have hR0 : input.layout.regionStart < 2 ^ 64 := by omega
  have hZ : input.layout.region < 2 ^ 64 := by omega
  obtain ⟨hlenN', hpa⟩ := parse_list args ns hp
  have hlenN : ns.length = input.arity := by omega
  have hr14 : core.readReg .r14 = UInt64.ofNat input.layout.regionStart := hA.r14
  have e50 : (cellsAt ce).addr B.place0 0 = (cellsAt ce).addr 50 0 := rfl
  rw [heap_eq, e50]
  have hm0 : ∀ a, (⟨core.memory.bytes, fun _ => true, fun _ => true⟩ : Memory).read64 a = core.memory.read64 a :=
    fun a => read64_same (fun _ _ => rfl)
  have hpe : X86.placeArgs D core.memory.bytes ns =
      if (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat % 8 = 0 ∧
          input.layout.regionStart + 640 ≤
            (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ∧
          (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ≤
            (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ∧
          (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ≤
            input.layout.regionStart + input.layout.region then
        Rt.placeNatArgs D.ctx ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ ns else none := by
    unfold X86.placeArgs
    simp only [hm0, hDr, hDs, toNat_small hR0, toNat_small hZ]
    rfl
  rw [hpe]
  have hc := checks_run ce core hr14 rfl rfl
  have hfile : ∀ c' : Core, (∀ y, OffRegion input.layout y → ¬ SlotByte input.layout y →
      c'.memory.bytes y = core.memory.bytes y) → FileIn (cellsAt ce) c'.memory := fun c' h i hi => by
    have hi' : i < ce.bytes.size := hi
    rw [h _ (.inl (by rw [toNat_small (by omega)]; omega)) (not_slot ce (.inl (by rw [toNat_small (by omega)]; omega)))]
    exact hA.file i hi
  rcases (Classical.em ((core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat % 8 = 0 ∧
      input.layout.regionStart + 640 ≤
        (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ∧
      (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 24)).toNat ≤
        (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ∧
      (core.memory.read64 (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat ≤
        input.layout.regionStart + input.layout.region)).symm with hP | hP
  · simp only [hP, ↓reduceIte]
    obtain ⟨c', g', hm'⟩ := hc.1 hP
    rcases g' fl with ⟨n, fl', hrun⟩ | hf
    · exact .inl ⟨n, c', fl', hrun, hfile c' (fun y _ _ => by rw [hm']), fun a _ _ => by rw [hm']⟩
    · exact .inr hf
  simp only [hP, and_self, ↓reduceIte]
  obtain ⟨c55, g55, hm55, h8, h9, h15, hk55⟩ := hc.2 hP
  have hloop := place_loop ce hDr hA hlen hlenN hpa (lim := (core.memory.read64
      (UInt64.ofNat input.layout.regionStart + UInt64.ofNat 32)).toNat) (by omega) input.arity c55
    ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ [] (by simp) (by rw [h15]; rfl)
    (by rw [h9, UInt64.ofNat_toNat]) (by rw [h8, hm0]) (by rw [h8]; omega) (by rw [h8]; omega)
    (by rw [hm0, UInt64.ofNat_toNat])
    (fun r hr => hk55 r (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide))
    (fun y _ => by rw [hm55]) (fun y _ => rfl) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ _ => by rw [hm55])
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hloop
  rcases hr : Rt.placeNatArgs D.ctx ⟨core.memory.bytes, fun _ => true, fun _ => true⟩ ns with _ | ⟨ws, m'⟩
  · simp only [hr] at hloop ⊢
    obtain ⟨c', g', hfr⟩ := hloop
    rcases (g55.trans g') fl with ⟨n, fl', hrun⟩ | hf
    · exact .inl ⟨n, c', fl', hrun, hfile c' hfr,
        fun a ha hs => hfr a (off_of_inRegion ce hDr hDs ha) hs⟩
    · exact .inr hf
  · simp only [hr] at hloop ⊢
    obtain ⟨c', g', hr', hsl', hag', hoff'⟩ := hloop
    rcases (g55.trans g') fl with ⟨n, fl', hrun⟩ | hf
    · refine .inl ⟨n, c', fl', hrun, (hr' .rbp (by simp)).trans hA.rbp, (hr' .r13 (by simp)).trans hA.r13,
        (hr' .r14 (by simp)).trans hA.r14, (hr' .rsp (by simp)).trans hA.rsp, hsl',
        hfile c' (fun y hy hs => (hag' y hs).trans (hoff' y hy)), hag',
        fun a ha => hoff' a (off_of_inRegion ce hDr hDs ha)⟩
    · exact .inr hf

end Cells

end IxCC.X86.Exe.Cells
